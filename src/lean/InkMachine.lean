import SkillModel

/-! Local inference and scoped sweeps on an oriented integer grid. -/

namespace Ink

open SkillModel

/-- A site on the oriented integer grid. -/
abbrev Site := Int × Int

/-- Bounds on the glyph alphabet, local window, table arity, and row count. -/
structure Limits where
  glyphs : Nat
  radius : Nat
  arity : Nat
  rows : Nat

variable {limits : Limits}

/-- A glyph within the fixed alphabet. -/
abbrev Glyph (limits : Limits) := Fin limits.glyphs

/-- A site relative to the cursor within the square local window. -/
abbrev Offset (limits : Limits) :=
  {offset : Site // offset.1.natAbs ≤ limits.radius ∧ offset.2.natAbs ≤ limits.radius}

/-- The visible ink and the current cursor position. -/
structure Board (limits : Limits) where
  ink : Site → Option (Glyph limits)
  pos : Site

/-- Translate a site by a relative offset. -/
def shift (site offset : Site) : Site := (site.1 + offset.1, site.2 + offset.2)

/-- Read the ink at an offset from the cursor. -/
def sample (board : Board limits) (offset : Offset limits) : Option (Glyph limits) :=
  board.ink (shift board.pos offset.val)

/-- A bounded, canonical local relation with a designated target column. -/
structure Table (limits : Limits) where
  target : Offset limits
  inputs : List (Offset limits)
  ordered : inputs.Pairwise (fun first second =>
    first.val.1 < second.val.1 ∨ (first.val.1 = second.val.1 ∧ first.val.2 < second.val.2))
  distinct : (target :: inputs).Nodup
  small : inputs.length + 1 ≤ limits.arity
  rows : List (Glyph limits × List (Glyph limits))
  bounded : rows.length ≤ limits.rows
  proper : rows.Pairwise (fun first second => (first.1 :: first.2) < (second.1 :: second.2)) ∧
    ∀ row ∈ rows, row.2.length = inputs.length

/-- Each sampled operand must match its column or be blank. -/
def agrees (samples : List (Option (Glyph limits))) (columns : List (Glyph limits)) : Bool :=
  (samples.zip columns).all fun (observed, glyph) => observed.isNone || observed == some glyph

/-- A nonempty list proposes a result only when all its entries agree. -/
def unanimous {Value : Type} [DecidableEq Value] : List Value → Option Value
  | [] => none
  | first :: rest => if rest.all (· == first) then some first else none

/-- Fill a fresh target when the supported rows unanimously determine its glyph. -/
def fill (table : Table limits) (board : Board limits) : Option (Board limits) := do
  guard (sample board table.target).isNone
  let samples := table.inputs.map (sample board)
  let support := table.rows.filter fun row => agrees samples row.2
  let glyph ← unanimous (support.map Prod.fst)
  let target := shift board.pos table.target.val
  return { board with ink := fun site => if site = target then some glyph else board.ink site }

/-- One compass step of Manhattan length one. -/
abbrev UnitStep := {step : Site // step.1.natAbs + step.2.natAbs = 1}

/-- A block of movement, local inference, and guarded body calls. -/
inductive Code (limits : Limits) where
  | stop
  | move (step : UnitStep) (rest : Code limits)
  | inferAt (table : Table limits) (rest : Code limits)
  | sweep (guardOffset : Offset limits) (body rest : Code limits)

/-- An accounting interval keyed by a local instruction. -/
abbrev Event (limits : Limits) := Moment (Code limits)

/-- Movement takes one tick with no binding or held slot. -/
def walk : Event limits := ⟨1, none, 0, []⟩

/-- Inference samples the ports, scans every row, and deposits the resulting glyph. -/
def lookup (table : Table limits) : Event limits :=
  let ports := table.inputs.length + 1
  let key := Code.inferAt table .stop
  ⟨ports + ports * table.rows.length + 1, some key, ports, [[key]]⟩

/-- A guard samples and dispatches while holding the sampled status. -/
def test (guardOffset : Offset limits) (body : Code limits) : Event limits :=
  let key := Code.sweep guardOffset body .stop
  ⟨2, some key, 1, [[key]]⟩

/-- A body runs with its caller's return slot and guard binding still live. -/
def inside (guardOffset : Offset limits) (body : Code limits) (trace : Trace (Code limits)) :
    Trace (Code limits) :=
  suspend 1 [Code.sweep guardOffset body .stop] trace

/-- Returning takes one tick and retains the guard binding through the transfer. -/
def resumeAt (guardOffset : Offset limits) (body : Code limits) : Event limits :=
  ⟨1, none, 1, [[Code.sweep guardOffset body .stop]]⟩

/-- The written outline visits each body once and accounts for its suspended caller. -/
def outline : Code limits → Trace (Code limits)
  | .stop => []
  | .move _ rest => walk :: outline rest
  | .inferAt table rest => lookup table :: outline rest
  | .sweep offset body rest =>
    test offset body :: (inside offset body (outline body) ++ resumeAt offset body :: outline rest)

/-- Instruction tokens with explicit delimiters for each sweep body. -/
inductive Token (limits : Limits) where
  | move (step : UnitStep)
  | rule (table : Table limits)
  | enter (guardOffset : Offset limits)
  | leave

/-- Expand a block into its complete token spelling. -/
def tokens : Code limits → List (Token limits)
  | .stop => []
  | .move step rest => .move step :: tokens rest
  | .inferAt table rest => .rule table :: tokens rest
  | .sweep offset body rest => .enter offset :: (tokens body ++ .leave :: tokens rest)

/-- Evaluate with a recursion-depth budget, retesting sweeps at the returned cursor. -/
def eval : Nat → Code limits → Board limits → Option (Board limits × Trace (Code limits))
  | 0, _, _ => none
  | _ + 1, .stop, board => some (board, [])
  | fuel + 1, .move step rest, board => do
    let (output, trace) ← eval fuel rest { board with pos := shift board.pos step.val }
    return (output, walk :: trace)
  | fuel + 1, .inferAt table rest, board => do
    let updated ← fill table board
    let (output, trace) ← eval fuel rest updated
    return (output, lookup table :: trace)
  | fuel + 1, .sweep offset body rest, board => do
    if (sample board offset).isSome then
      let (returned, bodyTrace) ← eval fuel body board
      let (output, trace) ← eval fuel (.sweep offset body rest) returned
      return (output, test offset body :: (inside offset body bodyTrace ++ resumeAt offset body :: trace))
    else
      let (output, trace) ← eval fuel rest board
      return (output, test offset body :: trace)

/-- The computation exposes successful executions at any sufficient depth budget. -/
def machine (limits : Limits) : Computation (Board limits) (Code limits) (Code limits) (Token limits) where
  outline := outline
  spelling := tokens
  run := fun code input output trace => ∃ fuel, eval fuel code input = some (output, trace)

/-- Increasing the recursion-depth budget preserves every successful result and trace. -/
theorem eval_stable {fuel extra : Nat} (enough : fuel ≤ extra)
    {code : Code limits} {input output : Board limits} {trace : Trace (Code limits)}
    (ran : eval fuel code input = some (output, trace)) :
    eval extra code input = some (output, trace) := by
  induction fuel generalizing extra code input output trace with
  | zero => simp [eval] at ran
  | succ fuel ih =>
    cases extra with
    | zero => omega
    | succ extra =>
      have stableChild := @ih extra (by omega)
      cases code <;> simp only [eval, bind, Option.bind, pure] at ran ⊢
      all_goals repeat' split at ran
      all_goals simp_all <;> grind

/-- Every interval of a successful evaluation occurs in the program's written outline. -/
theorem eval_included {fuel : Nat} {code : Code limits}
    {input output : Board limits} {trace : Trace (Code limits)}
    (ran : eval fuel code input = some (output, trace)) :
    ∀ moment ∈ trace, moment ∈ outline code := by
  induction fuel generalizing code input output trace with
  | zero => simp [eval] at ran
  | succ fuel ih =>
    cases code <;> simp only [eval, bind, Option.bind, pure] at ran
    all_goals repeat' split at ran
    all_goals simp_all [outline, inside, suspend] <;> grind [outline, inside, suspend]

private def depthStep : Token limits → Int
  | .enter _ => 1
  | .leave => -1
  | _ => 0

private def depthChange (spelling : List (Token limits)) : Int :=
  (spelling.map depthStep).sum

private theorem depth_append (first second : List (Token limits)) :
    depthChange (first ++ second) = depthChange first + depthChange second := by
  simp [depthChange, List.sum_append]

private theorem tokens_balanced (code : Code limits) :
    depthChange (tokens code) = 0 ∧
      ∀ prefixTokens suffixTokens, tokens code = prefixTokens ++ suffixTokens →
        0 ≤ depthChange prefixTokens := by
  induction code with
  | stop =>
    refine ⟨rfl, ?_⟩
    intro prefixTokens suffixTokens spelling
    simp [tokens] at spelling
    simp [spelling.1, depthChange]
  | move step rest ih =>
    refine ⟨by simpa [tokens, depthChange, depthStep] using ih.1, ?_⟩
    intro prefixTokens suffixTokens spelling
    cases prefixTokens with
    | nil => exact Int.le_refl 0
    | cons head prefixTokens =>
      simp only [tokens, List.cons_append, List.cons.injEq] at spelling
      obtain ⟨rfl, remaining⟩ := spelling
      simpa [depthChange, depthStep] using ih.2 _ _ remaining
  | inferAt table rest ih =>
    refine ⟨by simpa [tokens, depthChange, depthStep] using ih.1, ?_⟩
    intro prefixTokens suffixTokens spelling
    cases prefixTokens with
    | nil => exact Int.le_refl 0
    | cons head prefixTokens =>
      simp only [tokens, List.cons_append, List.cons.injEq] at spelling
      obtain ⟨rfl, remaining⟩ := spelling
      simpa [depthChange, depthStep] using ih.2 _ _ remaining
  | sweep offset body rest bodyBalanced restBalanced =>
    have closed : depthChange (Token.leave :: tokens rest) = -1 := by
      simpa [depthChange, depthStep] using congrArg (fun depth : Int => -1 + depth) restBalanced.1
    have entered (tail : List (Token limits)) :
        depthChange (.enter offset :: tail) = 1 + depthChange tail := rfl
    refine ⟨by rw [tokens, entered, depth_append, bodyBalanced.1, closed]; decide, ?_⟩
    intro prefixTokens suffixTokens spelling
    cases prefixTokens with
    | nil => exact Int.le_refl 0
    | cons head prefixTokens =>
      simp only [tokens, List.cons_append, List.cons.injEq] at spelling
      obtain ⟨rfl, remaining⟩ := spelling
      rw [entered]
      rcases List.append_eq_append_iff.mp remaining with ⟨extra, rfl, leftover⟩ | ⟨extra, bodySplit, _⟩
      · cases extra with
        | nil => simp [bodyBalanced.1]
        | cons token extra =>
          obtain ⟨rfl, tail⟩ := List.cons.inj leftover
          have nonnegative := restBalanced.2 _ _ tail
          rw [depth_append, bodyBalanced.1]
          change 0 ≤ 1 + (0 + (-1 + depthChange extra))
          omega
      · have nonnegative := bodyBalanced.2 _ _ bodySplit
        omega

-- The part of a balanced body after a prefix cannot offset the enclosing return.
private theorem fragment_before_leave {source : Code limits}
    {remaining tail suffixTokens : List (Token limits)} (depth : depthChange remaining ≤ 0)
    (spelling : remaining ++ .leave :: tail = tokens source ++ suffixTokens) :
    ∃ leftover, remaining = tokens source ++ leftover := by
  rcases List.append_eq_append_iff.mp spelling with ⟨extra, sourceEq, leftover⟩ | ⟨extra, same, _⟩
  · cases extra with
    | nil => exact ⟨[], by simpa using sourceEq.symm⟩
    | cons token extra =>
      obtain ⟨rfl, _⟩ := List.cons.inj leftover
      have nonnegative := (tokens_balanced source).2 (remaining ++ [.leave]) extra
        (by simpa [List.append_assoc] using sourceEq)
      rw [depth_append] at nonnegative
      change 0 ≤ depthChange remaining + (-1) at nonnegative
      omega
  · exact ⟨extra, same⟩

private theorem delimited_eq {first second : Code limits}
    {firstTail secondTail : List (Token limits)}
    (spelling : tokens first ++ .leave :: firstTail = tokens second ++ .leave :: secondTail) :
    tokens first = tokens second ∧ firstTail = secondTail := by
  obtain ⟨leftover, shorter⟩ := fragment_before_leave (by simp [(tokens_balanced first).1]) spelling
  obtain ⟨other, longer⟩ := fragment_before_leave (by simp [(tokens_balanced second).1]) spelling.symm
  have shorterLength := congrArg List.length shorter
  have longerLength := congrArg List.length longer
  simp only [List.length_append] at shorterLength longerLength
  have empty : leftover = [] := List.length_eq_zero_iff.mp (by omega)
  have bodies : tokens first = tokens second := by simpa [empty] using shorter
  rw [bodies] at spelling
  exact ⟨bodies, (List.cons.inj (List.append_cancel_left spelling)).2⟩

/-- The token spelling uniquely determines the code. -/
theorem tokens_injective {first second : Code limits}
    (spelling : tokens first = tokens second) : first = second := by
  induction first generalizing second with
  | stop => cases second <;> simp_all [tokens]
  | move step rest ih =>
    cases second <;> simp [tokens] at spelling ⊢
    exact ⟨spelling.1, ih spelling.2⟩
  | inferAt table rest ih =>
    cases second <;> simp [tokens] at spelling ⊢
    exact ⟨spelling.1, ih spelling.2⟩
  | sweep offset body rest bodyIH restIH =>
    cases second with
    | sweep otherOffset otherBody otherRest =>
      obtain ⟨sameHead, delimited⟩ := List.cons.inj spelling
      have sameOffset := Token.enter.inj sameHead
      subst otherOffset
      obtain ⟨bodies, rests⟩ := delimited_eq delimited
      rw [bodyIH bodies, restIH rests]
    | stop | move | inferAt => simp [tokens] at spelling

private def HasDirect (key code : Code limits) : Prop :=
  ∃ moment ∈ outline code, moment.direct = some key

private theorem direct_move {key rest : Code limits} {step : UnitStep} :
    HasDirect key (.move step rest) ↔ HasDirect key rest := by
  simp [HasDirect, outline, walk]

private theorem direct_infer {key rest : Code limits} {table : Table limits} :
    HasDirect key (.inferAt table rest) ↔ Code.inferAt table .stop = key ∨ HasDirect key rest := by
  simp [HasDirect, outline, lookup]

private theorem direct_sweep {key body rest : Code limits} {offset : Offset limits} :
    HasDirect key (.sweep offset body rest) ↔
      Code.sweep offset body .stop = key ∨ HasDirect key body ∨ HasDirect key rest := by
  constructor
  · rintro ⟨moment, member, direct⟩
    rcases List.mem_cons.mp member with rfl | afterTest
    · exact Or.inl (Option.some.inj direct)
    · rcases List.mem_append.mp afterTest with inBody | afterBody
      · obtain ⟨child, childMember, rfl⟩ := List.mem_map.mp inBody
        exact Or.inr (Or.inl ⟨child, childMember, direct⟩)
      · rcases List.mem_cons.mp afterBody with rfl | inRest
        · simp [resumeAt] at direct
        · exact Or.inr (Or.inr ⟨moment, inRest, direct⟩)
  · rintro (rfl | ⟨child, member, direct⟩ | ⟨moment, member, direct⟩)
    · exact ⟨test offset body, List.mem_cons_self, rfl⟩
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map_of_mem member)), direct⟩
    · exact ⟨moment, List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ member)), direct⟩

private theorem fragment_direct {source target key : Code limits}
    {prefixTokens suffixTokens : List (Token limits)}
    (spelling : tokens target = prefixTokens ++ tokens source ++ suffixTokens)
    (direct : HasDirect key source) : HasDirect key target := by
  induction target generalizing source prefixTokens suffixTokens with
  | stop =>
    cases source <;> simp_all [tokens, HasDirect, outline]
  | move step rest ih =>
    apply direct_move.mpr
    cases prefixTokens with
    | cons head prefixTokens =>
      exact ih (List.cons.inj spelling).2 direct
    | nil =>
      cases source with
      | stop => simp [HasDirect, outline] at direct
      | move sourceStep sourceRest =>
        exact ih (prefixTokens := []) (List.cons.inj spelling).2 (direct_move.mp direct)
      | inferAt | sweep => simp [tokens] at spelling
  | inferAt table rest ih =>
    apply direct_infer.mpr
    cases prefixTokens with
    | cons head prefixTokens =>
      exact Or.inr (ih (List.cons.inj spelling).2 direct)
    | nil =>
      cases source with
      | stop => simp [HasDirect, outline] at direct
      | inferAt sourceTable sourceRest =>
        obtain ⟨sameHead, sameRest⟩ := List.cons.inj spelling
        have sameTable : table = sourceTable := Token.rule.inj sameHead
        subst sourceTable
        rcases direct_infer.mp direct with localKey | inRest
        · exact Or.inl localKey
        · exact Or.inr (ih (prefixTokens := []) sameRest inRest)
      | move | sweep => simp [tokens] at spelling
  | sweep offset body rest bodyIH restIH =>
    apply direct_sweep.mpr
    cases prefixTokens with
    | nil =>
      cases source with
      | stop => simp [HasDirect, outline] at direct
      | sweep sourceOffset sourceBody sourceRest =>
        have delimited : Token.enter offset :: (tokens body ++ .leave :: tokens rest) =
            .enter sourceOffset :: (tokens sourceBody ++ .leave :: (tokens sourceRest ++ suffixTokens)) := by
          simpa [tokens, List.append_assoc] using spelling
        obtain ⟨sameHead, sameTail⟩ := List.cons.inj delimited
        have sameOffset : offset = sourceOffset := Token.enter.inj sameHead
        obtain ⟨sameBody, sameRest⟩ := delimited_eq sameTail
        subst sourceOffset
        have sameCode := tokens_injective sameBody
        subst sourceBody
        rcases direct_sweep.mp direct with localKey | inBody | inRest
        · exact Or.inl localKey
        · exact Or.inr (Or.inl inBody)
        · exact Or.inr (Or.inr (restIH (prefixTokens := []) sameRest inRest))
      | move | inferAt => simp [tokens] at spelling
    | cons head prefixTokens =>
      have splitAtHead : tokens body ++ .leave :: tokens rest =
          prefixTokens ++ (tokens source ++ suffixTokens) := by
        have tail : tokens body ++ .leave :: tokens rest =
            (prefixTokens ++ tokens source) ++ suffixTokens := (List.cons.inj spelling).2
        rw [List.append_assoc] at tail
        exact tail
      rcases List.append_eq_append_iff.mp splitAtHead with
        ⟨extra, rfl, afterBody⟩ | ⟨remaining, bodySplit, afterPrefix⟩
      · cases extra with
        | nil =>
          have contained := fragment_before_leave (remaining := []) (Int.le_refl 0) afterBody
          obtain ⟨leftover, empty⟩ := contained
          cases source <;> simp_all [tokens, HasDirect, outline]
        | cons token extra =>
          obtain ⟨_, afterLeave⟩ := List.cons.inj afterBody
          exact Or.inr (Or.inr (restIH (prefixTokens := extra) (by rw [List.append_assoc]; exact afterLeave) direct))
      · have depth := (tokens_balanced body).1
        rw [bodySplit, depth_append] at depth
        have nonnegative := (tokens_balanced body).2 _ _ bodySplit
        obtain ⟨leftover, fragment⟩ := fragment_before_leave (by omega) afterPrefix.symm
        exact Or.inr (Or.inl (bodyIH (suffixTokens := leftover)
          (by rw [bodySplit, fragment, List.append_assoc]) direct))

/-- A complete token fragment transfers each of its direct keys to the containing outline. -/
theorem tokens_sublist_direct {source target : Code limits} {prefixTokens suffixTokens : List (Token limits)}
    (spelling : tokens target = prefixTokens ++ tokens source ++ suffixTokens)
    (moment : Event limits) (member : moment ∈ outline source)
    (key : Code limits) (direct : moment.direct = some key) :
    ∃ outerMoment ∈ outline target, outerMoment.direct = some key :=
  fragment_direct spelling ⟨moment, member, direct⟩

/-- Every outlined interval with a direct binding charges a positive number of ticks. -/
theorem outline_positive_ticks (code : Code limits) (moment : Event limits)
    (member : moment ∈ outline code) (direct : moment.direct.isSome) : moment.ticks > 0 := by
  induction code generalizing moment with
  | stop => simp [outline] at member
  | move step rest ih =>
    rcases List.mem_cons.mp member with rfl | inRest
    · simp [walk] at direct
    · exact ih moment inRest direct
  | inferAt table rest ih =>
    rcases List.mem_cons.mp member with rfl | inRest
    · simp [lookup]
    · exact ih moment inRest direct
  | sweep offset body rest bodyIH restIH =>
    rcases List.mem_cons.mp member with rfl | afterTest
    · simp [test]
    · rcases List.mem_append.mp afterTest with inBody | afterBody
      · obtain ⟨child, childMember, rfl⟩ := List.mem_map.mp inBody
        exact bodyIH child childMember direct
      · rcases List.mem_cons.mp afterBody with rfl | inRest
        · simp [resumeAt] at direct
        · exact restIH moment inRest direct

/-- Successful ink executions satisfy determinism, accounting, containment, and positive ticks. -/
theorem lawful (limits : Limits) : Lawful (machine limits) where
  unique := by
    rintro code input output trace otherOutput otherTrace ⟨fuel, ran⟩ ⟨otherFuel, otherRan⟩
    have same := (eval_stable (Nat.le_max_left fuel otherFuel) ran).symm.trans
      (eval_stable (Nat.le_max_right fuel otherFuel) otherRan)
    exact Prod.mk.inj (Option.some.inj same)
  accounted := by
    rintro code input output trace ⟨fuel, ran⟩
    exact eval_included ran
  containment := fun _ _ _ _ => tokens_sublist_direct
  positive_ticks := outline_positive_ticks

end Ink
