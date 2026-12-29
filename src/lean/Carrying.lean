import FillingEffort

/-! When an edge that was judged in a small DAG still helps in a larger one.

In the larger DAG the learner knows more before the later skill, and what they know could take the place of the earlier skill. That can't
happen when each of the extra rules looks for a mark that never comes up in the later skill's questions. Then the edge helps in the larger
DAG exactly when it helps in the small one (`helps_carries`). The extra rules may come from any number of skills, and are listed
after the ones known before. Extra limits are not covered. This is about `Helps` alone: that no skill comes between the two, which `EdgeHelps`
also asks for, has to be checked again in the larger DAG. -/

set_option autoImplicit false

namespace Ink

variable {Mark : Type} [DecidableEq Mark] {Question : Type}

/-! Marks that never come up. -/

section Clean

variable (strange : Mark → Prop)

def CleanNames (names : Names Mark) : Prop := ∀ label mark, names label = some mark → ¬ strange mark

/-- None of these marks is on the page or in mind. -/
def Clean (work : Work Mark) : Prop := (∀ item ∈ work.page, ¬ strange item.2) ∧ ∀ mark ∈ work.mind, ¬ strange mark

/-- What the step writes or holds is not one of these marks, unless it copies one. -/
def Plain (step : Step Mark) : Prop := ∀ mark, (∃ place, step.does = .write place (.mark mark)) ∨ step.does = .hold (.mark mark) → ¬ strange mark

/-- The step looks for one of these marks on the page. -/
def Looks (step : Step Mark) : Prop := ∃ look ∈ step.sees, ∃ mark, look.2 = some (.mark mark) ∧ strange mark

variable {strange}

theorem read_clean {names after : Names Mark} {seen : Mark} (clean : CleanNames strange names) (fine : ¬ strange seen) {sign : Sign Mark}
    (reads : sign.read names seen = some after) : CleanNames strange after := by
  cases sign with
  | mark this => simp only [Sign.read] at reads; split at reads <;> simp_all
  | name label =>
    simp only [Sign.read] at reads
    split at reads
    · cases reads; intro other mark; dsimp only; split
      · intro same; cases same; exact fine
      · exact clean other mark
    · split at reads <;> simp_all

theorem looks_clean {page : Page Mark} (clean : ∀ item ∈ page, ¬ strange item.2) {place : Site} : ∀ {sees : List (Path × Option (Sign Mark))} {names after : Names Mark},
    CleanNames strange names → looks page place sees names = some after →
      CleanNames strange after ∧ ∀ look ∈ sees, ∀ mark, look.2 = some (.mark mark) → ¬ strange mark
  | [], _, _, fine, found => by cases found; exact ⟨fine, by simp⟩
  | (way, sign) :: rest, names, after, fine, found => by
    unfold looks at found
    split at found
    · cases found
    split at found
    · obtain ⟨one, two⟩ := looks_clean clean fine found
      exact ⟨one, by simpa using two⟩
    · rename_i sign seen here
      obtain ⟨names', reads, found⟩ := Option.bind_eq_some_iff.mp found
      have seen_ : ¬ strange seen := clean _ (Page.mem_of_at here)
      obtain ⟨one, two⟩ := looks_clean clean (read_clean fine seen_ reads) found
      refine ⟨one, List.forall_mem_cons.mpr ⟨fun mark same => ?_, two⟩⟩
      cases same
      simp only [Sign.read] at reads; split at reads
      · rename_i is_; exact is_ ▸ seen_
      · cases reads
    · cases found

theorem finds_clean : ∀ {recalls : List (Sign Mark × Bool)} {mind : List Mark} {names : Names Mark} {found : Names Mark × List Mark},
    (∀ mark ∈ mind, ¬ strange mark) → CleanNames strange names → found ∈ finds recalls mind names → CleanNames strange found.1
  | [], _, _, _, _, fine, member => by simp only [finds, List.mem_singleton] at member; subst member; exact fine
  | (sign, stays) :: rest, mind, names, found, clean, fine, member => by
    unfold finds at member
    obtain ⟨mark, there, member⟩ := List.mem_flatMap.mp member
    split at member
    · cases member
    · rename_i names' reads
      obtain ⟨more, there', rfl⟩ := List.mem_map.mp member
      show CleanNames strange more.1
      exact finds_clean (fun mark there => clean mark (List.mem_of_mem_erase there)) (read_clean fine (clean mark there) reads) there'

theorem fits_clean {step : Step Mark} {work : Work Mark} (clean : Clean strange work) {place : Site} {found : Names Mark × List Mark} (fits : found ∈ step.fits work place) :
    CleanNames strange found.1 ∧ ¬ Looks strange step := by
  unfold Step.fits at fits
  split at fits
  · cases fits
  · rename_i names seen
    obtain ⟨one, two⟩ := looks_clean clean.1 (by intro _ _ same; cases same) seen
    exact ⟨finds_clean clean.2 one fits, fun ⟨look, member, mark, same, is_⟩ => two look member mark same is_⟩

/-- A step that looks for a mark that isn't there does nothing. -/
theorem moves_silent {extra : List (Step Mark)} (silent : ∀ step ∈ extra, Looks strange step) {work : Work Mark} (clean : Clean strange work) : moves extra work = [] := by
  refine List.eq_nil_iff_forall_not_mem.mpr fun move can => ?_
  obtain ⟨there, can⟩ := mem_moves can
  obtain ⟨place, _, can⟩ := List.mem_flatMap.mp can
  obtain ⟨found, fits, _⟩ := List.mem_filterMap.mp can
  exact (fits_clean clean fits).2 (silent _ there)

theorem clean_after {all : List (Step Mark)} (plain : ∀ step ∈ all, Plain strange step) {work : Work Mark} (clean : Clean strange work) {move : Move Mark} (can : move ∈ moves all work) :
    Clean strange (work.after move.act) := by
  obtain ⟨there, can⟩ := mem_moves can
  obtain ⟨place, _, can⟩ := List.mem_flatMap.mp can
  obtain ⟨found, fits, can⟩ := List.mem_filterMap.mp can
  obtain ⟨done, does, made⟩ := Option.map_eq_some_iff.mp can
  have names := (fits_clean clean fits).1
  have plain := plain _ there
  have value : ∀ sign mark, (∃ place, move.step.does = .write place sign) ∨ move.step.does = .hold sign → sign.value found.1 = some mark → ¬ strange mark := by
    intro sign mark is_ same
    cases sign with
    | mark this => cases same; exact plain _ is_
    | name label => exact names label mark same
  rw [← made]
  cases act : move.step.does with
  | write far sign =>
    rw [act] at does
    obtain ⟨mark, same, does⟩ := Option.bind_eq_some_iff.mp does
    obtain ⟨site, _, does⟩ := Option.bind_eq_some_iff.mp does
    split at does
    · cases does
      exact ⟨List.forall_mem_cons.mpr ⟨value sign mark (.inl ⟨far, act⟩) same, clean.1⟩, fun mark there => clean.2 mark (List.mem_filter.mp there).1⟩
    · cases does
  | hold sign =>
    rw [act] at does
    obtain ⟨mark, same, does⟩ := Option.bind_eq_some_iff.mp does
    split at does
    · cases does
    · cases does
      refine ⟨clean.1, fun other there => ?_⟩
      rcases List.mem_append.mp there with there | there
      · exact clean.2 other (List.mem_filter.mp there).1
      · rw [List.mem_singleton.mp there]; exact value sign mark (.inr act) same

end Clean

/-! Knowing more. -/

section More

variable (subject : Subject Mark Question) {strange : Mark → Prop} {extra : List (Step Mark)} {before between after : List (Entry Mark)} {weights : Weights Question}
  (silent : ∀ step ∈ extra, Looks strange step) (plain : ∀ step, .step step ∈ before ++ between ++ after → Plain strange step)
  (clean : ∀ pair ∈ weights, ∀ item ∈ subject.page pair.1, ¬ strange item.2)
include silent plain clean

theorem more_alike : (limits (before ++ steps extra ++ between ++ after) = limits (before ++ between ++ after)) ∧
    (∀ work, Clean strange work → moves (rules (before ++ steps extra ++ between ++ after)) work = moves (rules (before ++ between ++ after)) work) ∧
    (∀ work, Clean strange work → ∀ move ∈ choices (before ++ steps extra ++ between ++ after) work, Clean strange (work.after move.act)) ∧
    ∀ pair ∈ weights, Clean strange (subject.start pair.1) := by
  have same : ∀ work, Clean strange work → moves (rules (before ++ steps extra ++ between ++ after)) work = moves (rules (before ++ between ++ after)) work := fun work here => by
    have gone := moves_silent silent here
    simp only [rules, List.filterMap_append] at *
    have : List.filterMap _ (steps extra) = extra := rules_steps
    simp only [moves, List.flatMap_append] at gone ⊢
    rw [this, gone, List.append_nil]
  refine ⟨?_, same, fun work here move can => ?_, fun pair member => ⟨clean pair member, by simp [Subject.start]⟩⟩
  · have : limits (steps extra) = [] := limits_steps
    simp only [limits, List.filterMap_append] at this ⊢; rw [this, List.append_nil]
  · have can := choices_sub can
    rw [same work here] at can
    exact clean_after (fun step member => plain step (mem_rules.mp member)) here can

theorem answers_more (count : Nat) : Answers subject (before ++ steps extra ++ between ++ after) count weights ↔ Answers subject (before ++ between ++ after) count weights := by
  obtain ⟨limits_, same, stays, start⟩ := more_alike subject silent plain clean
  exact forall_congr' fun pair => imp_congr_right fun member => ends_alike limits_ same stays _ count (start pair member)

theorem waysWith_more (entry : Entry Mark) (count : Nat) {pair : Question × Rat} (member : pair ∈ weights) :
    waysWith subject (before ++ steps extra ++ between ++ after) entry count pair.1 = waysWith subject (before ++ between ++ after) entry count pair.1 := by
  obtain ⟨limits_, same, stays, start⟩ := more_alike subject silent plain clean
  unfold waysWith
  rw [← ways_alike limits_ same stays count (start pair member)]
  exact List.filter_congr fun way there => comes_alike same stays entry (start pair member) (mem_ways there).1

theorem masters_more (count : Nat) : Masters subject (before ++ steps extra ++ between) after count weights ↔ Masters subject (before ++ between) after count weights := by
  have used : (∀ entry ∈ after, ∃ pair ∈ weights, waysWith subject (before ++ steps extra ++ between ++ after) entry count pair.1 ≠ []) ↔
      ∀ entry ∈ after, ∃ pair ∈ weights, waysWith subject (before ++ between ++ after) entry count pair.1 ≠ [] :=
    forall_congr' fun entry => imp_congr_right fun _ => exists_congr fun pair => and_congr_right fun member => by
      rw [waysWith_more subject silent plain clean entry count member]
  exact ⟨fun ⟨fair, ends, uses⟩ => ⟨fair, (answers_more subject silent plain clean count).mp ends, used.mp uses⟩,
    fun ⟨fair, ends, uses⟩ => ⟨fair, (answers_more subject silent plain clean count).mpr ends, used.mpr uses⟩⟩

omit silent plain clean in
theorem fresh_more (apart : ∀ step ∈ extra, .step step ∉ after) : fresh (before ++ steps extra ++ between) after = fresh (before ++ between) after := by
  unfold fresh
  refine congrArg List.eraseDups (List.filter_congr fun entry member => ?_)
  have : entry ∉ steps extra := fun there => by obtain ⟨step, known, rfl⟩ := List.mem_map.mp there; exact apart step known member
  simp [this]

theorem practises_more (entry : Entry Mark) {pair : Question × Rat} (member : pair ∈ weights) {way : List (Move Mark)} :
    Practises subject (before ++ steps extra ++ between ++ after) entry pair.1 way ↔ Practises subject (before ++ between ++ after) entry pair.1 way := by
  obtain ⟨limits_, same, stays, start⟩ := more_alike subject silent plain clean
  exact practises_alike limits_ same stays (start pair member)

theorem effort_more {new : List (Entry Mark)} {pair : Question × Rat} (member : pair ∈ weights) {way : List (Move Mark)}
    (can : Way (before ++ steps extra ++ between ++ after) (subject.start pair.1) way) :
    effort (before ++ steps extra ++ between ++ after) new (subject.start pair.1) way = effort (before ++ between ++ after) new (subject.start pair.1) way := by
  obtain ⟨limits_, same, stays, start⟩ := more_alike subject silent plain clean
  exact effort_alike limits_ same stays (start pair member) can

end More

/-- An edge judged in a small DAG helps in a larger one just as well, when each rule that the learner knows in addition looks for a mark that is
neither in the questions nor written by any of the other rules. None of the extra rules may be taught again by the later skill (`apart`). -/
theorem helps_carries (subject : Subject Mark Question) {strange : Mark → Prop} {extra : List (Step Mark)} {known first second : List (Entry Mark)} {weights : Weights Question}
    (silent : ∀ step ∈ extra, Looks strange step) (plain : ∀ step, .step step ∈ known ++ first ++ second → Plain strange step)
    (clean : ∀ pair ∈ weights, ∀ item ∈ subject.page pair.1, ¬ strange item.2) (apart : ∀ step ∈ extra, .step step ∉ second) :
    Helps subject (known ++ steps extra) first second weights ↔ Helps subject known first second weights := by
  have plain_ : ∀ step, .step step ∈ known ++ [] ++ second → Plain strange step := fun step member => plain step (by
    simp only [List.append_nil, List.mem_append] at member ⊢; rcases member with member | member <;> simp [member])
  have new := fresh_more (before := known) (between := []) apart
  have practises := fun entry {pair} member {way} => practises_more subject (between := []) silent plain_ clean entry (pair := pair) member (way := way)
  have efforts := fun {new_ pair} member {way} => effort_more subject (between := []) silent plain_ clean (new := new_) (pair := pair) member (way := way)
  simp only [List.append_nil] at new practises efforts
  refine and_congr (exists_congr fun count => masters_more subject silent plain clean count) ?_
  refine exists_congr fun entry => and_congr_right fun _ => exists_congr fun pair => and_congr_right fun member => exists_congr fun way => ?_
  rw [practises_more subject silent plain clean entry member, new, fresh_more apart]
  refine and_congr_right fun does => forall_congr' fun other => ?_
  rw [practises entry member]
  refine imp_congr_right fun does' => ?_
  rw [effort_more subject silent plain clean member ((practises_more subject silent plain clean entry member).mpr does).can, efforts member ((practises entry member).mpr does').can]

/-- A skill doesn't help if each of its rules looks for a mark that never comes up in the questions, because the learner never gets to use it. -/
theorem no_help (subject : Subject Mark Question) {strange : Mark → Prop} {extra first : List (Step Mark)} {known second : List (Entry Mark)} {weights : Weights Question}
    (silent : ∀ step ∈ extra ++ first, Looks strange step) (plain : ∀ step, .step step ∈ known ++ second → Plain strange step)
    (clean : ∀ pair ∈ weights, ∀ item ∈ subject.page pair.1, ¬ strange item.2) (apart : ∀ step ∈ extra ++ first, .step step ∉ second) :
    ¬ Helps subject (known ++ steps extra) (steps first) second weights := by
  have plain_ : ∀ step, .step step ∈ known ++ [] ++ second → Plain strange step := by simpa using plain
  have one : ∀ step ∈ extra, Looks strange step := fun step member => silent step (List.mem_append_left _ member)
  have near : ∀ step ∈ extra, .step step ∉ second := fun step member => apart step (List.mem_append_left _ member)
  obtain ⟨limits_, same, stays, start⟩ := more_alike subject (between := []) silent plain_ clean
  obtain ⟨limits', same', _, _⟩ := more_alike subject (between := []) one plain_ clean
  have new := (fresh_more (before := known) (between := []) apart).trans (fresh_more (before := known) (between := []) near).symm
  simp only [List.append_nil, steps_append, ← List.append_assoc] at limits_ same stays limits' same' new
  exact not_helps_of subject fun pair member entry _ =>
    not_eases_alike (limits_.trans limits'.symm) (fun work here => (same work here).trans (same' work here).symm) stays (start pair member) new entry

/-- It doesn't matter if the subject has other questions as well. -/
theorem helps_among {Other : Type} (subject : Subject Mark Question) (larger : Subject Mark Other) (as : Question → Other) (page : ∀ question, larger.page (as question) = subject.page question)
    (right : ∀ question, larger.right (as question) = subject.right question) {known first second : List (Entry Mark)} {weights : Weights Question} :
    Helps larger known first second (weights.map fun pair => (as pair.1, pair.2)) ↔ Helps subject known first second weights := by
  have start : ∀ question, larger.start (as question) = subject.start question := fun question => by unfold Subject.start; rw [page]
  have practises : ∀ {all entry question way}, Practises larger all entry (as question) way ↔ Practises subject all entry question way := fun {all entry question way} =>
    ⟨fun ⟨⟨count, sure⟩, can, over, up⟩ => ⟨⟨count, by rw [← right, ← start]; exact sure⟩, start question ▸ can, start question ▸ over, start question ▸ up⟩,
      fun ⟨⟨count, sure⟩, can, over, up⟩ => ⟨⟨count, by rw [right, start]; exact sure⟩, (start question).symm ▸ can, (start question).symm ▸ over, (start question).symm ▸ up⟩⟩
  have eases : ∀ {entry question}, Eases larger known first second entry (as question) ↔ Eases subject known first second entry question := by
    intro entry question; unfold Eases; simp only [practises, start]
  refine and_congr (exists_congr fun count => ⟨fun masters => ⟨?_, ?_, ?_⟩, fun masters => ⟨?_, ?_, ?_⟩⟩)
    (exists_congr fun entry => and_congr_right fun _ => ⟨fun ⟨_, there, ease⟩ => ?_, fun ⟨pair, there, ease⟩ => ⟨_, List.mem_map_of_mem there, eases.mpr ease⟩⟩)
  · exact fun pair member => masters.fair _ (List.mem_map_of_mem member)
  · exact fun pair member => by have := masters.ends _ (List.mem_map_of_mem member); simpa only [start, right] using this
  · intro entry member
    obtain ⟨_, there, comes⟩ := masters.used entry member
    obtain ⟨pair, inside, rfl⟩ := List.mem_map.mp there
    exact ⟨pair, inside, by simpa only [waysWith, start] using comes⟩
  · exact List.forall_mem_map.mpr masters.fair
  · exact List.forall_mem_map.mpr fun pair member => by simpa only [start, right] using masters.ends pair member
  · intro entry member
    obtain ⟨pair, there, comes⟩ := masters.used entry member
    exact ⟨_, List.mem_map_of_mem there, by simpa only [waysWith, start] using comes⟩
  · obtain ⟨pair, inside, rfl⟩ := List.mem_map.mp there
    exact ⟨pair, inside, eases.mp ease⟩

#print axioms helps_carries
#print axioms no_help
#print axioms helps_among

end Ink
