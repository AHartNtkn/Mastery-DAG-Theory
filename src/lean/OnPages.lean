import Better

/-! What a learner does on a page never takes more than the number from the rules.

`Better.lean` works out what a new rule takes from the rules alone. Here the learner starts with any page and any marks in mind, and works on it in any way. When they then use something new, they go by certain
marks. If they have just worked one of these out with another new rule, what they looked at for that rule counts too. `takes_most` shows that this is never more than the number from the rules. Nothing in the
comparison of DAGs depends on this file. It says why the number stands for something. It isn't always reached, because the rules may never fit together on one page. -/

set_option autoImplicit false

namespace Ink

variable {Mark : Type} [DecidableEq Mark]

/-- Where a mark can be found: in a square, or in mind. -/
inductive Spot (Mark : Type) where
  | square (site : Site)
  | mind (mark : Mark)
deriving DecidableEq

/-- Where the mark is that this left. -/
def Done.spot : Done Mark → Spot Mark
  | .written site _ => .square site
  | .held mark => .mind mark

/-- Where the marks are that the learner goes by for this rule. -/
def Step.spots (rule : Step Mark) (page : Page Mark) (place : Site) (names : Names Mark) : List (Spot Mark) :=
  (rule.goesBy.map fun way => .square (way.to page place)).eraseDups ++ rule.recalls.filterMap fun need => (need.1.value names).map .mind

/-- The learner uses this now, and goes by these marks. A rule is used by making a move with it, and a limit by not making a move that it stops. -/
def Entry.Uses (all : List (Entry Mark)) (work : Work Mark) (marks : List (Spot Mark)) (entry : Entry Mark) : Prop :=
  ∃ move, (match entry with | .step rule => move ∈ choices all work ∧ move.step = rule | .limit this => move ∈ moves (rules all) work ∧ this.stops work move) ∧
    ∃ found ∈ move.step.fits work move.place, marks = entry.case.spots work.page move.place found.1

/-- The page and the mind after this work. -/
def Work.afterAll (work : Work Mark) (way : List (Move Mark)) : Work Mark := way.foldl (fun now move => now.after move.act) work

instance decideWay (all : List (Entry Mark)) : ∀ work way, Decidable (Way all work way)
  | _, [] => .isTrue trivial
  | work, move :: later => have := decideWay all (work.after move.act) later; inferInstanceAs (Decidable (_ ∧ _))

/-- Making a move uses its rule. -/
theorem uses_move {all : List (Entry Mark)} {work : Work Mark} {move : Move Mark} (can : move ∈ choices all work) (nothing : move.step.recalls = []) :
    (Entry.step move.step).Uses all work (move.step.spots work.page move.place fun _ => none) := by
  have there := choices_sub can
  simp only [moves, List.mem_flatMap, List.mem_map] at there
  obtain ⟨_, _, _, _, act, offers, rfl⟩ := there
  obtain ⟨found, fits, _⟩ := List.mem_filterMap.mp offers
  exact ⟨_, ⟨can, rfl⟩, found, fits, by dsimp only [Entry.case, Step.spots] at nothing ⊢; rw [nothing]; rfl⟩

/-- What the learner looked at for this mark, if they have worked it out with another new rule. -/
def behind (new : List (Entry Mark)) (entry : Entry Mark) (way : List (Move Mark)) (spot : Spot Mark) : Nat :=
  match way.reverse.find? (·.act.done.spot = spot) with
  | some move => if .step move.step ∈ new ∧ .step move.step ≠ entry then move.step.parts else 0
  | none => 0

/-- Using this can take so much on a page, for a learner who knows all of these rules and limits, some of them new: there is a page, and a way of working on it, after which it does. -/
def Entry.TakesOnPage (all new : List (Entry Mark)) (entry : Entry Mark) (cost : Nat) : Prop :=
  ∃ start way marks, Way all start way ∧ entry.Uses all (start.afterAll way) marks ∧ cost = entry.least + (marks.map (behind new entry way)).sum

omit [DecidableEq Mark] in
theorem Sign.agrees_of [DecidableEq Mark] {writes seen : Sign Mark} {made names after : Names Mark} {mark : Mark} (wrote : writes.value made = some mark) (reads : seen.read names mark = some after) : writes.agrees seen = true := by
  cases writes with
  | name _ => rfl
  | mark one =>
    cases seen with
    | name _ => rfl
    | mark other =>
      cases wrote
      simp only [Sign.read] at reads
      split at reads
      · rename_i same; simp [Sign.agrees, same]
      · cases reads

/-- What the learner sees when they use a rule: for each square with something to look for, that mark is there. -/
theorem looks_reads {page : Page Mark} {place : Site} : ∀ {sees : List (Path × Option (Sign Mark))} {names last : Names Mark}, looks page place sees names = some last →
    ∀ look ∈ sees, ∀ sign, look.2 = some sign → ∃ mark names after, look.1.mark page place = some mark ∧ sign.read names mark = some after
  | (way, sign) :: rest, names, last, found, look, member, sign', is => by
    unfold looks at found
    split at found
    · rcases List.mem_cons.mp member with rfl | member
      · cases is
      · exact looks_reads found look member sign' is
    · rename_i sign seen here
      obtain ⟨names', reads, found⟩ := Option.bind_eq_some_iff.mp found
      rcases List.mem_cons.mp member with rfl | member
      · cases is; exact ⟨seen, names, names', here, reads⟩
      · exact looks_reads found look member sign' is
    · cases found

omit [DecidableEq Mark] in
/-- The mark that the learner sees at the end of a way is in the square where the way ends. -/
theorem Path.mark_to {page : Page Mark} {mark : Mark} : ∀ {path : Path} {here : Site}, path.mark page here = some mark → page.at (path.to page here) = some mark
  | [], _, seen => seen
  | [goes], here, seen => by obtain ⟨site, goes_, seen⟩ := Option.bind_eq_some_iff.mp seen; simpa [Path.to, goes_] using seen
  | _ :: next :: rest, _, seen => Path.mark_to (path := next :: rest) seen

/-- What a move leaves is what its rule says, and it only writes on blank squares. -/
theorem move_leaves {all : List (Entry Mark)} {work : Work Mark} {move : Move Mark} (can : move ∈ choices all work) :
    match move.act.done with
    | .written site mark => work.page.at site = none ∧ move.step.does.leaves.held = false ∧ ∃ names, move.step.does.leaves.sign.value names = some mark
    | .held mark => move.step.does.leaves.held = true ∧ ∃ names, move.step.does.leaves.sign.value names = some mark := by
  obtain ⟨_, place, _, offers⟩ := (mem_moves (choices_sub can)).imp id List.mem_flatMap.mp
  obtain ⟨found, _, offers⟩ := List.mem_filterMap.mp offers
  obtain ⟨done, does, same⟩ := Option.map_eq_some_iff.mp offers
  rw [← same]
  dsimp only
  cases doing : move.step.does with
  | write way sign =>
    rw [doing] at does
    obtain ⟨made, value, does⟩ := Option.bind_eq_some_iff.mp does
    split at does
    · rename_i blank; cases does; exact ⟨blank, rfl, _, value⟩
    · cases does
  | hold sign =>
    rw [doing] at does
    obtain ⟨made, value, does⟩ := Option.bind_eq_some_iff.mp does
    split at does
    · cases does
    · cases does; exact ⟨rfl, _, value⟩

omit [DecidableEq Mark] in
theorem at_cons (page : Page Mark) (site other : Site) (mark : Mark) : Page.at ((site, mark) :: page) other = if site = other then some mark else page.at other := by
  unfold Page.at; rw [List.find?_cons]; by_cases same : site = other <;> simp [same]

omit [DecidableEq Mark] in
theorem agrees_values {one other : Sign Mark} {names names' : Names Mark} {mark : Mark} [DecidableEq Mark] (first : one.value names = some mark) (second : other.value names' = some mark) :
    one.agrees other = true := by
  cases one <;> cases other <;> simp_all [Sign.agrees, Sign.value]

theorem move_open {all : List (Entry Mark)} {work : Work Mark} {move : Move Mark} (can : move ∈ choices all work) {site : Site} {mark : Mark} (there : work.page.at site = some mark) :
    (work.after move.act).page.at site = some mark := by
  have leaves := move_leaves can
  unfold Work.after
  cases done : move.act.done with
  | held _ => exact there
  | written other made =>
    rw [done] at leaves
    dsimp only
    rw [at_cons]; split
    · rename_i same; subst same; exact absurd (leaves.1.symm.trans there) nofun
    · exact there

/-- What was written stays. -/
theorem stays {all : List (Entry Mark)} : ∀ {way : List (Move Mark)} {work : Work Mark}, Way all work way → ∀ {site : Site} {mark : Mark}, work.page.at site = some mark →
    (work.afterAll way).page.at site = some mark
  | [], _, _, _, _, there => there
  | _ :: _, _, can, _, _, there => stays can.2 (move_open can.1 there)

/-- Every move on the way was possible, and what it wrote is still there. -/
theorem way_wrote {all : List (Entry Mark)} : ∀ {way : List (Move Mark)} {work : Work Mark}, Way all work way → ∀ move ∈ way,
    (∃ before, move ∈ choices all before) ∧ ∀ site mark, move.act.done = .written site mark → (work.afterAll way).page.at site = some mark
  | first :: rest, work, can, move, member => by
    rcases List.mem_cons.mp member with rfl | member
    · refine ⟨⟨_, can.1⟩, fun site mark wrote => stays can.2 ?_⟩
      unfold Work.after; rw [wrote]; dsimp only; rw [at_cons, ite_eq_left rfl]
    · exact way_wrote can.2 move member

/-- What is behind a mark is no more than what counts for it. -/
theorem behind_le {all new : List (Entry Mark)} {entry : Entry Mark} {start : Work Mark} {way : List (Move Mark)} (can : Way all start way) {spot : Spot Mark} {held : Bool} {signs : List (Sign Mark)}
    (reads : match spot with
      | .square site => held = false ∧ ∀ mark, (start.afterAll way).page.at site = some mark → ∀ sign ∈ signs, ∃ names after, sign.read names mark = some after
      | .mind mark => held = true ∧ ∀ sign ∈ signs, ∃ names, sign.value names = some mark) : behind new entry way spot ≤ longest new entry held signs := by
  unfold behind
  split
  · rename_i move found
    split
    · rename_i both
      have member := List.mem_reverse.mp (List.mem_of_find?_eq_some found)
      have same : move.act.done.spot = spot := by simpa using List.find?_some found
      obtain ⟨⟨before, could⟩, wrote⟩ := way_wrote can move member
      have leaves := move_leaves could
      refine le_max (List.mem_map.mpr ⟨.step move.step, List.mem_filter.mpr ⟨both.1, ?_⟩, rfl⟩)
      subst same
      simp only [ne_eq, both.2, not_false_eq_true, true_and, decide_eq_true_eq, Entry.leaves, Bool.and_eq_true, beq_iff_eq, List.all_eq_true]
      cases done : move.act.done with
      | written site mark =>
        rw [done] at leaves reads
        obtain ⟨_, held', made, value⟩ := leaves
        exact ⟨held'.trans reads.1.symm, fun sign there => let ⟨_, _, read⟩ := reads.2 mark (wrote site mark done) sign there; Sign.agrees_of value read⟩
      | held mark =>
        rw [done] at leaves reads
        obtain ⟨held', made, value⟩ := leaves
        exact ⟨held'.trans reads.1.symm, fun sign there => let ⟨_, value'⟩ := reads.2 sign there; agrees_values value value'⟩
    · exact Nat.zero_le _
  · exact Nat.zero_le _

theorem sum_filter {Thing : Type} {value : Thing → Nat} {keeps : Thing → Bool} : ∀ all : List Thing, ((all.filter keeps).map value).sum ≤ (all.map value).sum
  | [] => Nat.le_refl _
  | first :: rest => by
    have later := sum_filter (value := value) (keeps := keeps) rest
    rw [List.filter_cons]; split <;> simp only [List.map_cons, List.sum_cons] <;> omega

theorem sum_once {Thing : Type} [DecidableEq Thing] {value : Thing → Nat} : ∀ all : List Thing, (all.eraseDups.map value).sum ≤ (all.map value).sum
  | [] => Nat.le_refl _
  | first :: rest => by
    rw [List.eraseDups_cons, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]
    exact Nat.add_le_add_left (Nat.le_trans (sum_once _) (sum_filter _)) _
termination_by all => all.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le _ _)

/-- Nothing that a learner does on a page ever takes more than the number from the rules. -/
theorem takes_most {all new : List (Entry Mark)} {entry : Entry Mark} {cost : Nat} (takes : entry.TakesOnPage all new cost) : cost ≤ entry.takes new := by
  obtain ⟨start, way, marks, can, ⟨move, using_, found, fits, rfl⟩, rfl⟩ := takes
  generalize now : start.afterAll way = work at using_ fits ⊢
  have looks_ : ∀ look ∈ entry.case.sees, ∀ sign, look.2 = some sign → ∃ mark names after, look.1.mark work.page move.place = some mark ∧ sign.read names mark = some after := by
    have own : ∀ look ∈ move.step.sees, ∀ sign, look.2 = some sign → ∃ mark names after, look.1.mark work.page move.place = some mark ∧ sign.read names mark = some after := by
      unfold Step.fits at fits
      split at fits
      · cases fits
      · rename_i _ all_; exact looks_reads all_
    cases entry with
    | step rule => obtain ⟨_, rfl⟩ := using_; exact own
    | limit this =>
      obtain ⟨same, stops⟩ := Bool.and_eq_true .. ▸ using_.2
      obtain ⟨_, all_⟩ := Option.isSome_iff_exists.mp stops
      intro look member
      rcases List.mem_append.mp member with member | member
      · exact own look ((of_decide_eq_true same : this.rule = move.step) ▸ member)
      · exact looks_reads all_ look member
  unfold Entry.takes Step.spots
  rw [List.map_append, List.sum_append, ← Nat.add_assoc]
  refine Nat.add_le_add (Nat.add_le_add_left (Nat.le_trans (sum_once _) ?_) _) ?_
  · rw [List.map_map]
    refine sum_le fun path _ => behind_le can ⟨rfl, fun mark here sign there => ?_⟩
    obtain ⟨look, member, is⟩ := List.mem_filterMap.mp there
    split at is
    · rename_i same
      obtain ⟨mark', names, after, seen, reads⟩ := looks_ look member sign is
      rw [now, ← same, Path.mark_to seen] at here
      cases here; exact ⟨names, after, reads⟩
    · cases is
  · generalize entry.case.recalls = recalls
    induction recalls with
    | nil => exact Nat.le_refl _
    | cons need rest ih =>
      cases is : need.1.value found.1 with
      | none => simp only [List.filterMap_cons, is, Option.map_none, List.map_cons, List.sum_cons]; exact Nat.le_trans ih (Nat.le_add_left _ _)
      | some mark =>
        simp only [List.filterMap_cons, is, Option.map_some, List.map_cons, List.sum_cons]
        exact Nat.add_le_add (behind_le can ⟨rfl, fun sign there => by cases List.mem_singleton.mp there; exact ⟨_, is⟩⟩) ih

end Ink
