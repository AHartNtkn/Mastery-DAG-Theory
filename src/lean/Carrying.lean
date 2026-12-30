import Learner
import Filling

/-! When a learner who knows more still does a question in the same way.

What was proved about a skill in a small DAG has to be proved again in a larger one, because the learner knows more there. That isn't needed when each of the
extra rules looks for a mark that never comes up in the question. Then the learner can do exactly what they could do before, gets the question right
exactly when they did before, and thinks about the same at every step. The extra rules may come from any number of skills. Extra limits
are not covered. -/

set_option autoImplicit false

namespace Ink

variable {Mark : Type} [DecidableEq Mark]

theorem options_of_moves (all : List (Step Mark)) (work : Work Mark) : options all work = ((moves all work).map (·.act)).eraseDups := by
  simp only [options, moves, Step.acts, List.map_flatMap, List.map_map]
  congr 1
  refine congrArg (fun value => List.flatMap value all) (funext fun step => congrArg (fun value => List.flatMap value _) (funext fun place => ?_))
  exact (List.map_id _).symm

/-! Two learners who always have the same moves do the same. -/

omit [DecidableEq Mark] in
/-- What only concerns limits is the same for the same limits. -/
theorem entries_limits : ∀ {one other : List (Entry Mark)}, limits one = limits other → ∀ keep : Entry Mark → Bool, (∀ rule, keep (.step rule) = false) →
    one.filter keep = other.filter keep := by
  have only : ∀ (keep : Entry Mark → Bool), (∀ rule, keep (.step rule) = false) → ∀ all : List (Entry Mark), all.filter keep = ((limits all).map Entry.limit).filter keep := by
    intro keep none_ all
    induction all with
    | nil => rfl
    | cons entry rest ih =>
      cases entry with
      | step rule => rw [List.filter_cons, none_, ih]; rfl
      | limit this => rw [show limits (.limit this :: rest) = this :: limits rest from rfl, List.map_cons, List.filter_cons, List.filter_cons, ih]
  intro one other alike keep none_
  rw [only keep none_ one, only keep none_ other, alike]

section Same

variable {one other : List (Entry Mark)} {fine : Work Mark → Prop} (limits_ : limits one = limits other)
  (same : ∀ work, fine work → moves (rules one) work = moves (rules other) work)
  (stays : ∀ work, fine work → ∀ move ∈ choices one work, fine (work.after move.act))

section
include same

theorem stops_alike {work : Work Mark} (here : fine work) (entry : Entry Mark) : entry.stopsSome one work = entry.stopsSome other work := by
  cases entry with
  | step => rfl
  | limit => simp only [Entry.stopsSome, same work here]

include limits_ in
theorem choices_alike {work : Work Mark} (here : fine work) : choices one work = choices other work := by
  unfold choices; rw [same work here, limits_]
end

include limits_ same stays

theorem ends_alike (right : Page Mark → Bool) : ∀ (count : Nat) {work : Work Mark}, fine work → (EndsRight one right count work ↔ EndsRight other right count work)
  | 0, work, here => by rw [EndsRight, EndsRight, choices_alike limits_ same here]
  | count + 1, work, here => by
    unfold EndsRight
    rw [← choices_alike limits_ same here]
    exact and_congr_right fun _ => forall_congr' fun move => imp_congr_right fun can => ends_alike right count (stays _ here _ can)

theorem timeline_alike : ∀ {way : List (Move Mark)} {seen : List (Entry Mark)} {work : Work Mark}, fine work → Way one work way →
    timeline one seen work way = timeline other seen work way := by
  have noticed_ : ∀ {seen : List (Entry Mark)} {work : Work Mark}, fine work → noticed one seen work = noticed other seen work := by
    intro seen work here
    unfold noticed; simp only [stops_alike same here]
    exact entries_limits limits_ _ fun _ => rfl
  intro way
  induction way with
  | nil => intro seen work here _; rw [timeline, timeline, noticed_ here]
  | cons move later ih =>
    intro seen work here can
    have after_ := stays _ here _ can.1
    have busy_ : busy one work move = busy other work move := by
      unfold busy; rw [options_of_moves, options_of_moves, same _ here, choices_alike limits_ same after_, choices_alike limits_ same here]
    rw [timeline, timeline, busy_, noticed_ here, ih after_ can.2]

end Same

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
    · obtain ⟨one, two⟩ := looks_clean clean fine found
      exact ⟨one, by simpa using two⟩
    · rename_i sign seen here
      obtain ⟨names', reads, found⟩ := Option.bind_eq_some_iff.mp found
      have seen_ : ¬ strange seen := let ⟨_, there⟩ := Path.mark_at here; clean _ (Page.mem_of_at there)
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

variable {strange : Mark → Prop} {extra : List (Step Mark)} {known : List (Entry Mark)} (silent : ∀ step ∈ extra, Looks strange step)
  (plain : ∀ step, .step step ∈ known → Plain strange step) {work : Work Mark} (clean : Clean strange work)
include silent plain

theorem more_alike : (limits (known ++ steps extra) = limits known) ∧
    (∀ work, Clean strange work → moves (rules (known ++ steps extra)) work = moves (rules known) work) ∧
    ∀ work, Clean strange work → ∀ move ∈ choices (known ++ steps extra) work, Clean strange (work.after move.act) := by
  have same : ∀ work, Clean strange work → moves (rules (known ++ steps extra)) work = moves (rules known) work := fun work here => by
    have gone := moves_silent silent here
    have only : rules (steps extra) = extra := rules_steps
    have both : rules (known ++ steps extra) = rules known ++ rules (steps extra) := by simp only [rules, List.filterMap_append]
    simp only [moves] at gone ⊢
    rw [both, only, List.flatMap_append, gone, List.append_nil]
  refine ⟨?_, same, fun work here move can => ?_⟩
  · have none_ : limits (steps extra) = [] := by simp [limits, steps, List.filterMap_map, Function.comp_def]
    simp only [limits, List.filterMap_append] at none_ ⊢; rw [none_, List.append_nil]
  · have can := choices_sub can
    rw [same work here] at can
    exact clean_after (fun step member => plain step (mem_rules.mp member)) here can

include clean

/-- The learner always gets it right with the extra rules exactly when they do without them. -/
theorem right_more (right : Page Mark → Bool) (count : Nat) : EndsRight (known ++ steps extra) right count work ↔ EndsRight known right count work := by
  obtain ⟨limits_, same, stays⟩ := more_alike silent plain
  exact ends_alike limits_ same stays right count clean

/-- And at every step they think about the same. -/
theorem timeline_more {seen : List (Entry Mark)} {way : List (Move Mark)} (can : Way (known ++ steps extra) work way) :
    timeline (known ++ steps extra) seen work way = timeline known seen work way := by
  obtain ⟨limits_, same, stays⟩ := more_alike silent plain
  exact timeline_alike limits_ same stays clean can

end More

end Ink
