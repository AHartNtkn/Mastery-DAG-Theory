import Subtracting
import FillingEffort
import Comparing

/-! Draft: learning column subtraction in steps is better than learning the same rules at once.

The learner knows the differences up to 18 − 9 first. Then `gradually` teaches subtracting without borrowing, borrowing, and borrowing from
a 0. `atOnce` teaches all of these together. `split_better` says that `gradually` is better, whichever questions the other DAG uses. The total
is at most 1894 against at least 1963, and the maximum load is at most 6 against at least 11. The other DAG isn't allowed to split the skill in
some other way, and the measure tends to favor smaller skills.

The first skill is practiced on single digits only, such as 7 − 3, and a second column first comes with borrowing. That is enough here, because
no rule is new in the second column. Practice on longer numbers would cost more, and with enough of it the total could pass the 1963 that is
proved for the other DAG. `dag-comparison.md` has
calculated costs for a mix of longer questions.

Every edge of `gradually` helps, because the learner can't do the questions of the later skill without the earlier one. In these DAGs the learner
knows nothing else. `ColumnsDraft.lean` proves the same edges for a learner who also knows what comes before them in `DAG.md`.

The learner always notes whether a ten was borrowed, also when nothing is. One who skipped it at first would have to learn later when to
look for it.

Checking this takes a few minutes. `build.sh` leaves this file out. -/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000
set_option Elab.async false

namespace Ink.SubtractingEffort

open Subtracting Decimal Columns Columns.Mark Mastery

/-- A single difference such as 13 − 8, or a column subtraction. -/
inductive Question where
  | fact (value bottom : Nat)
  | subtract (problem : Problem)

/-- The page and the answer that is wanted. For a column subtraction, the digits of the difference have to be in the answer row. -/
def subject : Subject Mark Question where
  page
    | .fact value bottom => [((0, 0), now value), ((0, 4), digit bottom)]
    | .subtract problem => page problem
  right
    | .fact value bottom, page => page.at (0, 6) = some (digit (value - bottom))
    | .subtract problem, page => (List.range (size problem)).all fun column =>
        page.at (site column 3) = some (digit (digitOf (problem.val.1 - problem.val.2) column))

theorem finished_right {problem : Problem} {page : Page Mark} (ends : page.at = finished problem) : subject.right (.subtract problem) page = true := by
  simp only [subject, List.all_eq_true, List.mem_range, decide_eq_true_eq, ends]
  exact fun column few => answer_right problem few

theorem written {all : List (Step Mark)} (rules : ∀ step ∈ all, Rule step) (problem : Problem) : Written all (page problem) (finished problem) (ruleAt problem) := by
  intro now midway move can
  simp only [moves, List.mem_flatMap, List.mem_map] at can
  obtain ⟨step, member, place, _, act, offers, rfl⟩ := can
  have rule := rules _ member
  obtain ⟨far, first, others, target, mark, rfl⟩ := seeing rule
  obtain ⟨seen, _, made⟩ := see_here.mp offers
  have goes : (⟨see ((far, some first) :: others) target mark, place, act⟩ : Move Mark).site = shift place target := by simp [Move.site, made]
  rw [goes]
  refine (fit rule fun look there => ?_).2.symm
  have here := seen look there
  obtain ⟨far, mark⟩ := look
  cases mark with
  | some mark => exact midway.right _ _ here
  | none =>
    exfalso; clear seen here made goes offers midway
    rcases rule with same | ⟨_, same⟩ | ⟨_, same⟩ | same | ⟨_, _, same⟩ | same | ⟨_, _, same⟩ | same | ⟨_, _, same⟩ <;>
      obtain ⟨sees, _, _⟩ := see_inj.mp same <;> rw [sees] at there <;> simp at there

/-! What has to be on the page before a place can be filled. -/

section Before

variable {problem : Problem} {now : Page Mark} (grounded : Grounded (page problem) (ruleAt problem) now)
include grounded

theorem cue_there {column : Nat} {row : Int} (free : row ≠ 0 ∧ row ≠ 1) (here : now.at (site column row) ≠ none) {sees : List (Site × Option Mark)}
    {target : Site} {mark : Mark} (rule : ruleAt problem (site column row) = see sees target mark) (from_ : Nat) (row' : Int) (far : Site)
    (at_ : site from_ row' = shift (-1 - (column : Int) - target.1, row - target.2) far) {this : Mark} (looks : (far, some this) ∈ sees) :
    now.at (site from_ row') ≠ none := by
  rcases grounded _ here with start | ⟨⟨x, y⟩, sees', target', mark', rule', there, seen⟩
  · exact absurd (by rw [given_at, ite_eq_right]; omega) start
  · obtain ⟨rfl, rfl, rfl⟩ := see_inj.mp (rule.symm.trans rule')
    have := seen _ looks (by simp)
    simp only [shift, site, Prod.mk.injEq] at there at_ ⊢ this
    rwa [at_.1, at_.2, show -1 - (column : Int) - target.1 = x by omega, show row - target.2 = y by omega]

theorem left_before {column : Nat} (here : now.at (site column (-2)) ≠ none) : now.at (site column (-1)) ≠ none := by
  have rule := rule_left (problem := problem) (column := column)
  have find := fun {sees target mark} rule => cue_there grounded (sees := sees) (target := target) (mark := mark) (by decide) here rule column (-1) (0, -1)
  split at rule
  · exact find rule (by simp [site, shift]) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  · split at rule <;> exact find rule (by simp [site, shift]) (List.mem_cons_of_mem _ (List.mem_cons_self ..))

theorem lent_before {column : Nat} (here : now.at (site (column + 1) (-1)) ≠ none) : now.at (site column (-2)) ≠ none := by
  have rule := rule_lent (problem := problem) (column := column)
  have find := fun {sees target mark} rule => cue_there grounded (sees := sees) (target := target) (mark := mark) (by decide) here rule column (-2) (0, 0)
  split at rule <;> exact find rule (by simp [site, shift]; omega) (List.mem_cons_self ..)

theorem now_before {column : Nat} (here : now.at (site column (-3)) ≠ none) : now.at (site column (-2)) ≠ none := by
  have rule := rule_now (problem := problem) (column := column)
  have find := fun {sees target mark} rule => cue_there grounded (sees := sees) (target := target) (mark := mark) (by decide) here rule column (-2) (0, 0)
  split at rule <;> exact find rule (by simp [site, shift]) (List.mem_cons_self ..)

theorem take_before {column : Nat} (zero : ¬ (borrowed problem column = 1 ∧ top problem column = 0)) (here : now.at (site column (-3)) ≠ none) :
    now.at (site (column + 1) (-1)) ≠ none :=
  cue_there grounded (by decide) here (rule_now.trans (ite_eq_right zero)) (column + 1) (-1) (-1, 1) (by simp [site, shift]; omega) (List.mem_cons_of_mem _ (List.mem_cons_self ..))

end Before

/-! Learning all the rules at once, after the differences. -/

def rest : List (Step Mark) := withoutBorrowing ++ borrowing ++ borrowingFromZero

theorem rest_same (step : Step Mark) : step ∈ differences ++ rest ↔ step ∈ inSteps := by simp [inSteps, rest, or_assoc]

/-- The rules that are new for a learner who knows only the differences. -/
abbrev new : List (Step Mark) := untaught differences rest

theorem mem_new {step : Step Mark} (member : step ∈ inSteps) (other : ∀ value bottom, step ≠ difference value bottom) : step ∈ new := by
  have : step ∉ differences := fun there => by
    obtain ⟨bottom, _, there⟩ := List.mem_flatMap.mp there
    obtain ⟨answer, _, rfl⟩ := List.mem_map.mp there
    exact other _ _ rfl
  exact mem_untaught.mpr ⟨(List.mem_append.mp ((rest_same step).mpr member)).resolve_left this, this⟩

/-- A limit for what a rule costs: its own cue, and the new rules that are always used before it. -/
def below (step : Step Mark) : Nat := match step.sees with
  | [(_, some (.mark (.digit _))), (_, some (.mark (.lent borrowed)))] => if borrowed = 0 then 7 else 12
  | [(_, some (.mark (.left _))), (_, some (.mark (.digit _)))] => 10
  | [(_, some (.mark (.left _))), (_, some (.mark (.lent _)))] => 13
  | [(_, some (.mark .nine))] => 12
  | _ => step.least

section Least

variable {problem : Problem}

theorem waits_left {column : Nat} (few : column < size problem) : waits new (ruleAt problem (site column (-2))) = 3 := by
  have member := all_enough (problem := problem) (site column (-2)) (blank_site.mpr (by simp [few]))
  rw [waits, ite_eq_left (mem_new member ?_)]
  · rw [rule_left]; split
    · rfl
    · split <;> rfl
  · intro value bottom; rw [rule_left]; split
    · simp [keep, difference, see_inj]
    · split <;> simp [fromZero, oneLess, difference, see_inj]

theorem waits_lent {column : Nat} (few : column ≤ size problem) : 2 ≤ waits new (ruleAt problem (site column (-1))) := by
  have member := all_enough (problem := problem) (site column (-1)) (blank_site.mpr (by simp [few]))
  rw [waits, ite_eq_left (mem_new member ?_)]
  · cases column with
    | zero => rw [rule_first]; decide
    | succ column => rw [rule_lent]; split <;> simp [lendNine, lend, see, Step.parts]
  · intro value bottom
    cases column with
    | zero => rw [rule_first]; simp [firstLent, difference, see_inj]
    | succ column => rw [rule_lent]; split <;> simp [lendNine, lend, difference, see_inj]

theorem waits_lend {column : Nat} (few : column < size problem) (zero : ¬ (borrowed problem column = 1 ∧ top problem column = 0)) :
    waits new (ruleAt problem (site (column + 1) (-1))) = 3 := by
  have member := all_enough (problem := problem) (site (column + 1) (-1)) (blank_site.mpr (.inl ⟨rfl, few⟩))
  rw [rule_lent, ite_eq_right zero] at member ⊢
  rw [waits, ite_eq_left (mem_new member (by simp [lend, difference, see_inj]))]; rfl

variable {way : List (Move Mark)} (can : Way (steps (differences ++ rest)) ⟨page problem, []⟩ way)
include can

/-- A rule waits for everything that has to be there before it. -/
theorem least_with {use : Site} {list : List Site} (distinct : list.Nodup) (inside : ∀ place ∈ list, place ∈ blanks problem) (apart : use ∉ list)
    (first : ∀ now, Grounded (page problem) (ruleAt problem) now → now.at use ≠ none → ∀ place ∈ list, now.at place ≠ none) (used : ∃ move ∈ way, move.site = use) :
    (ruleAt problem use).least + (list.map fun place => waits new (ruleAt problem place)).sum ≤
      charge (steps new) (.step (ruleAt problem use)) (events (differences ++ rest) new ⟨page problem, []⟩ way) :=
  have rules : ∀ step ∈ differences ++ rest, Rule step := fun step member => inSteps_rule step ((rest_same step).mp member)
  have done := fills rules fun _ due => (rest_same _).mpr (all_enough _ due)
  charge_after done (written rules problem) distinct apart (fun now _ => first now) (fun _ member => ((done.listed _).mp (inside _ member)).1) can used

/-- However the learner does the question, a rule other than a difference costs at least this. -/
theorem below_charge {step : Step Mark} (other : ∀ value bottom, step ≠ difference value bottom) (used : ∃ move ∈ way, move.step = step) :
    below step ≤ charge (steps new) (.step step) (events (differences ++ rest) new ⟨page problem, []⟩ way) := by
  have rules : ∀ step ∈ differences ++ rest, Rule step := fun step member => inSteps_rule step ((rest_same step).mp member)
  have done := fills rules fun _ due => (rest_same _).mpr (all_enough (problem := problem) _ due)
  obtain ⟨move, member, same⟩ := used
  obtain ⟨there, writes⟩ := fills_only done (written rules problem) done.begin can move member
  rw [same] at writes; subst writes
  have used : ∃ other ∈ way, other.site = move.site := ⟨move, member, rfl⟩
  generalize move.site = place at *
  obtain ⟨x, y⟩ := place
  obtain ⟨column, rfl, here⟩ := mem_blanks.mp there
  change below (ruleAt problem (site column y)) ≤ charge _ (.step (ruleAt problem (site column y))) _
  change ∃ other ∈ way, other.site = site column y at used
  -- what is always there when a ten was borrowed from the column
  have start : borrowed problem 0 = 0 := rfl
  have apart : ∀ {one other : Nat} {row row' : Int}, site one row = site other row' ↔ one = other ∧ row = row' := by
    intro one other row row'; simp only [site, Prod.mk.injEq]; omega
  rcases here with ⟨rfl, few⟩ | ⟨rfl | rfl | rfl, few⟩
  · cases column with
    | zero =>
      have := least_with can (list := []) (by simp) (by simp) (by simp) (by simp) used
      rw [rule_first] at this ⊢; simpa [below, firstLent, see] using this
    | succ column =>
      have few : column < size problem := by omega
      have left := waits_left few
      have lent := waits_lent (problem := problem) (Nat.le_of_lt few)
      by_cases zero : borrowed problem column = 1 ∧ top problem column = 0
      · cases column with
        | zero => rw [start] at zero; omega
        | succ earlier =>
          have more := waits_left (problem := problem) (column := earlier) (by omega)
          have more_ := waits_lent (problem := problem) (column := earlier) (by omega)
          have := least_with can (list := [site (earlier + 1) (-2), site (earlier + 1) (-1), site earlier (-2), site earlier (-1)])
            (by simp [apart]) (by simp [blank_site]; omega) (by simp [apart]; omega)
            (fun now grounded here => by
              have one := lent_before grounded here
              have two := left_before grounded one
              have three := lent_before grounded two
              simp [one, two, three, left_before grounded three]) used
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at this
          rw [rule_lent, ite_eq_left zero] at this ⊢
          have : lendNine.least = 2 := rfl
          show 12 ≤ _
          omega
      · have := least_with can (list := [site column (-2), site column (-1)]) (by simp [apart]) (by simp [blank_site]; omega) (by simp [apart])
          (fun now grounded here => by have one := lent_before grounded here; simp [one, left_before grounded one]) used
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at this
        rw [rule_lent, ite_eq_right zero] at this ⊢
        have : (lend (top problem column - borrowed problem column) (bottom problem column)).least = 5 := by simp [lend, keep, take, oneLess, see, Step.least, Step.parts]
        show 10 ≤ _
        omega
  · by_cases none_ : borrowed problem column = 0
    · have lent := waits_lent (problem := problem) (Nat.le_of_lt few)
      have := least_with can (list := [site column (-1)]) (by simp) (by simp [blank_site]; omega) (by simp [apart])
        (fun now grounded here => by simp [left_before grounded here]) used
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at this
      rw [rule_left, ite_eq_left none_] at this ⊢
      have : (keep (top problem column)).least = 5 := by simp [lend, keep, take, oneLess, see, Step.least, Step.parts]
      show 7 ≤ _
      omega
    · cases column with
      | zero => exact absurd start none_
      | succ earlier =>
        have lent := waits_lent (problem := problem) (Nat.le_of_lt few)
        have more := waits_left (problem := problem) (column := earlier) (by omega)
        have more_ := waits_lent (problem := problem) (column := earlier) (by omega)
        have := least_with can (list := [site (earlier + 1) (-1), site earlier (-2), site earlier (-1)]) (by simp [apart]) (by simp [blank_site]; omega) (by simp [apart])
          (fun now grounded here => by
            have one := left_before grounded here
            have two := lent_before grounded one
            simp [one, two, left_before grounded two]) used
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at this
        rw [rule_left, ite_eq_right none_] at this ⊢
        by_cases top_ : top problem (earlier + 1) = 0
        · rw [ite_eq_left top_] at this ⊢
          have : fromZero.least = 5 := rfl
          show 12 ≤ _
          omega
        · rw [ite_eq_right top_] at this ⊢
          have : (oneLess (top problem (earlier + 1) - 1)).least = 5 := by simp [lend, keep, take, oneLess, see, Step.least, Step.parts]
          show 12 ≤ _
          omega
  · have left := waits_left few
    have lent := waits_lent (problem := problem) (Nat.le_of_lt few)
    by_cases zero : borrowed problem column = 1 ∧ top problem column = 0
    · cases column with
      | zero => rw [start] at zero; omega
      | succ earlier =>
        have more := waits_left (problem := problem) (column := earlier) (by omega)
        have more_ := waits_lent (problem := problem) (column := earlier) (by omega)
        have := least_with can (list := [site (earlier + 1) (-2), site (earlier + 1) (-1), site earlier (-2), site earlier (-1)])
          (by simp [apart]) (by simp [blank_site]; omega) (by simp [apart])
          (fun now grounded here => by
            have one := now_before grounded here
            have two := left_before grounded one
            have three := lent_before grounded two
            simp [one, two, three, left_before grounded three]) used
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at this
        rw [rule_now, ite_eq_left zero] at this ⊢
        have : takeNine.least = 2 := rfl
        show 12 ≤ _
        omega
    · have next_ := waits_lend few zero
      have := least_with can (list := [site (column + 1) (-1), site column (-2), site column (-1)]) (by simp [apart]) (by simp [blank_site]; omega) (by simp [apart])
        (fun now grounded here => by
          have one := now_before grounded here
          simp [one, take_before grounded zero here, left_before grounded one]) used
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at this
      rw [rule_now, ite_eq_right zero] at this ⊢
      have : (take (top problem column - borrowed problem column) (borrowed problem (column + 1))).least = 5 := by simp [lend, keep, take, oneLess, see, Step.least, Step.parts]
      show 13 ≤ _
      omega
  · exact absurd rule_answer (other _ _)

end Least

/-- Only column subtractions, of any size. -/
def Subtracts (weights : Weights Question) : Prop := ∀ pair ∈ weights, ∃ problem, pair.1 = .subtract problem

/-- Learning all the rules at once costs at least 1463 after the differences, whichever subtractions they are learned on. -/
theorem rest_least {count : Nat} {weights : Weights Question} (subtracts : Subtracts weights) (masters : Masters subject (steps differences) (steps rest) count weights) :
    1463 ≤ learning subject (steps differences) (steps rest) count weights := by
  have := learning_from subject masters below fun pair member way can step fresh_ used => by
    obtain ⟨problem, same⟩ := subtracts pair member
    rw [same] at can ⊢
    refine below_charge can (fun value bottom same => ?_) used
    subst same
    obtain ⟨there, new_⟩ := mem_untaught.mp fresh_
    have : ∀ step ∈ rest, ∀ value bottom, step ≠ difference value bottom := by
      intro step there value bottom same
      subst same
      simp [rest, withoutBorrowing, borrowing, borrowingFromZero, firstLent, keep, oneLess, fromZero, lend, lendNine, take, takeNine, difference, see_inj] at there
    exact this _ there _ _ rfl
  rwa [show ((untaught differences rest).map below).sum = 1463 by decide +kernel] at this

/-! The load of learning everything at once. -/

theorem borrowed_from {problem : Problem} : ∀ {column : Nat}, borrowed problem column = 1 → ∃ first < column, borrowed problem first = 0 ∧ borrowed problem (first + 1) = 1
  | 0, one => by cases one
  | column + 1, one => by
    rcases borrowed_le problem column with none_ | before
    · exact ⟨column, by omega, none_, one⟩
    · obtain ⟨first, less, found⟩ := borrowed_from before; exact ⟨first, by omega, found⟩

/-- The borrowing comes to an end. -/
theorem borrowed_until {problem : Problem} : ∀ (count column : Nat), size problem - column = count → column ≤ size problem → borrowed problem column = 1 →
    ∃ last, column ≤ last ∧ last < size problem ∧ borrowed problem last = 1 ∧ borrowed problem (last + 1) = 0
  | 0, column, same, few, one => by obtain rfl : column = size problem := by omega
                                    rw [borrowed_last] at one; cases one
  | count + 1, column, same, few, one => by
    rcases borrowed_le problem (column + 1) with none_ | more
    · exact ⟨column, Nat.le_refl _, by omega, one, none_⟩
    · obtain ⟨last, less, found⟩ := borrowed_until count (column + 1) (by omega) (by omega) more
      exact ⟨last, by omega, found⟩

/-- Whatever the learner does first, they have to think of at least 11 things at once in a question where a ten is borrowed from a 0, when all the
rules are new. Some question must have this, because the rule for it has to come up. -/
theorem rest_load {count : Nat} {weights : Weights Question} (subtracts : Subtracts weights) (masters : Masters subject (steps differences) (steps rest) count weights) :
    11 ≤ load subject (steps differences) (steps rest) count weights := by
  obtain ⟨pair, there, uses⟩ := masters.used (.step fromZero) (mem_steps.mpr (by decide +kernel))
  refine load_least subject pair there fun way here => ?_
  rw [fresh_steps, ← steps_append]
  rw [← steps_append] at uses here
  obtain ⟨problem, same⟩ := subtracts pair there
  have ends := masters.ends pair there
  rw [← steps_append] at ends
  rw [same] at uses here ends ⊢
  have rules : ∀ step ∈ differences ++ rest, Rule step := fun step member => inSteps_rule step ((rest_same step).mp member)
  have done := fills rules fun _ due => (rest_same _).mpr (all_enough (problem := problem) _ due)
  have writes := written rules problem
  obtain ⟨other, found⟩ := List.exists_mem_of_ne_nil _ uses
  obtain ⟨found, used⟩ := List.mem_filter.mp found
  rw [comes_steps] at used
  obtain ⟨move, moved, step⟩ := List.any_eq_true.mp used
  obtain ⟨due, rule⟩ := fills_only done writes done.begin (mem_ways found).1 move moved
  rw [decide_eq_true_eq] at step
  rw [step] at rule
  -- the column with the 0
  obtain ⟨column, few, one, zero⟩ : ∃ column < size problem, borrowed problem column = 1 ∧ top problem column = 0 := by
    generalize move.site = place at *
    obtain ⟨x, y⟩ := place
    obtain ⟨column, rfl, here⟩ := mem_blanks.mp due
    change _ = ruleAt problem (site column y) at rule
    rcases here with ⟨rfl, few⟩ | ⟨rfl | rfl | rfl, few⟩
    · cases column with
      | zero => rw [rule_first] at rule; simp [firstLent, fromZero, see_inj] at rule
      | succ column => rw [rule_lent] at rule; split at rule <;> simp [lend, lendNine, fromZero, see_inj] at rule
    · rw [rule_left] at rule
      have := borrowed_le problem column
      split at rule
      · simp [keep, fromZero, see_inj] at rule
      · split at rule
        · exact ⟨column, few, by omega, ‹_›⟩
        · simp [oneLess, fromZero, see_inj] at rule
    · rw [rule_now] at rule; split at rule <;> simp [take, takeNine, fromZero, see_inj] at rule
    · rw [rule_answer] at rule; simp [difference, fromZero, see_inj] at rule
  obtain ⟨first, less, none_, start⟩ := borrowed_from one
  obtain ⟨last, later, inside, still, stop⟩ := borrowed_until _ column rfl (Nat.le_of_lt few) one
  have top_ : top problem last ≠ 0 := fun gone => by rw [borrowed_zero ⟨still, gone⟩] at stop; cases stop
  have short : top problem first < bottom problem first := by
    have := borrowed_next (problem := problem) (column := first) (by omega)
    rw [start, none_] at this; split at this <;> omega
  have enough_ : ¬ top problem last - 1 < bottom problem last := by
    have := borrowed_next (problem := problem) (column := last) (by omega)
    rw [stop, still] at this; split at this <;> omega
  let used_ : List (Step Mark) := [firstLent, keep (top problem first), lend (top problem first) (bottom problem first), take (top problem first) 1, fromZero, lendNine, takeNine,
    oneLess (top problem last - 1), lend (top problem last - 1) (bottom problem last), take (top problem last - 1) 0]
  have places : ∀ step ∈ used_, ∃ place ∈ blanks problem, ruleAt problem place = step := by
    intro step member
    simp only [used_, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨site 0 (-1), blank_site.mpr (by simp), rule_first⟩
    · exact ⟨site first (-2), blank_site.mpr (by simp; omega), by rw [rule_left, ite_eq_left none_]⟩
    · exact ⟨site (first + 1) (-1), blank_site.mpr (by simp; omega), by rw [rule_lent, ite_eq_right (by omega), none_]; rfl⟩
    · exact ⟨site first (-3), blank_site.mpr (by simp; omega), by rw [rule_now, ite_eq_right (by omega), none_, start]; rfl⟩
    · exact ⟨site column (-2), blank_site.mpr (by simp; omega), by rw [rule_left, ite_eq_right (by omega), ite_eq_left zero]⟩
    · exact ⟨site (column + 1) (-1), blank_site.mpr (by simp; omega), by rw [rule_lent, ite_eq_left ⟨one, zero⟩]⟩
    · exact ⟨site column (-3), blank_site.mpr (by simp; omega), by rw [rule_now, ite_eq_left ⟨one, zero⟩]⟩
    · exact ⟨site last (-2), blank_site.mpr (by simp; omega), by rw [rule_left, ite_eq_right (by omega), ite_eq_right top_]⟩
    · exact ⟨site (last + 1) (-1), blank_site.mpr (by simp; omega), by rw [rule_lent, ite_eq_right (by omega), still]⟩
    · exact ⟨site last (-3), blank_site.mpr (by simp; omega), by rw [rule_now, ite_eq_right (by omega), still, stop]⟩
  have distinct : used_.Nodup := by
    simp [used_, firstLent, keep, lend, take, fromZero, lendNine, takeNine, oneLess, see_inj]; omega
  refine peak_least (some_ := used_) distinct (fun step member => ?_) (fun step member => ?_) (fun step member => ?_) (by simp [used_])
  · obtain ⟨place, due, rfl⟩ := places step member
    refine mem_new (all_enough _ due) fun value low same => ?_
    simp only [used_, List.mem_cons, List.not_mem_nil, or_false] at member
    rw [same] at member
    simp [firstLent, keep, lend, take, fromZero, lendNine, takeNine, oneLess, difference, see_inj] at member
  · obtain ⟨_, _, _, _, _, rfl⟩ := done.seeing _ (List.mem_append_right _ (mem_untaught.mp member).1)
    simp [see, Step.parts]
  · obtain ⟨place, due, rfl⟩ := places step member
    obtain ⟨move, moved, _, same⟩ := filled done writes due done.begin ((done.listed place).mp due).1 (full_of_ways ends here)
    exact ⟨move, moved, same⟩

/-! The questions for the split skills. -/

def subtracting (numbers : Nat × Nat) : Option Problem := if fits : numbers.2 ≤ numbers.1 then some ⟨numbers, fits⟩ else none

/-- 7 − 3 and all others with single digits. -/
def easy : List Problem := (List.range 10).flatMap fun top => (List.range (top + 1)).filterMap fun bottom => subtracting (top, bottom)

/-- 33 − 08 and others like it: a ten is borrowed for every pair of digits that needs it, and from every digit but 0. -/
def borrows : List Problem := (List.range 10).flatMap fun bottom => (List.range bottom).filterMap fun top => subtracting (10 * (1 + (top * 7 + bottom) % 9) + top, bottom)

/-- 403 − 105 and nine others that borrow from the 0. -/
def zeros : List Problem := (List.range 10).filterMap fun middle => subtracting (403, 105 + 10 * middle)

def problems : List Problem := easy ++ borrows ++ zeros

def facts : Weights Question := (List.range 10).flatMap fun bottom => (List.range 10).map fun answer => (.fact (bottom + answer) bottom, 1)
def each (problems : List Problem) : Weights Question := problems.map fun problem => (.subtract problem, 1)

/-! Mastering the skills on these questions. -/

theorem mem_each {problems : List Problem} {pair : Question × Rat} (member : pair ∈ each problems) : ∃ problem ∈ problems, pair = (.subtract problem, 1) := by
  obtain ⟨problem, there, rfl⟩ := List.mem_map.mp member; exact ⟨problem, there, rfl⟩

def finals : Question → Site → Option Mark | .subtract problem => finished problem | _ => fun _ => none
def placesOf : Question → List Site | .subtract problem => blanks problem | _ => []
def writers : Question → Site → Step Mark | .subtract problem => ruleAt problem | _ => fun _ => firstLent

/-- The rule for some place in one of these questions. -/
def Comes (problems : List Problem) (step : Step Mark) : Prop := ∃ problem ∈ problems, ∃ place ∈ blanks problem, ruleAt problem place = step

instance (problems : List Problem) (step : Step Mark) : Decidable (Comes problems step) := inferInstanceAs (Decidable (∃ problem ∈ problems, _))

/-- The skill has every rule that can come up in these questions, and each of its rules does. -/
structure Suits (known skill : List (Step Mark)) (problems : List Problem) : Prop where
  sub : ∀ step ∈ known ++ skill, step ∈ inSteps
  enough : ∀ problem ∈ problems, ∀ place ∈ blanks problem, ruleAt problem place ∈ known ++ skill
  comes : ∀ step ∈ skill, Comes problems step
  few : ∀ problem ∈ problems, (blanks problem).length ≤ 20

section Suits

variable {known skill : List (Step Mark)} {problems : List Problem} (suits : Suits known skill problems)
include suits

theorem Suits.completes : ∀ problem ∈ problems, Completes (known ++ skill) (page problem) (finished problem) (blanks problem) :=
  fun problem member => fills (fun step there => inSteps_rule step (suits.sub step there)) (suits.enough problem member)
theorem Suits.written : ∀ problem ∈ problems, Written (known ++ skill) (page problem) (finished problem) (ruleAt problem) :=
  fun problem _ => SubtractingEffort.written (fun step there => inSteps_rule step (suits.sub step there)) problem

theorem Suits.masters : Masters subject (steps known) (steps skill) 20 (each problems) := by
  refine .of_filled subject (finished := finals) (places := placesOf) (writer := writers) ?_ ?_ ?_ ?_ ?_ ?_
  · intro pair member; obtain ⟨_, _, rfl⟩ := mem_each member; exact (by decide : (0 : Rat) < 1)
  · intro pair member; obtain ⟨_, there, rfl⟩ := mem_each member; exact suits.completes _ there
  · intro pair member; obtain ⟨_, there, rfl⟩ := mem_each member; exact suits.written _ there
  · intro pair member; obtain ⟨_, there, rfl⟩ := mem_each member; exact fun _ => finished_right
  · intro pair member; obtain ⟨_, there, rfl⟩ := mem_each member; exact suits.few _ there
  · intro step member
    obtain ⟨problem, there, place, due, same⟩ := suits.comes step member
    exact ⟨(.subtract problem, 1), List.mem_map.mpr ⟨problem, there, rfl⟩, place, due, same⟩

end Suits

/-! What a skill costs at the most, when nothing is borrowed from a 0 in its questions. -/

/-- The notes above the columns are written in this order. -/
def chain (count : Nat) : Site := if count % 2 = 0 then site (count / 2) (-1) else site (count / 2) (-2)

/-- The last note that has to be there before a place is filled, or the place itself if it is a note. -/
def note (place : Site) : Nat :=
  let column := (-1 - place.1).toNat
  if place.2 = -1 then 2 * column else if place.2 = -2 then 2 * column + 1 else 2 * column + 2

/-- A note itself, and the places that can only be filled after it. For another place, only those that come after it. -/
def after (problem : Problem) (use : Site) : List Site := (blanks problem).filter fun place =>
  if use.2 = -3 then place = (use.1, 3) else use.2 ≠ 3 ∧ note use ≤ note place

section Late

variable {problem : Problem} {now : Page Mark} (grounded : Grounded (page problem) (ruleAt problem) now)
include grounded

theorem answer_before {column : Nat} (here : now.at (site column 3) ≠ none) : now.at (site column (-3)) ≠ none :=
  cue_there grounded (by decide) here rule_answer column (-3) (0, 0) (by simp [site, shift]) (List.mem_cons_self ..)

theorem chain_before {first : Nat} : ∀ (more : Nat), now.at (chain (first + more)) ≠ none → now.at (chain first) ≠ none
  | 0, here => here
  | more + 1, here => by
    refine chain_before more ?_
    rw [← Nat.add_assoc] at here
    generalize first + more = count at here ⊢
    unfold chain at here ⊢
    by_cases even : count % 2 = 0
    · rw [ite_eq_right (by omega), show (count + 1) / 2 = count / 2 by omega] at here
      rw [ite_eq_left even]; exact left_before grounded here
    · rw [ite_eq_left (by omega), show (count + 1) / 2 = count / 2 + 1 by omega] at here
      rw [ite_eq_right even]; exact lent_before grounded here

theorem late (zeros : ∀ column < size problem, ¬ (borrowed problem column = 1 ∧ top problem column = 0)) {use : Site} (due : use ∈ blanks problem) :
    ∀ place ∈ after problem use, now.at place ≠ none → now.at use ≠ none := by
  intro place member here
  obtain ⟨there, later⟩ := List.mem_filter.mp member
  obtain ⟨x, y⟩ := use
  obtain ⟨x', y'⟩ := place
  obtain ⟨column, rfl, use_⟩ := mem_blanks.mp due
  obtain ⟨other, rfl, place_⟩ := mem_blanks.mp there
  have sites : ∀ (column : Nat) (row : Int), ((-1 - (column : Int), row) : Site) = site column row := fun _ _ => rfl
  rw [sites] at here ⊢
  have noted : now.at (chain (note (site other y'))) ≠ none := by
    rcases place_ with ⟨rfl, _⟩ | ⟨rfl | rfl | rfl, few⟩
    · rw [show note (site other (-1)) = 2 * other by simp [note, site, back]]; unfold chain
      rw [ite_eq_left (by omega), show 2 * other / 2 = other by omega]; exact here
    · rw [show note (site other (-2)) = 2 * other + 1 by simp [note, site, back]]; unfold chain
      rw [ite_eq_right (by omega), show (2 * other + 1) / 2 = other by omega]; exact here
    · rw [show note (site other (-3)) = 2 * other + 2 by simp [note, site, back]]; unfold chain
      rw [ite_eq_left (by omega), show (2 * other + 2) / 2 = other + 1 by omega]; exact take_before grounded (zeros _ few) here
    · rw [show note (site other 3) = 2 * other + 2 by simp [note, site, back]]; unfold chain
      rw [ite_eq_left (by omega), show (2 * other + 2) / 2 = other + 1 by omega]; exact take_before grounded (zeros _ few) (answer_before grounded here)
  have least : ∀ {count}, count ≤ note (site other y') → now.at (chain count) ≠ none := fun {count} less =>
    chain_before grounded (note (site other y') - count) (by rwa [Nat.add_sub_cancel' less])
  simp only [sites] at later
  rcases use_ with ⟨rfl, _⟩ | ⟨rfl | rfl | rfl, few⟩
  · have := least (count := note (site column _)) (by simpa [site] using later)
    rw [show note (site column (-1)) = 2 * column by simp [note, site, back]] at this; unfold chain at this
    rwa [ite_eq_left (by omega), show 2 * column / 2 = column by omega] at this
  · have := least (count := note (site column _)) (by simpa [site] using later)
    rw [show note (site column (-2)) = 2 * column + 1 by simp [note, site, back]] at this; unfold chain at this
    rwa [ite_eq_right (by omega), show (2 * column + 1) / 2 = column by omega] at this
  · simp [site] at later
    obtain ⟨one, rfl⟩ := later
    obtain rfl : other = column := by omega
    exact answer_before grounded here
  · simp [site] at later

end Late

/-- Nothing is borrowed from a 0. Each new rule comes up once, and with what can come before it, it costs no more than this. At most `news` new
rules come up. -/
def Cheap (skill : List (Step Mark)) (most : Step Mark → Nat) (news : Nat) (problem : Problem) : Prop :=
  (∀ column < size problem, ¬ (borrowed problem column = 1 ∧ top problem column = 0)) ∧
  (∀ use ∈ blanks problem, ruleAt problem use ∈ skill → (∀ place ∈ blanks problem, ruleAt problem place = ruleAt problem use → place = use) ∧
    (ruleAt problem use).least + (((blanks problem).filter fun place => place ≠ use ∧ place ∉ after problem use).map fun place => waits skill (ruleAt problem place)).sum ≤
      most (ruleAt problem use)) ∧
  ((blanks problem).map fun place => if ruleAt problem place ∈ skill then 1 else 0).sum ≤ news

instance (skill : List (Step Mark)) (most : Step Mark → Nat) (news : Nat) (problem : Problem) : Decidable (Cheap skill most news problem) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

theorem looks_two {known skill : List (Step Mark)} (sub : ∀ step ∈ known ++ skill, step ∈ inSteps) : ∀ step ∈ known ++ skill, step.parts ≤ 2 := by
  intro step member
  rcases inSteps_rule step (sub step member) with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | rfl | ⟨_, _, rfl⟩ | rfl | ⟨_, _, rfl⟩ | rfl | ⟨_, _, rfl⟩ <;>
    simp [firstLent, keep, oneLess, fromZero, lend, lendNine, take, takeNine, difference, see, Step.parts]

section Costs

variable {known skill : List (Step Mark)} {problems : List Problem} (suits : Suits known skill problems) (fresh_ : untaught known skill = skill)
include suits fresh_

theorem Suits.load_most {news : Nat} (few : ∀ problem ∈ problems, ((blanks problem).map fun place => if ruleAt problem place ∈ skill then 1 else 0).sum ≤ news) :
    load subject (steps known) (steps skill) 20 (each problems) ≤ news + 2 := by
  refine load_le subject fun pair member way can => ?_
  obtain ⟨problem, there, rfl⟩ := mem_each member
  have done := suits.completes problem there
  rw [fresh_]
  refine peak_adds done (suits.written problem there) (by decide) (looks_two suits.sub) done.begin can ?_
  exact Nat.le_trans (Nat.le_of_eq (done.left_all _)) (few problem there)

theorem Suits.costs {most : Step Mark → Nat} {news : Nat} (cheap : ∀ problem ∈ problems, Cheap skill most news problem) :
    learning subject (steps known) (steps skill) 20 (each problems) ≤ ((skill.map most).sum : Nat) ∧ load subject (steps known) (steps skill) 20 (each problems) ≤ news + 2 := by
  refine ⟨?_, suits.load_most fresh_ fun problem there => (cheap problem there).2.2⟩
  conv => rhs; rw [← fresh_]
  refine learning_upto subject suits.masters most fun pair member way here step new_ => ?_
  obtain ⟨problem, there, rfl⟩ := mem_each member
  have done := suits.completes problem there
  have can := (mem_ways here).1
  rw [fresh_] at new_ ⊢
  show charge _ _ (events _ _ ⟨page problem, []⟩ _) ≤ _
  by_cases comes_ : ∃ move ∈ way.1, move.step = step
  · obtain ⟨move, moved, rfl⟩ := comes_
    obtain ⟨due, writes⟩ := fills_only done (suits.written problem there) done.begin can move moved
    rw [writes] at new_ ⊢
    obtain ⟨zeros, costs, _⟩ := cheap problem there
    obtain ⟨single, less⟩ := costs _ due new_
    refine Nat.le_trans (charge_before done (suits.written problem there) single (after := after problem move.site)
      (fun now _ grounded => late grounded zeros due) done.begin grounded_start can) ?_
    refine Nat.le_trans (Nat.add_le_add_left (Nat.le_of_eq ?_) _) less
    rw [Completes.left, List.filter_eq_self.mpr fun place member => by simpa using ((done.listed _).mp (List.mem_filter.mp member).1).1]
  · rw [charge_none]
    · exact Nat.zero_le _
    · rw [events_any]; exact List.any_eq_false.mpr fun move moved same => comes_ ⟨move, moved, by simpa using same⟩

end Costs

/-! The differences. -/

/-- The finished page of a difference. -/
def single : Question → Page Mark
  | .fact value bottom => ((0, 6), digit (value - bottom)) :: subject.page (.fact value bottom)
  | .subtract problem => page problem

/-- The learner gets this question right with the differences alone, no rule costs more than 5, and the load is at most 3. -/
def Simple (question : Question) : Prop :=
  Checked subject [] (steps differences) 20 single question ∧ ∀ way ∈ ways (few subject single ([] ++ steps differences) question) 20 (subject.start question),
    (∀ entry ∈ few subject single (fresh [] (steps differences)) question, charge (few subject single (fresh [] (steps differences)) question) entry
      (timeline (few subject single ([] ++ steps differences) question) (few subject single (fresh [] (steps differences)) question) [] (subject.start question) way.1) ≤ 5) ∧
    peak (few subject single (fresh [] (steps differences)) question)
      (timeline (few subject single ([] ++ steps differences) question) (few subject single (fresh [] (steps differences)) question) [] (subject.start question) way.1) ≤ 3

instance (question : Question) : Decidable (Simple question) := inferInstanceAs (Decidable (_ ∧ _))

theorem facts_simple : ∀ pair ∈ facts, Simple pair.1 := by decide +kernel
theorem facts_masters : Masters subject [] (steps differences) 20 facts :=
  .of subject (by decide +kernel) (fun pair member => (facts_simple pair member).1) (by decide +kernel)

theorem facts_costs : learning subject [] (steps differences) 20 facts ≤ 500 ∧ load subject [] (steps differences) 20 facts ≤ 3 := by
  have marks : Known subject ([] ++ steps differences) facts single := Known.of subject fun pair member => (facts_simple pair member).1
  have := learning_most subject facts_masters fun pair member => charge_few subject marks member fun way here entry new => ((facts_simple pair member).2 way here).1 entry new
  rw [show (fresh [] (steps differences)).length * 5 = 500 by decide +kernel] at this
  exact ⟨this, load_most subject marks fun pair member way here => ((facts_simple pair member).2 way here).2⟩

theorem facts_least {count : Nat} {weights : Weights Question} (masters : Masters subject [] (steps differences) count weights) : 500 ≤ learning subject [] (steps differences) count weights := by
  have := learning_least subject masters
  rwa [show ((fresh [] (steps differences)).map Entry.least).sum = 500 by decide +kernel] at this

/-! Subtracting without borrowing, and then borrowing. -/

/-- No other rules come up. -/
theorem easy_simple : ∀ problem ∈ easy, ∀ place ∈ blanks problem, ruleAt problem place ∉ borrowing ++ borrowingFromZero := by decide +kernel

theorem easy_suits : Suits differences withoutBorrowing easy where
  sub step member := by simp only [inSteps, List.mem_append] at member ⊢; exact .inl (.inl member)
  enough problem member place due := by
    have := all_enough place due
    rw [inSteps, List.append_assoc] at this
    exact (List.mem_append.mp this).resolve_right (easy_simple problem member place due)
  comes := by decide +kernel
  few := by decide +kernel
theorem easy_cheap : ∀ problem ∈ easy, Cheap withoutBorrowing below 4 problem := by decide +kernel
theorem easy_fresh : untaught differences withoutBorrowing = withoutBorrowing := by decide +kernel

/-- What a rule costs at the most when it is learned after subtracting without borrowing. -/
def borrowCost (step : Step Mark) : Nat := match step.sees with
  | [(_, some (.mark (.digit _))), _] => 14
  | [(_, some (.mark (.left _))), (_, some (.mark (.digit _)))] => 7
  | _ => 16

theorem borrows_cheap : ∀ problem ∈ borrows, Cheap borrowing borrowCost 3 problem := by decide +kernel
theorem borrows_fresh : untaught (differences ++ withoutBorrowing) borrowing = borrowing := by decide +kernel

/-- The rules for borrowing from a 0 never come up. -/
theorem borrows_simple : ∀ problem ∈ borrows, ∀ place ∈ blanks problem, ruleAt problem place ∉ borrowingFromZero := by decide +kernel

theorem borrows_suits : Suits (differences ++ withoutBorrowing) borrowing borrows where
  sub step member := by simp only [inSteps, List.mem_append] at member ⊢; exact .inl member
  enough problem member place due := (List.mem_append.mp (all_enough place due)).resolve_right (borrows_simple problem member place due)
  comes := by decide +kernel
  few := by decide +kernel

/-! All the questions together, for a skill that completes the rules. -/

theorem difference_comes : ∀ bottom_ < 10, ∀ answer < 10, ∃ problem ∈ easy ++ borrows, taken problem 0 = bottom_ + answer ∧ bottom problem 0 = bottom_ := by decide +kernel
theorem zero_comes : ∀ step ∈ borrowingFromZero, Comes zeros step := by decide +kernel

theorem all_come : ∀ step ∈ inSteps, Comes problems step := by
  intro step member
  simp only [inSteps, List.mem_append] at member
  rcases member with ((member | member) | member) | member
  · obtain ⟨bottom_, few, member⟩ := List.mem_flatMap.mp member
    obtain ⟨answer, few_, rfl⟩ := List.mem_map.mp member
    obtain ⟨problem, there, value, same⟩ := difference_comes _ (List.mem_range.mp few) _ (List.mem_range.mp few_)
    exact ⟨problem, List.mem_append_left _ there, site 0 3, blank_site.mpr (.inr ⟨by simp, width_pos _⟩), by rw [rule_answer, value, same]⟩
  · obtain ⟨problem, there, more⟩ := easy_suits.comes step member
    exact ⟨problem, by simp [problems, there], more⟩
  · obtain ⟨problem, there, more⟩ := borrows_suits.comes step member
    exact ⟨problem, by simp [problems, there], more⟩
  · obtain ⟨problem, there, more⟩ := zero_comes step member
    exact ⟨problem, by simp [problems, there], more⟩
theorem few_blanks : ∀ problem ∈ problems, (blanks problem).length ≤ 20 := by decide +kernel

theorem all_suits {known skill : List (Step Mark)} (same : ∀ step, step ∈ known ++ skill ↔ step ∈ inSteps) : Suits known skill problems where
  sub step := (same step).mp
  enough _ _ place due := (same _).mpr (all_enough place due)
  comes step member := all_come step ((same step).mp (List.mem_append_right _ member))
  few := few_blanks

/-- What comes before borrowing from a 0, in the order of the DAG. -/
def earlier : List (Step Mark) := differences ++ (withoutBorrowing ++ borrowing)

theorem earlier_same (step : Step Mark) : step ∈ earlier ++ borrowingFromZero ↔ step ∈ inSteps := by simp [earlier, inSteps, or_assoc]
theorem earlier_fresh : untaught earlier borrowingFromZero = borrowingFromZero := by decide +kernel
theorem zero_sums : ∀ problem ∈ problems, ((blanks problem).map fun place => adds borrowingFromZero (ruleAt problem place)).sum ≤ 19 := by decide +kernel
theorem zero_news : ∀ problem ∈ problems, ((blanks problem).map fun place => if ruleAt problem place ∈ borrowingFromZero then 1 else 0).sum ≤ 3 := by decide +kernel

theorem zero_costs : learning subject (steps earlier) (steps borrowingFromZero) 20 (each problems) ≤ 57 ∧ load subject (steps earlier) (steps borrowingFromZero) 20 (each problems) ≤ 5 := by
  have suits := all_suits earlier_same
  refine ⟨?_, suits.load_most earlier_fresh zero_news⟩
  have := learning_le subject suits.masters (most := 19) fun pair member way can step new_ => by
    obtain ⟨problem, there, rfl⟩ := mem_each member
    have done := suits.completes problem there
    refine Nat.le_trans (charge_adds done (suits.written problem there) new_ done.begin can) ?_
    rw [earlier_fresh]
    exact Nat.le_trans (Nat.le_of_eq (done.left_all _)) (zero_sums problem there)
  rwa [earlier_fresh] at this

theorem easy_costs : learning subject (steps differences) (steps withoutBorrowing) 20 (each easy) ≤ 752 ∧ load subject (steps differences) (steps withoutBorrowing) 20 (each easy) ≤ 6 := by
  have := easy_suits.costs easy_fresh easy_cheap
  rwa [show (withoutBorrowing.map below).sum = 752 by decide +kernel] at this

theorem borrows_costs : learning subject (steps (differences ++ withoutBorrowing)) (steps borrowing) 20 (each borrows) ≤ 585 ∧
    load subject (steps (differences ++ withoutBorrowing)) (steps borrowing) 20 (each borrows) ≤ 5 := by
  have := borrows_suits.costs borrows_fresh borrows_cheap
  rwa [show (borrowing.map borrowCost).sum = 585 by decide +kernel] at this

/-! Comparing the DAGs. -/

/-- The only task is subtracting a number of any length from one that is at least as large. -/
def tasks : Unit → Question → Prop := fun _ question => ∃ problem, question = .subtract problem

inductive Skill where
  | differences
  | withoutBorrowing
  | borrowing
  | borrowingFromZero
deriving DecidableEq

def Skill.place : Skill → Nat | .differences => 0 | .withoutBorrowing => 1 | .borrowing => 2 | .borrowingFromZero => 3

/-- Differences, subtracting without borrowing, borrowing, and borrowing from a 0, each after the one before. -/
def gradually : Course (learner subject tasks) Skill where
  dag := {
    vertices := [.differences, .withoutBorrowing, .borrowing, .borrowingFromZero]
    nodup := by decide
    before := fun one other => one.place < other.place
    ends := by intro one other _; cases one <;> cases other <;> simp
    irrefl := by intro one; simp
    trans := by intro one other third; exact Nat.lt_trans }
  part := fun | .differences => steps Subtracting.differences | .withoutBorrowing => steps Subtracting.withoutBorrowing | .borrowing => steps Subtracting.borrowing | .borrowingFromZero => steps Subtracting.borrowingFromZero
  anchor _ := .borrowingFromZero
  taught _ := by simp
  writing := ()

inductive Large where
  | differences
  | subtracting
deriving DecidableEq

/-- Differences, and then all the rules for subtracting at once. -/
def atOnce : Course (learner subject tasks) Large where
  dag := {
    vertices := [.differences, .subtracting]
    nodup := by decide
    before := fun one other => one = .differences ∧ other = .subtracting
    ends := by rintro _ _ ⟨rfl, rfl⟩; simp
    irrefl := by rintro _ ⟨rfl, same⟩; cases same
    trans := by rintro _ _ _ ⟨rfl, rfl⟩ ⟨same, _⟩; cases same }
  part := fun | .differences => steps Subtracting.differences | .subtracting => steps rest
  anchor _ := .subtracting
  taught _ := by simp
  writing := ()

instance (first second : Skill) : Decidable (gradually.dag.before first second) := inferInstanceAs (Decidable (first.place < second.place))
instance (first second : Large) : Decidable (atOnce.dag.before first second) := inferInstanceAs (Decidable (first = .differences ∧ second = .subtracting))

/-- The questions of each skill. -/
def questions : Skill → Weights Question
  | .differences => facts
  | .withoutBorrowing => each easy
  | .borrowing => each borrows
  | .borrowingFromZero => each problems

theorem solved (problem : Problem) :
    EndsRight (steps inSteps) (subject.right (.subtract problem)) (blanks problem).length (subject.start (.subtract problem)) :=
  ends_of_over (all_fill problem).over_within fun _ reaches over => finished_right ((all_fill problem).ends reaches over)

theorem before_zero : known gradually .borrowingFromZero = steps earlier := by
  show steps differences ++ (steps withoutBorrowing ++ (steps borrowing ++ [])) = _; rw [List.append_nil, earlier, steps_append, steps_append]
theorem before_borrowing : known gradually .borrowing = steps (differences ++ withoutBorrowing) := by
  show steps differences ++ (steps withoutBorrowing ++ []) = _; rw [List.append_nil, steps_append]
theorem before_without : known gradually .withoutBorrowing = steps differences := List.append_nil _
theorem before_all : known atOnce .subtracting = steps differences := List.append_nil _

/-- A skill that is mastered on all these questions with all the rules puts them together. -/
theorem anchors {known skill : List (Step Mark)} (same : ∀ step, step ∈ known ++ skill ↔ step ∈ inSteps) :
    Anchors subject (steps known) (steps skill) 20 (each problems) fun page => ∃ question, tasks () question ∧ page = subject.page question := by
  have suits := all_suits same
  refine ⟨suits.masters, fun pair member => ?_, fun _ _ _ _ entry member _ => ?_⟩
  · obtain ⟨problem, _, rfl⟩ := mem_each member; exact ⟨_, ⟨problem, rfl⟩, rfl⟩
  · rw [← steps_append] at member ⊢
    obtain ⟨step, known_, rfl⟩ := List.mem_map.mp member
    obtain ⟨problem, there, place, due, writes⟩ := all_come step ((same _).mp known_)
    have listed : (.subtract problem, 1) ∈ each problems := List.mem_map.mpr ⟨problem, there, rfl⟩
    exact ⟨_, listed, writes ▸ comes_up subject (suits.completes problem there) (suits.written problem there) (steps_append ▸ suits.masters.ends _ listed) due⟩

theorem gradually_works : Works gradually questions 20 where
  covers := by
    have solves : ∀ {skills : Skill → Prop}, (∀ skill, skills skill) → gradually.Solves skills () := by
      rintro skills every ⟨_, problem, rfl⟩
      refine ⟨steps inSteps, _, fun entry => ?_, solved problem⟩
      simp only [inSteps, steps_append, List.mem_append]
      constructor
      · rintro (((member | member) | member) | member)
        · exact ⟨.differences, every _, member⟩
        · exact ⟨.withoutBorrowing, every _, member⟩
        · exact ⟨.borrowing, every _, member⟩
        · exact ⟨.borrowingFromZero, every _, member⟩
      · rintro ⟨_ | _ | _ | _, _, member⟩
        · exact .inl (.inl (.inl member))
        · exact .inl (.inl (.inr member))
        · exact .inl (.inr member)
        · exact .inr member
    rintro ⟨⟩
    exact ⟨solves (by intro skill; cases skill <;> simp [Course.program, gradually, Skill.place]), solves (by intro skill; cases skill <;> simp [Course.all, gradually])⟩
  mastered := by
    rintro (_ | _ | _ | _) _
    · exact facts_masters
    · rw [before_without]; exact easy_suits.masters
    · rw [before_borrowing]; exact borrows_suits.masters
    · rw [before_zero]; exact (all_suits earlier_same).masters
  anchored := by rintro ⟨⟩; show Anchors subject (known gradually .borrowingFromZero) (steps borrowingFromZero) 20 (each problems) _; rw [before_zero]; exact anchors earlier_same

/-- What each skill costs at the most. -/
def limit : Skill → Rat | .differences => 500 | .withoutBorrowing => 752 | .borrowing => 585 | .borrowingFromZero => 57

theorem within (skill : Skill) : learning subject (known gradually skill) (gradually.part skill) 20 (questions skill) ≤ limit skill := by
  cases skill with
  | differences => exact facts_costs.1
  | withoutBorrowing => rw [before_without]; exact easy_costs.1
  | borrowing => rw [before_borrowing]; exact borrows_costs.1
  | borrowingFromZero => rw [before_zero]; exact zero_costs.1

theorem gradually_total : totalLearning gradually questions 20 ≤ 1894 := by
  refine Rat.le_trans (sum_le_sum _ limit _ fun skill _ => within skill) ?_
  rw [show gradually.dag.vertices = [.differences, .withoutBorrowing, .borrowing, .borrowingFromZero] from rfl]
  decide +kernel

theorem gradually_load : maxLoad gradually questions 20 ≤ 6 := by
  refine highest_le_of fun value member => ?_
  obtain ⟨skill, _, rfl⟩ := List.mem_map.mp member
  cases skill with
  | differences => exact Nat.le_trans facts_costs.2 (by decide)
  | withoutBorrowing => rw [before_without]; exact easy_costs.2
  | borrowing => rw [before_borrowing]; exact Nat.le_trans borrows_costs.2 (by decide)
  | borrowingFromZero => rw [before_zero]; exact Nat.le_trans zero_costs.2 (by decide)

/-- Questions that look like a column subtraction are one. -/
theorem whole_questions {weights : Weights Question} (tasks_ : ∀ pair ∈ weights, ∃ question, tasks () question ∧ subject.page pair.1 = subject.page question) :
    Subtracts weights := by
  intro pair member
  obtain ⟨_, ⟨problem, rfl⟩, same⟩ := tasks_ pair member
  have here : ((0, 0), minus) ∈ subject.page pair.1 := by
    rw [same]; exact Page.mem_of_at (by show (page problem).at (0, 0) = _; rw [page_right problem 0 0 (by decide)]; simp [finished])
  cases question : pair.1 with
  | fact value bottom => rw [question] at here; simp [subject] at here
  | subtract other => exact ⟨other, rfl⟩

/-- Learning the same rules at once, on any questions, costs at least 1963 with a load of at least 11. -/
theorem whole_least {theirs : Large → Weights Question} {count : Nat} (works : Works atOnce theirs count) :
    1963 ≤ totalLearning atOnce theirs count ∧ 11 ≤ maxLoad atOnce theirs count := by
  have subtracts : Subtracts (theirs .subtracting) := whole_questions (works.anchored ()).2.1
  have masters := works.mastered .subtracting (by simp [atOnce])
  rw [before_all] at masters
  have more := rest_least subtracts masters
  have first := facts_least (works.mastered .differences (by simp [atOnce]))
  constructor
  · show 1963 ≤ learning subject [] (steps differences) _ _ + (learning subject (known atOnce .subtracting) (steps rest) _ _ + 0)
    rw [before_all]; grind
  · refine le_highest (List.mem_map.mpr ⟨.subtracting, by simp [atOnce], rfl⟩) ?_
    rw [before_all]; exact rest_load subtracts masters

/-- The other DAG can be learned, for example on the same questions. -/
def sameQuestions : Large → Weights Question
  | .differences => facts
  | .subtracting => each problems

theorem other_works : Works atOnce sameQuestions 20 where
  covers := by
    have solves : ∀ {skills : Large → Prop}, (∀ skill, skills skill) → atOnce.Solves skills () := by
      rintro skills every ⟨_, problem, rfl⟩
      refine ⟨steps inSteps, _, fun entry => ?_, solved problem⟩
      have same : entry ∈ steps inSteps ↔ entry ∈ steps differences ∨ entry ∈ steps rest := by
        rw [← List.mem_append, ← steps_append]; simp only [steps, List.mem_map, rest_same]
      rw [same]
      constructor
      · rintro (member | member)
        · exact ⟨.differences, every _, member⟩
        · exact ⟨.subtracting, every _, member⟩
      · rintro ⟨_ | _, _, member⟩
        · exact .inl member
        · exact .inr member
    rintro ⟨⟩
    exact ⟨solves (by intro skill; cases skill <;> simp [Course.program, atOnce]), solves (by intro skill; cases skill <;> simp [Course.all, atOnce])⟩
  mastered := by
    rintro (_ | _) _
    · exact facts_masters
    · rw [before_all]; exact (all_suits rest_same).masters
  anchored := by rintro ⟨⟩; show Anchors subject (known atOnce .subtracting) (steps rest) 20 (each problems) _; rw [before_all]; exact anchors rest_same

/-- Splitting the skill is better than learning the same rules at once, whichever questions the other DAG uses. The total is at most 1894
against at least 1963, and the maximum load is at most 6 against at least 11. -/
theorem split_better (theirs : Large → Weights Question) (works : ∃ count, Works atOnce theirs count) (mix : Mix tasks) :
    Better mix gradually atOnce questions theirs := by
  obtain ⟨count, works⟩ := works
  have ours := gradually_works.more count
  have works : Works atOnce theirs (20 + count) := Nat.add_comm count 20 ▸ works.more 20
  have least := whole_least works
  have same := gradually_works.same ours
  have total_ := gradually_total
  have load_ := gradually_load
  rw [same.1] at total_; rw [same.2] at load_
  refine better_of_same ours works (fun entry => ?_) (by grind) (by omega) (.inl (by grind)) mix
  show entry ∈ steps differences ++ (steps withoutBorrowing ++ (steps borrowing ++ (steps borrowingFromZero ++ []))) ↔ entry ∈ steps differences ++ (steps rest ++ [])
  simp only [rest, steps_append, List.mem_append, List.not_mem_nil, or_false, or_assoc]

/-! Every edge of `gradually` helps, because the learner can't do without the skill before. -/

/-- A skill helps if a subtraction can't be done without it. With the skill, a rule of the later one is always used at this place. Without it, the
marks that are on the page after these picks are the only ones that can be written, and a digit of the answer isn't among them. -/
theorem helps_if_stuck {known first second : List (Step Mark)} {some_ : List Problem} (suits : Suits (known ++ first) second some_)
    (masters : Masters subject (steps (known ++ first)) (steps second) 20 (each some_)) (problem : Problem) (member : problem ∈ some_)
    {place : Site} (due : place ∈ blanks problem) (mine : ruleAt problem place ∈ second) (picks : List Nat) (column : Nat) (few : column < size problem)
    (stuck : Closed (rules (steps known ++ steps second)) (page problem) (follow (steps known ++ steps second) picks (subject.start (.subtract problem))).page ∧
      (∀ mark ∈ page problem, mark ∈ (follow (steps known ++ steps second) picks (subject.start (.subtract problem))).page) ∧
      (site column 3, digit (digitOf (problem.val.1 - problem.val.2) column)) ∉ (follow (steps known ++ steps second) picks (subject.start (.subtract problem))).page) :
    Helps subject (steps known) (steps first) (steps second) (each some_) := by
  have there : ((.subtract problem, 1) : Question × Rat) ∈ each some_ := List.mem_map.mpr ⟨_, member, rfl⟩
  have up := comes_up subject (question := .subtract problem) (suits.completes _ member) (suits.written _ member) (by rw [steps_append]; exact masters.ends _ there) due
  rw [steps_append, steps_append] at up
  rw [steps_append] at masters
  exact .of_missing subject masters _ there (mem_steps.mpr mine) up ⟨stuck.1, stuck.2.1, stuck.2.2, fun _ right => by
    have := of_decide_eq_true (List.all_eq_true.mp right column (List.mem_range.mpr few))
    exact this⟩

/-- 0 − 0 can't be finished without the differences. -/
theorem differences_help : Helps subject (steps []) (steps differences) (steps withoutBorrowing) (each easy) :=
  helps_if_stuck easy_suits easy_suits.masters ⟨(0, 0), by decide⟩ (by decide +kernel) (place := site 0 (-1)) (by decide +kernel) (by decide +kernel)
    (List.replicate 20 0) 0 (by decide +kernel) (by decide +kernel)

/-- Without subtracting without borrowing, the learner doesn't know how to start 20 − 1. -/
theorem without_helps : Helps subject (steps differences) (steps withoutBorrowing) (steps borrowing) (each borrows) :=
  helps_if_stuck borrows_suits borrows_suits.masters ⟨(20, 1), by decide⟩ (by decide +kernel) (place := site 1 (-1)) (by decide +kernel) (by decide +kernel)
    (List.replicate 20 0) 0 (by decide +kernel) (by decide +kernel)

theorem every_suits : Suits (differences ++ withoutBorrowing ++ borrowing) borrowingFromZero problems := all_suits fun step => by simp [inSteps, or_assoc]

/-- 403 − 105 can't be done without borrowing, also when the learner knows how to borrow from a 0. -/
theorem borrowing_helps : Helps subject (steps (differences ++ withoutBorrowing)) (steps borrowing) (steps borrowingFromZero) (each problems) :=
  helps_if_stuck every_suits every_suits.masters ⟨(403, 105), by decide⟩ (by decide +kernel) (place := site 2 (-1)) (by decide +kernel) (by decide +kernel)
    (List.replicate 20 0) 0 (by decide +kernel) (by decide +kernel)

theorem edge_differences : EdgeHelps gradually questions .differences .withoutBorrowing :=
  ⟨⟨by decide, by rintro ⟨middle, one, two⟩; cases middle <;> revert one two <;> decide⟩, differences_help⟩

theorem edge_without : EdgeHelps gradually questions .withoutBorrowing .borrowing := by
  refine ⟨⟨by decide, by rintro ⟨middle, one, two⟩; cases middle <;> revert one two <;> decide⟩, ?_⟩
  rw [show knownWithout gradually .withoutBorrowing .borrowing = steps differences from List.append_nil _]
  exact without_helps

theorem edge_borrowing : EdgeHelps gradually questions .borrowing .borrowingFromZero := by
  refine ⟨⟨by decide, by rintro ⟨middle, one, two⟩; cases middle <;> revert one two <;> decide⟩, ?_⟩
  rw [show knownWithout gradually .borrowing .borrowingFromZero = steps (differences ++ withoutBorrowing) from
    (congrArg (steps differences ++ ·) (List.append_nil _)).trans steps_append.symm]
  exact borrowing_helps

#print axioms split_better
#print axioms other_works
#print axioms edge_differences
#print axioms edge_without
#print axioms edge_borrowing

end Ink.SubtractingEffort
