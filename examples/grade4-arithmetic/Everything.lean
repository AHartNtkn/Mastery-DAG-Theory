import Adding
import Dividing
import Multiples

/-! Every skill still comes out right for a learner who knows all of them.

A skill is added here with its rules. Then every task is checked again. For most rules it is enough that they look for a mark that never comes up in the problems of
that task. A rule whose marks do come up needs a proof that they never stand where it looks for them. Otherwise it could start in the middle of another calculation. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace Ink.Everything

open Columns Together

/-- The phases of every task with several calculations. -/
def phases : List (Nat × Ledger.Phase) := Ledger.gcdPhases ++ Ledger.lcmPhases

theorem named : Ledger.Named phases := by unfold Ledger.Named; decide

/-- Everything that the learner knows. -/
def known : List (Step Mark) := places ++ (sums ++ columns) ++ Subtracting.inSteps ++ Multiplying.inSteps ++ Dividing.dividing ++ Ledger.working phases

/-- The learner knows the same if the rules are listed in another order, with those of one skill first. -/
theorem same_known {first others : List (Step Mark)} (same : ∀ step, step ∈ first ++ others ↔ step ∈ known) {right : Page Mark → Bool} {count : Nat} {work : Work Mark}
    (ends : EndsRight (steps (first ++ others)) right count work) : EndsRight (steps known) right count work :=
  endsRight_same (fun entry => by simp only [steps, List.mem_map, same]) ends

theorem addition_right (problem : ColumnAddition.Problem) : ∃ count, EndsRight (steps known) (Adding.added problem) count ⟨Adding.page problem, []⟩ :=
  let ⟨count, ends⟩ := Adding.addition_right (others := places ++ Subtracting.inSteps ++ Multiplying.inSteps ++ Dividing.dividing ++ Ledger.working phases) (looks_of (by decide +kernel)) problem
  ⟨count, same_known (fun step => by simp only [known, List.mem_append]; grind) ends⟩

theorem subtraction_right (problem : Subtracting.Problem) : ∃ count, EndsRight (steps known) (Subtracting.subject.right problem) count ⟨Subtracting.page problem, []⟩ :=
  ⟨_, same_known (first := Subtracting.inSteps) (others := places ++ (sums ++ columns) ++ Multiplying.inSteps ++ Dividing.dividing ++ Ledger.working phases) (fun step => by simp only [known, List.mem_append]; grind)
    (by rw [steps, List.map_append]; exact Together.subtraction_right (looks_of (by decide +kernel)) problem)⟩

theorem multiplication_right (problem : Multiplying.Problem) : ∃ count, EndsRight (steps known) (Multiplying.subject.right problem) count ⟨Multiplying.page problem, []⟩ :=
  ⟨_, same_known (first := Multiplying.inSteps) (others := places ++ (sums ++ columns) ++ Subtracting.inSteps ++ Dividing.dividing ++ Ledger.working phases) (fun step => by simp only [known, List.mem_append]; grind)
    (by rw [steps, List.map_append]; exact Together.multiplication_right (looks_of (by decide +kernel)) problem)⟩

theorem division_right (problem : Dividing.Problem) : ∃ count, EndsRight (steps known) (Dividing.divided problem) count ⟨Dividing.page problem, []⟩ :=
  let ⟨count, ends⟩ := Dividing.division_right (others := places ++ (sums ++ columns) ++ Multiplying.inSteps ++ Ledger.working phases) (looks_of (by decide +kernel)) problem
  ⟨count, same_known (fun step => by simp only [known, Dividing.all, List.mem_append]; grind) ends⟩

/-! Tasks with several calculations. -/

section Several

open Mark Ledger

/-- A mark that never comes up in these tasks. -/
def NotSeveral : Mark → Prop
  | asked _ | cross | times _ | product _ | sum _ | count _ | Mark.rest | starting | closing | going | finishing => True
  | _ => False

instance : DecidablePred NotSeveral := fun mark => by cases mark <;> unfold NotSeveral <;> infer_instance

theorem run_only {run : Run} {site : Site} {mark : Mark} (here : run.final site = some mark) : ¬ NotSeveral mark := by
  obtain ⟨_, ⟨row, _, _, here⟩ | ⟨turn, row, _, _, low, high, here⟩⟩ := Run.final_some here
  · rcases Run.top_cases here with ⟨_, ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩⟩ | ⟨_, _, ⟨_, _, rfl⟩ | ⟨_, _, _, _, rfl⟩⟩ <;> exact id
  · rcases Run.frame_cases low high here with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, calculation, _, here⟩
    any_goals exact id
    have := Calculation.only here
    cases mark <;> first | exact id | exact this.elim

theorem run_low {run : Run} {site : Site} {mark : Mark} (here : run.final site = some mark) : 0 ≤ site.2 := by
  refine Classical.byContradiction fun low => ?_
  rw [Run.final, ite_eq_left (.inr (by omega))] at here; cases here

theorem run_line {run : Run} {site : Site} (here : run.final site = some line) : site.2 = 0 ∧ run.Wide site.1 := by
  obtain ⟨wide, ⟨row, _, at_, here⟩ | ⟨turn, row, _, _, low, high, here⟩⟩ := Run.final_some here
  · rcases Run.top_cases here with ⟨rfl, _⟩ | ⟨_, _, ⟨_, _, is_⟩ | ⟨_, _, _, _, is_⟩⟩
    · exact ⟨at_, wide⟩
    · cases is_
    · cases is_
  · rcases Run.frame_cases low high here with ⟨_, is_⟩ | ⟨_, _, is_⟩ | ⟨_, _, _, _, _, _, is_⟩ | ⟨_, _, _, _, _, _, is_⟩ | ⟨_, _, _, is_⟩ | ⟨_, _, calculation, _, here⟩
    any_goals cases is_
    exact (Calculation.only here).elim

/-- The other rules never go wrong in these tasks. Some rules for long division and for the last carry of a multiplication go by marks that come up here, but never in
the place where they look. Comparing is used here too. -/
theorem others_right {run : Run} {page : Page Mark} (follows : run.Follows phases) (question : page.at = run.shown) :
    ∀ step ∈ places ++ Multiplying.inSteps ++ Dividing.dividing, step.StaysRight page run.final run.needs := by
  have strange : ∀ {all : List (Step Mark)}, (∀ step ∈ all, Looks NotSeveral step) → ∀ step ∈ all, step.StaysRight page run.final run.needs :=
    fun looks step member => (looks step member).fits fun _ _ => run_only
  have never : ∀ {sees target mark}, Rooted sees → (∀ place, ¬ ∀ far mark, (far, some mark) ∈ sees → run.final (shift place far) = some mark) → (see sees target mark).StaysRight page run.final run.needs :=
    fun rooted no => Belongs.fits (fun _ partway place seen _ => (no place fun far mark member => partway.right _ _ (seen _ member)).elim) rooted
  have below : ∀ {which : Ordering} {value : Nat} {place : Site}, run.final (shift place (0, 0)) = some (noted which) → run.final (shift place (0, 1)) = some (digit value) → False := by
    intro which value place here next
    rw [shift_zero] at here
    obtain ⟨turn, made, at_, inside, _⟩ := Run.of_noted here
    rw [at_, Run.from_spot, Run.final_spot made (by omega) (by omega) (by omega)] at next
    simp [Run.frame] at next
  intro step member
  rcases List.mem_append.mp member with member | member
  · simp only [Multiplying.inSteps, Multiplying.withCarrying, List.mem_append] at member
    rcases member with member | (((member | member) | member) | member | member)
    · exact strange (looks_of (by decide +kernel)) step member
    · exact strange (looks_of (by decide +kernel)) step member
    · exact strange (looks_of (by decide +kernel)) step member
    · exact strange (looks_of (by decide +kernel)) step member
    · obtain ⟨value, _, rfl⟩ := List.mem_map.mp member
      refine never ⟨_, .head _⟩ fun place seen => ?_
      have low := (run_line (seen _ _ (.tail _ (.tail _ (.head _))))).1
      have := run_low (seen _ _ (.head _))
      simp only [shift] at low this; omega
    · exact strange (looks_of (by decide +kernel)) step member
  simp only [Dividing.dividing, List.mem_append] at member
  rcases member with (((member | member) | member) | member) | member
  · exact Run.comparing_right follows question step member
  · rcases List.mem_append.mp member with member | member
    · exact strange (looks_of (by decide +kernel)) step member
    rcases List.mem_cons.mp member with rfl | member
    · refine never ⟨_, .head _⟩ fun place seen => ?_
      have here := seen _ _ (.head _)
      have next := seen _ _ (.tail _ (.head _))
      obtain ⟨turn, made, at_⟩ := Run.of_front next
      obtain ⟨turn', made', row, at_', low, high, _⟩ := Run.of_own (row' := -1) rfl here
      have one := congrArg Prod.snd at_
      have other := congrArg Prod.snd at_'
      simp only [shift, Run.spot] at one other; omega
    · obtain ⟨which, _, member⟩ := List.mem_flatMap.mp member
      obtain ⟨value, _, member⟩ := List.mem_flatMap.mp member
      rcases List.mem_cons.mp member with rfl | member
      · exact never ⟨_, .head _⟩ fun place seen => below (seen _ _ (.head _)) (seen _ _ (.tail _ (.head _)))
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp member
        exact never ⟨_, .head _⟩ fun place seen => below (seen _ _ (.head _)) (seen _ _ (.tail _ (.head _)))
  · exact strange (looks_of (by decide +kernel)) step member
  · exact strange (looks_of (by decide +kernel)) step member
  · exact strange (looks_of (by decide +kernel)) step member

/-- A task with several calculations comes out right with everything known. -/
theorem several_right {Input Output : Type} {written : Notation Input Output Mark} {input : Input} {output : Output} (comes : ComesTo phases written input output) {right : Page Mark → Bool}
    (good : ∀ last : Page Mark, last.Shows (written.toLayout.answer input output) → right last) : ∃ count, EndsRight (steps known) right count ⟨written.question input, []⟩ := by
  obtain ⟨run, follows, question, settles, ends⟩ := comes
  obtain ⟨count, ends⟩ := (settles.more (others_right follows question)).ends (right := right) fun last is_ => good last (ends last is_)
  exact ⟨count, endsRight_same (fun entry => by
    simp only [steps, List.mem_map]
    refine exists_congr fun step => and_congr_left fun _ => ?_
    simp only [known, Ledger.rules, calculating, Dividing.dividing, List.mem_append]; grind) ends⟩

theorem gcd_right (input : Positive) {right : Page Mark → Bool} (good : ∀ last : Page Mark, last.Shows (gcdNotation.toLayout.answer input (Nat.gcd input.1.val input.2.val)) → right last) :
    ∃ count, EndsRight (steps known) right count ⟨gcdNotation.question input, []⟩ :=
  several_right (Ledger.gcd_right phases named (fun _ => List.mem_append_left _) input) good

theorem lcm_right (input : Positive) {right : Page Mark → Bool} (good : ∀ last : Page Mark, last.Shows (lcmNotation.toLayout.answer input (Nat.lcm input.1.val input.2.val)) → right last) :
    ∃ count, EndsRight (steps known) right count ⟨lcmNotation.question input, []⟩ :=
  several_right (Ledger.lcm_right phases named (fun _ => List.mem_append_right _) input) good

end Several

end Ink.Everything
