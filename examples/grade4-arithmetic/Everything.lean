import Decimals
import Expressions

/-! Every one of the 22 tasks comes out right for a learner who knows all the rules. `Solves` says what this means, and there is one theorem for each task.

Most tasks are written on pages with several calculations, and one proof shows that all rules together do what the phases say (`Following.lean`). Column addition and column subtraction are also asked
on pages of their own. There, every other rule looks for a mark that never comes up. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace Ink.Everything

open Columns Together Ledger Grade4

/-- Everything that the learner knows. -/
def known : List (Step Mark) := Ledger.rules phases

/-- The learner knows the same if the rules are listed in another order, with those of one skill first. -/
theorem same_known {first others : List (Step Mark)} (same : ∀ step, step ∈ first ++ others ↔ step ∈ known) {right : Page Mark → Bool} {count : Nat} {work : Work Mark}
    (ends : EndsRight (steps (first ++ others)) right count work) : EndsRight (steps known) right count work :=
  endsRight_same (fun entry => by simp only [steps, List.mem_map, same]) ends

theorem addition_right (problem : ColumnAddition.Problem) : ∃ count, EndsRight (steps known) (Adding.added problem) count ⟨Adding.page problem, []⟩ :=
  let ⟨count, ends⟩ := Adding.addition_right (others := working phases ++ Dividing.comparing ++ Subtracting.inSteps ++ OneDigit.all) (looks_of (by decide +kernel)) problem
  ⟨count, same_known (fun step => by simp only [known, Ledger.rules, calculating, List.mem_append]; grind) ends⟩

theorem subtraction_right (problem : Subtracting.Problem) : ∃ count, EndsRight (steps known) (Subtracting.subject.right problem) count ⟨Subtracting.page problem, []⟩ :=
  ⟨_, same_known (first := Subtracting.inSteps) (others := working phases ++ Dividing.comparing ++ (sums ++ columns) ++ OneDigit.all) (fun step => by simp only [known, Ledger.rules, calculating, List.mem_append]; grind)
    (by rw [steps, List.map_append]; exact Together.subtraction_right (looks_of (by decide +kernel)) problem)⟩

/-- A task with several calculations comes out right with everything known. -/
theorem several_right {Input Output : Type} {written : Notation Input Output Mark} {input : Input} {output : Output} (comes : ComesTo phases written input output) {right : Page Mark → Bool}
    (good : ∀ last : Page Mark, last.Shows (written.toLayout.answer input output) → right last) : ∃ count, EndsRight (steps known) right count ⟨written.question input, []⟩ := by
  obtain ⟨run, follows, question, settles, ends⟩ := comes
  exact settles.ends fun last is_ => good last (ends last is_)

/-- With everything known, every question of this task comes to an end with an accepted answer on the page. -/
def Solves (tag : Suite.Tag) (written : Notation (Suite.Input tag) (Suite.Answer tag) Mark) : Prop :=
  ∀ input, ∃ output, (Suite.tasks tag).accepts input output ∧ ∀ right : Page Mark → Bool, (∀ last : Page Mark, last.Shows (written.toLayout.answer input output) → right last) →
    ∃ count, EndsRight (steps known) right count ⟨written.question input, []⟩

theorem Solves.of {tag : Suite.Tag} {written : Notation (Suite.Input tag) (Suite.Answer tag) Mark}
    (all : ∀ input, ∃ output, (Suite.tasks tag).accepts input output ∧ ComesTo phases written input output) : Solves tag written := fun input =>
  let ⟨output, fine, comes⟩ := all input
  ⟨output, fine, fun _ => several_right comes⟩

/-- Whatever counts as right on more pages is reached too. -/
theorem right_wider {right right' : Page Mark → Bool} (wider : ∀ last, right last → right' last) : ∀ {count : Nat} {work : Work Mark}, EndsRight (steps known) right count work → EndsRight (steps known) right' count work
  | 0, _, ends => ⟨ends.1, wider _ ends.2⟩
  | _ + 1, _, ends => ⟨fun stuck => wider _ (ends.1 stuck), fun move can => right_wider wider (ends.2 move can)⟩

theorem add_solved : Solves .add Adding.columnNotation := fun input => ⟨_, rfl, fun _ good =>
  let ⟨count, ends⟩ := addition_right (ColumnAddition.ordinary input)
  ⟨count, right_wider (fun last fine => good last (Adding.added_shows fine)) ends⟩⟩

theorem subtract_solved : Solves .subtract Subtracting.columnNotation := fun input => ⟨input.val.1 - input.val.2, (Nat.add_sub_cancel' input.property).symm, fun _ good =>
  let ⟨count, ends⟩ := subtraction_right (Subtracting.shortest input)
  ⟨count, right_wider (fun last fine => good last (by obtain ⟨_, rfl, shows_⟩ := Subtracting.asks.right () input last fine; exact shows_)) ends⟩⟩

theorem multiply_solved : Solves .multiply multiplyNotation := .of fun input => ⟨_, rfl, multiply_right input⟩
theorem divmod_solved : Solves .divmod divmodNotation := .of fun input => ⟨_, divmod_correct input, divmod_right input⟩
theorem compare_solved : Solves .compare compareNotation := .of fun input => ⟨_, compare_correct _ _, compare_right input⟩
theorem roundToPlace_solved : Solves .roundToPlace roundNotation := .of round_right
theorem evalExpr_solved : Solves .evalExpr expressionNotation := .of fun input => ⟨_, input.property.choose_spec, expression_right input input.property.choose_spec⟩
theorem isPrime_solved : Solves .isPrime primeNotation := .of prime_right
theorem factors_solved : Solves .factors factorsNotation := .of fun input => ⟨_, factorsOf_correct input, factors_right input⟩
theorem gcd_solved : Solves .gcd gcdNotation := .of fun input => ⟨_, rfl, gcd_right input⟩
theorem lcm_solved : Solves .lcm lcmNotation := .of fun input => ⟨_, rfl, lcm_right input⟩
theorem reduceFraction_solved : Solves .reduceFraction reduceNotation := .of fun input => ⟨_, reduce_correct input, reduce_right input⟩
theorem compareFraction_solved : Solves .compareFraction compareFractionNotation := .of fun input => ⟨_, compare_correct _ _, compareFraction_right input⟩
theorem addFraction_solved : Solves .addFraction addFractionNotation := .of addFraction_right
theorem subtractFraction_solved : Solves .subtractFraction subtractFractionNotation := .of subtractFraction_right
theorem multiplyFractionWhole_solved : Solves .multiplyFractionWhole scaleNotation := .of fun input => ⟨_, scale_correct input, scale_right input⟩
theorem improperToMixed_solved : Solves .improperToMixed improperNotation := .of fun input => ⟨_, mixedOf_correct input, improper_right input⟩
theorem mixedToImproper_solved : Solves .mixedToImproper mixedNotation := .of fun input => ⟨_, improper_correct input, mixed_right input⟩
theorem fractionToDecimal_solved : Solves .fractionToDecimal toDecimalNotation := .of fun input => ⟨_, decimalOf_correct input, toDecimal_right input⟩
theorem decimalToFraction_solved : Solves .decimalToFraction toFractionNotation := .of fun input => ⟨_, toFraction_correct input, toFraction_right input⟩
theorem compareDecimal_solved : Solves .compareDecimal compareDecimalNotation := .of fun input => ⟨_, compareDecimal_correct input, compareDecimal_right input⟩
theorem placeValue_solved : Solves .placeValue worthNotation := .of fun input => ⟨_, worth_correct input, worth_right input⟩

end Ink.Everything
