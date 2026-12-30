import SkillRules
import Decimals
import Expressions
import Learner

/-! One DAG for all of Grade 4 arithmetic, and a proof that it covers the 22 tasks.

Each task comes out right for a learner who knows only the skill of that task and the skills before it. It also comes out right for a learner who knows all of them (`grade4_covers`). Both follow from
the same proof: the skills that a task uses are enough, and none of the other rules of the DAG leads the learner astray (`Covered`). -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace Ink.Grade4Dag

open Columns Together Ledger Grade4 SkillModel Mastery

theorem every (skill : Skill) : skill ∈ allSkills := by cases skill <;> decide

theorem earlier_all : ∀ skill ∈ allSkills, ∀ other ∈ earlier skill, other ≠ skill ∧ ∀ first ∈ earlier other, first ∈ earlier skill := by decide +kernel

def dag : MasteryDAG Skill where
  vertices := allSkills
  nodup := by decide +kernel
  before first second := first ∈ earlier second
  ends _ _ _ := ⟨every _, every _⟩
  irrefl skill before := (earlier_all skill (every _) skill before).1 rfl
  trans first middle second one two := (earlier_all second (every _) middle two).2 first one

/-! The rules that work uses are taught by the skills that it uses and those before them. -/

theorem required : ∀ skill ∈ allSkills, ∀ entry ∈ phasesOf skill, ∀ other ∈ requires entry.2, other = skill ∨ other ∈ earlier skill := by decide +kernel

theorem owner : ∀ skill ∈ allSkills, ∀ entry ∈ phasesOf skill, skillOf entry.1 = some skill := by decide +kernel

theorem teacher_used {used : List Skill} {skill : Skill} (uses : skill ∈ used) {step : Step Mark} (next : ∀ name, leads step = some name → ∃ what, (name, what) ∈ work used) : teacher skill step ∈ used := by
  unfold teacher
  cases is_ : leads step with
  | none => exact uses
  | some name =>
    obtain ⟨what, member⟩ := next name is_
    obtain ⟨other, here, member⟩ := List.mem_flatMap.mp member
    rw [Option.bind_some, owner other (every _) _ member]
    simp only
    split <;> assumption

theorem in_plain {skill : Skill} {step : Step Mark} (member : step ∈ plainRules skill) : step ∈ rulesOf skill := List.mem_append_left _ member

theorem in_phase {skill other : Skill} {name : Nat} {what : Phase} {step : Step Mark} (known : (name, what) ∈ phasesOf other)
    (member : step ∈ (numberRules name what).filter (teacher other · = skill) ++ match withText other with
      | none => []
      | some keeper => (textRules name what).filter (teacher keeper · = skill)) : step ∈ rulesOf skill :=
  List.mem_append_right _ (List.mem_flatMap.mpr ⟨other, every _, List.mem_flatMap.mpr ⟨_, known, member⟩⟩)

/-- If these skills are known and everything before them is, all the rules that the work uses are known. -/
theorem uses_taught {used : List Skill} {known : Skill → Prop} (has : ∀ skill ∈ used, known skill) (closed : ∀ skill, known skill → ∀ other ∈ earlier skill, known other) {text : Prop}
    (keeps : text → ∀ skill ∈ used, ∃ keeper ∈ used, withText skill = some keeper) {step : Step Mark} (uses : Uses (work used) text step) : ∃ skill, known skill ∧ step ∈ rulesOf skill := by
  have needed : ∀ {name : Nat} {what : Phase}, (name, what) ∈ work used → ∀ other ∈ requires what, known other := fun member other needs => by
    obtain ⟨skill, here, member⟩ := List.mem_flatMap.mp member
    rcases required skill (every _) _ member other needs with rfl | before
    · exact has _ here
    · exact closed _ (has _ here) _ before
  cases uses with
  | phase member there next =>
    obtain ⟨skill, here, member⟩ := List.mem_flatMap.mp member
    exact ⟨_, has _ (teacher_used here next), in_phase member (List.mem_append_left _ (List.mem_filter.mpr ⟨there, decide_eq_true rfl⟩))⟩
  | text some_ member there next =>
    obtain ⟨skill, here, member⟩ := List.mem_flatMap.mp member
    obtain ⟨keeper, here', keeps⟩ := keeps some_ skill here
    refine ⟨_, has _ (teacher_used here' next), in_phase member (List.mem_append_right _ ?_)⟩
    rw [keeps]
    exact List.mem_filter.mpr ⟨there, decide_eq_true rfl⟩
  | compares member two there =>
    refine ⟨.comparing, needed member _ (List.mem_append_left _ ?_), in_plain there⟩
    rw [ite_eq_left (List.any_eq_true.mpr ⟨_, two, rfl⟩)]
    exact .head _
  | goes_over member op there =>
    refine ⟨.layingOut, needed member _ (List.mem_append_right _ ?_), in_plain there⟩
    split
    · exact absurd ‹_› op
    · exact .head _
  | @calculates _ _ kind _ _ _ member op there =>
    have needed : ∀ other ∈ kindSkills kind, known other := fun other needs => needed member other (List.mem_append_right _ (by rw [op]; exact .tail _ needs))
    cases kind <;> simp only [kindRules, Subtracting.inSteps, OneDigit.all, List.mem_append] at there <;> simp only [kindSkills, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at needed
    · exact there.elim (fun there => ⟨_, needed.1, in_plain there⟩) fun there => ⟨_, needed.2, in_plain there⟩
    · rcases there with ((there | there) | there) | there
      · exact ⟨_, needed.1, in_plain there⟩
      · exact ⟨_, needed.2.1, in_plain there⟩
      · exact ⟨_, needed.2.2.1, in_plain there⟩
      · exact ⟨_, needed.2.2.2, in_plain there⟩
    · exact there.elim (fun there => ⟨_, needed.1, in_plain there⟩) fun there => ⟨_, needed.2, in_plain there⟩

/-- The skills teach nothing but the rules of the phases and the calculations. -/
theorem taught_rules {skill : Skill} {step : Step Mark} (member : step ∈ rulesOf skill) : step ∈ Ledger.rules (work allSkills) := by
  rcases List.mem_append.mp member with member | member
  · cases skill <;> simp only [plainRules, List.not_mem_nil] at member <;>
      simp only [Ledger.rules, working, calculating, Subtracting.inSteps, OneDigit.all, List.mem_append, member, true_or, or_true]
  · obtain ⟨other, _, member⟩ := List.mem_flatMap.mp member
    obtain ⟨⟨name, what⟩, known, member⟩ := List.mem_flatMap.mp member
    refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨(name, what), List.mem_flatMap.mpr ⟨other, every _, known⟩, ?_⟩)))
    rcases List.mem_append.mp member with member | member
    · exact List.mem_append_left _ (List.mem_filter.mp member).1
    · split at member
      · cases member
      · exact List.mem_append_right _ (List.mem_filter.mp member).1

/-! The tasks. -/

def notations : ∀ tag, Notation (Suite.Input tag) (Suite.Answer tag) Mark
  | .add => Adding.columnNotation
  | .subtract => Subtracting.columnNotation
  | .multiply => multiplyNotation
  | .divmod => divmodNotation
  | .compare => compareNotation
  | .roundToPlace => roundNotation
  | .evalExpr => expressionNotation
  | .isPrime => primeNotation
  | .factors => factorsNotation
  | .gcd => gcdNotation
  | .lcm => lcmNotation
  | .reduceFraction => reduceNotation
  | .compareFraction => compareFractionNotation
  | .addFraction => addFractionNotation
  | .subtractFraction => subtractFractionNotation
  | .multiplyFractionWhole => scaleNotation
  | .improperToMixed => improperNotation
  | .mixedToImproper => mixedNotation
  | .fractionToDecimal => toDecimalNotation
  | .decimalToFraction => toFractionNotation
  | .compareDecimal => compareDecimalNotation
  | .placeValue => worthNotation

/-- The skill of each task. -/
def anchor : Suite.Tag → Skill
  | .add => .columnAddition
  | .subtract => .columnSubtraction
  | .multiply => .longMultiplication
  | .divmod => .longDivision
  | .compare => .comparing
  | .roundToPlace => .rounding
  | .evalExpr => .expressions
  | .isPrime => .primes
  | .factors => .factors
  | .gcd => .gcd
  | .lcm => .lcm
  | .reduceFraction => .lowestTerms
  | .compareFraction => .comparingFractions
  | .addFraction => .addingFractions
  | .subtractFraction => .subtractingFractions
  | .multiplyFractionWhole => .scaling
  | .improperToMixed => .improperToMixed
  | .mixedToImproper => .mixedToImproper
  | .fractionToDecimal => .fractionToDecimal
  | .decimalToFraction => .decimalToFraction
  | .compareDecimal => .comparingDecimals
  | .placeValue => .placeValue

/-- Whoever knows the skill of this task and everything before it gets every question right, whatever other skills they know. -/
def Covered (tag : Suite.Tag) : Prop := ∀ input, ∃ output, (Suite.tasks tag).accepts input output ∧ ∀ (known : Skill → Prop) (all : List (Step Mark)), known (anchor tag) →
  (∀ skill, known skill → ∀ other ∈ earlier skill, known other) → (∀ step, step ∈ all ↔ ∃ skill, known skill ∧ step ∈ rulesOf skill) →
  ∃ final needs, Settles all ((notations tag).question input) final needs ∧ ∀ last : Page Mark, last.at = final → last.Shows ((notations tag).toLayout.answer input output)

instance (phases : List (Nat × Phase)) : Decidable (Named phases) := inferInstanceAs (Decidable (List.Nodup _))

theorem all_named : Named (work allSkills) := by decide +kernel

/-- It is enough to go through the phases of some of these skills. -/
theorem Covered.of {tag : Suite.Tag} (used : List Skill) (before : ∀ skill ∈ used, skill = anchor tag ∨ skill ∈ earlier (anchor tag))
    (text : (∀ input, ((notations tag).question input).at (8, 0) = none) ∨ ∀ skill ∈ used, ∃ keeper ∈ used, withText skill = some keeper)
    (comes : ∀ input, ∃ output, (Suite.tasks tag).accepts input output ∧ ComesTo (work used) (notations tag) input output) : Covered tag := fun input =>
  let ⟨output, fine, comes⟩ := comes input
  ⟨output, fine, fun _ _ has closed same => comes.settles all_named (fun _ member =>
      let ⟨skill, _, member⟩ := List.mem_flatMap.mp member
      List.mem_flatMap.mpr ⟨skill, every _, member⟩)
    (fun step uses => (same step).mpr (uses_taught (fun skill here => (before skill here).elim (· ▸ has) (closed _ has skill))
      closed (fun some_ => text.resolve_left fun none_ => some_ (none_ input)) uses))
    fun step member => let ⟨_, _, member⟩ := (same step).mp member; taught_rules member⟩

/-- There is no text on such a page. -/
theorem no_text {Input : Type} (question : Question Input) (none_ : ∀ input, question.text input = []) (input : Input) : (question.page input).at (8, 0) = none := by
  rw [Question.page, sheet_at, printed, none_]; rfl

theorem add_covered : Covered .add := fun input => ⟨_, rfl, fun _ _ has closed same => by
  refine ⟨_, _, (Adding.settles (ColumnAddition.ordinary input)).wider (fun step member => (same step).mpr ?_) fun step member => ?_, fun last is_ => Adding.added_shows (Adding.added_right is_)⟩
  · exact (List.mem_append.mp member).elim (fun member => ⟨.digitSums, closed _ has _ (by decide +kernel), in_plain member⟩) fun member => ⟨_, has, in_plain member⟩
  · obtain ⟨_, _, member⟩ := (same step).mp member
    rcases List.mem_append.mp (taught_rules member) with member | member
    · exact (looks_of (strange := Adding.NotAdding) (all := working (work allSkills) ++ Dividing.comparing) (by decide +kernel) step member).fits (Adding.adding_only _)
    · exact (Calculation.add (ColumnAddition.ordinary input)).block.settles.fits step member⟩

theorem subtract_covered : Covered .subtract := fun input => ⟨input.val.1 - input.val.2, (Nat.add_sub_cancel' input.property).symm, fun _ _ has closed same => by
  refine ⟨_, _, (Subtracting.all_fill (Subtracting.shortest input)).settles.wider (fun step member => (same step).mpr ?_) fun step member => ?_, fun last is_ => ?_⟩
  · simp only [Subtracting.inSteps, List.mem_append] at member
    rcases member with ((member | member) | member) | member
    · exact ⟨.digitDifferences, closed _ has _ (by decide +kernel), in_plain member⟩
    · exact ⟨.withoutBorrowing, closed _ has _ (by decide +kernel), in_plain member⟩
    · exact ⟨.borrowing, closed _ has _ (by decide +kernel), in_plain member⟩
    · exact ⟨_, has, in_plain member⟩
  · obtain ⟨_, _, member⟩ := (same step).mp member
    rcases List.mem_append.mp (taught_rules member) with member | member
    · refine (looks_of (strange := NotSubtracting) (all := working (work allSkills) ++ Dividing.comparing) (by decide +kernel) step member).fits fun site mark here => ?_
      simp only [Subtracting.finished, Subtracting.cell] at here
      repeat' split at here
      all_goals first | (cases here; exact id) | cases here
    · exact (Calculation.take (Subtracting.shortest input)).block.settles.fits step member
  · obtain ⟨_, rfl, shows_⟩ := Subtracting.asks.right () input last (Subtracting.finished_right is_)
    exact shows_⟩

instance : Distinct (work [.longMultiplication, .layingOut]) := ⟨by decide +kernel⟩
instance : Distinct (work [.longDivision]) := ⟨by decide +kernel⟩
instance : Distinct (work [.comparing]) := ⟨by decide +kernel⟩
instance : Distinct (work [.rounding, .layingOut]) := ⟨by decide +kernel⟩
instance : Distinct (work [.textLine, .nextOperation, .longMultiplication, .longDivision, .expressions]) := ⟨by decide +kernel⟩
instance : Distinct (work [.primes, .longDivision]) := ⟨by decide +kernel⟩
instance : Distinct (work [.factors, .longDivision, .textLine]) := ⟨by decide +kernel⟩
instance : Distinct (work [.gcd, .longDivision, .layingOut]) := ⟨by decide +kernel⟩
instance : Distinct (work [.lcm, .gcd, .longDivision, .longMultiplication, .layingOut]) := ⟨by decide +kernel⟩
instance : Distinct (work [.lowestTerms, .gcd, .longDivision]) := ⟨by decide +kernel⟩
instance : Distinct (work [.comparingFractions, .commonBottoms, .longMultiplication, .comparing]) := ⟨by decide +kernel⟩
instance : Distinct (work [.addingFractions, .commonBottoms, .longMultiplication, .lowestTerms, .gcd, .longDivision]) := ⟨by decide +kernel⟩
instance : Distinct (work [.subtractingFractions, .commonBottoms, .longMultiplication, .lowestTerms, .gcd, .longDivision]) := ⟨by decide +kernel⟩
instance : Distinct (work [.scaling, .longMultiplication, .lowestTerms, .gcd, .longDivision]) := ⟨by decide +kernel⟩
instance : Distinct (work [.improperToMixed, .longDivision]) := ⟨by decide +kernel⟩
instance : Distinct (work [.mixedToImproper, .longMultiplication]) := ⟨by decide +kernel⟩
instance : Distinct (work [.fractionToDecimal]) := ⟨by decide +kernel⟩
instance : Distinct (work [.decimalToFraction, .lowestTerms, .gcd, .longDivision]) := ⟨by decide +kernel⟩
instance : Distinct (work [.comparingDecimals, .comparing]) := ⟨by decide +kernel⟩
instance : Distinct (work [.placeValue]) := ⟨by decide +kernel⟩

theorem covered : ∀ tag, Covered tag
  | .add => add_covered
  | .subtract => subtract_covered
  | .multiply => .of [.longMultiplication, .layingOut] (by decide +kernel) (.inl (no_text multiplyQuestion fun _ => rfl)) fun input => ⟨_, rfl, multiply_right input⟩
  | .divmod => .of [.longDivision] (by decide +kernel) (.inl (no_text divmodQuestion fun _ => rfl)) fun input => ⟨_, divmod_correct input, divmod_right input⟩
  | .compare => .of [.comparing] (by decide +kernel) (.inl (no_text compareQuestion fun _ => rfl)) fun input => ⟨_, compare_correct _ _, compare_right input⟩
  | .roundToPlace => .of [.rounding, .layingOut] (by decide +kernel) (.inl (no_text roundQuestion fun _ => rfl)) fun input => round_right input
  | .evalExpr => .of [.textLine, .nextOperation, .longMultiplication, .longDivision, .expressions] (by decide +kernel) (.inr (by decide)) fun input => ⟨_, input.property.choose_spec, expression_right input input.property.choose_spec⟩
  | .isPrime => .of [.primes, .longDivision] (by decide +kernel) (.inl (no_text primeQuestion fun _ => rfl)) fun input => prime_right input
  | .factors => .of [.factors, .longDivision, .textLine] (by decide +kernel) (.inr (by decide)) fun input => ⟨_, factorsOf_correct input, factors_right input⟩
  | .gcd => .of [.gcd, .longDivision, .layingOut] (by decide +kernel) (.inl (no_text gcdQuestion fun _ => rfl)) fun input => ⟨_, rfl, gcd_right input⟩
  | .lcm => .of [.lcm, .gcd, .longDivision, .longMultiplication, .layingOut] (by decide +kernel) (.inl (no_text lcmQuestion fun _ => rfl)) fun input => ⟨_, rfl, lcm_right input⟩
  | .reduceFraction => .of [.lowestTerms, .gcd, .longDivision] (by decide +kernel) (.inl (no_text reduceQuestion fun _ => rfl)) fun input => ⟨_, reduce_correct input, reduce_right input⟩
  | .compareFraction => .of [.comparingFractions, .commonBottoms, .longMultiplication, .comparing] (by decide +kernel) (.inl (no_text (pairQuestion _ _ _) fun _ => rfl)) fun input => ⟨_, compare_correct _ _, compareFraction_right input⟩
  | .addFraction => .of [.addingFractions, .commonBottoms, .longMultiplication, .lowestTerms, .gcd, .longDivision] (by decide +kernel) (.inl (no_text (pairQuestion _ _ _) fun _ => rfl)) fun input => addFraction_right input
  | .subtractFraction => .of [.subtractingFractions, .commonBottoms, .longMultiplication, .lowestTerms, .gcd, .longDivision] (by decide +kernel) (.inl (no_text (pairQuestion _ _ _) fun _ => rfl)) fun input => subtractFraction_right input
  | .multiplyFractionWhole => .of [.scaling, .longMultiplication, .lowestTerms, .gcd, .longDivision] (by decide +kernel) (.inl (no_text scaleQuestion fun _ => rfl)) fun input => ⟨_, scale_correct input, scale_right input⟩
  | .improperToMixed => .of [.improperToMixed, .longDivision] (by decide +kernel) (.inl (no_text improperQuestion fun _ => rfl)) fun input => ⟨_, mixedOf_correct input, improper_right input⟩
  | .mixedToImproper => .of [.mixedToImproper, .longMultiplication] (by decide +kernel) (.inl (no_text mixedQuestion fun _ => rfl)) fun input => ⟨_, improper_correct input, mixed_right input⟩
  | .fractionToDecimal => .of [.fractionToDecimal] (by decide +kernel) (.inl (no_text tenthsQuestion fun _ => rfl)) fun input => ⟨_, decimalOf_correct input, toDecimal_right input⟩
  | .decimalToFraction => .of [.decimalToFraction, .lowestTerms, .gcd, .longDivision] (by decide +kernel) (.inl (no_text decimalQuestion fun _ => rfl)) fun input => ⟨_, toFraction_correct input, toFraction_right input⟩
  | .compareDecimal => .of [.comparingDecimals, .comparing] (by decide +kernel) (.inl (no_text decimalsQuestion fun _ => rfl)) fun input => ⟨_, compareDecimal_correct input, compareDecimal_right input⟩
  | .placeValue => .of [.placeValue] (by decide +kernel) (.inl (no_text worthQuestion fun _ => rfl)) fun input => ⟨_, worth_correct input, worth_right input⟩

/-! The DAG. -/

open Classical in
/-- What is asked, and what counts as right: a page that shows an accepted answer. -/
noncomputable def subject : Subject Mark (Sigma Suite.Input) where
  page question := (notations question.1).question question.2
  right question page := decide (∃ output, (Suite.tasks question.1).accepts question.2 output ∧ page.Shows ((notations question.1).toLayout.answer question.2 output))

def asked (tag : Suite.Tag) (question : Sigma Suite.Input) : Prop := ∃ input, question = ⟨tag, input⟩

noncomputable def asks : Asks Suite.tasks subject asked := .of Suite.tasks notations

/-- The 32 skills with their rules. Each task belongs to one of them. -/
noncomputable def grade4 : Course (learner subject asked) Skill := ⟨⟨dag, fun skill => steps (rulesOf skill)⟩, anchor, fun _ => every _⟩

theorem solves {tag : Suite.Tag} {known : Skill → Prop} (has : known (anchor tag)) (closed : ∀ skill, known skill → ∀ other ∈ earlier skill, known other) : grade4.Solves known tag := by
  classical
  rintro ⟨_, input, rfl⟩
  obtain ⟨output, fine, settles⟩ := covered tag input
  have same : ∀ step, step ∈ (allSkills.filter known).flatMap rulesOf ↔ ∃ skill, known skill ∧ step ∈ rulesOf skill := fun step => by
    simp only [List.mem_flatMap, List.mem_filter, decide_eq_true_eq, every, true_and]
  obtain ⟨final, needs, settles, shows_⟩ := settles known _ has closed same
  obtain ⟨count, ends⟩ := settles.ends (right := subject.right ⟨tag, input⟩) fun last is_ => decide_eq_true ⟨output, fine, shows_ last is_⟩
  refine ⟨_, count, fun entry => ?_, ends⟩
  simp only [steps, List.mem_map, same, Course.parts, grade4]
  exact ⟨fun ⟨step, ⟨skill, here, member⟩, is_⟩ => ⟨skill, here, step, member, is_⟩, fun ⟨skill, here, step, member, is_⟩ => ⟨step, ⟨skill, here, member⟩, is_⟩⟩

/-- Every task comes out right with only its skill and the skills before it, and also with all 32 mastered. -/
theorem grade4_valid : grade4.Valid := fun _ =>
  ⟨solves (.inl rfl) fun _ known _ before => .inr (known.elim (· ▸ before) fun known => dag.trans _ _ _ before known), solves (every _) fun _ _ _ _ => every _⟩

/-- The DAG covers all 22 tasks. -/
noncomputable def grade4_covers : Covers Suite.tasks grade4 := ⟨asks, grade4_valid⟩

end Ink.Grade4Dag
