import SkillRules
import Decimals
import Expressions
import Learner

/-! One DAG for all of Grade 4 arithmetic, and a proof that it covers the 22 tasks.

Each task comes out right for a learner who knows only the skill of that task and the skills before it. It also comes out right for a learner who knows all of them (`grade4_covers`). Both follow from
the same proof: the skill of a task contains every rule that the task uses, and none of the other rules of the DAG leads the learner astray (`Covered`). -/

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

/-- The parts of a skill come before it. -/
theorem whole_before : ∀ skill ∈ allSkills, ∀ part ∈ whole skill, part = skill ∨ part ∈ earlier skill := by decide +kernel

/-- The parts of a part of a skill are parts of that skill too. -/
theorem parts_whole : ∀ skill ∈ allSkills, ∀ part ∈ whole skill, ∀ other ∈ parts part, other ∈ whole skill := by decide +kernel

/-- Every skill right before another one is a part of it, with this exception. These two skills only share the sums with 0 and 1. -/
theorem no_part : (allSkills.flatMap fun skill => ((direct skill).filter (· ∉ whole skill)).map fun first => (first, skill)) =
    [(.addingOne, .digitSums)] := by decide +kernel

/-- No skill has a rule that goes on to something that the learner doesn't know. -/
theorem goes_on_known : ∀ skill ∈ allSkills, ∀ step ∈ ownRules skill, ((leads step).all fun name => (skill :: earlier skill).any fun other => (phasesOf other).any (·.1 == name)) = true := by decide +kernel

/-! The rules that the work of a skill uses are in that skill. -/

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

theorem in_plain {skill : Skill} {step : Step Mark} (member : step ∈ plainRules skill) : step ∈ ownRules skill := List.mem_append_left _ member

theorem in_phase {skill other : Skill} {name : Nat} {what : Phase} {step : Step Mark} (known : (name, what) ∈ phasesOf other)
    (member : step ∈ (numberRules name what).filter (teacher other · = skill) ++ match withText other with
      | none => []
      | some keeper => (textRules name what).filter (teacher keeper · = skill)) : step ∈ ownRules skill :=
  List.mem_append_right _ (List.mem_flatMap.mpr ⟨other, every _, List.mem_flatMap.mpr ⟨_, known, member⟩⟩)

/-- A skill contains all the rules that the work of its parts uses. -/
theorem uses_taught {skill : Skill} {used : List Skill} (within : ∀ part ∈ used, part ∈ whole skill) {text : Prop}
    (keeps : text → ∀ part ∈ used, ∃ keeper ∈ used, withText part = some keeper) {step : Step Mark} (uses_ : Uses (work used) text step) : step ∈ rulesOf skill := by
  have in_whole : ∀ {part}, part ∈ whole skill → step ∈ ownRules part → step ∈ rulesOf skill := fun here member => List.mem_flatMap.mpr ⟨_, here, member⟩
  have needed : ∀ {name : Nat} {what : Phase}, (name, what) ∈ work used → ∀ other ∈ requires what, other ∈ whole skill := fun member other needs => by
    obtain ⟨part, here, member⟩ := List.mem_flatMap.mp member
    by_cases same : other = part
    · exact same ▸ within _ here
    · exact parts_whole skill (every _) part (within _ here) other (List.mem_filter.mpr ⟨List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, member, needs⟩), decide_eq_true same⟩)
  cases uses_ with
  | phase member there next =>
    obtain ⟨part, here, member⟩ := List.mem_flatMap.mp member
    exact in_whole (within _ (teacher_used here next)) (in_phase member (List.mem_append_left _ (List.mem_filter.mpr ⟨there, decide_eq_true rfl⟩)))
  | text some_ member there next =>
    obtain ⟨part, here, member⟩ := List.mem_flatMap.mp member
    obtain ⟨keeper, here', keeps⟩ := keeps some_ part here
    refine in_whole (within _ (teacher_used here' next)) (in_phase member (List.mem_append_right _ ?_))
    rw [keeps]
    exact List.mem_filter.mpr ⟨there, decide_eq_true rfl⟩
  | compares member two there =>
    refine in_whole (needed member .comparing (List.mem_append_left _ ?_)) (in_plain there)
    rw [ite_eq_left (List.any_eq_true.mpr ⟨_, two, rfl⟩)]
    exact .head _
  | goes_over member op there =>
    refine in_whole (needed member .lookingOver (List.mem_append_right _ ?_)) (in_plain there)
    split
    · exact absurd ‹_› op
    · exact .head _
  | @calculates _ _ op_ _ member op there =>
    have needed : ∀ other ∈ opSkills op_, other ∈ whole skill := fun other needs => needed member other (List.mem_append_right _ (by rw [op]; exact .tail _ needs))
    obtain ⟨kind, one, two⟩ := op_
    unfold opRules at there
    split at there
    · exact in_whole (needed .addingOne (by rename_i same; cases same; exact .head _)) (in_plain there)
    · exact in_whole (needed .addingOne (by rename_i same; cases same; exact .head _)) (in_plain there)
    rename_i small power same
    cases same
    have needed : ∀ other ∈ kindSkills kind, other ∈ whole skill := by
      unfold opSkills at needed
      split at needed
      · rename_i same; cases same; exact (small rfl rfl).elim
      · rename_i same; cases same; exact (power _ rfl rfl).elim
      · rename_i same; cases same; exact needed
    cases kind <;> simp only [kindRules, Subtracting.inSteps, OneDigit.all, List.mem_append] at there <;> simp only [kindSkills, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at needed
    · exact there.elim (fun there => in_whole needed.1 (in_plain there)) fun there => in_whole needed.2 (in_plain there)
    · rcases there with ((there | there) | there) | there
      · exact in_whole needed.1 (in_plain there)
      · exact in_whole needed.2.1 (in_plain there)
      · exact in_whole needed.2.2.1 (in_plain there)
      · exact in_whole needed.2.2.2 (in_plain there)
    · exact there.elim (fun there => in_whole needed.1 (in_plain there)) fun there => in_whole needed.2 (in_plain there)

/-- The skills teach nothing but the rules of the phases and the calculations. -/
theorem taught_rules {skill : Skill} {step : Step Mark} (member : step ∈ rulesOf skill) : step ∈ Ledger.rules (work allSkills) := by
  obtain ⟨part, _, member⟩ := List.mem_flatMap.mp member
  rcases List.mem_append.mp member with member | member
  · by_cases one : part = .addingOne
    · subst one; exact List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ (Adding.one_adds step member)))
    cases part <;> first | exact absurd rfl one | skip
    all_goals simp only [plainRules, List.not_mem_nil] at member <;>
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

/-- Whoever knows the skill of this task gets every question right, whatever other skills they know. The skill is written in full, so nothing else is needed. -/
def Covered (tag : Suite.Tag) : Prop := ∀ input, ∃ output, (Suite.tasks tag).accepts input output ∧ ∀ (known : Skill → Prop) (all : List (Step Mark)), known (anchor tag) →
  (∀ step, step ∈ all ↔ ∃ skill, known skill ∧ step ∈ rulesOf skill) →
  ∃ final needs, Settles all ((notations tag).question input) final needs ∧ ∀ last : Page Mark, last.at = final → last.Shows ((notations tag).toLayout.answer input output)

/-- No two phases have the same name, in one skill or in different ones. -/
theorem work_named {used : List Skill} (once : used.Nodup) : Named (work used) := by
  have own : ∀ skill ∈ allSkills, ((phasesOf skill).map (·.1)).Nodup := by decide +kernel
  rw [Named, work, List.map_flatMap, List.Nodup, List.pairwise_flatMap]
  refine ⟨fun skill _ => own skill (every _), once.imp fun {one other} apart name here name' there same => apart ?_⟩
  subst same
  obtain ⟨entry, member, rfl⟩ := List.mem_map.mp here
  obtain ⟨entry', member', same⟩ := List.mem_map.mp there
  have := owner other (every _) entry' member'
  rw [same, owner one (every _) entry member] at this
  exact Option.some.inj this

/-- It is enough to go through the phases of some of these skills. -/
theorem Covered.of {tag : Suite.Tag} (used : List Skill) (once : used.Nodup) (within : ∀ part ∈ used, part ∈ whole (anchor tag))
    (text : (∀ input, ((notations tag).question input).at (8, 0) = none) ∨ ∀ skill ∈ used, ∃ keeper ∈ used, withText skill = some keeper)
    (comes : [Distinct (work used)] → ∀ input, ∃ output, (Suite.tasks tag).accepts input output ∧ ComesTo (work used) (notations tag) input output) : Covered tag := fun input =>
  let ⟨output, fine, comes⟩ := @comes ⟨work_named once⟩ input
  ⟨output, fine, fun _ _ has same => comes.settles (work_named dag.nodup) (fun _ member =>
      let ⟨skill, _, member⟩ := List.mem_flatMap.mp member
      List.mem_flatMap.mpr ⟨skill, every _, member⟩)
    (fun step uses => (same step).mpr ⟨_, has, uses_taught within (fun some_ => text.resolve_left fun none_ => some_ (none_ input)) uses⟩)
    fun step member => let ⟨_, _, member⟩ := (same step).mp member; taught_rules member⟩

/-- There is no text on such a page. -/
theorem no_text {Input : Type} (question : Question Input) (none_ : ∀ input, question.text input = []) (input : Input) : (question.page input).at (8, 0) = none := by
  rw [Question.page, sheet_at, printed, none_]; rfl

/-- The rules for single digits and columns, as a part of a skill. -/
theorem in_rules {skill : Skill} (part : Skill) (here : part ∈ whole skill) {step : Step Mark} (member : step ∈ plainRules part) : step ∈ rulesOf skill := List.mem_flatMap.mpr ⟨part, here, in_plain member⟩

theorem add_covered : Covered .add := fun input => ⟨_, rfl, fun _ _ has same => by
  refine ⟨_, _, (Adding.settles (ColumnAddition.ordinary input)).wider (fun step member => (same step).mpr ?_) fun step member => ?_, fun last is_ => Adding.added_shows (Adding.added_right is_)⟩
  · exact ⟨_, has, (List.mem_append.mp member).elim (in_rules .digitSums (by decide +kernel)) (in_rules .columnAddition (by decide +kernel))⟩
  · obtain ⟨_, _, member⟩ := (same step).mp member
    rcases List.mem_append.mp (taught_rules member) with member | member
    · exact (looks_of (strange := Adding.NotAdding) (all := working (work allSkills) ++ Ledger.comparing) (by decide +kernel) step member).fits (Adding.adding_only _)
    · exact (Calculation.add (ColumnAddition.ordinary input)).block.settles.fits step member⟩

theorem subtract_covered : Covered .subtract := fun input => ⟨input.val.1 - input.val.2, (Nat.add_sub_cancel' input.property).symm, fun _ _ has same => by
  refine ⟨_, _, (Subtracting.all_fill (Subtracting.shortest input)).settles.wider (fun step member => (same step).mpr ?_) fun step member => ?_, fun last is_ => ?_⟩
  · refine ⟨_, has, ?_⟩
    simp only [Subtracting.inSteps, List.mem_append] at member
    rcases member with ((member | member) | member) | member
    · exact in_rules .digitDifferences (by decide +kernel) member
    · exact in_rules .withoutBorrowing (by decide +kernel) member
    · exact in_rules .borrowing (by decide +kernel) member
    · exact in_rules .columnSubtraction (by decide +kernel) member
  · obtain ⟨_, _, member⟩ := (same step).mp member
    rcases List.mem_append.mp (taught_rules member) with member | member
    · refine (looks_of (strange := NotSubtracting) (all := working (work allSkills) ++ Ledger.comparing) (by decide +kernel) step member).fits fun site mark here => ?_
      simp only [Subtracting.finished, Subtracting.cell] at here
      repeat' split at here
      all_goals first | (cases here; exact id) | cases here
    · exact (Calculation.take (Subtracting.shortest input)).block.settles.fits step member
  · obtain ⟨_, rfl, shows_⟩ := Subtracting.asks.right () input last (Subtracting.finished_right is_)
    exact shows_⟩


theorem covered : ∀ tag, Covered tag
  | .add => add_covered
  | .subtract => subtract_covered
  | .multiply => .of [.longMultiplication, .lookingOver] (by decide) (by decide +kernel) (.inl (no_text multiplyQuestion fun _ => rfl)) fun input => ⟨_, rfl, multiply_right input⟩
  | .divmod => .of [.longDivision] (by decide) (by decide +kernel) (.inl (no_text divmodQuestion fun _ => rfl)) fun input => ⟨_, divmod_correct input, divmod_right input⟩
  | .compare => .of [.comparing] (by decide) (by decide +kernel) (.inl (no_text compareQuestion fun _ => rfl)) fun input => ⟨_, compare_correct _ _, compare_right input⟩
  | .roundToPlace => .of [.rounding, .lookingOver] (by decide) (by decide +kernel) (.inl (no_text roundQuestion fun _ => rfl)) fun input => round_right input
  | .evalExpr => .of [.textLine, .nextOperation, .longMultiplication, .longDivision, .keepingPlace, .expressions] (by decide) (by decide +kernel) (.inr (by decide)) fun input => ⟨_, input.property.choose_spec, expression_right input input.property.choose_spec⟩
  | .isPrime => .of [.primes, .tryingDivisors, .longDivision] (by decide) (by decide +kernel) (.inl (no_text primeQuestion fun _ => rfl)) fun input => prime_right input
  | .factors => .of [.factors, .tryingDivisors, .longDivision, .keepingPlace, .textLine] (by decide) (by decide +kernel) (.inr (by decide)) fun input => ⟨_, factorsOf_correct input, factors_right input⟩
  | .gcd => .of [.gcd, .longDivision, .lookingOver] (by decide) (by decide +kernel) (.inl (no_text gcdQuestion fun _ => rfl)) fun input => ⟨_, rfl, gcd_right input⟩
  | .lcm => .of [.lcm, .gcd, .longDivision, .longMultiplication, .lookingOver] (by decide) (by decide +kernel) (.inl (no_text lcmQuestion fun _ => rfl)) fun input => ⟨_, rfl, lcm_right input⟩
  | .reduceFraction => .of [.lowestTerms, .gcd, .longDivision] (by decide) (by decide +kernel) (.inl (no_text reduceQuestion fun _ => rfl)) fun input => ⟨_, reduce_correct input, reduce_right input⟩
  | .compareFraction => .of [.comparingFractions, .commonBottoms, .longMultiplication, .comparing] (by decide) (by decide +kernel) (.inl (no_text (pairQuestion _ _ _) fun _ => rfl)) fun input => ⟨_, compare_correct _ _, compareFraction_right input⟩
  | .addFraction => .of [.addingFractions, .commonBottoms, .longMultiplication, .lowestTerms, .gcd, .longDivision] (by decide) (by decide +kernel) (.inl (no_text (pairQuestion _ _ _) fun _ => rfl)) fun input => addFraction_right input
  | .subtractFraction => .of [.subtractingFractions, .commonBottoms, .longMultiplication, .lowestTerms, .gcd, .longDivision] (by decide) (by decide +kernel) (.inl (no_text (pairQuestion _ _ _) fun _ => rfl)) fun input => subtractFraction_right input
  | .multiplyFractionWhole => .of [.scaling, .longMultiplication, .lowestTerms, .gcd, .longDivision] (by decide) (by decide +kernel) (.inl (no_text scaleQuestion fun _ => rfl)) fun input => ⟨_, scale_correct input, scale_right input⟩
  | .improperToMixed => .of [.improperToMixed, .longDivision] (by decide) (by decide +kernel) (.inl (no_text improperQuestion fun _ => rfl)) fun input => ⟨_, mixedOf_correct input, improper_right input⟩
  | .mixedToImproper => .of [.mixedToImproper, .longMultiplication] (by decide) (by decide +kernel) (.inl (no_text mixedQuestion fun _ => rfl)) fun input => ⟨_, improper_correct input, mixed_right input⟩
  | .fractionToDecimal => .of [.fractionToDecimal] (by decide) (by decide +kernel) (.inl (no_text tenthsQuestion fun _ => rfl)) fun input => ⟨_, decimalOf_correct input, toDecimal_right input⟩
  | .decimalToFraction => .of [.decimalToFraction, .lowestTerms, .gcd, .longDivision] (by decide) (by decide +kernel) (.inl (no_text decimalQuestion fun _ => rfl)) fun input => ⟨_, toFraction_correct input, toFraction_right input⟩
  | .compareDecimal => .of [.comparingDecimals, .comparing] (by decide) (by decide +kernel) (.inl (no_text decimalsQuestion fun _ => rfl)) fun input => ⟨_, compareDecimal_correct input, compareDecimal_right input⟩
  | .placeValue => .of [.placeValue] (by decide) (by decide +kernel) (.inl (no_text worthQuestion fun _ => rfl)) fun input => ⟨_, worth_correct input, worth_right input⟩

/-! The DAG. -/

open Classical in
/-- What is asked, and what counts as right: a page that shows an accepted answer. -/
noncomputable def subject : Subject Mark (Sigma Suite.Input) where
  page question := (notations question.1).question question.2
  right question page := decide (∃ output, (Suite.tasks question.1).accepts question.2 output ∧ page.Shows ((notations question.1).toLayout.answer question.2 output))

def asked (tag : Suite.Tag) (question : Sigma Suite.Input) : Prop := ∃ input, question = ⟨tag, input⟩

noncomputable def asks : Asks Suite.tasks subject asked := .of Suite.tasks notations

/-- The 35 skills with their rules. Each task belongs to one of them. -/
noncomputable def grade4 : Course (learner subject asked) Skill := ⟨⟨dag, fun skill => steps (rulesOf skill)⟩, anchor, fun _ => every _⟩

theorem solves {tag : Suite.Tag} {known : Skill → Prop} (has : known (anchor tag)) : grade4.Solves known tag := by
  classical
  rintro ⟨_, input, rfl⟩
  obtain ⟨output, fine, settles⟩ := covered tag input
  have same : ∀ step, step ∈ (allSkills.filter known).flatMap rulesOf ↔ ∃ skill, known skill ∧ step ∈ rulesOf skill := fun step => by
    simp only [List.mem_flatMap, List.mem_filter, decide_eq_true_eq, every, true_and]
  obtain ⟨final, needs, settles, shows_⟩ := settles known _ has same
  obtain ⟨count, ends⟩ := settles.ends (right := subject.right ⟨tag, input⟩) fun last is_ => decide_eq_true ⟨output, fine, shows_ last is_⟩
  refine ⟨_, count, fun entry => ?_, ends⟩
  simp only [steps, List.mem_map, same, Course.parts, grade4]
  exact ⟨fun ⟨step, ⟨skill, here, member⟩, is_⟩ => ⟨skill, here, step, member, is_⟩, fun ⟨skill, here, step, member, is_⟩ => ⟨step, ⟨skill, here, member⟩, is_⟩⟩

/-- Each skill with a task is enough for it, even without the skills before it. So nothing that the task uses is left out of the skill. -/
theorem skill_enough (tag : Suite.Tag) : grade4.Solves (· = anchor tag) tag := solves rfl

/-- Every task comes out right with only its skill and the skills before it, and also with all 35 mastered. -/
theorem grade4_valid : grade4.Valid := fun _ => ⟨solves (.inl rfl), solves (every _)⟩

/-- The DAG covers all 22 tasks. -/
noncomputable def grade4_covers : Covers Suite.tasks grade4 := ⟨asks, grade4_valid⟩

end Ink.Grade4Dag
