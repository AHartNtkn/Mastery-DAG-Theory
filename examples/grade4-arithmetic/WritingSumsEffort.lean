import MultiplyingEffort

/-! Draft: writing down the sum of a column, as a skill of its own.

In `gradual` from `Multiplying.lean`, multiplying by one digit brings two new things together: what to do with a sum such as 63, and how a
multiplication ends. Here the first comes before it as a skill of its own. The learner sees 63 in a column, writes 3 below and carries 6.
The rules are the same as before.

Whichever questions `gradual` uses, the new DAG can use the same ones for the times tables, for adding a carry and for multiplying without
carrying. Its total is then lower by at least 870 (`apart_total`), and its load is no higher (`apart_better`). Each of its edges helps with
the questions given here (`edge_writing` and the theorems after it). `ColumnsDraft.lean` proves the edges for the draft DAG.

What the split saves is this. In a whole multiplication, the learner first notes the multiplier, recalls the product and adds the carry. All that
time, they have to stay ready for a new rule about the sum. In a question that shows only the sum, they use it right away. `gradual` can't ask such questions, because
its last skill has to be mastered on whole multiplications. The measure favors small skills with short questions in general, so whether a split makes sense to a
teacher has to be judged as well. `DAG.md` gives the reason for this one.

Checking this takes a few minutes with the files that it imports. `build.sh` leaves it out. -/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000
set_option Elab.async false

namespace Ink.MultiplyingEffort

open Multiplying Decimal Columns Columns.Mark Mastery

/-- See 63 in a column, write 3 below and carry 6. The sums below 10 are learned in multiplying without carrying. -/
def writingSums : List (Step Mark) := otherSums.flatMap Multiplying.split

/-- Every sum that is 10 or more, and 1. -/
def writeQuestions : Weights Question := otherSums.map fun value => (.write value, 1)

inductive Finer where
  | timesTables
  | addingTheCarry
  | withoutCarrying
  | writingSums
  | byOneDigit
deriving DecidableEq

/-- `gradual` with writing sums as a skill of its own. What is left for multiplying by one digit is to write the last carry in front, and to put
everything together. -/
def apart : Course (learner subject tasks) Finer where
  dag := {
    vertices := [.timesTables, .addingTheCarry, .withoutCarrying, .writingSums, .byOneDigit]
    nodup := by decide
    before := fun one other => (one = .timesTables ∧ other = .withoutCarrying) ∨ (one ≠ .byOneDigit ∧ other = .byOneDigit)
    ends := by intro one other _; cases one <;> cases other <;> simp
    irrefl := by intro one; cases one <;> simp
    trans := by intro one other third; cases one <;> cases other <;> cases third <;> simp }
  part := fun
    | .timesTables => steps timesTables
    | .addingTheCarry => steps addingTheCarry
    | .withoutCarrying => steps withoutCarrying
    | .writingSums => steps writingSums
    | .byOneDigit => steps lastCarries
  anchor _ := .byOneDigit
  taught _ := by simp
  writing := ()

instance (first second : Finer) : Decidable (apart.dag.before first second) :=
  inferInstanceAs (Decidable ((first = .timesTables ∧ second = .withoutCarrying) ∨ (first ≠ .byOneDigit ∧ second = .byOneDigit)))

/-- The same questions as the other DAG for the skills that didn't change. -/
def sharing (theirs : SmallSkill → Weights Question) : Finer → Weights Question
  | .timesTables => theirs .timesTables
  | .addingTheCarry => theirs .addingTheCarry
  | .withoutCarrying => theirs .withoutCarrying
  | .writingSums => writeQuestions
  | .byOneDigit => each problems

/-! Writing sums. -/

/-- The learner gets this question right with this skill alone, each rule costs at most one more than what there is to look at for it, and the
load is at most 8. The one more is for waiting, because every sum takes two rules. -/
def Short (question : Question) : Prop :=
  Checked subject [] (steps writingSums) 20 single question ∧ ∀ way ∈ ways (few subject single ([] ++ steps writingSums) question) 20 (subject.start question),
    (∀ entry ∈ few subject single (fresh [] (steps writingSums)) question, charge entry
      (timeline (few subject single ([] ++ steps writingSums) question) [] (subject.start question) way.1) ≤ entry.parts + 1) ∧
    peak (few subject single (fresh [] (steps writingSums)) question)
      (timeline (few subject single ([] ++ steps writingSums) question) [] (subject.start question) way.1) ≤ 8

instance (question : Question) : Decidable (Short question) := inferInstanceAs (Decidable (_ ∧ _))

theorem writing_short : ∀ pair ∈ writeQuestions, Short pair.1 := by decide +kernel

theorem writing_masters : Masters subject [] (steps writingSums) 20 writeQuestions :=
  .of subject (by decide +kernel) (fun pair member => (writing_short pair member).1) (by decide +kernel)

theorem writing_costs : learning subject [] (steps writingSums) 20 writeQuestions ≤ 810 ∧ load subject [] (steps writingSums) 20 writeQuestions ≤ 8 := by
  have marks : Known subject ([] ++ steps writingSums) writeQuestions single := Known.of subject fun pair member => (writing_short pair member).1
  refine ⟨?_, load_most subject marks fun pair member way here => ((writing_short pair member).2 way here).2⟩
  have := learning_upto subject (known := []) writing_masters (fun step => step.parts + 1) fun pair member way here step new =>
    charge_few subject marks member (most := fun entry => entry.parts + 1) (fun way here entry new => ((writing_short pair member).2 way here).1 entry new) way here (.step step)
      (show _ ∈ fresh (steps []) (steps writingSums) by rw [fresh_steps]; exact mem_steps.mpr new)
  rwa [show ((untaught [] writingSums).map fun step => step.parts + 1).sum = 810 by decide +kernel] at this

/-! Multiplying by one digit, once sums can be written down. -/

def soFar : List (Step Mark) := timesTables ++ (addingTheCarry ++ (withoutCarrying ++ writingSums))

theorem soFar_mem (step : Step Mark) : step ∈ soFar ++ lastCarries ↔ step ∈ inSteps := by
  simp only [soFar, inSteps, withCarrying, writingSums, List.mem_append]; grind

/-- Only the place in front of the number calls for the last carry. -/
theorem only_last {problem : Problem} {place : Site} (due : place ∈ blanks true problem) (last : ruleAt true problem place ∈ lastCarries) : place = site (size problem) 5 := by
  obtain ⟨value, _, same⟩ := List.mem_map.mp last
  obtain ⟨x, y⟩ := place
  obtain ⟨left, here⟩ := mem_blanks.mp due
  obtain ⟨count, rfl⟩ : ∃ count : Nat, x = -1 - count := ⟨(-1 - x).toNat, by omega⟩
  rw [back] at here
  change _ = ruleAt true problem (site count y) at same
  rcases here with ⟨rfl, few⟩ | ⟨rfl | rfl | rfl | ⟨rfl, _⟩, few⟩ | ⟨rfl, rfl, some_⟩
  · cases count with
    | zero => rw [show ruleAt true problem (site 0 (-1)) = firstCarry by simp [ruleAt, site]] at same; simp [firstCarry, lastCarry, see_inj] at same
    | succ count => rw [rule_carry] at same; simp [lastCarry, see_inj] at same
  · cases count with
    | zero => rw [show ruleAt true problem (site 0 (-2)) = note problem.2.val by simp [ruleAt, site]] at same; simp [note, lastCarry, see_inj] at same
    | succ count => rw [rule_times] at same; simp [noteNext, lastCarry, see_inj] at same
  · rw [rule_product] at same; simp [fact, lastCarry, see_inj] at same
  · rw [rule_answer few] at same; simp [lastCarry, see_inj] at same
  · rw [rule_sum] at same; simp [Multiplying.add, lastCarry, see_inj] at same
  · rfl

theorem last_news : ∀ problem ∈ problems, ((blanks true problem).map fun place => if ruleAt true problem place ∈ lastCarries then 1 else 0).sum ≤ 1 := by decide +kernel

theorem last_most (value : Nat) : most (lastCarry value) = 19 := by
  have : (lastCarry value).parts = 8 := (see_parts ..).trans (by simp only [List.map]; decide)
  show (lastCarry value).parts + 11 = 19
  rw [this]

theorem last_price : ∀ problem ∈ problems, ∀ place ∈ blanks true problem, ruleAt true problem place ∈ lastCarries → price problem (ruleAt true problem place) ≤ 19 :=
  fun problem there place due last => later_price problem there place due (List.mem_append_left _ last) |> fun less => by
    obtain rfl := only_last due last
    rw [rule_last] at less ⊢; exact Nat.le_trans less (Nat.le_of_eq (last_most _))

theorem last_masters : Masters subject (steps soFar) (steps lastCarries) 20 (each problems) := all_masters soFar_mem

theorem last_costs : learning subject (steps soFar) (steps lastCarries) 20 (each problems) ≤ 152 ∧ load subject (steps soFar) (steps lastCarries) 20 (each problems) ≤ 9 := by
  have := (all_suits soFar_mem).costs (parts := 8) (by decide) (fun step member => small_looks step ((soFar_mem step).mp (List.mem_append_right _ member))) last_masters (top := fun _ => 19)
    last_price last_news
  rwa [show ((untaught soFar lastCarries).map fun _ => 19).sum = 152 by decide +kernel] at this

/-! At least this much has to be learned when writing sums is not a skill of its own. -/

theorem later_enough_ : Enough true (earlier ++ withCarrying) := Enough.perm inSteps_enough fun step => (later_mem step).symm

theorem later_facts : ∀ step ∈ withCarrying, ∀ value multiplier, step ≠ fact value multiplier := by
  intro step member value multiplier same
  subst same
  simp only [withCarrying, lastCarries, List.mem_append, List.mem_map, List.mem_flatMap, Multiplying.split, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with ⟨_, _, same⟩ | ⟨_, _, same | same⟩ <;> simp [lastCarry, fact, see_inj] at same

theorem later_sum : ((untaught earlier withCarrying).map (below true)).sum = 1832 := by decide +kernel

theorem later_least {count : Nat} {weights : Weights Question} (multiplies : Multiplies weights) (masters : Masters subject (steps earlier) (steps withCarrying) count weights) :
    1832 ≤ learning subject (steps earlier) (steps withCarrying) count weights := by
  have := learning_from subject masters (below true) fun pair member way can step fresh_ used => by
    obtain ⟨problem, same⟩ := multiplies pair member
    rw [same] at can ⊢
    exact below_charge later_enough_ (later_facts step (mem_untaught.mp fresh_).1) can used
  rwa [later_sum] at this

theorem lasts_new : ∀ value < 8, lastCarry (value + 1) ∈ untaught earlier withCarrying := by decide +kernel

/-- In a question that ends with a carry, writing the carry in front has eight squares to look at. -/
theorem later_load {count : Nat} {weights : Weights Question} (multiplies : Multiplies weights) (masters : Masters subject (steps earlier) (steps withCarrying) count weights) :
    9 ≤ load subject (steps earlier) (steps withCarrying) count weights := by
  obtain ⟨pair, there, uses⟩ := masters.used (.step (lastCarry 1)) (mem_steps.mpr (mem_untaught.mp (lasts_new 0 (by decide))).1)
  refine load_least subject pair there fun way here => ?_
  rw [fresh_steps, ← steps_append]
  rw [← steps_append] at uses here
  obtain ⟨problem, same⟩ := multiplies pair there
  have ends := masters.ends pair there
  rw [← steps_append] at ends
  rw [same] at uses here ends ⊢
  have done := fills later_enough_ problem
  have writes := written later_enough_.rule problem
  obtain ⟨other, found⟩ := List.exists_mem_of_ne_nil _ uses
  obtain ⟨found, used⟩ := List.mem_filter.mp found
  rw [comes_steps] at used
  obtain ⟨move, moved, step⟩ := List.any_eq_true.mp used
  obtain ⟨due, rule⟩ := fills_only done writes done.begin (mem_ways found).1 move moved
  rw [decide_eq_true_eq] at step
  rw [step] at rule
  have at_ := only_last due (rule ▸ List.mem_map.mpr ⟨0, by decide, rfl⟩)
  rw [at_] at due rule
  rw [rule_last] at rule
  have one : carryInto problem (size problem) = 1 := by simpa [lastCarry, see_inj, eq_comm] using rule
  have parts_ : (lastCarry 1).parts = 8 := by decide +kernel
  have := peak_waits done writes (use := site (size problem) 5) (others := []) (new := untaught earlier withCarrying) due (by rw [rule_last, one]; exact lasts_new 0 (by decide))
    List.nodup_nil (fun _ member => by cases member) done.begin grounded_start (full_of_ways ends here) (blank_start (by decide))
  rw [rule_last, one, parts_] at this
  exact this

/-! Comparing the DAGs. -/

theorem apart_with : known apart .byOneDigit = steps soFar := by
  show steps timesTables ++ (steps addingTheCarry ++ (steps withoutCarrying ++ (steps writingSums ++ []))) = _
  rw [List.append_nil, soFar, steps_append, steps_append, steps_append]
theorem apart_without : known apart .withoutCarrying = steps timesTables := List.append_nil _

theorem apart_rules (rule : Step Mark) : (∃ skill, .step rule ∈ apart.part skill) ↔ rule ∈ inSteps := by
  rw [← soFar_mem]; simp only [soFar, List.mem_append]
  constructor
  · rintro ⟨_ | _ | _ | _ | _, member⟩ <;> have := mem_steps.mp member <;> simp [this]
  · rintro ((member | member | member | member) | member)
    · exact ⟨.timesTables, mem_steps.mpr member⟩
    · exact ⟨.addingTheCarry, mem_steps.mpr member⟩
    · exact ⟨.withoutCarrying, mem_steps.mpr member⟩
    · exact ⟨.writingSums, mem_steps.mpr member⟩
    · exact ⟨.byOneDigit, mem_steps.mpr member⟩

theorem apart_works {theirs : SmallSkill → Weights Question} {count : Nat} (works : Works gradually theirs count) : Works apart (sharing theirs) (20 + count) where
  covers := by
    have solves : ∀ {skills : Finer → Prop}, (∀ skill, skills skill) → apart.Solves skills () := by
      rintro skills every ⟨_, problem, rfl⟩
      refine ⟨steps inSteps, _, fun entry => ?_, solved_by inSteps_enough problem⟩
      constructor
      · intro member
        obtain ⟨rule, there, rfl⟩ := List.mem_map.mp member
        obtain ⟨skill, member⟩ := (apart_rules rule).mpr there
        exact ⟨skill, every _, member⟩
      · rintro ⟨skill, _, member⟩
        obtain ⟨rule, rfl⟩ : ∃ rule, entry = .step rule := by
          cases skill <;> obtain ⟨rule, _, rfl⟩ := List.mem_map.mp member <;> exact ⟨rule, rfl⟩
        exact mem_steps.mpr ((apart_rules rule).mp ⟨skill, member⟩)
    rintro ⟨⟩
    exact ⟨solves (by intro skill; cases skill <;> simp [Course.program, apart]), solves (by intro skill; cases skill <;> simp [Course.all, apart])⟩
  mastered := by
    have works := Nat.add_comm count 20 ▸ works.more 20
    rintro (_ | _ | _ | _ | _) _
    · exact works.mastered .timesTables (by simp [gradually, gradual])
    · exact works.mastered .addingTheCarry (by simp [gradually, gradual])
    · exact works.mastered .withoutCarrying (by simp [gradually, gradual])
    · exact writing_masters.more subject count
    · rw [apart_with]; exact last_masters.more subject count
  anchored := by
    rintro ⟨⟩
    show Anchors subject (known apart .byOneDigit) (steps lastCarries) (20 + count) (each problems) _
    rw [apart_with]
    obtain ⟨masters, tasks_, all⟩ := anchors soFar_mem
    refine ⟨masters.more subject count, tasks_, fun page task way can entry member up => ?_⟩
    obtain ⟨pair, there, uses⟩ := all page task way can entry member up
    exact ⟨pair, there, by unfold waysWith at uses ⊢; rwa [ways_more count (masters.ends pair there)]⟩

/-- With the same questions for the skills that the two DAGs share, the total is lower by at least 870. The new skill costs at most 810 and what is left
of multiplying by one digit at most 152, against at least 1832 for both at once. -/
theorem apart_total {theirs : SmallSkill → Weights Question} {count : Nat} (works : Works gradually theirs count) :
    totalLearning apart (sharing theirs) (20 + count) + 870 ≤ totalLearning gradually theirs (20 + count) := by
  have works : Works gradually theirs (20 + count) := Nat.add_comm count 20 ▸ works.more 20
  have masters := works.mastered .withCarrying (by simp [gradually, gradual])
  rw [before_with] at masters
  have multiplies : Multiplies (theirs .withCarrying) := whole_questions (works.anchored ()).2.1
  have least := later_least multiplies masters
  have writing_ := writing_costs.1
  rw [learning_same subject writing_masters (writing_masters.more subject count)] at writing_
  have last_ := last_costs.1
  rw [learning_same subject last_masters (last_masters.more subject count)] at last_
  show learning subject [] (steps timesTables) _ _ + (learning subject [] (steps addingTheCarry) _ _ + (learning subject (known apart .withoutCarrying) (steps withoutCarrying) _ _ +
      (learning subject [] (steps writingSums) _ writeQuestions + (learning subject (known apart .byOneDigit) (steps lastCarries) _ (each problems) + 0)))) + 870 ≤
    learning subject [] (steps timesTables) _ _ + (learning subject [] (steps addingTheCarry) _ _ + (learning subject (known gradually .withoutCarrying) (steps withoutCarrying) _ _ +
      (learning subject (known gradually .withCarrying) (steps withCarrying) _ _ + 0)))
  rw [apart_without, before_without, apart_with, before_with]
  dsimp only [sharing]
  grind

/-- Writing down sums is better learned as a skill of its own, whichever questions the other DAG uses. That the practice is enough in both DAGs isn't
proved here. -/
theorem apart_better (theirs : SmallSkill → Weights Question) (works : ∃ count, Works gradually theirs count) (mix : Mix tasks)
    (practised : PractisedEnough apart (sharing theirs) mix ∧ PractisedEnough gradually theirs mix) :
    Better mix apart gradually (sharing theirs) theirs := by
  obtain ⟨count, works⟩ := works
  have total_ := apart_total works
  have ours := apart_works works
  have works : Works gradually theirs (20 + count) := Nat.add_comm count 20 ▸ works.more 20
  have masters := works.mastered .withCarrying (by simp [gradually, gradual])
  rw [before_with] at masters
  have multiplies : Multiplies (theirs .withCarrying) := whole_questions (works.anchored ()).2.1
  have heavy := later_load multiplies masters
  have writing_ := writing_costs.2
  rw [load_same subject writing_masters (writing_masters.more subject count)] at writing_
  have last_ := last_costs.2
  rw [load_same subject last_masters (last_masters.more subject count)] at last_
  refine better_of_same ours works (fun entry => ?_) (by grind) ?_ (.inl (by grind)) mix practised
  · simp only [everything, List.mem_flatMap]
    constructor
    · rintro ⟨skill, _, member⟩
      obtain ⟨rule, rfl⟩ : ∃ rule, entry = .step rule := by
        cases skill <;> obtain ⟨rule, _, rfl⟩ := List.mem_map.mp member <;> exact ⟨rule, rfl⟩
      have there := (apart_rules rule).mp ⟨skill, member⟩
      simp only [inSteps, List.mem_append] at there
      rcases there with ((there | there) | there) | there
      · exact ⟨.timesTables, by simp [gradually, gradual], mem_steps.mpr there⟩
      · exact ⟨.addingTheCarry, by simp [gradually, gradual], mem_steps.mpr there⟩
      · exact ⟨.withoutCarrying, by simp [gradually, gradual], mem_steps.mpr there⟩
      · exact ⟨.withCarrying, by simp [gradually, gradual], mem_steps.mpr there⟩
    · rintro ⟨skill, _, member⟩
      obtain ⟨rule, rfl⟩ : ∃ rule, entry = .step rule := by
        cases skill <;> obtain ⟨rule, _, rfl⟩ := List.mem_map.mp member <;> exact ⟨rule, rfl⟩
      have there : rule ∈ inSteps := by
        have : rule ∈ timesTables ∨ rule ∈ addingTheCarry ∨ rule ∈ withoutCarrying ∨ rule ∈ withCarrying := by
          cases skill
          · exact .inl (mem_steps.mp member)
          · exact .inr (.inl (mem_steps.mp member))
          · exact .inr (.inr (.inl (mem_steps.mp member)))
          · exact .inr (.inr (.inr (mem_steps.mp member)))
        simpa only [inSteps, List.mem_append, or_assoc] using this
      obtain ⟨skill, member⟩ := (apart_rules rule).mpr there
      exact ⟨skill, by cases skill <;> simp [apart], member⟩
  show max (load subject [] (steps timesTables) _ _) (max (load subject [] (steps addingTheCarry) _ _) (max (load subject (known apart .withoutCarrying) (steps withoutCarrying) _ _)
      (max (load subject [] (steps writingSums) _ writeQuestions) (max (load subject (known apart .byOneDigit) (steps lastCarries) _ (each problems)) 0)))) ≤
    max (load subject [] (steps timesTables) _ _) (max (load subject [] (steps addingTheCarry) _ _) (max (load subject (known gradually .withoutCarrying) (steps withoutCarrying) _ _)
      (max (load subject (known gradually .withCarrying) (steps withCarrying) _ _) 0)))
  rw [apart_without, before_without, apart_with, before_with]
  dsimp only [sharing]
  omega

/-! Every edge helps. 35 × 4 can't be done if any one of the three skills before multiplying by one digit is missing. -/

theorem writing_helps : Helps subject (steps (timesTables ++ addingTheCarry ++ withoutCarrying)) (steps writingSums) (steps lastCarries) (each problems) :=
  have suits_ : Suits (timesTables ++ addingTheCarry ++ withoutCarrying ++ writingSums) lastCarries problems := all_suits fun step => by simp only [writingSums, inSteps, withCarrying, List.mem_append]; grind
  helps_of_wrong subject (all_masters fun step => by simp only [writingSums, inSteps, withCarrying, List.mem_append]; grind) (pair := (.multiply (35, ⟨4, by decide⟩), 1))
    (List.mem_map.mpr ⟨_, by decide +kernel, rfl⟩) (suits_.completes _ (by decide +kernel)) (suits_.written _ (by decide +kernel)) (place := site 2 5) (by decide +kernel) (by decide +kernel)
    (List.replicate 8 0) (by decide +kernel) (by decide +kernel)

theorem adding_helps : Helps subject (steps (timesTables ++ withoutCarrying ++ writingSums)) (steps addingTheCarry) (steps lastCarries) (each problems) :=
  have suits_ : Suits (timesTables ++ withoutCarrying ++ writingSums ++ addingTheCarry) lastCarries problems := all_suits fun step => by simp only [writingSums, inSteps, withCarrying, List.mem_append]; grind
  helps_of_wrong subject (all_masters fun step => by simp only [writingSums, inSteps, withCarrying, List.mem_append]; grind) (pair := (.multiply (35, ⟨4, by decide⟩), 1))
    (List.mem_map.mpr ⟨_, by decide +kernel, rfl⟩) (suits_.completes _ (by decide +kernel)) (suits_.written _ (by decide +kernel)) (place := site 2 5) (by decide +kernel) (by decide +kernel)
    (List.replicate 8 0) (by decide +kernel) (by decide +kernel)

theorem easy_helps : Helps subject (steps (timesTables ++ addingTheCarry ++ writingSums)) (steps withoutCarrying) (steps lastCarries) (each problems) :=
  have suits_ : Suits (timesTables ++ addingTheCarry ++ writingSums ++ withoutCarrying) lastCarries problems := all_suits fun step => by simp only [writingSums, inSteps, withCarrying, List.mem_append]; grind
  helps_of_wrong subject (all_masters fun step => by simp only [writingSums, inSteps, withCarrying, List.mem_append]; grind) (pair := (.multiply (35, ⟨4, by decide⟩), 1))
    (List.mem_map.mpr ⟨_, by decide +kernel, rfl⟩) (suits_.completes _ (by decide +kernel)) (suits_.written _ (by decide +kernel)) (place := site 2 5) (by decide +kernel) (by decide +kernel)
    (List.replicate 8 0) (by decide +kernel) (by decide +kernel)

/-- No skill comes between the two. -/
theorem apart_direct {first second : Finer} (edge : (first, second) ∈ [(Finer.writingSums, Finer.byOneDigit), (.addingTheCarry, .byOneDigit),
    (.withoutCarrying, .byOneDigit), (.timesTables, .withoutCarrying)] := by decide) :
    ¬ ∃ middle, apart.dag.before first middle ∧ apart.dag.before middle second := by
  rintro ⟨middle, one, two⟩
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at edge
  rcases edge with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases middle <;> simp [apart] at one two

theorem edge_writing : EdgeHelps apart (sharing questions) .writingSums .byOneDigit := by
  refine ⟨⟨.inr ⟨by decide, rfl⟩, apart_direct⟩, ?_⟩
  rw [show knownWithout apart .writingSums .byOneDigit = steps (timesTables ++ addingTheCarry ++ withoutCarrying) by simp [knownWithout, apart, steps_append]]
  exact writing_helps

theorem edge_adding : EdgeHelps apart (sharing questions) .addingTheCarry .byOneDigit := by
  refine ⟨⟨.inr ⟨by decide, rfl⟩, apart_direct⟩, ?_⟩
  rw [show knownWithout apart .addingTheCarry .byOneDigit = steps (timesTables ++ withoutCarrying ++ writingSums) by simp [knownWithout, apart, steps_append]]
  exact adding_helps

theorem edge_easy : EdgeHelps apart (sharing questions) .withoutCarrying .byOneDigit := by
  refine ⟨⟨.inr ⟨by decide, rfl⟩, apart_direct⟩, ?_⟩
  rw [show knownWithout apart .withoutCarrying .byOneDigit = steps (timesTables ++ addingTheCarry ++ writingSums) by simp [knownWithout, apart, steps_append]]
  exact easy_helps

theorem edge_products : EdgeHelps apart (sharing questions) .timesTables .withoutCarrying := by
  refine ⟨⟨.inl ⟨rfl, rfl⟩, apart_direct⟩, ?_⟩
  rw [show knownWithout apart .timesTables .withoutCarrying = [] from rfl]
  exact tables_help

#print axioms apart_total
#print axioms apart_better
#print axioms edge_writing
#print axioms edge_adding
#print axioms edge_easy
#print axioms edge_products

end Ink.MultiplyingEffort
