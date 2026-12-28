import SkillModel
import InkWorksheet

/-! Comparison of finite prerequisite organizations of skills. Learning is judged by
the total effort over all skills and the greatest effort of any one skill. Carrying out is judged
problem by problem, by the number of steps. -/

set_option autoImplicit false

namespace Ink.DAG

open SkillModel Contracts

/-- What the comparison needs to know about skills. How hard a skill is to learn depends on which others are
mastered, and mastering more never makes it harder. Working with a skill on a sheet may come to an end in
several ways, or may not be sure to. What the learner can do on the sheet may depend on everything mastered. -/
class Skills (Skill : Type) (limits : outParam Limits) where
  LearnsAt : List Skill → Skill → Nat → Prop
  mono : ∀ {fewer more skill effort}, LearnsAt fewer skill effort → fewer ⊆ more → LearnsAt more skill effort
  /-- With these skills mastered, the work on this sheet comes to an end whatever the learner chooses. -/
  Ends : List Skill → Skill → Board limits → Prop
  /-- With these skills mastered, the work on the first sheet can end after this many steps, leaving the second. -/
  Finishes : List Skill → Skill → Board limits → Nat → Board limits → Prop
  /-- Work that is sure to come to an end leaves some sheet behind. -/
  leaves : ∀ {mastered skill board}, Ends mastered skill board → ∃ steps after, Finishes mastered skill board steps after

theorem Skills.LearnsAt.mono {limits : Limits} {Skill : Type} [Skills Skill limits] {fewer more : List Skill}
    {skill : Skill} {effort : Nat} (learns : Skills.LearnsAt fewer skill effort) (included : fewer ⊆ more) :
    Skills.LearnsAt more skill effort := Skills.mono learns included

theorem Skills.LearnsAt.of_same_members {limits : Limits} {Skill : Type} [Skills Skill limits]
    {first second : List Skill} {skill : Skill} {effort : Nat} (learns : Skills.LearnsAt first skill effort)
    (same : ∀ prior, prior ∈ first ↔ prior ∈ second) : Skills.LearnsAt second skill effort :=
  learns.mono fun prior => (same prior).mp

variable {limits : Limits} {Skill : Type} [Skills Skill limits]

/-- An organization is a finite strict prerequisite order on skills. A skill is
learned once all its strict ancestors are mastered. -/
abbrev Organization (Skill : Type) := MasteryDAG Skill

open Classical in
/-- The skills mastered before a skill is learned. -/
noncomputable def Organization.ancestors (organization : Organization Skill) (term : Skill) :
    List Skill :=
  organization.vertices.filter (fun prior => decide (organization.before prior term))

@[simp] theorem Organization.mem_ancestors (organization : Organization Skill) (prior term : Skill) :
    prior ∈ organization.ancestors term ↔ organization.before prior term := by
  classical
  simp only [Organization.ancestors, List.mem_filter, decide_eq_true_eq]
  exact ⟨And.right, fun before => ⟨(organization.ends prior term before).1, before⟩⟩

/-- The effort of learning a whole organization, and of learning its hardest skill. -/
structure Learning where
  total : Nat
  hardest : Nat

def Learning.le (first second : Learning) : Prop :=
  first.total ≤ second.total ∧ first.hardest ≤ second.hardest

instance (first second : Learning) : Decidable (first.le second) := inferInstanceAs (Decidable (_ ∧ _))

theorem Learning.le_refl (learning : Learning) : learning.le learning := ⟨Nat.le_refl _, Nat.le_refl _⟩

theorem Learning.le_trans {first middle last : Learning} (lower : first.le middle) (upper : middle.le last) :
    first.le last := ⟨Nat.le_trans lower.1 upper.1, Nat.le_trans lower.2 upper.2⟩

/-- What learning takes when each skill takes the given effort. -/
def Organization.learning (organization : Organization Skill) (effort : Skill → Nat) : Learning :=
  ⟨(organization.vertices.map effort).sum, organization.vertices.foldr (fun term most => max (effort term) most) 0⟩

/-- Every skill can be learned from its strict ancestors at the effort counted for it. Only the
ancestors are mastered, because the order promises nothing else. When one of two unordered skills
would help with the other, an edge between them says so and earns the saving. -/
def Prepares (organization : Organization Skill) (learning : Learning) : Prop :=
  ∃ effort : Skill → Nat,
    (∀ term ∈ organization.vertices, Skills.LearnsAt (organization.ancestors term) term (effort term)) ∧
    learning = organization.learning effort

section Benefit

open Classical in
/-- The ancestors of `second` apart from `first`. -/
noncomputable def Organization.otherAncestors (organization : Organization Skill)
    (first second : Skill) : List Skill :=
  (organization.ancestors second).filter (fun prior => decide (prior ≠ first))

@[simp] theorem Organization.mem_otherAncestors (organization : Organization Skill)
    (first second prior : Skill) :
    prior ∈ organization.otherAncestors first second ↔ organization.before prior second ∧ prior ≠ first := by
  classical
  simp only [Organization.otherAncestors, List.mem_filter, decide_eq_true_eq, Organization.mem_ancestors]

/-- For a learner who has mastered `others`, mastering `first` as well makes `second` take less
effort than every way of learning it without `first`. It holds in particular when `second`
cannot be learned at all without `first`. -/
def Eases (others : List Skill) (first second : Skill) : Prop :=
  ∃ effort, Skills.LearnsAt (first :: others) second effort ∧ ∀ other, Skills.LearnsAt others second other → effort < other

/-- Mastering `first` can reduce the effort of learning `second`. This relates the two skills
alone, so it mentions no organization, and it asks only that `first` help some learner. Two
prerequisites that teach the same thing are both beneficial. Whether an organization needs both
is the separate question of whether dropping one costs effort. The author supplies the proof. -/
def Beneficial (first second : Skill) : Prop := ∃ others, Eases others first second

/-- Every direct prerequisite is there because it can help the skill it leads to. -/
def Justified (organization : Organization Skill) : Prop :=
  ∀ first second, Cover organization first second → Beneficial first second

end Benefit

section Task

variable {Input Output : Type} {task : Task Input Output}
  (representation : Representation task (Board limits) (Board limits)) (organization : Organization Skill)

/-- The skill performs the task. On every legal sheet the work comes to an end, and only correct answers
are left on the sheet. -/
def Performs (entry : Skill) : Prop :=
  entry ∈ organization.vertices ∧ ∀ display : representation.ValidDisplay,
    Skills.Ends organization.vertices entry display.val ∧
    ∀ steps board, Skills.Finishes organization.vertices entry display.val steps board →
      representation.concreteTask.accepts display (representation.abstractOutput board)

/-- Working with the skill, the problem can take this many steps and end in this answer. -/
def Takes (entry : Skill) (input : Input) (output : Output) (steps : Nat) : Prop :=
  entry ∈ organization.vertices ∧ ∃ display : representation.ValidDisplay, representation.abstractInput display = input ∧
    ∃ board, Skills.Finishes organization.vertices entry display.val steps board ∧ representation.abstractOutput board = some output

end Task

section Family

variable {Tag : Type} {Input Output : Tag → Type}
  {tasks : ∀ tag, Task (Input tag) (Output tag)}

/-- An organization teaches the tasks when each is performed by one of its skills. A tag names a
task the learner is told to do. Telling several kinds of problem apart is part of the skill only
when they form one task. -/
def Teaches (representations : ∀ tag, Representation (tasks tag) (Board limits) (Board limits))
    (organization : Organization Skill) : Prop :=
  ∀ tag, ∃ entry, Performs (representations tag) organization entry

variable {content : Content Input Output}

/-- Which skill does each task, and which skills rewrite between the notations of the presentation. -/
structure Method (presentation : Presentation limits tasks content) (organization : Organization Skill) where
  solve : Tag → Skill
  solves : ∀ tag, Performs (presentation.representations tag) organization (solve tag)
  fromHome : ∀ kind, presentation.Style kind → Skill
  toHome : ∀ kind, presentation.Style kind → Skill
  leavesHome : ∀ kind other different used,
    Performs (presentation.fromHome kind other different used).representation organization (fromHome kind other)
  returns : ∀ kind other different used,
    Performs (presentation.toHome kind other different used).representation organization (toHome kind other)

/-- An organization teaches the tasks as it presents them, along with rewriting into each further
notation that its questions use and out of each one that its answers use. -/
def TeachesIn (presentation : Presentation limits tasks content) (organization : Organization Skill) : Prop :=
  Nonempty (Method presentation organization)

/-- The number is a sum of one possible cost for each item. -/
def Totals {Item : Type} (costs : Item → Nat → Prop) : List Item → Nat → Prop
  | [], total => total = 0
  | item :: items, total => ∃ first rest, costs item first ∧ Totals costs items rest ∧ total = first + rest

namespace Method

variable {presentation : Presentation limits tasks content} {organization : Organization Skill}
  (method : Method presentation organization)

/-- The steps of bringing a given value from its home notation into the notation of the question. -/
def Arrives (tag : Tag) (value : Sigma content.Value) (steps : Nat) : Prop :=
  (presentation.asked tag value.1 = presentation.home value.1 ∧ steps = 0) ∨
  ∃ different, Takes (presentation.fromHome value.1 (presentation.asked tag value.1) different ⟨tag, rfl⟩).representation
    organization (method.fromHome value.1 (presentation.asked tag value.1)) value.2 value.2 steps

/-- The steps of bringing an answer back into its home notation. -/
def Departs (tag : Tag) (value : Sigma content.Value) (steps : Nat) : Prop :=
  (presentation.answered tag value.1 = presentation.home value.1 ∧ steps = 0) ∨
  ∃ different, Takes (presentation.toHome value.1 (presentation.answered tag value.1) different ⟨tag, rfl⟩).representation
    organization (method.toHome value.1 (presentation.answered tag value.1)) value.2 value.2 steps

/-- The problem can take this many steps. Every step counts, whatever is mastered, including any
rewriting that the choice of notation makes necessary. -/
def Carries (tag : Tag) (input : Input tag) (steps : Nat) : Prop :=
  ∃ output before during after,
    Totals (method.Arrives tag) (content.question tag input) before ∧
    Takes (presentation.representations tag) organization (method.solve tag) input output during ∧
    Totals (method.Departs tag) (content.answer tag output) after ∧ steps = before + during + after

end Method

/-- The most steps that each problem may take. A problem without an entry may take any number. -/
abbrev Allowance (Input : Tag → Type) := ∀ tag, Input tag → Option Nat

/-- The organization teaches the tasks and can always do so within the steps allowed. -/
def CarriesOut (presentation : Presentation limits tasks content) (organization : Organization Skill)
    (allowance : Allowance Input) : Prop :=
  ∃ method : Method presentation organization, ∀ tag input steps, method.Carries tag input steps →
    ∀ most ∈ allowance tag input, steps ≤ most

theorem CarriesOut.teaches {presentation : Presentation limits tasks content} {organization : Organization Skill}
    {allowance : Allowance Input} (carries : CarriesOut presentation organization allowance) :
    TeachesIn presentation organization := ⟨carries.choose⟩

theorem TeachesIn.carriesOut {presentation : Presentation limits tasks content} {organization : Organization Skill}
    (teaches : TeachesIn presentation organization) :
    CarriesOut presentation organization fun _ _ => none :=
  ⟨Classical.choice teaches, fun _ _ _ _ _ impossible => by cases impossible⟩

/-- With one notation for each kind of value there is no rewriting, so each task is judged on its
own sheet. -/
theorem carriesOut_single [Nonempty Skill] {notations : ∀ kind, Notation limits (content.Value kind)}
    {definite : ∀ kind {value first second}, (notations kind).writes value first →
      (notations kind).writes value second → first = second}
    {sheet : ∀ tag, Worksheet (tasks tag) (content.question tag) (content.answer tag) notations notations}
    {organization : Organization Skill} {allowance : Allowance Input} :
    CarriesOut (Presentation.single notations definite sheet) organization allowance ↔
      ∀ tag, ∃ entry, Performs (sheet tag).representation organization entry ∧
        ∀ input output steps, Takes (sheet tag).representation organization entry input output steps →
          ∀ most ∈ allowance tag input, steps ≤ most := by
  have free {costs : Sigma content.Value → Nat → Prop} (none : ∀ value, costs value 0) :
      ∀ values, Totals costs values 0 := by
    intro values
    induction values with
    | nil => rfl
    | cons value values ih => exact ⟨0, 0, none value, ih, rfl⟩
  constructor
  · rintro ⟨method, within⟩ tag
    refine ⟨method.solve tag, method.solves tag, fun input output steps taken => ?_⟩
    exact within tag input steps ⟨output, 0, steps, 0, free (fun _ => .inl ⟨rfl, rfl⟩) _, taken,
      free (fun _ => .inl ⟨rfl, rfl⟩) _, by simp⟩
  · intro each
    have only {costs : Sigma content.Value → Nat → Prop} (none : ∀ value steps, costs value steps → steps = 0) :
        ∀ values total, Totals costs values total → total = 0 := by
      intro values
      induction values with
      | nil => exact fun _ same => same
      | cons value values ih =>
        rintro _ ⟨first, rest, cost, later, rfl⟩
        rw [none _ _ cost, ih _ later]
    refine ⟨⟨fun tag => (each tag).choose, fun tag => (each tag).choose_spec.1, fun _ _ => Classical.ofNonempty, fun _ _ => Classical.ofNonempty,
      fun _ _ different => (different rfl).elim, fun _ _ different => (different rfl).elim⟩, ?_⟩
    rintro tag input _ ⟨output, before, during, after, arrives, solved, departs, rfl⟩ most allowed
    rw [only (fun _ _ => fun | .inl held => held.2 | .inr ⟨different, _⟩ => (different rfl).elim) _ _ arrives,
      only (fun _ _ => fun | .inl held => held.2 | .inr ⟨different, _⟩ => (different rfl).elim) _ _ departs,
      Nat.zero_add, Nat.add_zero]
    exact (each tag).choose_spec.2 input output during solved most allowed

/-- With one notation for each kind of value, teaching the tasks is enough. -/
theorem teachesIn_single [Nonempty Skill] {notations : ∀ kind, Notation limits (content.Value kind)}
    {definite : ∀ kind {value first second}, (notations kind).writes value first →
      (notations kind).writes value second → first = second}
    {sheet : ∀ tag, Worksheet (tasks tag) (content.question tag) (content.answer tag) notations notations}
    {organization : Organization Skill}
    (teaches : Teaches (fun tag => (sheet tag).representation) organization) :
    TeachesIn (Presentation.single notations definite sheet) organization :=
  CarriesOut.teaches (allowance := fun _ _ => none) (carriesOut_single.mpr fun tag =>
    (teaches tag).imp fun _ performs => ⟨performs, fun _ _ _ _ _ impossible => by cases impossible⟩)

end Family

section Verdict

variable {Tag : Type} {Input Output : Tag → Type}
  {tasks : ∀ tag, Task (Input tag) (Output tag)} {content : Content Input Output}

/-- An amount of effort on each axis: for learning, and for carrying out each problem. -/
structure Budget (Input : Tag → Type) where
  learning : Learning
  allowance : Allowance Input

variable (presentation : Presentation limits tasks content)

/-- The organization teaches the tasks within the budget. -/
def Achieves (organization : Organization Skill) (budget : Budget Input) : Prop :=
  (∃ learning, Prepares organization learning ∧ learning.le budget.learning) ∧
  CarriesOut presentation organization budget.allowance

variable (baselinePresentation : Presentation limits tasks content)

/-- The candidate achieves every budget that the baseline achieves for the same tasks. So it is no
worse at learning, in total or at its hardest skill, and no worse at carrying out any problem.
Each side has its own notations and layouts, so a verdict can favour a notation. It is
only as good as the case for both presentations. If question layouts print
the answers to every task, or notations write them into the questions, a DAG that teaches nothing
dominates. Against a plan with a lower total, cutting skills into tiny pieces can win a tradeoff but not dominance. A baseline that achieves none makes this vacuous. -/
def Dominates (candidate baseline : Organization Skill) : Prop :=
  ∀ budget, Achieves baselinePresentation baseline budget → Achieves presentation candidate budget

/-- Some budget is achieved by the candidate alone, in addition to dominance. -/
def StrictlyDominates (candidate baseline : Organization Skill) : Prop :=
  Dominates presentation baselinePresentation candidate baseline ∧
  ¬ Dominates baselinePresentation presentation baseline candidate

/-- Both teach the tasks and neither dominates, so each is better at something. -/
def TradesOff (first second : Organization Skill) : Prop :=
  (∃ budget, Achieves presentation first budget) ∧ (∃ budget, Achieves baselinePresentation second budget) ∧
  ¬ Dominates presentation baselinePresentation first second ∧
  ¬ Dominates baselinePresentation presentation second first

/-- The verdict on all large enough problems. Both teach the tasks, there are infinitely many problems,
and for any lead the candidate saves at least that many steps on all but finitely many of them. A
constant saving is a win on those problems too, but it need not repay harder learning. -/
def Outpaces (candidate baseline : Organization Skill) : Prop :=
  TeachesIn presentation candidate ∧ TeachesIn baselinePresentation baseline ∧
  (∀ few : List (Sigma Input), ∃ problem, problem ∉ few) ∧
  ∀ lead, ∃ few : List (Sigma Input), ∀ allowance, CarriesOut baselinePresentation baseline allowance →
    ∃ saved, CarriesOut presentation candidate saved ∧
      ∀ tag input, ⟨tag, input⟩ ∉ few → ∀ most ∈ allowance tag input,
        ∃ fewer ∈ saved tag input, fewer + lead ≤ most

variable {presentation baselinePresentation} {candidate baseline : Organization Skill}

/-- However much a step of learning is worth beside a step of carrying out, the savings on any one of
all but finitely many problems repay any extra learning. -/
theorem Outpaces.repays (outpaces : Outpaces presentation baselinePresentation candidate baseline)
    (candidateLearning baselineLearning worth : Nat) :
    ∃ few : List (Sigma Input), ∀ allowance, CarriesOut baselinePresentation baseline allowance →
      ∃ saved, CarriesOut presentation candidate saved ∧
        ∀ tag input, ⟨tag, input⟩ ∉ few → ∀ most ∈ allowance tag input, ∃ fewer ∈ saved tag input,
          worth * candidateLearning + fewer < worth * baselineLearning + most := by
  obtain ⟨few, saves⟩ := outpaces.2.2.2 (worth * candidateLearning + 1)
  refine ⟨few, fun allowance carries => (saves allowance carries).imp fun saved held => ⟨held.1, ?_⟩⟩
  intro tag input large most allowed
  obtain ⟨fewer, kept, less⟩ := held.2 tag input large most allowed
  exact ⟨fewer, kept, by omega⟩

end Verdict

section Least

variable {organization : Organization Skill}

/-- The total effort and greatest single effort that no way of learning the organization improves on. -/
def Least (organization : Organization Skill) (learning : Learning) : Prop :=
  Prepares organization learning ∧ ∀ other, Prepares organization other → learning.le other

/-- Lower efforts at every vertex lower both the total and the greatest. -/
theorem learning_le {effort other : Skill → Nat}
    (below : ∀ term ∈ organization.vertices, effort term ≤ other term) :
    (organization.learning effort).le (organization.learning other) := by
  unfold Organization.learning
  revert below
  induction organization.vertices with
  | nil => exact fun _ => Learning.le_refl _
  | cons term terms ih =>
    intro below
    have first := below term List.mem_cons_self
    obtain ⟨total, hardest⟩ := ih fun later member => below later (List.mem_cons_of_mem _ member)
    simp only [Learning.le, List.map_cons, List.sum_cons, List.foldr_cons] at total hardest ⊢
    omega

private theorem exists_least_effort {accepts : Nat → Prop} (bound : Nat) (accepted : accepts bound) :
    ∃ least, accepts least ∧ ∀ other, accepts other → least ≤ other := by
  classical
  induction bound using Nat.strongRecOn with
  | ind bound smaller =>
    by_cases lower : ∃ other, accepts other ∧ other < bound
    · obtain ⟨other, valid, below⟩ := lower
      exact smaller other below valid
    · exact ⟨bound, accepted, fun other valid => Nat.le_of_not_lt fun below => lower ⟨other, valid, below⟩⟩

/-- Skills are learned at independent efforts, so an organization that can be learned has
one least effort. Its total and its greatest single effort are attained together. -/
theorem Prepares.exists_least {learning : Learning} (prepared : Prepares organization learning) :
    ∃ least, Least organization least := by
  classical
  obtain ⟨effort, learned, _⟩ := prepared
  let least (term : Skill) : Nat :=
    if member : term ∈ organization.vertices then
      (exists_least_effort (effort term) (learned term member)).choose else 0
  have spec (term : Skill) (member : term ∈ organization.vertices) :
      Skills.LearnsAt (organization.ancestors term) term (least term) ∧
        ∀ other, Skills.LearnsAt (organization.ancestors term) term other → least term ≤ other := by
    simpa only [least, dite_eq_left member] using
      (exists_least_effort (effort term) (learned term member)).choose_spec
  refine ⟨_, ⟨least, fun term member => (spec term member).1, rfl⟩, ?_⟩
  rintro _ ⟨other, otherLearned, rfl⟩
  exact learning_le fun term member => (spec term member).2 _ (otherLearned term member)

variable {Tag : Type} {Input Output : Tag → Type}
  {tasks : ∀ tag, Task (Input tag) (Output tag)} {content : Content Input Output}
  {presentation baselinePresentation : Presentation limits tasks content}
  {candidate baseline : Organization Skill} {candidateLearning baselineLearning : Learning}

/-- Dominance compares the least efforts of learning and, on each problem, the steps of carrying out. -/
theorem dominates_iff
    (candidateLeast : Least candidate candidateLearning) (baselineLeast : Least baseline baselineLearning)
    (baselineTeaches : TeachesIn baselinePresentation baseline) :
    Dominates presentation baselinePresentation candidate baseline ↔
      candidateLearning.le baselineLearning ∧ ∀ allowance,
        CarriesOut baselinePresentation baseline allowance → CarriesOut presentation candidate allowance := by
  constructor
  · intro dominates
    have achieved {allowance} (carries : CarriesOut baselinePresentation baseline allowance) :=
      dominates ⟨baselineLearning, allowance⟩ ⟨⟨_, baselineLeast.1, Learning.le_refl _⟩, carries⟩
    obtain ⟨⟨_, prepared, within⟩, _⟩ := achieved baselineTeaches.carriesOut
    exact ⟨Learning.le_trans (candidateLeast.2 _ prepared) within, fun _ carries => (achieved carries).2⟩
  · rintro ⟨lower, preserves⟩ budget ⟨⟨_, prepared, within⟩, carries⟩
    exact ⟨⟨_, candidateLeast.1, Learning.le_trans lower (Learning.le_trans (baselineLeast.2 _ prepared) within)⟩,
      preserves _ carries⟩

/-- An organization with a better total and another with a gentler hardest skill trade off. -/
theorem tradesOff_of_learning
    (candidateLeast : Least candidate candidateLearning) (baselineLeast : Least baseline baselineLearning)
    (candidateTeaches : TeachesIn presentation candidate) (baselineTeaches : TeachesIn baselinePresentation baseline)
    (total : candidateLearning.total < baselineLearning.total)
    (hardest : baselineLearning.hardest < candidateLearning.hardest) :
    TradesOff presentation baselinePresentation candidate baseline := by
  refine ⟨⟨⟨_, _⟩, ⟨_, candidateLeast.1, Learning.le_refl _⟩, candidateTeaches.carriesOut⟩,
    ⟨⟨_, _⟩, ⟨_, baselineLeast.1, Learning.le_refl _⟩, baselineTeaches.carriesOut⟩, ?_, ?_⟩
  · intro dominates
    exact Nat.not_le_of_lt hardest ((dominates_iff candidateLeast baselineLeast baselineTeaches).mp dominates).1.2
  · intro dominates
    exact Nat.not_le_of_lt total ((dominates_iff baselineLeast candidateLeast candidateTeaches).mp dominates).1.1

end Least

section Shape

/-- The skills can be mastered one after another in a chain of this many prerequisites. -/
inductive Chain (organization : Organization Skill) : Skill → Nat → Prop where
  | single {term} (known : term ∈ organization.vertices) : Chain organization term 1
  | step {first second length} (chain : Chain organization first length)
      (before : organization.before first second) : Chain organization second (length + 1)

/-- The number of skills on a longest chain of prerequisites. This and the number of skills are
shown beside the two axes and decide nothing. Cutting a skill into tiny pieces shows up here. -/
def HasDepth (organization : Organization Skill) (depth : Nat) : Prop :=
  (depth = 0 ∨ ∃ term, Chain organization term depth) ∧ ∀ term length, Chain organization term length → length ≤ depth

end Shape

end Ink.DAG
