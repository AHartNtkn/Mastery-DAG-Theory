import InkStudyWork
import InkWorksheet

/-! Comparison of finite prerequisite organizations for the Ink controller by the
total effort of learning every skill and the greatest effort of learning one. -/

set_option autoImplicit false

namespace Ink.Control.DAG

open SkillModel Contracts Study

variable {limits : Limits}

/-- An organization is a finite strict prerequisite order on skills. A skill is
learned once all its strict ancestors are mastered. -/
abbrev Organization (limits : Limits) := MasteryDAG (Term limits)

/-- The memory of a learner who has mastered every vertex and starts work from `entry`. -/
def Organization.memory (organization : Organization limits) (entry : Term limits) : Memory limits :=
  ⟨organization.vertices, some entry⟩

open Classical in
/-- The study memory of a vertex contains its strict ancestors. -/
noncomputable def Organization.ancestors (organization : Organization limits) (term : Term limits) :
    Memory limits :=
  ⟨organization.vertices.filter (fun prior => decide (organization.before prior term)), none⟩

/-- A term belongs to a study memory precisely when it is a strict ancestor. -/
@[simp] theorem Organization.mem_ancestors (organization : Organization limits) (prior term : Term limits) :
    prior ∈ (organization.ancestors term).procedures ↔ organization.before prior term := by
  classical
  simp only [Organization.ancestors, List.mem_filter, decide_eq_true_eq]
  exact ⟨And.right, fun before => ⟨(organization.ends prior term before).1, before⟩⟩

/-- The cost of an organization whose vertices take the given efforts to learn. Each skill is
charged with only its ancestors mastered, because the order promises nothing else. When one of two
unordered skills would help with the other, an edge between them says so and earns the saving.
Its investment is the total effort, and its peak is the greatest effort of a
single skill. -/
def preparationCharge (organization : Organization limits) (effort : Term limits → Nat) : SkillCost :=
  organization.vertices.foldr
    (fun term total => (SkillCost.studyCharge ⟨effort term, effort term, 0⟩).add total) SkillCost.zero

/-- Every vertex can be learned from its strict ancestors at the effort charged for
it, and the finished repertoire fits the address capacity. -/
def Prepares (prices : Weights) (capacity : Nat) (organization : Organization limits)
    (preparation : SkillCost) : Prop :=
  Fits capacity ⟨organization.vertices, none⟩ ∧
  ∃ effort : Term limits → Nat,
    (∀ term ∈ organization.vertices, LearnsAt prices (organization.ancestors term) term (effort term)) ∧
    preparation = preparationCharge organization effort

section Benefit

open Classical in
/-- The ancestors of `second` apart from `first`. -/
noncomputable def Organization.otherAncestors (organization : Organization limits)
    (first second : Term limits) : Memory limits :=
  ⟨(organization.ancestors second).procedures.filter (fun prior => decide (prior ≠ first)), none⟩

@[simp] theorem Organization.mem_otherAncestors (organization : Organization limits)
    (first second prior : Term limits) :
    prior ∈ (organization.otherAncestors first second).procedures ↔
      organization.before prior second ∧ prior ≠ first := by
  classical
  simp only [Organization.otherAncestors, List.mem_filter, decide_eq_true_eq, Organization.mem_ancestors]

/-- For a learner who has mastered `others`, mastering `first` as well makes `second` take less
effort than every way of learning it without `first`. It holds in particular when `second`
cannot be learned at all without `first`, as when it calls it. -/
def Eases (prices : Weights) (others : Memory limits) (first second : Term limits) : Prop :=
  ∃ effort, LearnsAt prices (install others first) second effort ∧
    ∀ other, LearnsAt prices others second other → effort < other

/-- Mastering `first` can reduce the effort of learning `second`. This relates the two skills
alone, so it mentions no organization, and it asks only that `first` help some learner. Two
prerequisites that teach the same thing are both beneficial. Whether an organization needs both
is the separate question of whether dropping one costs effort. The author supplies the proof. -/
def Beneficial (prices : Weights) (first second : Term limits) : Prop :=
  ∃ others, Eases prices others first second

/-- Whether a prerequisite can help does not depend on how work and decisions are priced. -/
theorem Eases.at_prices {prices : Weights} {known : Memory limits} {first second : Term limits}
    (eases : Eases prices known first second) (others : Weights) : Eases others known first second := by
  obtain ⟨_, learns, cheaper⟩ := eases
  obtain ⟨learned, _, derives, rfl⟩ := learnsAt_iff.mp learns
  obtain ⟨_, repriced⟩ := derives.reprice others
  refine ⟨_, learnsAt_iff.mpr ⟨learned, _, repriced, rfl⟩, ?_⟩
  intro other without
  obtain ⟨otherLearned, _, otherDerives, rfl⟩ := learnsAt_iff.mp without
  obtain ⟨_, original⟩ := otherDerives.reprice prices
  have less := cheaper _ (learnsAt_iff.mpr ⟨otherLearned, _, original, rfl⟩)
  exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left
    (Nat.lt_of_mul_lt_mul_left (Nat.lt_of_add_lt_add_left less)) others.positive.2.1) _

theorem Beneficial.at_prices {prices : Weights} {first second : Term limits}
    (beneficial : Beneficial prices first second) (others : Weights) : Beneficial others first second :=
  beneficial.imp fun _ eases => eases.at_prices others

/-- Every direct prerequisite is there because it can help the skill it leads to. A proof at one
choice of prices holds at all of them. -/
def Justified (prices : Weights) (organization : Organization limits) : Prop :=
  ∀ first second, Cover organization first second → Beneficial prices first second

end Benefit

section Family

variable {Tag : Type} {Input Output : Tag → Type}
  {tasks : ∀ tag, Task (Input tag) (Output tag)}
  (representations : ∀ tag, Representation (tasks tag) (Board limits) (Board limits))

/-- The performance a task demands of a mastered skill, such as a limit on time. It comes
with the tasks and applies alike to every organization meant to teach them. -/
abbrev Standard (Input : Tag → Type) := ∀ tag, Input tag → Trace → Prop

/-- An organization teaches the tasks when each is performed by one of its skills. The
learner starts from that skill with the whole repertoire mastered. On every valid display
the work must finish, and every submission must be correct and meet the standard. A tag
names a task the learner is told to do. Telling several kinds of problem apart is part of
the skill only when they form one task. -/
def Teaches (standard : Standard Input) (organization : Organization limits) : Prop :=
  ∀ tag, ∃ entry ∈ organization.vertices, ∀ display : (representations tag).ValidDisplay,
    Finishes (organization.memory entry) (State.start entry display.val) ∧
    ∀ trace output, Submitted (organization.memory entry) display.val trace output →
      (representations tag).concreteTask.accepts display ((representations tag).abstractOutput output) ∧
      standard tag ((representations tag).abstractInput display) trace

end Family

section Verdict

variable {Tag : Type} {Input Output : Tag → Type}
  {tasks : ∀ tag, Task (Input tag) (Output tag)} {content : Content Input Output}
  (presentation : Presentation limits tasks content)

/-- An organization teaches the tasks as it presents them, along with rewriting between the
notations it uses. The tasks set no standard for rewriting, because which notations are used
is the organization's own choice. -/
def TeachesIn (standard : Standard Input) (organization : Organization limits) : Prop :=
  Teaches presentation.representations standard organization ∧
  ∀ kind other different,
    Teaches (fun _ : Unit => (presentation.fromHome kind other different).representation)
      (fun _ _ _ => True) organization ∧
    Teaches (fun _ : Unit => (presentation.toHome kind other different).representation)
      (fun _ _ _ => True) organization

/-- With one notation for each kind of value, teaching the tasks is enough. -/
theorem teachesIn_single {notations : ∀ kind, Notation limits (content.Value kind)}
    {definite : ∀ kind {value first second}, (notations kind).writes value first →
      (notations kind).writes value second → first = second}
    {sheet : ∀ tag, Worksheet (tasks tag) (content.question tag) (content.answer tag) notations notations}
    {standard : Standard Input} {organization : Organization limits}
    (teaches : Teaches (fun tag => (sheet tag).representation) standard organization) :
    TeachesIn (Presentation.single notations definite sheet) standard organization :=
  ⟨teaches, fun _ _ different => (different rfl).elim⟩

/-- The organization teaches the tasks within a budget for total effort and for the
effort of any one skill. -/
def Achieves (standard : Standard Input) (prices : Weights) (capacity : Nat)
    (organization : Organization limits) (budget : SkillCost) : Prop :=
  TeachesIn presentation standard organization ∧
  ∃ preparation, Prepares prices capacity organization preparation ∧ SkillCost.le preparation budget

variable (baselinePresentation : Presentation limits tasks content)

/-- The candidate achieves every budget that the baseline achieves for the same tasks and
standard. Each side has its own notations and layouts, so a verdict can favour a notation. It is
only as good as the case for the two question layouts, since a sheet that prints the answers
would let a DAG that teaches nothing dominate. A baseline that achieves none makes this vacuous. -/
def DominatesAt (standard : Standard Input) (prices : Weights) (capacity : Nat)
    (candidate baseline : Organization limits) : Prop :=
  ∀ budget, Achieves baselinePresentation standard prices capacity baseline budget →
    Achieves presentation standard prices capacity candidate budget

/-- Some budget is achieved by the candidate alone, in addition to dominance. -/
def StrictlyDominatesAt (standard : Standard Input) (prices : Weights) (capacity : Nat)
    (candidate baseline : Organization limits) : Prop :=
  DominatesAt presentation baselinePresentation standard prices capacity candidate baseline ∧
  ¬ DominatesAt baselinePresentation presentation standard prices capacity baseline candidate

/-- Robust dominance means dominance at every common price. -/
def Dominates (standard : Standard Input) (capacity : Nat) (candidate baseline : Organization limits) : Prop :=
  ∀ prices, DominatesAt presentation baselinePresentation standard prices capacity candidate baseline

/-- Robust strict dominance requires robust dominance with a gain at some common price. -/
def StrictlyDominates (standard : Standard Input) (capacity : Nat)
    (candidate baseline : Organization limits) : Prop :=
  Dominates presentation baselinePresentation standard capacity candidate baseline ∧
  ∃ prices, StrictlyDominatesAt presentation baselinePresentation standard prices capacity
    candidate baseline

end Verdict

section Least

variable {prices : Weights} {capacity : Nat} {organization : Organization limits}

/-- The total effort and greatest single effort that no preparation of the organization improves on. -/
def Least (prices : Weights) (capacity : Nat) (organization : Organization limits) (cost : SkillCost) : Prop :=
  Prepares prices capacity organization cost ∧
  ∀ other, Prepares prices capacity organization other → SkillCost.le cost other

/-- Lower efforts at every vertex lower both the total and the greatest. -/
theorem preparationCharge_le {effort other : Term limits → Nat}
    (below : ∀ term ∈ organization.vertices, effort term ≤ other term) :
    SkillCost.le (preparationCharge organization effort) (preparationCharge organization other) := by
  unfold preparationCharge
  revert below
  induction organization.vertices with
  | nil => exact fun _ => SkillCost.orderedCost.le_refl _
  | cons term terms ih =>
    intro below
    have first := below term List.mem_cons_self
    exact SkillCost.orderedCost.add_le_add ⟨first, first, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩
      (ih fun later member => below later (List.mem_cons_of_mem _ member))

private theorem exists_least_effort {accepts : Nat → Prop} (bound : Nat) (accepted : accepts bound) :
    ∃ least, accepts least ∧ ∀ other, accepts other → least ≤ other := by
  classical
  induction bound using Nat.strongRecOn with
  | ind bound smaller =>
    by_cases lower : ∃ other, accepts other ∧ other < bound
    · obtain ⟨other, valid, below⟩ := lower
      exact smaller other below valid
    · exact ⟨bound, accepted, fun other valid => Nat.le_of_not_lt fun below => lower ⟨other, valid, below⟩⟩

/-- Skills are learned at independent efforts, so an organization that can be prepared has
one least cost. Its total effort and its greatest single effort are attained together. -/
theorem Prepares.exists_least {preparation : SkillCost}
    (prepared : Prepares prices capacity organization preparation) :
    ∃ cost, Least prices capacity organization cost := by
  classical
  obtain ⟨fits, effort, learned, _⟩ := prepared
  let least (term : Term limits) : Nat :=
    if member : term ∈ organization.vertices then
      (exists_least_effort (effort term) (learned term member)).choose else 0
  have spec (term : Term limits) (member : term ∈ organization.vertices) :
      LearnsAt prices (organization.ancestors term) term (least term) ∧
        ∀ other, LearnsAt prices (organization.ancestors term) term other → least term ≤ other := by
    simpa only [least, dite_eq_left member] using
      (exists_least_effort (effort term) (learned term member)).choose_spec
  refine ⟨_, ⟨fits, least, fun term member => (spec term member).1, rfl⟩, ?_⟩
  rintro _ ⟨_, other, otherLearned, rfl⟩
  exact preparationCharge_le fun term member => (spec term member).2 _ (otherLearned term member)

variable {Tag : Type} {Input Output : Tag → Type}
  {tasks : ∀ tag, Task (Input tag) (Output tag)} {content : Content Input Output}
  {presentation baselinePresentation : Presentation limits tasks content}
  {standard : Standard Input} {candidate baseline : Organization limits}
  {candidateCost baselineCost : SkillCost}

/-- Between organizations that teach the tasks, dominance compares the two least costs. -/
theorem dominatesAt_iff_least
    (candidateTeaches : TeachesIn presentation standard candidate)
    (baselineTeaches : TeachesIn baselinePresentation standard baseline)
    (candidateLeast : Least prices capacity candidate candidateCost)
    (baselineLeast : Least prices capacity baseline baselineCost) :
    DominatesAt presentation baselinePresentation standard prices capacity candidate baseline ↔
      candidateCost.investment ≤ baselineCost.investment ∧ candidateCost.peak ≤ baselineCost.peak := by
  have unassessed {organization : Organization limits} {cost : SkillCost}
      (prepared : Prepares prices capacity organization cost) :
      cost.time = 0 ∧ cost.live = 0 ∧ cost.marks = 0 := by
    obtain ⟨_, effort, _, rfl⟩ := prepared
    unfold preparationCharge
    induction organization.vertices with
    | nil => exact ⟨rfl, rfl, rfl⟩
    | cons term terms ih =>
      obtain ⟨time, live, marks⟩ := ih
      exact ⟨(Nat.zero_add _).trans time, (Nat.zero_max _).trans live, (Nat.zero_add _).trans marks⟩
  constructor
  · intro dominates
    obtain ⟨_, preparation, prepared, within⟩ := dominates baselineCost
      ⟨baselineTeaches, _, baselineLeast.1, SkillCost.orderedCost.le_refl _⟩
    have below := SkillCost.orderedCost.le_trans (candidateLeast.2 _ prepared) within
    exact ⟨below.1, below.2.1⟩
  · rintro ⟨total, greatest⟩ budget ⟨_, preparation, prepared, within⟩
    obtain ⟨time, live, marks⟩ := unassessed candidateLeast.1
    refine ⟨candidateTeaches, _, candidateLeast.1, SkillCost.orderedCost.le_trans
      ⟨total, greatest, ?_, ?_, ?_⟩ (SkillCost.orderedCost.le_trans (baselineLeast.2 _ prepared) within)⟩
    · exact time ▸ Nat.zero_le _
    · exact live ▸ Nat.zero_le _
    · exact marks ▸ Nat.zero_le _

/-- Neither organization is better outright. The first takes less total effort, and the
second asks for less effort at its hardest skill. -/
def TradesOff (prices : Weights) (capacity : Nat) (lighter gentler : Organization limits) : Prop :=
  ∃ lighterCost gentlerCost,
    Least prices capacity lighter lighterCost ∧ Least prices capacity gentler gentlerCost ∧
    lighterCost.investment < gentlerCost.investment ∧ gentlerCost.peak < lighterCost.peak

/-- A tradeoff leaves both directions of dominance false. -/
theorem TradesOff.not_dominates (trade : TradesOff prices capacity candidate baseline)
    (candidateTeaches : TeachesIn presentation standard candidate)
    (baselineTeaches : TeachesIn baselinePresentation standard baseline) :
    ¬ DominatesAt presentation baselinePresentation standard prices capacity candidate baseline ∧
    ¬ DominatesAt baselinePresentation presentation standard prices capacity baseline candidate := by
  obtain ⟨_, _, candidateLeast, baselineLeast, total, greatest⟩ := trade
  constructor
  · intro dominates
    exact Nat.not_le_of_lt greatest
      ((dominatesAt_iff_least candidateTeaches baselineTeaches candidateLeast baselineLeast).mp dominates).2
  · intro dominates
    exact Nat.not_le_of_lt total
      ((dominatesAt_iff_least baselineTeaches candidateTeaches baselineLeast candidateLeast).mp dominates).1

end Least

end Ink.Control.DAG
