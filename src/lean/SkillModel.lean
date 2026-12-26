import Order
import Comparison
import TaskContract

/-! Instrumented computations, acquisition in finite prerequisite orders, and task ports. -/

namespace SkillModel

open Order Contracts

/-- An interval's ticks, direct binding, shared slots, and private activation frames. -/
structure Moment (Key : Type) where
  ticks : Nat
  direct : Option Key
  shared : Nat
  attention : List (List Key)

/-- The successive intervals of an execution or a written outline. -/
abbrev Trace (Key : Type) := List (Moment Key)

/-- Keep the caller's slots and private frame live throughout the child trace. -/
def suspend {Key : Type} (slots : Nat) (keys : List Key) (trace : Trace Key) : Trace Key :=
  trace.map fun moment =>
    { moment with shared := slots + moment.shared, attention := keys :: moment.attention }

/-- A program's static accounting, token spelling, and successful executions. -/
structure Computation (Display Program Key Token : Type) where
  outline : Program → Trace Key
  spelling : Program → List Token
  run : Program → Display → Display → Trace Key → Prop

variable {Display Program Key Token : Type}

/-- Execution is deterministic and outlined, with transferable, paid direct bindings. -/
structure Lawful (computation : Computation Display Program Key Token) : Prop where
  unique : ∀ program input output trace otherOutput otherTrace,
    computation.run program input output trace →
    computation.run program input otherOutput otherTrace →
    output = otherOutput ∧ trace = otherTrace
  accounted : ∀ program input output trace, computation.run program input output trace →
    ∀ moment ∈ trace, moment ∈ computation.outline program
  containment : ∀ source target prefixTokens suffixTokens,
    computation.spelling target = prefixTokens ++ computation.spelling source ++ suffixTokens →
    ∀ moment ∈ computation.outline source, ∀ key, moment.direct = some key →
      ∃ outerMoment ∈ computation.outline target, outerMoment.direct = some key
  positive_ticks : ∀ program moment, moment ∈ computation.outline program →
    moment.direct.isSome → moment.ticks > 0

/-- Positive prices for physical work, bindings, holdings, and cue rivals. -/
structure Weights where
  tick : Nat
  bind : Nat
  slot : Nat
  focus : Nat
  rival : Nat
  positive : tick > 0 ∧ bind > 0 ∧ slot > 0 ∧ focus > 0 ∧ rival > 0

/-- Work, simultaneous live load, and cue fan for one activity. -/
structure Effort where
  work : Nat
  live : Nat
  fan : Nat

/-- Cumulative study investment and peak, and assessment work, load, and fan. -/
structure SkillCost where
  investment : Nat
  peak : Nat
  work : Nat
  live : Nat
  fan : Nat

namespace SkillCost

/-- The charge for an empty sequence. -/
def zero : SkillCost := ⟨0, 0, 0, 0, 0⟩

/-- Work and fan accumulate, while concurrent load takes the larger peak. -/
def add (first second : SkillCost) : SkillCost :=
  ⟨first.investment + second.investment, max first.peak second.peak,
    first.work + second.work, max first.live second.live, first.fan + second.fan⟩

/-- Every coordinate of the first charge fits the corresponding bound. -/
def le (first second : SkillCost) : Prop :=
  first.investment ≤ second.investment ∧ first.peak ≤ second.peak ∧
    first.work ≤ second.work ∧ first.live ≤ second.live ∧ first.fan ≤ second.fan

/-- Study contributes investment and study peak. -/
def studyCharge (effort : Effort) : SkillCost := ⟨effort.work, effort.live, 0, 0, 0⟩

/-- Assessment contributes work, live load, and fan. -/
def assessCharge (effort : Effort) : SkillCost := ⟨0, 0, effort.work, effort.live, effort.fan⟩

/-- The additive and peak coordinates form a coordinatewise ordered cost. -/
def orderedCost : OrderedCost SkillCost where
  zero := zero
  add := add
  zero_add := by rintro ⟨_, _, _, _, _⟩; simp [zero, add]
  add_zero := by rintro ⟨_, _, _, _, _⟩; simp [zero, add]
  add_assoc := by intros; simp [add, Nat.add_assoc, Nat.max_assoc]
  le := le
  le_refl := by intro; simp [le]
  le_trans := by
    rintro _ _ _ ⟨_, _, _, _, _⟩ ⟨_, _, _, _, _⟩
    exact ⟨Nat.le_trans ‹_› ‹_›, Nat.le_trans ‹_› ‹_›, Nat.le_trans ‹_› ‹_›,
      Nat.le_trans ‹_› ‹_›, Nat.le_trans ‹_› ‹_›⟩
  add_le_add := by
    rintro _ _ _ _ ⟨_, _, _, _, _⟩ ⟨_, _, _, _, _⟩
    dsimp [le, add]
    exact ⟨Nat.add_le_add ‹_› ‹_›, by omega, Nat.add_le_add ‹_› ‹_›,
      by omega, Nat.add_le_add ‹_› ‹_›⟩
  zero_le := by intro; simp [le, zero]

/-- A lesson cap bounds the study peak coordinate. -/
def peakBound : PeakBound orderedCost Nat where
  fits charge bound := charge.peak ≤ bound
  fits_le smaller within := Nat.le_trans smaller.2.1 within

end SkillCost

/-- The set of currently mastered programs. -/
abbrev MasteryState (Program : Type) := Program → Prop

variable (computation : Computation Display Program Key Token) (weights : Weights)

/-- A key is automatic when a mastered outline contains it as a direct binding. -/
def easy (mastered : MasteryState Program) (key : Key) : Prop :=
  ∃ program, mastered program ∧ ∃ moment ∈ computation.outline program, moment.direct = some key

open Classical in
/-- A cold key requires one deliberate binding. -/
noncomputable def cold (mastered : MasteryState Program) (key : Key) : Nat :=
  if easy computation mastered key then 0 else 1

private noncomputable def momentWork (mastered : MasteryState Program) (moment : Moment Key) : Nat :=
  weights.tick * moment.ticks + weights.bind * (moment.direct.map (cold computation mastered)).getD 0

open Classical in
private noncomputable def momentLive (mastered : MasteryState Program) (moment : Moment Key) : Nat :=
  weights.slot * moment.shared + weights.focus *
    (moment.attention.map fun frame => (frame.eraseDups.map (cold computation mastered)).sum).sum

/-- Sum interval work and take the largest simultaneous load, deduplicating within each frame. -/
noncomputable def measure (mastered : MasteryState Program) (trace : Trace Key) : Effort :=
  ⟨(trace.map (momentWork computation weights mastered)).sum,
    trace.foldr (fun moment peak => max (momentLive computation weights mastered moment) peak) 0, 0⟩

/-- A fluent program is a nonempty whole spelling within a mastered program. -/
def fluent (mastered : MasteryState Program) (program : Program) : Prop :=
  computation.spelling program ≠ [] ∧ ∃ carrier, mastered carrier ∧
    ∃ prefixTokens suffixTokens,
      computation.spelling carrier = prefixTokens ++ computation.spelling program ++ suffixTokens

/-- Growing mastery preserves fluent programs. -/
theorem fluent_mono {earlier later : MasteryState Program} {program : Program}
    (grows : ∀ candidate, earlier candidate → later candidate) (known : fluent computation earlier program) :
    fluent computation later program := by
  obtain ⟨nonempty, carrier, mastered, fragment⟩ := known
  exact ⟨nonempty, carrier, grows carrier mastered, fragment⟩

/-- A nonempty fragment of a fluent program is fluent. -/
theorem fluent_trans {mastered : MasteryState Program} {inner outer : Program}
    {prefixTokens suffixTokens : List Token} (nonempty : computation.spelling inner ≠ [])
    (fragment : computation.spelling outer = prefixTokens ++ computation.spelling inner ++ suffixTokens)
    (known : fluent computation mastered outer) :
    fluent computation mastered inner := by
  obtain ⟨_, carrier, learned, outerPrefix, outerSuffix, spelling⟩ := known
  refine ⟨nonempty, carrier, learned, outerPrefix ++ prefixTokens, suffixTokens ++ outerSuffix, ?_⟩
  simp [spelling, fragment, List.append_assoc]

open Classical in
/-- Assessment counts each other fluent menu entry once, before checking applicability. -/
noncomputable def assessCost (menu : List Program) (mastered : MasteryState Program)
    (program : Program) (trace : Trace Key) : Effort :=
  let rivals := menu.eraseDups.filter fun rival => decide (rival ≠ program ∧ fluent computation mastered rival)
  { measure computation weights mastered trace with fan := weights.rival * rivals.length }

/-- Growing mastery preserves automatic bindings. -/
theorem easy_mono {earlier later : MasteryState Program} {key : Key}
    (grows : ∀ program, earlier program → later program) (known : easy computation earlier key) :
    easy computation later key := by
  obtain ⟨program, mastered, evidence⟩ := known
  exact ⟨program, grows program mastered, evidence⟩

private theorem sum_map_mono {Item : Type} (items : List Item) {lower upper : Item → Nat}
    (below : ∀ item, lower item ≤ upper item) :
    (items.map lower).sum ≤ (items.map upper).sum := by
  induction items with
  | nil => simp
  | cons item rest ih => simpa using Nat.add_le_add (below item) ih

/-- Growing mastery cannot increase work or live load on a fixed trace. -/
theorem measure_antitone {earlier later : MasteryState Program}
    (grows : ∀ program, earlier program → later program) (trace : Trace Key) :
    (measure computation weights later trace).work ≤ (measure computation weights earlier trace).work ∧
    (measure computation weights later trace).live ≤ (measure computation weights earlier trace).live := by
  classical
  have coldBelow key : cold computation later key ≤ cold computation earlier key := by
    by_cases known : easy computation earlier key
    · simp [cold, known, easy_mono computation grows known]
    · simp [cold, known]; split <;> omega
  have workBelow (moment : Moment Key) :
      momentWork computation weights later moment ≤ momentWork computation weights earlier moment := by
    unfold momentWork
    apply Nat.add_le_add_left
    apply Nat.mul_le_mul_left
    cases direct : moment.direct with
    | none => simp
    | some key => simpa using coldBelow key
  have liveBelow (moment : Moment Key) :
      momentLive computation weights later moment ≤ momentLive computation weights earlier moment := by
    unfold momentLive
    apply Nat.add_le_add_left
    apply Nat.mul_le_mul_left
    exact sum_map_mono _ (fun frame => sum_map_mono frame.eraseDups coldBelow)
  refine ⟨sum_map_mono trace workBelow, ?_⟩
  induction trace with
  | nil => simp [measure]
  | cons moment rest ih =>
    have below := liveBelow moment
    simp only [measure, List.foldr_cons] at ih ⊢
    omega

/-- Lawful containment makes every direct key of a fluent fragment automatic. -/
theorem fluent_implies_easy (law : Lawful computation) {mastered : MasteryState Program}
    {program : Program} {moment : Moment Key} {key : Key}
    (known : fluent computation mastered program) (member : moment ∈ computation.outline program)
    (direct : moment.direct = some key) : easy computation mastered key := by
  obtain ⟨_, carrier, learned, prefixTokens, suffixTokens, spelling⟩ := known
  exact ⟨carrier, learned, law.containment program carrier prefixTokens suffixTokens spelling moment member key direct⟩

private theorem live_le_iff (mastered : MasteryState Program) (trace : Trace Key) (bound : Nat) :
    (measure computation weights mastered trace).live ≤ bound ↔
      ∀ moment ∈ trace, momentLive computation weights mastered moment ≤ bound := by
  induction trace with
  | nil => simp [measure]
  | cons moment rest ih =>
    simp only [measure, List.foldr_cons, Nat.max_le, List.mem_cons, forall_eq_or_imp] at ih ⊢
    rw [ih]

/-- Every successful run fits within the written outline's live load. -/
theorem execution_live_le_outline_live (law : Lawful computation) (mastered : MasteryState Program)
    {program : Program} {input output : Display} {trace : Trace Key}
    (executed : computation.run program input output trace) :
    (measure computation weights mastered trace).live ≤
      (measure computation weights mastered (computation.outline program)).live := by
  apply (live_le_iff computation weights mastered trace _).mpr
  intro moment member
  exact (live_le_iff computation weights mastered _ _).mp (Nat.le_refl _) moment
    (law.accounted program input output trace executed moment member)

private theorem member_le_sum_map {Item : Type} {items : List Item} {item : Item}
    (member : item ∈ items) (value : Item → Nat) : value item ≤ (items.map value).sum := by
  induction items with
  | nil => simp at member
  | cons head tail ih =>
    simp only [List.mem_cons] at member
    rcases member with rfl | member
    · simp
    · have below := ih member
      simp only [List.map_cons, List.sum_cons]
      omega

/-- Any direct key in a lawful outline forces at least one physical tick's work. -/
theorem direct_work_lower_bound (law : Lawful computation) (mastered : MasteryState Program)
    {program : Program} {moment : Moment Key} {key : Key}
    (member : moment ∈ computation.outline program) (direct : moment.direct = some key) :
    weights.tick ≤ (measure computation weights mastered (computation.outline program)).work := by
  have ticks := law.positive_ticks program moment member (by simp [direct])
  calc
    weights.tick = weights.tick * 1 := by simp
    _ ≤ weights.tick * moment.ticks := Nat.mul_le_mul_left _ ticks
    _ ≤ momentWork computation weights mastered moment := Nat.le_add_right _ _
    _ ≤ _ := member_le_sum_map member _

/-- A direct binding incurs positive work even when it is automatic. -/
theorem direct_work_pos (law : Lawful computation) (mastered : MasteryState Program)
    {program : Program} {moment : Moment Key} {key : Key}
    (member : moment ∈ computation.outline program) (direct : moment.direct = some key) :
    0 < (measure computation weights mastered (computation.outline program)).work := by
  exact Nat.lt_of_lt_of_le weights.positive.1
    (direct_work_lower_bound computation weights law mastered member direct)

/-- A finite strict prerequisite order over nonempty programs. -/
structure MasteryDAG (computation : Computation Display Program Key Token) where
  vertices : List Program
  nonempty : ∀ program ∈ vertices, computation.spelling program ≠ []
  before : Program → Program → Prop
  ends : ∀ first second, before first second → first ∈ vertices ∧ second ∈ vertices
  irrefl : ∀ program, ¬ before program program
  trans : ∀ first middle second, before first middle → before middle second → before first second

variable {computation} (dag : MasteryDAG computation)

/-- A mastery ideal contains only vertices and includes all their prerequisites. -/
def Ideal (mastered : MasteryState Program) : Prop :=
  (∀ program, mastered program → program ∈ dag.vertices) ∧
    ∀ first second, dag.before first second → mastered second → mastered first

/-- Every program in an ideal is fluent in that state. -/
theorem ideal_mastered_fluent {mastered : MasteryState Program} {program : Program}
    (ideal : Ideal dag mastered) (known : mastered program) :
    fluent computation mastered program := by
  exact ⟨dag.nonempty program (ideal.1 program known), program, known, [], [], by simp⟩

/-- An unmastered vertex is offered once all its predecessors are mastered. -/
def Front (mastered : MasteryState Program) (program : Program) : Prop :=
  program ∈ dag.vertices ∧ ¬ mastered program ∧ ∀ prior, dag.before prior program → mastered prior

/-- Add a single program to mastery. -/
def gain (mastered : MasteryState Program) (program : Program) : MasteryState Program :=
  fun candidate => mastered candidate ∨ candidate = program

/-- A cover is a strict prerequisite pair without an intervening vertex. -/
def Cover (first second : Program) : Prop :=
  dag.before first second ∧ ¬ ∃ middle, dag.before first middle ∧ dag.before middle second

variable (computation)

/-- Learning a program pays for its entire written outline. -/
noncomputable def study (mastered : MasteryState Program) (program : Program) : Effort :=
  measure computation weights mastered (computation.outline program)

/-- The study load fits the given cap. -/
def Fits (mastered : MasteryState Program) (program : Program) (cap : Nat) : Prop :=
  (study computation weights mastered program).live ≤ cap

variable {computation}

/-- At an enabling cap the target fits with all its predecessors, exceeds the cap when the
cover prerequisite is omitted, and every predecessor fits with its own predecessors. -/
def EnablesPeak (prereq target : Program) : Prop :=
  let prior := fun item => dag.before item target
  Cover dag prereq target ∧
  ∃ cap, Fits computation weights prior target cap ∧
    ¬ Fits computation weights (fun item => prior item ∧ item ≠ prereq) target cap ∧
    ∀ ancestor, dag.before ancestor target →
      Fits computation weights (fun item => dag.before item ancestor) ancestor cap

/-- Mastery obtainable by finitely many additions from the empty state. -/
inductive Attain (step : MasteryState Program → Program → Prop) : MasteryState Program → Prop where
  | start : Attain step (fun _ => False)
  | step {mastered program} : Attain step mastered → step mastered program →
      Attain step (gain mastered program)

private theorem gain_ideal {mastered : MasteryState Program} {program : Program}
    (ideal : Ideal dag mastered) (front : Front dag mastered program) :
    Ideal dag (gain mastered program) := by
  constructor
  · rintro item (known | rfl)
    · exact ideal.1 item known
    · exact front.1
  · rintro first second before (known | rfl)
    · exact Or.inl (ideal.2 first second before known)
    · exact Or.inl (front.2.2 first before)

private theorem maximal_member (items : List Program) (nonempty : items ≠ []) :
    ∃ last ∈ items, ∀ other ∈ items, ¬ dag.before last other := by
  classical
  induction items with
  | nil => exact (nonempty rfl).elim
  | cons head tail ih =>
    by_cases empty : tail = []
    · subst tail
      exact ⟨head, by simp, by simpa using dag.irrefl head⟩
    · obtain ⟨last, member, maximal⟩ := ih empty
      by_cases beforeHead : dag.before last head
      · refine ⟨head, by simp, ?_⟩
        intro other belongs
        rcases List.mem_cons.mp belongs with rfl | inTail
        · exact dag.irrefl _
        · exact fun before => maximal other inTail (dag.trans _ _ _ beforeHead before)
      · refine ⟨last, List.mem_cons_of_mem _ member, ?_⟩
        intro other belongs
        rcases List.mem_cons.mp belongs with rfl | inTail
        · exact beforeHead
        · exact maximal other inTail

private theorem filter_shorter {items : List Program} {item : Program} {keep : Program → Bool}
    (member : item ∈ items) (drops : keep item = false) :
    (items.filter keep).length < items.length := by
  induction items with
  | nil => simp at member
  | cons head tail ih =>
    rcases List.mem_cons.mp member with rfl | inTail
    · simpa [drops] using Nat.lt_succ_of_le (List.length_filter_le keep tail)
    · have shorter := ih inTail
      simp only [List.filter_cons, List.length_cons]
      split <;> (try simp only [List.length_cons]) <;> omega

/-- The attainable mastery states are exactly the ideals of the finite prerequisite order. -/
theorem attain_front_iff_ideal {mastered : MasteryState Program} :
    Attain (Front dag) mastered ↔ Ideal dag mastered := by
  constructor
  · intro attained
    induction attained with
    | start => exact ⟨fun _ impossible => impossible.elim, fun _ _ _ impossible => impossible.elim⟩
    | step _ front ih => exact gain_ideal dag ih front
  · classical
    have enumerate (size : Nat) (items : List Program) (length : items.length = size)
        (state : MasteryState Program) (ideal : Ideal dag state)
        (lists : ∀ item, item ∈ items ↔ state item) : Attain (Front dag) state := by
      induction size using Nat.strongRecOn generalizing items state with
      | ind size ih =>
        by_cases empty : items = []
        · have stateEmpty : state = fun _ => False := by
            funext item
            exact propext (by simpa [empty] using (lists item).symm)
          rw [stateEmpty]
          exact .start
        · obtain ⟨last, member, maximal⟩ := maximal_member dag items empty
          let earlier : MasteryState Program := fun item => state item ∧ item ≠ last
          let remaining := items.filter fun item => decide (item ≠ last)
          have earlierIdeal : Ideal dag earlier :=
            ⟨fun item known => ideal.1 item known.1, fun first second before known =>
              ⟨ideal.2 first second before known.1, fun same =>
                maximal second ((lists second).mpr known.1) (same ▸ before)⟩⟩
          have earlierFront : Front dag earlier last :=
            ⟨ideal.1 last ((lists last).mp member), fun known => known.2 rfl,
              fun prior before => ⟨ideal.2 prior last before ((lists last).mp member),
                fun same => dag.irrefl last (same ▸ before)⟩⟩
          have shorter : remaining.length < size := by
            rw [← length]
            exact filter_shorter member (by simp)
          have reached := ih remaining.length shorter remaining rfl earlier earlierIdeal
            (fun item => by simp [remaining, earlier, lists])
          have restored : gain earlier last = state := by
            funext item
            apply propext
            change (state item ∧ item ≠ last ∨ item = last) ↔ state item
            have learned := (lists last).mp member
            by_cases same : item = last <;> simp_all
          exact restored ▸ Attain.step reached earlierFront
    intro ideal
    let items := dag.vertices.filter fun item => decide (mastered item)
    exact enumerate items.length items rfl mastered ideal
      (fun item => by simp [items, and_iff_right_of_imp (ideal.1 item)])

/-- A frontier lesson that fits with its prerequisites also fits with the current mastery. -/
theorem front_fits_of_prior_fits {mastered : MasteryState Program} {program : Program} {cap : Nat}
    (front : Front dag mastered program)
    (fits : Fits computation weights (fun item => dag.before item program) program cap) :
    Fits computation weights mastered program cap :=
  Nat.le_trans (measure_antitone computation weights front.2.2 _).2 fits

/-- An ideal is reachable under a cap if each lesson fits with its predecessors. -/
theorem attain_fits_of_cone_fits {goal : MasteryState Program} {cap : Nat}
    (ideal : Ideal dag goal)
    (coneFits : ∀ item, goal item →
      Fits computation weights (fun ancestor => dag.before ancestor item) item cap) :
    Attain (fun mastered program => Front dag mastered program ∧
      Fits computation weights mastered program cap) goal := by
  have attained := (attain_front_iff_ideal dag).mpr ideal
  clear ideal
  induction attained with
  | start => exact .start
  | step _ front ih =>
    exact .step (ih (fun item known => coneFits item (.inl known)))
      ⟨front, front_fits_of_prior_fits weights dag front (coneFits _ (.inr rfl))⟩

/-- The same enabling cap reaches both prerequisite states and the state that adds the target. -/
theorem enablesPeak_reachable {prereq target : Program} (enabled : EnablesPeak weights dag prereq target) :
    let prior := fun item => dag.before item target
    let without := fun item => prior item ∧ item ≠ prereq
    ∃ cap, Fits computation weights prior target cap ∧
      ¬ Fits computation weights without target cap ∧
      (∀ ancestor, prior ancestor →
        Fits computation weights (fun item => dag.before item ancestor) ancestor cap) ∧
      let step := fun mastered program => Front dag mastered program ∧ Fits computation weights mastered program cap
      Attain step without ∧ Attain step prior ∧ Attain step (gain prior target) := by
  obtain ⟨cover, cap, targetFits, withoutFails, coneFits⟩ := enabled
  have priorIdeal : Ideal dag (fun item => dag.before item target) :=
    ⟨fun item before => (dag.ends item target before).1,
      fun first second before prior => dag.trans first second target before prior⟩
  have withoutIdeal : Ideal dag (fun item => dag.before item target ∧ item ≠ prereq) := by
    refine ⟨fun item known => priorIdeal.1 item known.1, ?_⟩
    rintro first second before ⟨prior, _⟩
    refine ⟨priorIdeal.2 first second before prior, ?_⟩
    rintro rfl
    exact cover.2 ⟨second, before, prior⟩
  have priorReached := attain_fits_of_cone_fits weights dag priorIdeal coneFits
  have targetFront : Front dag (fun item => dag.before item target) target :=
    ⟨(dag.ends prereq target cover.1).2, dag.irrefl target, fun _ before => before⟩
  exact ⟨cap, targetFits, withoutFails, coneFits,
    attain_fits_of_cone_fits weights dag withoutIdeal (fun item known => coneFits item known.1),
    priorReached, .step priorReached ⟨targetFront, targetFits⟩⟩

variable (computation)

/-- A program returns an accepted readout for every input at this port. -/
def Solves {Input Output : Type} (task : Task Input Output) (port : Port task Display Display)
    (program : Program) : Prop :=
  ∀ input, ∃ output trace, computation.run program (port.display input) output trace ∧
    task.accepts input (port.readout output)

variable {computation}

/-- A frontier study transition gains the lesson and charges its outline effort. -/
def studyStep (mastered : MasteryState Program) (program : Program)
    (nextState : MasteryState Program) (effort : Effort) : Prop :=
  Ideal dag mastered ∧ Front dag mastered program ∧
    nextState = gain mastered program ∧ effort = study computation weights mastered program

variable (computation)

section Ports

variable {Tag Entrant : Type} {Input Output : Tag → Type}
  {tasks : ∀ tag, Task (Input tag) (Output tag)}
  (menu : Tag → List Program) (ports : ∀ tag, Port (tasks tag) Display Display)

/-- An assessment is a licensed execution whose readout is accepted at the given input. -/
def assess (mastered : MasteryState Program) (tag : Tag) (program : Program)
    (input : Input tag) (effort : Effort) : Prop :=
  program ∈ menu tag ∧ fluent computation mastered program ∧
    ∃ output trace, computation.run program ((ports tag).display input) output trace ∧
      (tasks tag).accepts input ((ports tag).readout output) ∧
      effort = assessCost computation weights (menu tag) mastered program trace

open Classical in
/-- License fluent menu programs and read a charge from their successful execution. -/
noncomputable def toInterpreter :
    Interpreter SkillCost ports (MasteryState Program) (fun _ => Program) where
  use mastered tag program := program ∈ menu tag ∧ fluent computation mastered program
  run mastered tag program display :=
    if executed : ∃ output trace, computation.run program display output trace then
      some (executed.choose, SkillCost.assessCharge
        (assessCost computation weights (menu tag) mastered program executed.choose_spec.choose))
    else none

/-- The interpreter returns exactly the result and charge of the unique lawful execution. -/
theorem exact_toInterpreter_run (law : Lawful computation) {mastered : MasteryState Program}
    {tag : Tag} {program : Program} {display output : Display} {charge : SkillCost} :
    (toInterpreter computation weights menu ports).run mastered tag program display = some (output, charge) ↔
      ∃ trace, computation.run program display output trace ∧
        charge = SkillCost.assessCharge (assessCost computation weights (menu tag) mastered program trace) := by
  classical
  change (if executed : ∃ result trace, computation.run program display result trace then
    some (executed.choose, SkillCost.assessCharge
      (assessCost computation weights (menu tag) mastered program executed.choose_spec.choose))
    else none) = some (output, charge) ↔ _
  split
  · rename_i executed
    have chosen := executed.choose_spec.choose_spec
    constructor
    · intro same
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj same)
      exact ⟨_, chosen, rfl⟩
    · rintro ⟨trace, runs, rfl⟩
      obtain ⟨sameOutput, sameTrace⟩ := law.unique _ _ _ _ _ _ chosen runs
      exact congrArg some (Prod.ext sameOutput (congrArg (fun executionTrace =>
        SkillCost.assessCharge (assessCost computation weights (menu tag) mastered program executionTrace)) sameTrace))
  · rename_i absent
    simp only [reduceCtorEq, false_iff]
    rintro ⟨trace, runs, _⟩
    exact absent ⟨output, trace, runs⟩

/-- The fluent closure determines automatic bindings, costs, and interpreter behavior. -/
theorem fluency_invariance (law : Lawful computation) {first second : MasteryState Program}
    (firstNonempty : ∀ program, first program → computation.spelling program ≠ [])
    (secondNonempty : ∀ program, second program → computation.spelling program ≠ [])
    (sameFluent : ∀ program, fluent computation first program ↔ fluent computation second program) :
    (∀ key, easy computation first key ↔ easy computation second key) ∧
    (∀ trace, measure computation weights first trace = measure computation weights second trace) ∧
    (∀ program, study computation weights first program = study computation weights second program) ∧
    (∀ program cap, Fits computation weights first program cap ↔ Fits computation weights second program cap) ∧
    (∀ menu program trace,
      assessCost computation weights menu first program trace =
        assessCost computation weights menu second program trace) ∧
    ∀ {Tag : Type} {Input Output : Tag → Type} {tasks : ∀ tag, Task (Input tag) (Output tag)}
      (menu : Tag → List Program) (ports : ∀ tag, Port (tasks tag) Display Display),
      let interpreter := toInterpreter computation weights menu ports
      interpreter.use first = interpreter.use second ∧ interpreter.run first = interpreter.run second := by
  classical
  have transfer {earlier later : MasteryState Program}
      (nonempty : ∀ p, earlier p → computation.spelling p ≠ [])
      (fluentTransfer : ∀ p, fluent computation earlier p → fluent computation later p)
      {key : Key} (known : easy computation earlier key) : easy computation later key := by
    obtain ⟨program, learned, moment, member, direct⟩ := known
    exact fluent_implies_easy computation law
      (fluentTransfer program ⟨nonempty program learned, program, learned, [], [], by simp⟩) member direct
  have sameEasy key : easy computation first key ↔ easy computation second key :=
    ⟨transfer firstNonempty (fun p => (sameFluent p).mp),
      transfer secondNonempty (fun p => (sameFluent p).mpr)⟩
  have sameCold : cold computation first = cold computation second := by
    funext key
    simp only [cold, propext (sameEasy key)]
  have sameMeasure trace : measure computation weights first trace = measure computation weights second trace := by
    have sameWork : momentWork computation weights first = momentWork computation weights second := by
      funext moment
      simp only [momentWork, sameCold]
    simp only [measure, sameWork, momentLive, sameCold]
  have sameStudy program : study computation weights first program = study computation weights second program :=
    sameMeasure (computation.outline program)
  have sameAssessment menu program trace :
      assessCost computation weights menu first program trace =
        assessCost computation weights menu second program trace := by
    simp only [assessCost, sameMeasure, sameFluent]
  refine ⟨sameEasy, sameMeasure, sameStudy, fun program cap => ?_, sameAssessment, ?_⟩
  · simp only [Fits, sameStudy]
  · intro Tag Input Output tasks menu ports
    constructor
    · funext tag program
      exact propext (and_congr_right fun _ => sameFluent program)
    · funext tag program display
      simp only [toInterpreter, sameAssessment]

variable {computation}

/-- Ideals with the same fluent closure have the same costs and interpreter behavior. -/
theorem ideal_fluency_invariance (law : Lawful computation)
    {firstDAG secondDAG : MasteryDAG computation} {first second : MasteryState Program}
    (firstIdeal : Ideal firstDAG first) (secondIdeal : Ideal secondDAG second)
    (sameFluent : ∀ program, fluent computation first program ↔ fluent computation second program) :
    (∀ key, easy computation first key ↔ easy computation second key) ∧
    (∀ trace, measure computation weights first trace = measure computation weights second trace) ∧
    (∀ program, study computation weights first program = study computation weights second program) ∧
    (∀ program cap, Fits computation weights first program cap ↔ Fits computation weights second program cap) ∧
    (∀ menu program trace,
      assessCost computation weights menu first program trace =
        assessCost computation weights menu second program trace) ∧
    ∀ {Tag : Type} {Input Output : Tag → Type} {tasks : ∀ tag, Task (Input tag) (Output tag)}
      (menu : Tag → List Program) (ports : ∀ tag, Port (tasks tag) Display Display),
      let interpreter := toInterpreter computation weights menu ports
      interpreter.use first = interpreter.use second ∧ interpreter.run first = interpreter.run second := by
  exact fluency_invariance computation weights law
    (fun p known => firstDAG.nonempty p (firstIdeal.1 p known))
    (fun p known => secondDAG.nonempty p (secondIdeal.1 p known)) sameFluent

open Classical in
/-- Compile the prerequisite order and interpreter at shared ports, with empty mastery by default. -/
noncomputable def toPortCandidate (init : Entrant → MasteryState Program := fun _ _ => False) :
    PortCandidate SkillCost ports Entrant Program (MasteryState Program) (fun _ => Program) where
  interp := toInterpreter computation weights menu ports
  init := init
  front := Front dag
  learn mastered program :=
    if Ideal dag mastered ∧ Front dag mastered program then
      some (gain mastered program, SkillCost.studyCharge (study computation weights mastered program))
    else none
  learn_front := by
    intro mastered program nextState charge learned
    split at learned
    · rename_i available
      exact available.2
    · cases learned

/-- A compiled lesson transition is exactly an available study step with its study charge. -/
theorem exact_toPortCandidate_learn (init : Entrant → MasteryState Program)
    {mastered nextState : MasteryState Program} {program : Program} {charge : SkillCost} :
    (compile (toPortCandidate weights dag menu ports init)).learn mastered program =
      some (nextState, charge) ↔
      ∃ effort, studyStep weights dag mastered program nextState effort ∧
        charge = SkillCost.studyCharge effort := by
  classical
  change (if Ideal dag mastered ∧ Front dag mastered program then _ else none) = _ ↔ _
  split
  · rename_i available
    constructor
    · intro learned
      obtain ⟨sameState, sameCharge⟩ := Prod.mk.inj (Option.some.inj learned)
      exact ⟨_, ⟨available.1, available.2, sameState.symm, rfl⟩, sameCharge.symm⟩
    · rintro ⟨_, ⟨_, _, rfl, rfl⟩, rfl⟩
      rfl
  · rename_i unavailable
    simp only [reduceCtorEq, false_iff]
    rintro ⟨_, ⟨ideal, frontier, _, _⟩, _⟩
    exact unavailable ⟨ideal, frontier⟩

/-- A compiled assessment call is exactly an accepted assessment with its assessment charge. -/
theorem exact_toPortCandidate_call (init : Entrant → MasteryState Program) (law : Lawful computation)
    {mastered : MasteryState Program} {tag : Tag} {program : Program} {input : Input tag}
    {charge : SkillCost} :
    (compile (toPortCandidate weights dag menu ports init)).call mastered tag program input =
      some charge ↔
      ∃ effort, assess computation weights menu ports mastered tag program input effort ∧
        charge = SkillCost.assessCharge effort := by
  change call (toInterpreter computation weights menu ports) mastered tag program input = some charge ↔ _
  rw [exact_call]
  constructor
  · rintro ⟨⟨member, fluentProgram⟩, output, runs, accepted⟩
    obtain ⟨trace, executed, charged⟩ := (exact_toInterpreter_run computation weights menu ports law).mp runs
    exact ⟨_, ⟨member, fluentProgram, output, trace, executed, accepted, rfl⟩, charged⟩
  · rintro ⟨effort, ⟨member, fluentProgram, output, trace, executed, accepted, rfl⟩, charged⟩
    exact ⟨⟨member, fluentProgram⟩, output,
      (exact_toInterpreter_run computation weights menu ports law).mpr ⟨trace, executed, charged⟩, accepted⟩

/-- For an ideal entrant, readiness is precisely peak fit at each reachable prescribed frontier. -/
theorem ready_iff_front_fits {Continuation : Type} (init : Entrant → MasteryState Program)
    (entry : Entrant) (initialIdeal : Ideal dag (init entry)) (cap : Nat)
    (demand : Comparison.Demand Tag Continuation)
    (plan : Comparison.Prescription Program (fun _ => Program) demand) :
    let ops := compile (toPortCandidate weights dag menu ports init)
    Comparison.Ready SkillCost.orderedCost SkillCost.peakBound ops entry cap demand plan ↔
      ∀ program mastered, Comparison.Uses program demand plan →
        Comparison.Reach SkillCost.orderedCost SkillCost.peakBound ops entry cap mastered →
        Front dag mastered program → Fits computation weights mastered program cap := by
  dsimp only
  have reachedIdeal {mastered : MasteryState Program}
      (reached : Comparison.Reach SkillCost.orderedCost SkillCost.peakBound
        (compile (toPortCandidate weights dag menu ports init)) entry cap mastered) :
      Ideal dag mastered := by
    unfold Comparison.Reach at reached
    cases reached with
    | start => exact initialIdeal
    | step _ transition =>
      obtain ⟨program, charge, _, _, learned⟩ := transition
      obtain ⟨effort, ⟨ideal, frontier, rfl, _⟩, _⟩ :=
        (exact_toPortCandidate_learn weights dag menu ports init).mp learned
      exact gain_ideal dag ideal frontier
  constructor
  · intro ready program mastered used reached frontier
    obtain ⟨nextState, charge, learned, fits⟩ := ready program mastered used reached frontier
    obtain ⟨effort, ⟨_, _, _, rfl⟩, rfl⟩ :=
      (exact_toPortCandidate_learn weights dag menu ports init).mp learned
    exact fits
  · intro fits program mastered used reached frontier
    exact ⟨_, _, (exact_toPortCandidate_learn weights dag menu ports init).mpr
      ⟨_, ⟨reachedIdeal reached, frontier, rfl, rfl⟩, rfl⟩, fits program mastered used reached frontier⟩

variable (computation)

/-- Totality at the committed port is exactly license and all-input correctness. -/
theorem totalAt_iff_solves (law : Lawful computation) {mastered : MasteryState Program}
    {tag : Tag} {program : Program} :
    TotalAt (toInterpreter computation weights menu ports) mastered tag program ↔
      (program ∈ menu tag ∧ fluent computation mastered program) ∧
        Solves computation (tasks tag) (ports tag) program := by
  constructor
  · rintro ⟨licensed, total⟩
    refine ⟨licensed, fun input => ?_⟩
    obtain ⟨output, _, runs, accepted⟩ := total input
    obtain ⟨trace, executed, _⟩ := (exact_toInterpreter_run computation weights menu ports law).mp runs
    exact ⟨output, trace, executed, accepted⟩
  · rintro ⟨licensed, solves⟩
    refine ⟨licensed, fun input => ?_⟩
    obtain ⟨output, trace, executed, accepted⟩ := solves input
    exact ⟨output, _, (exact_toInterpreter_run computation weights menu ports law).mpr
      ⟨trace, executed, rfl⟩, accepted⟩

end Ports
end SkillModel
