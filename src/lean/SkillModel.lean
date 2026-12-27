import Order
import Comparison
import TaskContract

/-! Instrumented computations, acquisition in finite prerequisite orders, and task ports. -/

set_option autoImplicit false

namespace SkillModel

open Order Contracts

/-- An interval's ticks, direct binding, shared slots, private activation frames and mark count. -/
structure Moment (Key : Type) where
  ticks : Nat
  direct : Option Key
  shared : Nat
  attention : List (List Key)
  marks : Nat

/-- The successive intervals of an execution or a written outline. -/
abbrev Trace (Key : Type) := List (Moment Key)

/-- Keep the caller's slots and private frame live throughout the child trace. -/
def suspend {Key : Type} (slots : Nat) (keys : List Key) (trace : Trace Key) : Trace Key :=
  trace.map fun moment =>
    { moment with shared := slots + moment.shared, attention := keys :: moment.attention }

/-- A program model specifies binding demand, static outlines and guarded executions. -/
structure Computation (Display Program Key : Type) where
  demand : (Key → Prop) → Key → Nat
  antitone : ∀ {earlier later : Key → Prop}, (∀ key, earlier key → later key) →
    ∀ key, demand later key ≤ demand earlier key
  automatic : ∀ (known : Key → Prop) key, known key → demand known key = 0
  outline : Program → Trace Key
  run : Program → Display → (Display × Bool) → Trace Key → Prop

variable {Display Program Key : Type}

/-- Runs are deterministic and outlined, with positive ticks for declines and direct bindings. -/
structure Lawful (computation : Computation Display Program Key) : Prop where
  unique : ∀ program input output trace otherOutput otherTrace,
    computation.run program input output trace →
    computation.run program input otherOutput otherTrace →
    output = otherOutput ∧ trace = otherTrace
  paid : ∀ program input output trace, computation.run program input (output, false) trace →
    ∃ moment ∈ trace, 0 < moment.ticks
  accounted : ∀ program input output trace, computation.run program input output trace →
    ∀ moment ∈ trace, moment ∈ computation.outline program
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

/-- Work, simultaneous live load, and marks for one activity. -/
structure Effort where
  work : Nat
  live : Nat
  marks : Nat

/-- Cumulative study investment and peak, and assessment time, load and marks. -/
structure SkillCost where
  investment : Nat
  peak : Nat
  time : Nat
  live : Nat
  marks : Nat

namespace SkillCost

/-- The charge for an empty sequence. -/
def zero : SkillCost := ⟨0, 0, 0, 0, 0⟩

/-- Time and marks accumulate, while concurrent load takes the larger peak. -/
def add (first second : SkillCost) : SkillCost :=
  ⟨first.investment + second.investment, max first.peak second.peak,
    first.time + second.time, max first.live second.live,
    first.marks + second.marks⟩

/-- Every coordinate of the first charge fits the corresponding bound. -/
def le (first second : SkillCost) : Prop :=
  first.investment ≤ second.investment ∧ first.peak ≤ second.peak ∧
    first.time ≤ second.time ∧ first.live ≤ second.live ∧
    first.marks ≤ second.marks

/-- Study contributes investment and study peak. -/
def studyCharge (effort : Effort) : SkillCost := ⟨effort.work, effort.live, 0, 0, 0⟩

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

variable (computation : Computation Display Program Key) (weights : Weights)

/-- A key is automatic when a mastered outline contains it as a direct binding. -/
def easy (mastered : MasteryState Program) (key : Key) : Prop :=
  ∃ program, mastered program ∧ ∃ moment ∈ computation.outline program, moment.direct = some key

/-- Deliberate demand against the automatic keys at entry. -/
def cold (mastered : MasteryState Program) : Key → Nat :=
  computation.demand (easy computation mastered)

/-- Automatic bindings require no deliberate effort. -/
theorem cold_eq_zero_of_easy {mastered : MasteryState Program} {key : Key}
    (known : easy computation mastered key) : cold computation mastered key = 0 :=
  computation.automatic _ _ known

/-- Charge physical ticks and any deliberate demand of the direct binding. -/
noncomputable def momentWork (mastered : MasteryState Program) (moment : Moment Key) : Nat :=
  weights.tick * moment.ticks + weights.bind * (moment.direct.map (cold computation mastered)).getD 0

open Classical in
/-- Charge shared slots and each distinct deliberate binding per activation frame. -/
noncomputable def momentLive (mastered : MasteryState Program) (moment : Moment Key) : Nat :=
  weights.slot * moment.shared + weights.focus *
    (moment.attention.map fun frame => (frame.eraseDups.map (cold computation mastered)).sum).sum

/-- Sum interval work and take the largest simultaneous load, deduplicating within each frame. -/
noncomputable def measure (mastered : MasteryState Program) (trace : Trace Key) : Effort :=
  ⟨(trace.map (momentWork computation weights mastered)).sum,
    trace.foldr (fun moment peak => max (momentLive computation weights mastered moment) peak) 0,
    (trace.map Moment.marks).sum⟩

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

/-- Pointwise lower deliberate demand cannot increase work or live load on a fixed trace. -/
theorem measure_le_of_cold_le {earlier later : MasteryState Program}
    (coldBelow : ∀ key, cold computation later key ≤ cold computation earlier key)
    (trace : Trace Key) :
    (measure computation weights later trace).work ≤ (measure computation weights earlier trace).work ∧
    (measure computation weights later trace).live ≤ (measure computation weights earlier trace).live := by
  classical
  have workBelow (moment : Moment Key) :
      momentWork computation weights later moment ≤ momentWork computation weights earlier moment := by
    unfold momentWork
    apply Nat.add_le_add_left
    apply Nat.mul_le_mul_left
    cases direct : moment.direct with
    | none => simp
    | some key => simpa [direct] using coldBelow key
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

/-- Growing mastery cannot increase work or live load on a fixed trace. -/
theorem measure_antitone {earlier later : MasteryState Program}
    (grows : ∀ program, earlier program → later program) (trace : Trace Key) :
    (measure computation weights later trace).work ≤ (measure computation weights earlier trace).work ∧
    (measure computation weights later trace).live ≤ (measure computation weights earlier trace).live :=
  measure_le_of_cold_le computation weights
    (computation.antitone (fun _ => easy_mono computation grows)) trace

/-- The trace peak fits exactly when every interval fits. -/
theorem live_le_iff (mastered : MasteryState Program) (trace : Trace Key) (bound : Nat) :
    (measure computation weights mastered trace).live ≤ bound ↔
      ∀ moment ∈ trace, momentLive computation weights mastered moment ≤ bound := by
  induction trace with
  | nil => simp [measure]
  | cons moment rest ih =>
    simp only [measure, List.foldr_cons, Nat.max_le, List.mem_cons, forall_eq_or_imp] at ih ⊢
    rw [ih]

/-- Every successful run fits within the written outline's live load. -/
theorem execution_live_le_outline_live (law : Lawful computation) (mastered : MasteryState Program)
    {program : Program} {input : Display} {output : Display × Bool} {trace : Trace Key}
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

/-- A finite strict order on distinct program vertices. -/
structure MasteryDAG (Program : Type) where
  vertices : List Program
  nodup : vertices.Nodup
  before : Program → Program → Prop
  ends : ∀ first second, before first second → first ∈ vertices ∧ second ∈ vertices
  irrefl : ∀ program, ¬ before program program
  trans : ∀ first middle second, before first middle → before middle second → before first second

variable (dag : MasteryDAG Program)

/-- A mastery ideal contains only vertices and includes all their prerequisites. -/
def Ideal (mastered : MasteryState Program) : Prop :=
  (∀ program, mastered program → program ∈ dag.vertices) ∧
    ∀ first second, dag.before first second → mastered second → mastered first

/-- An unmastered vertex is offered once all its predecessors are mastered. -/
def Front (mastered : MasteryState Program) (program : Program) : Prop :=
  program ∈ dag.vertices ∧ ¬ mastered program ∧ ∀ prior, dag.before prior program → mastered prior

/-- Add a single program to mastery. -/
def gain (mastered : MasteryState Program) (program : Program) : MasteryState Program :=
  fun candidate => mastered candidate ∨ candidate = program

/-- A cover is a strict prerequisite pair without an intervening vertex. -/
def Cover (first second : Program) : Prop :=
  dag.before first second ∧ ¬ ∃ middle, dag.before first middle ∧ dag.before middle second

/-- Learning a program pays for its entire written outline. -/
noncomputable def study (mastered : MasteryState Program) (program : Program) : Effort :=
  measure computation weights mastered (computation.outline program)

/-- The study load fits the given cap. -/
def Fits (mastered : MasteryState Program) (program : Program) (cap : Nat) : Prop :=
  (study computation weights mastered program).live ≤ cap

/-- A feasible cap admits all prior lessons but requires this cover for the target to fit. -/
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

/-- Every finite strict prerequisite order has a linear extension. -/
theorem MasteryDAG.exists_linear_extension (dag : MasteryDAG Program) :
    ∃ order : List Program,
      order.Perm dag.vertices ∧ order.Pairwise (fun earlier later => ¬ dag.before later earlier) := by
  have extend (size : Nat) (items : List Program) (length : items.length = size) :
      ∃ order : List Program,
        order.Perm items ∧ order.Pairwise (fun earlier later => ¬ dag.before later earlier) := by
    induction size using Nat.strongRecOn generalizing items with
    | ind size smaller =>
      by_cases empty : items = []
      · subst items
        exact ⟨[], .nil, .nil⟩
      obtain ⟨last, member, maximal⟩ := maximal_member dag items empty
      obtain ⟨head, tail, rfl⟩ := List.append_of_mem member
      have shorter : (head ++ tail).length < size := by simp at length ⊢; omega
      obtain ⟨ordered, enumerates, respects⟩ := smaller (head ++ tail).length shorter (head ++ tail) rfl
      have rebuilt : (head ++ tail ++ [last]).Perm (head ++ last :: tail) :=
        (List.perm_append_singleton last (head ++ tail)).trans List.perm_middle.symm
      refine ⟨ordered ++ [last], (enumerates.append_right [last]).trans rebuilt,
        List.pairwise_append.mpr ⟨respects, by simp, ?_⟩⟩
      intro earlier earlierIn later laterIn
      obtain rfl := List.mem_singleton.mp laterIn
      have belongs := rebuilt.mem_iff.mp (List.mem_append_left _ (enumerates.mem_iff.mp earlierIn))
      exact maximal earlier belongs
  exact extend dag.vertices.length dag.vertices rfl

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
      ⟨front, front_fits_of_prior_fits computation weights dag front (coneFits _ (.inr rfl))⟩

/-- The same enabling cap reaches both prerequisite states and the state that adds the target. -/
theorem enablesPeak_reachable {prereq target : Program} (enabled : EnablesPeak computation weights dag prereq target) :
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
  have priorReached := attain_fits_of_cone_fits computation weights dag priorIdeal coneFits
  have targetFront : Front dag (fun item => dag.before item target) target :=
    ⟨(dag.ends prereq target cover.1).2, dag.irrefl target, fun _ before => before⟩
  exact ⟨cap, targetFits, withoutFails, coneFits,
    attain_fits_of_cone_fits computation weights dag withoutIdeal (fun item known => coneFits item known.1),
    priorReached, .step priorReached ⟨targetFront, targetFits⟩⟩

/-- A frontier study transition gains the lesson and charges its outline effort. -/
def studyStep (mastered : MasteryState Program) (program : Program)
    (nextState : MasteryState Program) (effort : Effort) : Prop :=
  Ideal dag mastered ∧ Front dag mastered program ∧
    nextState = gain mastered program ∧ effort = study computation weights mastered program

section Recovery

/-- The target together with all its strict prerequisites. -/
def principalIdeal (target : Program) : MasteryState Program :=
  fun item => item = target ∨ dag.before item target

/-- Every vertex generates an ideal. -/
theorem principalIdeal_is_ideal {target : Program} (member : target ∈ dag.vertices) :
    Ideal dag (principalIdeal dag target) := by
  constructor
  · rintro item (rfl | before)
    · exact member
    · exact (dag.ends _ _ before).1
  · rintro first second before (rfl | prior)
    · exact Or.inr before
    · exact Or.inr (dag.trans _ _ _ before prior)

/-- A strict prerequisite is a distinct vertex forced by mastery of the target. -/
theorem before_iff_ideal_subset {first second : Program}
    (secondMember : second ∈ dag.vertices) :
    dag.before first second ↔ first ≠ second ∧
      ∀ state, Ideal dag state → state second → state first := by
  constructor
  · intro before
    exact ⟨fun same => dag.irrefl second (same ▸ before),
      fun _ ideal => ideal.2 _ _ before⟩
  · rintro ⟨different, forced⟩
    exact (forced _ (principalIdeal_is_ideal dag secondMember) (Or.inl rfl)).resolve_left different

/-- Full mastery includes exactly the curriculum's vertices. -/
def full : MasteryState Program := fun program => program ∈ dag.vertices

/-- Full mastery is an ideal of every prerequisite order. -/
theorem full_is_ideal : Ideal dag (full dag) := by
  exact ⟨fun _ member => member, fun _ _ before _ => (dag.ends _ _ before).1⟩

/-- Identical attainable ideals determine the same strict order everywhere. -/
theorem order_eq_of_same_ideals (firstDag secondDag : MasteryDAG Program)
    (ideals : ∀ state, Ideal firstDag state ↔ Ideal secondDag state) :
    ∀ first second, firstDag.before first second ↔ secondDag.before first second := by
  intro first second
  have member : second ∈ firstDag.vertices ↔ second ∈ secondDag.vertices :=
    ⟨((ideals _).mp (full_is_ideal firstDag)).1 second,
      ((ideals _).mpr (full_is_ideal secondDag)).1 second⟩
  by_cases present : second ∈ firstDag.vertices
  · rw [before_iff_ideal_subset firstDag present, before_iff_ideal_subset secondDag (member.mp present)]
    simp only [ideals]
  · exact iff_of_false (fun before => present (firstDag.ends _ _ before).2)
      (fun before => present (member.mpr (secondDag.ends _ _ before).2))

/-- A nonempty path of covers in the prerequisite order. -/
inductive CoverPath : Program → Program → Prop where
  | single {first second} : Cover dag first second → CoverPath first second
  | extend {first middle second} :
      CoverPath first middle → Cover dag middle second → CoverPath first second

/-- The covers generate exactly the strict order. -/
theorem coverPath_iff_before {first second : Program} :
    CoverPath dag first second ↔ dag.before first second := by
  classical
  constructor
  · intro path
    induction path with
    | single cover => exact cover.1
    | extend _ cover prior => exact dag.trans _ _ _ prior cover.1
  · intro before
    have paths {state : MasteryState Program} (reached : Attain (Front dag) state) :
        ∀ target, state target → dag.before first target → CoverPath dag first target := by
      induction reached with
      | start => exact fun _ impossible => impossible.elim
      | step _ front earlier =>
        rintro target (known | rfl) prior
        · exact earlier target known prior
        let between := dag.vertices.filter fun item =>
          decide (dag.before first item ∧ dag.before item target)
        have includes (item : Program) (lower : dag.before first item) (upper : dag.before item target) :
            item ∈ between := List.mem_filter.mpr ⟨(dag.ends _ _ upper).1, decide_eq_true ⟨lower, upper⟩⟩
        by_cases empty : between = []
        · exact .single ⟨prior, fun ⟨item, lower, upper⟩ => by
            simpa [empty] using includes item lower upper⟩
        obtain ⟨middle, member, maximal⟩ := maximal_member dag between empty
        obtain ⟨lower, upper⟩ := of_decide_eq_true (List.mem_filter.mp member).2
        refine .extend (earlier middle (front.2.2 middle upper) lower) ⟨upper, ?_⟩
        rintro ⟨item, next, last⟩
        exact maximal item (includes item (dag.trans _ _ _ lower next) last) next
    exact paths ((attain_front_iff_ideal dag).mpr
      (principalIdeal_is_ideal dag (dag.ends _ _ before).2)) second (Or.inl rfl) before

/-- A separating family on the vertices closed under intersections and binary unions, with both bounds. -/
structure IdealClosed (vertices : List Program) (family : MasteryState Program → Prop) : Prop where
  supported : ∀ state, family state → ∀ item, state item → item ∈ vertices
  empty : family (fun _ => False)
  full : family (fun item => item ∈ vertices)
  inter : ∀ collection : MasteryState Program → Prop, (∀ state, collection state → family state) →
    family (fun item => item ∈ vertices ∧ ∀ state, collection state → state item)
  union : ∀ first second, family first → family second → family (fun item => first item ∨ second item)
  separates : ∀ first ∈ vertices, ∀ second ∈ vertices,
    (∀ state, family state → (state first ↔ state second)) → first = second

/-- The ideals distinguish vertices and form a bounded lattice of sets. -/
theorem ideal_closed : IdealClosed dag.vertices (Ideal dag) := by
  refine ⟨fun _ ideal => ideal.1, ⟨by simp, by simp⟩,
    full_is_ideal dag, ?_, ?_, ?_⟩
  · intro collection ideals
    exact ⟨fun _ known => known.1, fun first second before known =>
      ⟨(dag.ends _ _ before).1, fun state member =>
        (ideals state member).2 first second before (known.2 state member)⟩⟩
  · intro first second left right
    exact ⟨fun item known => known.elim (left.1 item) (right.1 item),
      fun prior target before => Or.imp (left.2 prior target before) (right.2 prior target before)⟩
  · intro first firstMember second secondMember same
    apply Classical.byContradiction
    intro different
    have forward := (before_iff_ideal_subset dag secondMember).mpr
      ⟨different, fun state ideal => (same state ideal).mpr⟩
    have backward := (before_iff_ideal_subset dag firstMember).mpr
      ⟨Ne.symm different, fun state ideal => (same state ideal).mp⟩
    exact dag.irrefl first (dag.trans _ _ _ forward backward)

/-- A separating bounded family closed under union and intersection is exactly a DAG ideal family. -/
theorem exists_dag_iff_idealClosed
    {vertices : List Program} (nodup : vertices.Nodup) {family : MasteryState Program → Prop} :
    IdealClosed vertices family ↔ ∃ order : MasteryDAG Program,
      order.vertices = vertices ∧ ∀ state, Ideal order state ↔ family state := by
  classical
  constructor
  · intro closed
    let forces := fun target prior => ∀ state, family state → state target → state prior
    let order : MasteryDAG Program := {
      vertices := vertices
      nodup := nodup
      before := fun prior target => prior ∈ vertices ∧ target ∈ vertices ∧
        prior ≠ target ∧ forces target prior
      ends := fun _ _ before => ⟨before.1, before.2.1⟩
      irrefl := fun _ before => before.2.2.1 rfl
      trans := by
        rintro first middle last ⟨member, mid, different, left⟩ ⟨_, final, _, right⟩
        refine ⟨member, final, ?_, fun state valid known => left state valid (right state valid known)⟩
        rintro rfl
        exact different (closed.separates first member middle mid fun state valid =>
          ⟨right state valid, left state valid⟩)
    }
    refine ⟨order, rfl, fun state => ⟨?_, fun valid =>
      ⟨closed.supported state valid, fun _ _ before => before.2.2.2 state valid⟩⟩⟩
    intro ideal
    let cone := fun target item => item ∈ vertices ∧ forces target item
    have belongs (target : Program) : family (cone target) := by
      simpa only [cone, forces, and_imp] using
        closed.inter (fun other => family other ∧ other target) (fun _ member => member.1)
    have build (items : List Program) :
        family (fun item => ∃ target ∈ items, state target ∧ cone target item) := by
      induction items with
      | nil => simpa using closed.empty
      | cons target rest earlier =>
        by_cases known : state target
        · simpa [known, or_and_right, exists_or] using closed.union _ _ (belongs target) earlier
        · simpa [known, or_and_right, exists_or] using earlier
    have recover : (fun item => ∃ target ∈ vertices, state target ∧ cone target item) = state := by
      funext item
      apply propext
      constructor
      · rintro ⟨target, member, known, present, forced⟩
        by_cases same : item = target
        · exact same.symm ▸ known
        exact ideal.2 item target ⟨present, member, same, forced⟩ known
      · intro known
        exact ⟨item, ideal.1 item known, known, ideal.1 item known, fun _ _ proof => proof⟩
    exact recover ▸ build vertices
  · rintro ⟨order, rfl, same⟩
    rw [← show Ideal order = family from funext fun state => propext (same state)]
    exact ideal_closed order

/-- Two preparations without their intersection preclude any compulsory prerequisite order. -/
theorem disjunctive_not_dag
    {family : MasteryState Program → Prop} {first second : MasteryState Program}
    (left : family first) (right : family second)
    (missing : ¬ family (fun item => first item ∧ second item)) :
    ¬ ∃ order : MasteryDAG Program, ∀ state, Ideal order state ↔ family state := by
  rintro ⟨order, same⟩
  have firstIdeal := (same first).mpr left
  have secondIdeal := (same second).mpr right
  exact missing ((same _).mp ⟨fun item known => firstIdeal.1 item known.1,
    fun prior target before known => ⟨firstIdeal.2 prior target before known.1,
      secondIdeal.2 prior target before known.2⟩⟩)

end Recovery

/-- A sequence of open calls, each with its own priority order. -/
abbrev Method (Program : Type) := List (List Program)

/-- The cue index selects which vertices a learner can retrieve in each context. -/
structure Curriculum (Program Cue : Type)
    extends MasteryDAG Program where
  indexed : Cue → Program → Prop
  indexed_mem : ∀ cue program, indexed cue program → program ∈ vertices

variable {Cue : Type} (curriculum : Curriculum Program Cue) (cue : Cue)

/-- Each queue must offer at least one choice and every candidate must be retrievable. -/
def Available (mastered : MasteryState Program) (method : Method Program) : Prop :=
  method ≠ [] ∧ ∀ queue ∈ method, queue ≠ [] ∧
    ∀ program ∈ queue, mastered program ∧ curriculum.indexed cue program

/-- A method is licensed at an ideal when it is available at the cue. -/
def Licensed (mastered : MasteryState Program) (method : Method Program) : Prop :=
  Ideal curriculum.toMasteryDAG mastered ∧
    Available curriculum cue mastered method

open Classical in
/-- Select the outcome and trace of a terminating execution, if one exists. -/
noncomputable def fire (program : Program) (input : Display) : Option ((Display × Bool) × Trace Key) :=
  if executed : ∃ result : (Display × Bool) × Trace Key, computation.run program input result.1 result.2
  then some executed.choose else none

/-- The selected execution agrees exactly with the lawful run relation. -/
theorem fire_iff (law : Lawful computation) (program : Program) (input : Display)
    (output : Display × Bool) (trace : Trace Key) :
    fire computation program input = some (output, trace) ↔ computation.run program input output trace := by
  unfold fire
  split
  · rename_i executed
    constructor
    · intro result
      have chosen := executed.choose_spec
      rwa [Option.some.inj result] at chosen
    · intro run
      obtain ⟨sameOutput, sameTrace⟩ := law.unique _ _ _ _ _ _ executed.choose_spec run
      exact congrArg some (Prod.ext sameOutput sameTrace)
  · rename_i absent
    exact iff_of_false (by simp) (fun run => absent ⟨(output, trace), run⟩)

/-- Try programs in order, retaining the display, trace and visit of every decline. -/
noncomputable def attempt : List Program → Display → Option (Display × Trace Key × List Program)
  | [], _ => none
  | program :: rest, input => do
    let ((display, commit), trace) ← fire computation program input
    if commit then return (display, trace, [program])
    else
      let (output, tail, visits) ← attempt rest display
      return (output, trace ++ tail, program :: visits)

/-- Run the queues in sequence, requiring one commitment per queue. -/
noncomputable def play : Method Program → Display → Option (Display × Trace Key × List Program)
  | [], input => some (input, [], [])
  | queue :: rest, input => do
    let (display, trace, visits) ← attempt computation queue input
    let (output, tail, remaining) ← play rest display
    return (output, trace ++ tail, visits ++ remaining)

/-- One fixed method must produce an accepted readout on every input. -/
def Solves {Input Output : Type} (task : Task Input Output) (port : Port task Display Display)
    (method : Method Program) : Prop :=
  ∀ input, ∃ output trace visits,
    play computation method (port.display input) = some (output, trace, visits) ∧
    task.accepts input (port.readout output)

open Classical in
/-- The mastered programs indexed at this cue compete for each retrieval. -/
noncomputable def rivals (mastered : MasteryState Program) : List Program :=
  curriculum.vertices.filter fun program => decide (mastered program ∧ curriculum.indexed cue program)

/-- Count competing programs once each, including the selected program. -/
noncomputable def rivalCount (mastered : MasteryState Program) : Nat :=
  (rivals curriculum cue mastered).length

/-- Assessment charges ticks, one selection per visit, peak live load and all marks. -/
noncomputable def assessCost (mastered : MasteryState Program) (trace : Trace Key)
    (visits : List Program) : SkillCost :=
  ⟨0, 0, weights.tick * (trace.map Moment.ticks).sum +
    weights.rival * (rivalCount curriculum cue mastered - 1) * visits.length,
    (measure computation weights mastered trace).live, (trace.map Moment.marks).sum⟩

section
variable {computation curriculum cue} {mastered : MasteryState Program}

/-- Cue membership needs exactly mastery and an index entry. -/
theorem mem_rivals {program : Program} :
    program ∈ rivals curriculum cue mastered ↔ mastered program ∧ curriculum.indexed cue program := by
  classical
  simp only [rivals, List.mem_filter, decide_eq_true_eq]
  exact and_iff_right_of_imp fun indexed => curriculum.indexed_mem cue program indexed.2

/-- Each interval of licensed play belongs to a mastered, cue-indexed outline. -/
theorem play_accounted {method : Method Program} {input output : Display}
    {trace : Trace Key} {visits : List Program} (law : Lawful computation)
    (licensed : Licensed curriculum cue mastered method)
    (played : play computation method input = some (output, trace, visits)) :
    ∀ moment ∈ trace, ∃ program, mastered program ∧ curriculum.indexed cue program ∧
      moment ∈ computation.outline program := by
  let covered := fun intervals : Trace Key =>
    ∀ moment ∈ intervals, ∃ program, mastered program ∧ curriculum.indexed cue program ∧
      moment ∈ computation.outline program
  have queueCovered {queue : List Program} {start finish intervals attempts}
      (available : ∀ program ∈ queue, mastered program ∧ curriculum.indexed cue program)
      (ran : attempt computation queue start = some (finish, intervals, attempts)) :
      covered intervals := by
    induction queue generalizing start intervals attempts with
    | nil => cases ran
    | cons program rest inductionStep =>
      rw [attempt] at ran
      obtain ⟨⟨⟨_, commit⟩, head⟩, fired, next⟩ := Option.bind_eq_some_iff.mp ran
      obtain ⟨known, indexed⟩ := available program List.mem_cons_self
      have first : covered head := fun moment member =>
        ⟨program, known, indexed,
          law.accounted _ _ _ _ ((fire_iff _ law _ _ _ _).mp fired) moment member⟩
      cases commit
      · obtain ⟨⟨_, _, _⟩, remaining, same⟩ := Option.bind_eq_some_iff.mp next
        cases same
        have tail := inductionStep (fun item member =>
          available item (List.mem_cons_of_mem _ member)) remaining
        exact fun moment member => (List.mem_append.mp member).elim (first moment) (tail moment)
      · cases next
        exact first
  have known := licensed.2.2
  clear licensed
  induction method generalizing input trace visits with
  | nil => cases played; simp
  | cons queue rest inductionStep =>
    rw [play] at played
    obtain ⟨⟨_, _, _⟩, ran, next⟩ := Option.bind_eq_some_iff.mp played
    obtain ⟨⟨_, _, _⟩, remaining, same⟩ := Option.bind_eq_some_iff.mp next
    cases same
    have first := queueCovered (known _ List.mem_cons_self).2 ran
    have tail := inductionStep remaining (fun item member => known item (List.mem_cons_of_mem _ member))
    exact fun moment member => (List.mem_append.mp member).elim (first moment) (tail moment)

end

section Ports

variable {Tag Entrant : Type} {Input Output : Tag → Type}
  {tasks : ∀ tag, Task (Input tag) (Output tag)}
  (cueOf : Tag → Cue) (ports : ∀ tag, Port (tasks tag) Display Display)

/-- Interpret each task at its fixed cue, pricing the actual play. -/
noncomputable def toInterpreter :
    Interpreter SkillCost ports (MasteryState Program) (fun _ => Method Program) where
  use mastered tag method := Licensed curriculum (cueOf tag) mastered method
  run mastered tag method input := (play computation method input).map fun (output, trace, visits) =>
    (output, assessCost computation weights curriculum (cueOf tag) mastered trace visits)

open Classical in
/-- Compile the prerequisite order and interpreter at shared ports, with empty mastery by default. -/
noncomputable def toPortCandidate (init : Entrant → MasteryState Program := fun _ _ => False) :
    PortCandidate SkillCost ports Entrant Program (MasteryState Program) (fun _ => Method Program) where
  interp := toInterpreter computation weights curriculum cueOf ports
  init := init
  front := Front curriculum.toMasteryDAG
  learn mastered program :=
    if Ideal curriculum.toMasteryDAG mastered ∧ Front curriculum.toMasteryDAG mastered program then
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
    (compile (toPortCandidate computation weights curriculum cueOf ports init)).learn mastered program =
      some (nextState, charge) ↔
      ∃ effort, studyStep computation weights curriculum.toMasteryDAG mastered program nextState effort ∧
        charge = SkillCost.studyCharge effort := by
  classical
  change (if Ideal curriculum.toMasteryDAG mastered ∧ Front curriculum.toMasteryDAG mastered program
    then _ else none) = _ ↔ _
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

/-- A compiled call checks the license and task readout and charges exactly the played trace. -/
theorem exact_toPortCandidate_call (init : Entrant → MasteryState Program)
    {mastered : MasteryState Program} {tag : Tag} {method : Method Program}
    {input : Input tag} {charge : SkillCost} :
    (compile (toPortCandidate computation weights curriculum cueOf ports init)).call mastered tag method input =
      some charge ↔
      Licensed curriculum (cueOf tag) mastered method ∧ ∃ output trace visits,
        play computation method ((ports tag).display input) = some (output, trace, visits) ∧
        (tasks tag).accepts input ((ports tag).readout output) ∧
        charge = assessCost computation weights curriculum (cueOf tag) mastered trace visits := by
  change call (toInterpreter computation weights curriculum cueOf ports) mastered tag method input = some charge ↔ _
  rw [exact_call]
  cases played : play computation method ((ports tag).display input) with
  | none => simp [toInterpreter, played]
  | some result =>
    obtain ⟨output, trace, visits⟩ := result
    simp [toInterpreter, played, and_assoc]
    grind

/-- Empty mastery licenses no method, giving both curricula the same entry baseline. -/
theorem sharedBaseline_empty (first second : Curriculum Program Cue)
    (cueOf : Tag → Cue) (ports : ∀ tag, Port (tasks tag) Display Display) :
    SharedBaseline SkillCost.orderedCost
      (toPortCandidate (Entrant := Entrant) computation weights first cueOf ports)
      (toPortCandidate computation weights second cueOf ports) := by
  constructor <;> refine ⟨⟨fun _ method => method, ?_⟩⟩ <;>
    intro entrant tag method input charge called <;>
    have available := ((exact_call _).mp called).1.2 <;>
    obtain ⟨queue, member⟩ := List.exists_mem_of_ne_nil method available.1 <;>
    obtain ⟨nonempty, retrievable⟩ := available.2 queue member <;>
    obtain ⟨program, offered⟩ := List.exists_mem_of_ne_nil queue nonempty <;>
    exact False.elim (retrievable program offered).1

/-- For an ideal entrant, readiness is precisely peak fit at each reachable prescribed frontier. -/
theorem ready_iff_front_fits {Continuation : Type} (init : Entrant → MasteryState Program)
    (entry : Entrant) (initialIdeal : Ideal curriculum.toMasteryDAG (init entry)) (cap : Nat)
    (demand : Comparison.Demand Tag Continuation)
    (plan : Comparison.Prescription Program (fun _ => Method Program) demand) :
    let ops := compile (toPortCandidate computation weights curriculum cueOf ports init)
    Comparison.Ready SkillCost.orderedCost SkillCost.peakBound ops entry cap demand plan ↔
      ∀ program mastered, Comparison.Uses program demand plan →
        Comparison.Reach SkillCost.orderedCost SkillCost.peakBound ops entry cap mastered →
        Front curriculum.toMasteryDAG mastered program → Fits computation weights mastered program cap := by
  dsimp only
  have reachedIdeal {mastered : MasteryState Program}
      (reached : Comparison.Reach SkillCost.orderedCost SkillCost.peakBound
        (compile (toPortCandidate computation weights curriculum cueOf ports init)) entry cap mastered) :
      Ideal curriculum.toMasteryDAG mastered := by
    unfold Comparison.Reach at reached
    cases reached with
    | start => exact initialIdeal
    | step _ transition =>
      obtain ⟨program, charge, _, _, learned⟩ := transition
      obtain ⟨effort, ⟨ideal, frontier, rfl, _⟩, _⟩ :=
        (exact_toPortCandidate_learn computation weights curriculum cueOf ports init).mp learned
      exact gain_ideal curriculum.toMasteryDAG ideal frontier
  constructor
  · intro ready program mastered used reached frontier
    obtain ⟨nextState, charge, learned, fits⟩ := ready program mastered used reached frontier
    obtain ⟨effort, ⟨_, _, _, rfl⟩, rfl⟩ :=
      (exact_toPortCandidate_learn computation weights curriculum cueOf ports init).mp learned
    exact fits
  · intro fits program mastered used reached frontier
    exact ⟨_, _, (exact_toPortCandidate_learn computation weights curriculum cueOf ports init).mpr
      ⟨_, ⟨reachedIdeal reached, frontier, rfl, rfl⟩, rfl⟩, fits program mastered used reached frontier⟩

/-- Totality at the port is exactly licensing and full-domain correctness. -/
theorem totalAt_iff_solves {mastered : MasteryState Program} {tag : Tag} {method : Method Program} :
    TotalAt (toInterpreter computation weights curriculum cueOf ports) mastered tag method ↔
      Licensed curriculum (cueOf tag) mastered method ∧
        Solves computation (tasks tag) (ports tag) method := by
  constructor
  · rintro ⟨licensed, runs⟩
    refine ⟨licensed, fun input => ?_⟩
    obtain ⟨output, charge, run, accepted⟩ := runs input
    obtain ⟨⟨display, trace, visits⟩, played, same⟩ := Option.map_eq_some_iff.mp run
    exact ⟨display, trace, visits, played, (Prod.mk.inj same).1.symm ▸ accepted⟩
  · rintro ⟨licensed, solves⟩
    refine ⟨licensed, fun input => ?_⟩
    obtain ⟨output, trace, visits, played, accepted⟩ := solves input
    exact ⟨output, _, Option.map_eq_some_iff.mpr ⟨(output, trace, visits), played, rfl⟩, accepted⟩

/-- Equal mastery and cue access give equal charges and behavior for ideal mastery states. -/
theorem state_invariance {first second : Curriculum Program Cue}
    {firstState secondState : MasteryState Program}
    (firstIdeal : Ideal first.toMasteryDAG firstState)
    (secondIdeal : Ideal second.toMasteryDAG secondState)
    (sameMastery : ∀ program, firstState program ↔ secondState program)
    (sameAccess : ∀ cue program, (firstState program ∧ first.indexed cue program) ↔
      (secondState program ∧ second.indexed cue program)) :
    (∀ key, easy computation firstState key ↔ easy computation secondState key) ∧
    (∀ trace, measure computation weights firstState trace = measure computation weights secondState trace) ∧
    (∀ program, study computation weights firstState program = study computation weights secondState program) ∧
    (∀ program cap, Fits computation weights firstState program cap ↔ Fits computation weights secondState program cap) ∧
    (∀ cue, rivalCount first cue firstState = rivalCount second cue secondState) ∧
    (∀ cue trace visits, assessCost computation weights first cue firstState trace visits =
      assessCost computation weights second cue secondState trace visits) ∧
    let firstInterpreter := toInterpreter computation weights first cueOf ports
    let secondInterpreter := toInterpreter computation weights second cueOf ports
    firstInterpreter.run firstState = secondInterpreter.run secondState ∧
      ∀ tag,
        firstInterpreter.use firstState tag = secondInterpreter.use secondState tag := by
  have sameState : firstState = secondState := funext fun program => propext (sameMastery program)
  subst secondState
  have sameCount cue : rivalCount first cue firstState = rivalCount second cue firstState := by
    have sameMembers : ∀ program, program ∈ rivals first cue firstState ↔
        program ∈ rivals second cue firstState := by
      simp [mem_rivals, sameAccess]
    exact ((List.perm_ext_iff_of_nodup
      (first.nodup.sublist List.filter_sublist)
      (second.nodup.sublist List.filter_sublist)).mpr sameMembers).length_eq
  have sameCost cue trace visits : assessCost computation weights first cue firstState trace visits =
      assessCost computation weights second cue firstState trace visits := by
    simp only [assessCost, sameCount]
  refine ⟨fun _ => Iff.rfl, fun _ => rfl, fun _ => rfl, fun _ _ => Iff.rfl,
    sameCount, sameCost, ?_, ?_⟩
  · funext tag method input
    simp only [toInterpreter, sameCost]
  · intro tag
    funext method
    simp only [toInterpreter, Licensed, firstIdeal, secondIdeal, true_and, Available, sameAccess]

end Ports

section Competition

variable {computation curriculum cue} {earlier later mastered : MasteryState Program}
  {method : Method Program} {input output : Display}
  {trace : Trace Key} {visits : List Program}

private theorem rivals_grow (grows : ∀ program, earlier program → later program) :
    rivals curriculum cue earlier ⊆ rivals curriculum cue later := by
  intro program member
  obtain ⟨known, indexed⟩ := mem_rivals.mp member
  exact mem_rivals.mpr ⟨grows program known, indexed⟩

/-- With a fixed cue index, more mastery cannot shrink the competing repertoire. -/
theorem rivalCount_mono (grows : ∀ program, earlier program → later program) :
    rivalCount curriculum cue earlier ≤ rivalCount curriculum cue later :=
  (curriculum.nodup.sublist List.filter_sublist).length_le_of_subset (rivals_grow grows)

/-- Unindexed helpers preserve assessment time, and the full charge exactly when live load agrees. -/
theorem helpers_neutral (grows : ∀ program, earlier program → later program)
    (hidden : ∀ program, later program → ¬ earlier program → ¬ curriculum.indexed cue program)
    (trace : Trace Key) (visits : List Program) :
    rivalCount curriculum cue earlier = rivalCount curriculum cue later ∧
    (assessCost computation weights curriculum cue earlier trace visits).time =
      (assessCost computation weights curriculum cue later trace visits).time ∧
    (assessCost computation weights curriculum cue earlier trace visits =
      assessCost computation weights curriculum cue later trace visits ↔
      (measure computation weights earlier trace).live = (measure computation weights later trace).live) := by
  have same : rivals curriculum cue earlier = rivals curriculum cue later := by
    classical
    unfold rivals
    apply List.filter_congr
    intro program _
    by_cases known : earlier program
    · simp [known, grows program known]
    · by_cases learned : later program
      · simp [known, hidden program learned known]
      · simp [known, learned]
  simp [assessCost, rivalCount, same]

/-- Every successful queue contributes at least one visit. -/
theorem visits_bound (played : play computation method input = some (output, trace, visits)) :
    method.length ≤ visits.length := by
  induction method generalizing input trace visits with
  | nil => simp
  | cons queue rest inductionStep =>
    rw [play] at played
    obtain ⟨⟨_, _, attempts⟩, first, next⟩ := Option.bind_eq_some_iff.mp played
    obtain ⟨⟨_, _, _⟩, remaining, same⟩ := Option.bind_eq_some_iff.mp next
    cases same
    have bound := inductionStep remaining
    have positive : 0 < attempts.length := by
      cases queue with
      | nil => cases first
      | cons program tail =>
        rw [attempt] at first
        obtain ⟨⟨⟨_, commit⟩, _⟩, _, step⟩ := Option.bind_eq_some_iff.mp first
        cases commit
        · obtain ⟨⟨_, _, _⟩, _, result⟩ := Option.bind_eq_some_iff.mp step
          cases result
          simp
        · cases step
          simp
    simp only [List.length_cons, List.length_append]
    omega

private theorem licensed_positive (licensed : Licensed curriculum cue mastered method)
    (played : play computation method input = some (output, trace, visits)) :
    0 < rivalCount curriculum cue mastered ∧ 0 < visits.length := by
  have available := licensed.2
  obtain ⟨queue, member⟩ := List.exists_mem_of_ne_nil method available.1
  obtain ⟨nonempty, retrievable⟩ := available.2 queue member
  obtain ⟨program, offered⟩ := List.exists_mem_of_ne_nil queue nonempty
  have indexed : program ∈ rivals curriculum cue mastered := mem_rivals.mpr (retrievable program offered)
  exact ⟨List.length_pos_of_mem indexed,
    Nat.lt_of_lt_of_le (List.length_pos_iff.mpr available.1) (visits_bound played)⟩

/-- Licensed play pays only for ticks exactly when the cue retrieves a single program. -/
theorem no_competition_iff (licensed : Licensed curriculum cue mastered method)
    (played : play computation method input = some (output, trace, visits)) :
    (assessCost computation weights curriculum cue mastered trace visits).time =
      weights.tick * (trace.map Moment.ticks).sum ↔ rivalCount curriculum cue mastered = 1 := by
  obtain ⟨retrievable, visited⟩ := licensed_positive licensed played
  have positive := weights.positive.2.2.2.2
  simp only [assessCost, Nat.add_eq_left, Nat.mul_eq_zero]
  omega

/-- More mastery cannot increase the study charge for a fixed lesson. -/
theorem prompted (computation : Computation Display Program Key)
    (grows : ∀ program, earlier program → later program) (program : Program) :
    SkillCost.le (SkillCost.studyCharge (study computation weights later program))
      (SkillCost.studyCharge (study computation weights earlier program)) := by
  have bound := measure_antitone computation weights grows (computation.outline program)
  exact ⟨bound.1, bound.2, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩

/-- A decline before a successful tail adds positive tick time and exactly one retrieval charge. -/
theorem paid_decline (curriculum : Curriculum Program Cue) (cue : Cue) (mastered : MasteryState Program)
    {program : Program} {rest : List Program} {display : Display} {tail : Trace Key}
    (law : Lawful computation) (decline : fire computation program input = some ((display, false), trace))
    (next : attempt computation rest display = some (output, tail, visits)) :
    attempt computation (program :: rest) input = some (output, trace ++ tail, program :: visits) ∧
    (assessCost computation weights curriculum cue mastered (trace ++ tail) (program :: visits)).time =
      (assessCost computation weights curriculum cue mastered tail visits).time +
        weights.tick * (trace.map Moment.ticks).sum +
        weights.rival * (rivalCount curriculum cue mastered - 1) ∧
    0 < weights.tick * (trace.map Moment.ticks).sum := by
  obtain ⟨moment, member, positive⟩ := law.paid _ _ _ _ ((fire_iff _ law _ _ _ _).mp decline)
  refine ⟨by simp [attempt, decline, next], ?_, Nat.mul_pos weights.positive.1 ?_⟩
  · simp only [assessCost, List.map_append, List.sum_append, List.length_cons, Nat.mul_add]
    omega
  · exact Nat.lt_of_lt_of_le positive (member_le_sum_map member Moment.ticks)

/-- Adding a fresh indexed program strictly increases the time of the same licensed play. -/
theorem replay (licensed : Licensed curriculum cue earlier method)
    (played : play computation method input = some (output, trace, visits))
    (grows : ∀ program, earlier program → later program)
    {program : Program} (fresh : ¬ earlier program) (learned : later program)
    (indexed : curriculum.indexed cue program) :
    (assessCost computation weights curriculum cue earlier trace visits).time <
      (assessCost computation weights curriculum cue later trace visits).time := by
  obtain ⟨retrievable, visited⟩ := licensed_positive licensed played
  have distinct : (program :: rivals curriculum cue earlier).Nodup :=
    List.nodup_cons.mpr ⟨fun member => fresh (mem_rivals.mp member).1,
      curriculum.nodup.sublist List.filter_sublist⟩
  have increase : rivalCount curriculum cue earlier < rivalCount curriculum cue later := by
    apply distinct.length_le_of_subset
    intro item member
    rcases List.mem_cons.mp member with rfl | old
    · exact mem_rivals.mpr ⟨learned, indexed⟩
    · exact rivals_grow grows old
  apply Nat.add_lt_add_left
  apply Nat.mul_lt_mul_of_pos_right _ visited
  apply Nat.mul_lt_mul_of_pos_left _ weights.positive.2.2.2.2
  omega

variable {first second : Curriculum Program Cue}
  {firstState secondState : MasteryState Program} {otherTrace : Trace Key} {otherVisits : List Program}

/-- Extra rival exposure pays off exactly when the tick savings exceed its cost. -/
theorem break_even {extra : Nat}
    (gap : (rivalCount second cue secondState - 1) * otherVisits.length =
      (rivalCount first cue firstState - 1) * visits.length + extra) :
    (assessCost computation weights second cue secondState otherTrace otherVisits).time <
      (assessCost computation weights first cue firstState trace visits).time ↔
    weights.tick * (otherTrace.map Moment.ticks).sum + weights.rival * extra <
      weights.tick * (trace.map Moment.ticks).sum := by
  simp only [assessCost, Nat.mul_assoc, gap, Nat.mul_add]
  omega

/-- With no fewer visits, each added rival consumes one retrieval price per original visit. -/
theorem bounded_repertoire {added saving : Nat}
    (nonempty : 1 ≤ rivalCount first cue firstState)
    (gap : rivalCount first cue firstState + added ≤ rivalCount second cue secondState)
    (visitsBound : visits.length ≤ otherVisits.length)
    (work : weights.tick * (trace.map Moment.ticks).sum ≤
      weights.tick * (otherTrace.map Moment.ticks).sum + saving) :
    (assessCost computation weights first cue firstState trace visits).time + weights.rival * added * visits.length ≤
      (assessCost computation weights second cue secondState otherTrace otherVisits).time + saving := by
  have increase : rivalCount first cue firstState - 1 + added ≤ rivalCount second cue secondState - 1 := by
    omega
  have bound := Nat.mul_le_mul (Nat.mul_le_mul_left weights.rival increase) visitsBound
  rw [Nat.mul_add, Nat.add_mul] at bound
  simp only [assessCost]
  omega

/-- On licensed play every direct binding is automatic, so measured work is pure tick time. -/
theorem assessment_time_eq_measure (law : Lawful computation)
    (licensed : Licensed curriculum cue mastered method)
    (played : play computation method input = some (output, trace, visits)) :
    weights.tick * (trace.map Moment.ticks).sum = (measure computation weights mastered trace).work := by
  have included := play_accounted law licensed played
  clear played
  induction trace with
  | nil => simp [measure]
  | cons moment rest inductionStep =>
    have free : momentWork computation weights mastered moment = weights.tick * moment.ticks := by
      obtain ⟨program, known, _, member⟩ := included moment List.mem_cons_self
      cases direct : moment.direct with
      | none => simp [momentWork, direct]
      | some key =>
        have automatic : easy computation mastered key := ⟨program, known, moment, member, direct⟩
        simp [momentWork, direct, cold_eq_zero_of_easy computation automatic]
    have tail := inductionStep (fun item member => included item (List.mem_cons_of_mem _ member))
    simp only [measure, List.map_cons, List.sum_cons, Nat.mul_add, free] at tail ⊢
    rw [tail]

end Competition

section Modularity

/-- Local prerequisites, binding demand and cue access are independent of foreign mastery within the curriculum. -/
structure BlockSeparated (curriculum : Curriculum Program Cue)
    (block : Program → Prop) (localCue : Cue → Prop) : Prop where
  prior : ∀ prior target, block target → curriculum.before prior target → block prior
  demand : ∀ mastered program moment key,
    (∀ item, mastered item → item ∈ curriculum.vertices) →
    block program → moment ∈ computation.outline program →
    (moment.direct = some key ∨ ∃ frame ∈ moment.attention, key ∈ frame) →
    cold computation mastered key = cold computation (fun item => mastered item ∧ block item) key
  access : ∀ cue program, localCue cue → curriculum.indexed cue program → block program

variable {computation curriculum cue} {block : Program → Prop} {localCue : Cue → Prop}
  (separated : BlockSeparated computation curriculum block localCue)
  (mastered : MasteryState Program) {program : Program}

include separated

/-- Restricting mastery to a block preserves its frontier decisions. -/
theorem separable_front_iff (inside : block program) :
    Front curriculum.toMasteryDAG mastered program ↔
      Front curriculum.toMasteryDAG (fun item => mastered item ∧ block item) program := by
  constructor
  · rintro ⟨member, fresh, ready⟩
    exact ⟨member, fun known => fresh known.1,
      fun prior before => ⟨ready prior before, separated.prior prior program inside before⟩⟩
  · rintro ⟨member, fresh, ready⟩
    exact ⟨member, fun known => fresh ⟨known, inside⟩, fun prior before => (ready prior before).1⟩

private theorem measure_restricted {trace : Trace Key}
    (supported : ∀ item, mastered item → item ∈ curriculum.vertices)
    (origin : ∀ moment ∈ trace, ∃ source, block source ∧ moment ∈ computation.outline source) :
    measure computation weights mastered trace =
      measure computation weights (fun item => mastered item ∧ block item) trace := by
  classical
  let restricted := fun item => mastered item ∧ block item
  induction trace with
  | nil => rfl
  | cons moment rest earlier =>
    obtain ⟨source, inside, member⟩ := origin moment (by simp)
    have same := fun key => separated.demand mastered source moment key supported inside member
    have work : momentWork computation weights mastered moment =
        momentWork computation weights restricted moment := by
      unfold momentWork
      cases direct : moment.direct with
      | none => rfl
      | some key => simp only [Option.map_some, same key (Or.inl direct), restricted]
    have live : momentLive computation weights mastered moment =
        momentLive computation weights restricted moment := by
      unfold momentLive
      congr 3
      apply List.map_congr_left
      intro frame present
      apply congrArg List.sum
      apply List.map_congr_left
      exact fun key found => same key (Or.inr ⟨frame, present, List.mem_eraseDups.mp found⟩)
    have tail := earlier fun item found => origin item (List.mem_cons_of_mem _ found)
    have tailWork := congrArg Effort.work tail
    have tailLive := congrArg Effort.live tail
    simp only [measure] at tailWork tailLive
    simp only [measure, List.map_cons, List.sum_cons, List.foldr_cons, work, live, restricted,
      tailWork, tailLive]

/-- Mastery outside a block cannot change the cost of studying a local program. -/
theorem separable_study_eq (supported : ∀ item, mastered item → item ∈ curriculum.vertices)
    (inside : block program) :
    study computation weights mastered program =
      study computation weights (fun item => mastered item ∧ block item) program := by
  exact measure_restricted weights separated mastered supported fun _ member => ⟨program, inside, member⟩

/-- A local cue has exactly as many rivals under restricted mastery. -/
theorem separable_rivalCount_eq (localAccess : localCue cue) :
    rivalCount curriculum cue mastered =
      rivalCount curriculum cue (fun item => mastered item ∧ block item) := by
  classical
  unfold rivalCount rivals
  apply congrArg List.length
  apply List.filter_congr
  intro item _
  by_cases indexed : curriculum.indexed cue item
  · simp [indexed, separated.access cue item localAccess indexed]
  · simp [indexed]

/-- Local cue prices agree on every trace drawn from block outlines. -/
theorem separable_assessCost_eq (supported : ∀ item, mastered item → item ∈ curriculum.vertices)
    (localAccess : localCue cue) {trace : Trace Key}
    (origin : ∀ moment ∈ trace, ∃ source, block source ∧ moment ∈ computation.outline source)
    (visits : List Program) :
    assessCost computation weights curriculum cue mastered trace visits =
      assessCost computation weights curriculum cue (fun item => mastered item ∧ block item) trace visits := by
  unfold assessCost
  rw [separable_rivalCount_eq separated mastered localAccess,
    measure_restricted weights separated mastered supported origin]

/-- Intersecting mastery with a prerequisite-closed block preserves ideality. -/
theorem separable_ideal (ideal : Ideal curriculum.toMasteryDAG mastered) :
    Ideal curriculum.toMasteryDAG (fun item => mastered item ∧ block item) := by
  exact ⟨fun item known => ideal.1 item known.1, fun prior target before known =>
    ⟨ideal.2 prior target before known.1, separated.prior prior target known.2 before⟩⟩

/-- At a local cue, licenses depend only on local mastery. -/
theorem separable_licensed_iff (ideal : Ideal curriculum.toMasteryDAG mastered)
    (localAccess : localCue cue) {method : Method Program} :
    Licensed curriculum cue mastered method ↔
      Licensed curriculum cue (fun item => mastered item ∧ block item) method := by
  have indexed (item : Program) :
      (mastered item ∧ curriculum.indexed cue item) ↔
        ((mastered item ∧ block item) ∧ curriculum.indexed cue item) :=
    ⟨fun known => ⟨⟨known.1, separated.access cue item localAccess known.2⟩, known.2⟩,
      fun known => ⟨known.1.1, known.2⟩⟩
  simp [Licensed, ideal, separable_ideal separated mastered ideal, Available, indexed]

/-- Restricting mastery leaves every checked local call unchanged. -/
theorem separable_call_eq (law : Lawful computation) (ideal : Ideal curriculum.toMasteryDAG mastered)
    {Tag Entrant : Type} {Input Output : Tag → Type} {tasks : ∀ tag, Task (Input tag) (Output tag)}
    (cueOf : Tag → Cue) (ports : ∀ tag, Port (tasks tag) Display Display)
    (init : Entrant → MasteryState Program) {tag : Tag}
    (localAccess : localCue (cueOf tag))
    (method : Method Program) (input : Input tag) :
    let ops := compile (toPortCandidate computation weights curriculum cueOf ports init)
    ops.call mastered tag method input =
      ops.call (fun item => mastered item ∧ block item) tag method input := by
  dsimp only
  apply Option.ext
  intro charge
  rw [exact_toPortCandidate_call, exact_toPortCandidate_call]
  rw [← separable_licensed_iff separated mastered ideal localAccess]
  apply and_congr_right
  intro licensed
  apply exists_congr
  intro output
  apply exists_congr
  intro trace
  apply exists_congr
  intro visits
  apply and_congr_right
  intro played
  rw [separable_assessCost_eq weights separated mastered ideal.1 localAccess _ visits]
  intro moment member
  obtain ⟨program, _, indexed, occurs⟩ := play_accounted law licensed played moment member
  exact ⟨program, separated.access _ _ localAccess indexed, occurs⟩

end Modularity

end SkillModel
