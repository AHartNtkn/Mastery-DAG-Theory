import Order

/-! Instrumented computations and acquisition in finite prerequisite orders. -/

set_option autoImplicit false

namespace SkillModel

open Order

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

/-- Positive prices for physical work, bindings, shared slots, and private attention. -/
structure Weights where
  tick : Nat
  bind : Nat
  slot : Nat
  focus : Nat
  positive : tick > 0 ∧ bind > 0 ∧ slot > 0 ∧ focus > 0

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

end SkillModel
