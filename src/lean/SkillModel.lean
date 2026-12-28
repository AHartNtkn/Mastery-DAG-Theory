import Std

/-! Finite prerequisite orders and the sets of skills that can be mastered in them. -/

set_option autoImplicit false

namespace SkillModel

/-- The set of currently mastered programs. -/
abbrev MasteryState (Skill : Type) := Skill → Prop

variable {Skill : Type}

/-- A finite strict order on distinct skill vertices. -/
structure MasteryDAG (Skill : Type) where
  vertices : List Skill
  nodup : vertices.Nodup
  before : Skill → Skill → Prop
  ends : ∀ first second, before first second → first ∈ vertices ∧ second ∈ vertices
  irrefl : ∀ skill, ¬ before skill skill
  trans : ∀ first middle second, before first middle → before middle second → before first second

variable (dag : MasteryDAG Skill)

/-- A mastery ideal contains only vertices and includes all their prerequisites. -/
def Ideal (mastered : MasteryState Skill) : Prop :=
  (∀ skill, mastered skill → skill ∈ dag.vertices) ∧
    ∀ first second, dag.before first second → mastered second → mastered first

/-- An unmastered vertex is offered once all its predecessors are mastered. -/
def Front (mastered : MasteryState Skill) (skill : Skill) : Prop :=
  skill ∈ dag.vertices ∧ ¬ mastered skill ∧ ∀ prior, dag.before prior skill → mastered prior

/-- Add a single skill to mastery. -/
def gain (mastered : MasteryState Skill) (skill : Skill) : MasteryState Skill :=
  fun candidate => mastered candidate ∨ candidate = skill

/-- A cover is a strict prerequisite pair without an intervening vertex. -/
def Cover (first second : Skill) : Prop :=
  dag.before first second ∧ ¬ ∃ middle, dag.before first middle ∧ dag.before middle second

/-- Mastery obtainable by finitely many additions from the empty state. -/
inductive Attain (step : MasteryState Skill → Skill → Prop) : MasteryState Skill → Prop where
  | start : Attain step (fun _ => False)
  | step {mastered skill} : Attain step mastered → step mastered skill →
      Attain step (gain mastered skill)

private theorem gain_ideal {mastered : MasteryState Skill} {skill : Skill}
    (ideal : Ideal dag mastered) (front : Front dag mastered skill) :
    Ideal dag (gain mastered skill) := by
  constructor
  · rintro item (known | rfl)
    · exact ideal.1 item known
    · exact front.1
  · rintro first second before (known | rfl)
    · exact Or.inl (ideal.2 first second before known)
    · exact Or.inl (front.2.2 first before)

private theorem maximal_member (items : List Skill) (nonempty : items ≠ []) :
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
theorem MasteryDAG.exists_linear_extension (dag : MasteryDAG Skill) :
    ∃ order : List Skill,
      order.Perm dag.vertices ∧ order.Pairwise (fun earlier later => ¬ dag.before later earlier) := by
  have extend (size : Nat) (items : List Skill) (length : items.length = size) :
      ∃ order : List Skill,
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

private theorem filter_shorter {items : List Skill} {item : Skill} {keep : Skill → Bool}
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
theorem attain_front_iff_ideal {mastered : MasteryState Skill} :
    Attain (Front dag) mastered ↔ Ideal dag mastered := by
  constructor
  · intro attained
    induction attained with
    | start => exact ⟨fun _ impossible => impossible.elim, fun _ _ _ impossible => impossible.elim⟩
    | step _ front ih => exact gain_ideal dag ih front
  · classical
    have enumerate (size : Nat) (items : List Skill) (length : items.length = size)
        (state : MasteryState Skill) (ideal : Ideal dag state)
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
          let earlier : MasteryState Skill := fun item => state item ∧ item ≠ last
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


section Recovery

/-- The target together with all its strict prerequisites. -/
def principalIdeal (target : Skill) : MasteryState Skill :=
  fun item => item = target ∨ dag.before item target

/-- Every vertex generates an ideal. -/
theorem principalIdeal_is_ideal {target : Skill} (member : target ∈ dag.vertices) :
    Ideal dag (principalIdeal dag target) := by
  constructor
  · rintro item (rfl | before)
    · exact member
    · exact (dag.ends _ _ before).1
  · rintro first second before (rfl | prior)
    · exact Or.inr before
    · exact Or.inr (dag.trans _ _ _ before prior)

/-- A strict prerequisite is a distinct vertex forced by mastery of the target. -/
theorem before_iff_ideal_subset {first second : Skill}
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
def full : MasteryState Skill := fun skill => skill ∈ dag.vertices

/-- Full mastery is an ideal of every prerequisite order. -/
theorem full_is_ideal : Ideal dag (full dag) := by
  exact ⟨fun _ member => member, fun _ _ before _ => (dag.ends _ _ before).1⟩

/-- Identical attainable ideals determine the same strict order everywhere. -/
theorem order_eq_of_same_ideals (firstDag secondDag : MasteryDAG Skill)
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
inductive CoverPath : Skill → Skill → Prop where
  | single {first second} : Cover dag first second → CoverPath first second
  | extend {first middle second} :
      CoverPath first middle → Cover dag middle second → CoverPath first second

/-- The covers generate exactly the strict order. -/
theorem coverPath_iff_before {first second : Skill} :
    CoverPath dag first second ↔ dag.before first second := by
  classical
  constructor
  · intro path
    induction path with
    | single cover => exact cover.1
    | extend _ cover prior => exact dag.trans _ _ _ prior cover.1
  · intro before
    have paths {state : MasteryState Skill} (reached : Attain (Front dag) state) :
        ∀ target, state target → dag.before first target → CoverPath dag first target := by
      induction reached with
      | start => exact fun _ impossible => impossible.elim
      | step _ front earlier =>
        rintro target (known | rfl) prior
        · exact earlier target known prior
        let between := dag.vertices.filter fun item =>
          decide (dag.before first item ∧ dag.before item target)
        have includes (item : Skill) (lower : dag.before first item) (upper : dag.before item target) :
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
structure IdealClosed (vertices : List Skill) (family : MasteryState Skill → Prop) : Prop where
  supported : ∀ state, family state → ∀ item, state item → item ∈ vertices
  empty : family (fun _ => False)
  full : family (fun item => item ∈ vertices)
  inter : ∀ collection : MasteryState Skill → Prop, (∀ state, collection state → family state) →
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
    {vertices : List Skill} (nodup : vertices.Nodup) {family : MasteryState Skill → Prop} :
    IdealClosed vertices family ↔ ∃ order : MasteryDAG Skill,
      order.vertices = vertices ∧ ∀ state, Ideal order state ↔ family state := by
  classical
  constructor
  · intro closed
    let forces := fun target prior => ∀ state, family state → state target → state prior
    let order : MasteryDAG Skill := {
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
    have belongs (target : Skill) : family (cone target) := by
      simpa only [cone, forces, and_imp] using
        closed.inter (fun other => family other ∧ other target) (fun _ member => member.1)
    have build (items : List Skill) :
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
    {family : MasteryState Skill → Prop} {first second : MasteryState Skill}
    (left : family first) (right : family second)
    (missing : ¬ family (fun item => first item ∧ second item)) :
    ¬ ∃ order : MasteryDAG Skill, ∀ state, Ideal order state ↔ family state := by
  rintro ⟨order, same⟩
  have firstIdeal := (same first).mpr left
  have secondIdeal := (same second).mpr right
  exact missing ((same _).mp ⟨fun item known => firstIdeal.1 item known.1,
    fun prior target before known => ⟨firstIdeal.2 prior target before known.1,
      secondIdeal.2 prior target before known.2⟩⟩)

end Recovery

end SkillModel
