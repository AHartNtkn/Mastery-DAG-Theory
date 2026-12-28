import Std

/-! Competition from finite relations between observed cue patterns and responses. -/

set_option autoImplicit false

namespace Ink.Overlap

/-- A fact assigns one value to one observation role. -/
abbrev Fact (Role Value : Type) := Role × Value

/-- An observation enumerates the graph of a finite partial assignment. -/
abbrev Observation (Role Value : Type) := List (Fact Role Value)

/-- An association pairs a nonempty cue pattern with an acquired response. -/
abbrev Association (Role Value Response : Type) := Observation Role Value × Response

section Relations

variable {Role Value Response : Type}

/-- An assignment has at most one value at each role. -/
def IsAssignment (facts : Observation Role Value) : Prop :=
  ∀ fact ∈ facts, ∀ seen ∈ facts, fact.1 = seen.1 → fact.2 = seen.2

/-- Two assignments are compatible when they agree at all shared roles. -/
def Compatible (cue observed : Observation Role Value) : Prop :=
  ∀ fact ∈ cue, ∀ seen ∈ observed, fact.1 = seen.1 → fact.2 = seen.2

/-- Two observations share a fact when their graphs intersect. -/
def Shares (cue observed : Observation Role Value) : Prop :=
  ∃ fact ∈ cue, fact ∈ observed

/-- A full match contains every fact required by the cue. -/
def FullyMatches (cue observed : Observation Role Value) : Prop :=
  cue ⊆ observed

/-- Finite cue evaluation distinguishes a possible suggestion from a full match. -/
def fullMatch [DecidableEq Role] [DecidableEq Value]
    (cue observed : Observation Role Value) : Bool :=
  cue.all (· ∈ observed)

@[simp] theorem fullMatch_iff [DecidableEq Role] [DecidableEq Value]
    {cue observed : Observation Role Value} : fullMatch cue observed = true ↔ FullyMatches cue observed := by
  simp [fullMatch, FullyMatches, List.subset_def]

/-- On valid assignments, compatibility means their union is again an assignment. -/
theorem compatible_iff_union_assignment {cue observed : Observation Role Value}
    (validCue : IsAssignment cue) (validObserved : IsAssignment observed) :
    Compatible cue observed ↔ IsAssignment (cue ++ observed) := by
  constructor
  · intro compatible fact factIn seen seenIn sameRole
    rcases List.mem_append.mp factIn with inCue | inObserved <;>
      rcases List.mem_append.mp seenIn with seenCue | seenObserved
    · exact validCue fact inCue seen seenCue sameRole
    · exact compatible fact inCue seen seenObserved sameRole
    · exact (compatible seen seenCue fact inObserved sameRole.symm).symm
    · exact validObserved fact inObserved seen seenObserved sameRole
  · intro union fact factIn seen seenIn sameRole
    exact union fact (List.mem_append_left _ factIn) seen (List.mem_append_right _ seenIn) sameRole

/-- Every full match of a nonempty cue on a valid assignment is a compatible suggestion. -/
theorem fullyMatches_suggests {cue observed : Observation Role Value}
    (nonempty : cue ≠ []) (validObserved : IsAssignment observed)
    (full : FullyMatches cue observed) : Shares cue observed ∧ Compatible cue observed := by
  constructor
  · obtain ⟨fact, member⟩ := List.exists_mem_of_ne_nil cue nonempty
    exact ⟨fact, member, full member⟩
  · exact fun fact member => validObserved fact (full member)

variable [DecidableEq Role] [DecidableEq Value] [DecidableEq Response]

private def compatible (cue observed : Observation Role Value) : Bool :=
  cue.all fun fact => observed.all fun seen => fact.1 != seen.1 || fact.2 == seen.2

private theorem compatible_iff {cue observed : Observation Role Value} :
    compatible cue observed = true ↔ Compatible cue observed := by
  simp only [compatible, List.all_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq, Compatible]
  constructor
  · intro agrees fact member seen seenMember same
    exact (agrees fact member seen seenMember).resolve_left (fun different => different same)
  · intro agrees fact member seen seenMember
    by_cases same : fact.1 = seen.1
    · exact Or.inr (agrees fact member seen seenMember same)
    · exact Or.inl same

private def distinct {Element : Type} [DecidableEq Element] : List Element → List Element
  | [] => []
  | item :: rest => if item ∈ rest then distinct rest else item :: distinct rest

@[simp] private theorem mem_distinct {Element : Type} [DecidableEq Element]
    {items : List Element} {item : Element} : item ∈ distinct items ↔ item ∈ items := by
  induction items with
  | nil => rfl
  | cons head rest inductionHypothesis =>
    by_cases duplicate : head ∈ rest
    · simp only [distinct, ite_eq_left duplicate, inductionHypothesis, List.mem_cons]
      exact ⟨Or.inr, fun compatible => compatible.elim (fun same => same ▸ duplicate) id⟩
    · simp [distinct, duplicate, inductionHypothesis]

private theorem distinct_nodup {Element : Type} [DecidableEq Element]
    (items : List Element) : (distinct items).Nodup := by
  induction items with
  | nil => exact List.nodup_nil
  | cons head rest inductionHypothesis =>
    by_cases duplicate : head ∈ rest
    · simpa [distinct, duplicate] using inductionHypothesis
    · simp [distinct, duplicate, inductionHypothesis]

/-- The cardinality of the intersection of the cue and observation fact sets. -/
def sharedFactCount (cue observed : Observation Role Value) : Nat :=
  (distinct observed).countP (· ∈ cue)

private theorem sharedFactCount_positive {cue observed : Observation Role Value} :
    1 ≤ sharedFactCount cue observed ↔ Shares cue observed := by
  simp only [sharedFactCount, List.one_le_countP_iff, mem_distinct, decide_eq_true_eq, Shares]
  exact exists_congr (fun _ => and_comm)

/-- Distinct rivals supported by at least this many facts on a single compatible cue. -/
def supportedResponses (memory : List (Association Role Value Response))
    (observed : Observation Role Value) (selected : Response) (threshold : Nat) : List Response :=
  distinct ((memory.filter fun learned => learned.2 != selected &&
    decide (threshold ≤ sharedFactCount learned.1 observed) && compatible learned.1 observed).map Prod.snd)

/-- Distinct rivals supported by any observed fact on a compatible cue. -/
def compatibleResponses (memory : List (Association Role Value Response))
    (observed : Observation Role Value) (selected : Response) : List Response :=
  supportedResponses memory observed selected 1

/-- Membership requires enough overlap and compatibility on the same acquired cue. -/
theorem mem_supportedResponses {memory : List (Association Role Value Response)}
    {observed : Observation Role Value} {selected response : Response} {threshold : Nat} :
    response ∈ supportedResponses memory observed selected threshold ↔
      response ≠ selected ∧ ∃ cue, (cue, response) ∈ memory ∧
        threshold ≤ sharedFactCount cue observed ∧ Compatible cue observed := by
  simp only [supportedResponses, mem_distinct, List.mem_map, List.mem_filter, Bool.and_eq_true,
    bne_iff_ne, decide_eq_true_eq, compatible_iff]
  constructor
  · rintro ⟨⟨cue, _⟩, ⟨learned, ⟨⟨other, enough⟩, agrees⟩⟩, rfl⟩
    exact ⟨other, cue, learned, enough, agrees⟩
  · rintro ⟨other, cue, learned, enough, agrees⟩
    exact ⟨(cue, response), ⟨learned, ⟨⟨other, enough⟩, agrees⟩⟩, rfl⟩

/-- The distinct other responses suggested by an individual observed fact. -/
def factResponses (memory : List (Association Role Value Response))
    (fact : Fact Role Value) (selected : Response) : List Response :=
  distinct ((memory.filter fun learned => learned.2 != selected && decide (fact ∈ learned.1)).map Prod.snd)

/-- Membership characterizes the compatible rival set by the existence of a supporting cue. -/
theorem mem_compatibleResponses {memory : List (Association Role Value Response)}
    {observed : Observation Role Value} {selected response : Response} :
    response ∈ compatibleResponses memory observed selected ↔
      response ≠ selected ∧ ∃ cue, (cue, response) ∈ memory ∧ Shares cue observed ∧ Compatible cue observed := by
  simp only [compatibleResponses, mem_supportedResponses, sharedFactCount_positive]

/-- Membership characterizes individual rivals by the existence of a cue containing that fact. -/
theorem mem_factResponses {memory : List (Association Role Value Response)}
    {fact : Fact Role Value} {selected response : Response} :
    response ∈ factResponses memory fact selected ↔
      response ≠ selected ∧ ∃ cue, (cue, response) ∈ memory ∧ fact ∈ cue := by
  simp only [factResponses, mem_distinct, List.mem_map, List.mem_filter, Bool.and_eq_true,
    bne_iff_ne, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨cue, _⟩, ⟨learned, other, supports⟩, rfl⟩
    exact ⟨other, cue, learned, supports⟩
  · rintro ⟨other, cue, learned, supports⟩
    exact ⟨(cue, response), ⟨learned, other, supports⟩, rfl⟩

theorem supportedResponses_nodup (memory : List (Association Role Value Response))
    (observed : Observation Role Value) (selected : Response) (threshold : Nat) :
    (supportedResponses memory observed selected threshold).Nodup := distinct_nodup _

theorem compatibleResponses_nodup (memory : List (Association Role Value Response))
    (observed : Observation Role Value) (selected : Response) :
    (compatibleResponses memory observed selected).Nodup := distinct_nodup _

theorem factResponses_nodup (memory : List (Association Role Value Response))
    (fact : Fact Role Value) (selected : Response) :
    (factResponses memory fact selected).Nodup := distinct_nodup _

end Relations

/-- The anonymous profile of a decision records the positive maximum supports of
compatible rivals and the positive rival counts of individual facts, each in increasing order. -/
structure Profile where
  compatibleSupports : List Nat
  factRivals : List Nat
  deriving DecidableEq, Repr

/-- The number of distinct compatible rivals. -/
def Profile.compatibleRivals (profile : Profile) : Nat := profile.compatibleSupports.length

/-- The number of compatible rivals with at least the specified single-cue support. -/
def Profile.supportAtLeast (profile : Profile) (threshold : Nat) : Nat :=
  profile.compatibleSupports.countP fun support => threshold ≤ support

/-- The number of individual facts with at least the specified number of rivals. -/
def Profile.atLeast (profile : Profile) (threshold : Nat) : Nat :=
  profile.factRivals.countP fun count => threshold ≤ count

/-- Coordinatewise comparison of compatible support and positive individual thresholds.
Threshold zero for compatible support gives the total count. -/
def Profile.noMoreThan (first second : Profile) : Prop :=
  (∀ threshold, first.supportAtLeast threshold ≤ second.supportAtLeast threshold) ∧
    ∀ threshold, 0 < threshold → first.atLeast threshold ≤ second.atLeast threshold

/-- The common interference price accepts only anonymous counts. -/
structure Law where
  price : Profile → Nat
  zero : price ⟨[], []⟩ = 0
  monotone : ∀ {first second}, first.noMoreThan second → price first ≤ price second

/-- A calibration with no interference surcharge. -/
def zeroLaw : Law := ⟨fun _ => 0, rfl, fun _ => Nat.le_refl _⟩

section Construction

variable {Role Value Response : Type} [DecidableEq Role] [DecidableEq Value] [DecidableEq Response]

private def responseSupport (memory : List (Association Role Value Response))
    (observed : Observation Role Value) (response : Response) : Nat :=
  (((memory.filter fun learned => learned.2 == response && compatible learned.1 observed).map
    fun learned => sharedFactCount learned.1 observed).max?).getD 0

private theorem le_responseSupport {memory : List (Association Role Value Response)}
    {observed : Observation Role Value} {response : Response} {threshold : Nat} (positive : 0 < threshold) :
    threshold ≤ responseSupport memory observed response ↔
      ∃ cue, (cue, response) ∈ memory ∧ threshold ≤ sharedFactCount cue observed ∧ Compatible cue observed := by
  let counts := (memory.filter fun learned => learned.2 == response && compatible learned.1 observed).map
    fun learned => sharedFactCount learned.1 observed
  have membership : ∀ count, count ∈ counts ↔
      ∃ cue, (cue, response) ∈ memory ∧ Compatible cue observed ∧ sharedFactCount cue observed = count := by
    intro count
    simp only [counts, List.mem_map, List.mem_filter, Bool.and_eq_true, beq_iff_eq, compatible_iff]
    constructor
    · rintro ⟨⟨cue, _⟩, ⟨learned, rfl, agrees⟩, rfl⟩
      exact ⟨cue, learned, agrees, rfl⟩
    · rintro ⟨cue, learned, agrees, rfl⟩
      exact ⟨(cue, response), ⟨learned, rfl, agrees⟩, rfl⟩
  change threshold ≤ counts.max?.getD 0 ↔ _
  cases maximum : counts.max? with
  | none =>
    have empty := List.max?_eq_none_iff.mp maximum
    constructor
    · simp [Nat.not_le_of_gt positive]
    · rintro ⟨cue, learned, _, agrees⟩
      have present := (membership _).mpr ⟨cue, learned, agrees, rfl⟩
      simp [empty] at present
  | some greatest =>
    change threshold ≤ greatest ↔ _
    constructor
    · intro enough
      obtain ⟨cue, learned, agrees, rfl⟩ := (membership _).mp (List.max?_mem maximum)
      exact ⟨cue, learned, enough, agrees⟩
    · rintro ⟨cue, learned, enough, agrees⟩
      exact Nat.le_trans enough ((List.max?_le_iff maximum).mp (Nat.le_refl _)
        _ ((membership _).mpr ⟨cue, learned, agrees, rfl⟩))

/-- Each compatible rival contributes its maximum shared fact count exactly once.
Each observed fact contributes its positive rival count, including incompatible cues. -/
def profile (memory : List (Association Role Value Response))
    (observed : Observation Role Value) (selected : Response) : Profile :=
  ⟨((compatibleResponses memory observed selected).map (responseSupport memory observed)).mergeSort,
    (((distinct observed).map fun fact => (factResponses memory fact selected).length).filter
      (0 < ·)).mergeSort⟩

/-- The compatible count agrees with the first support threshold on generated profiles. -/
theorem profile_compatibleRivals (memory : List (Association Role Value Response))
    (observed : Observation Role Value) (selected : Response) :
    (profile memory observed selected).compatibleRivals =
      (compatibleResponses memory observed selected).length := by
  simp [Profile.compatibleRivals, profile]

@[simp] theorem Profile.supportAtLeast_zero (profile : Profile) :
    profile.supportAtLeast 0 = profile.compatibleRivals := by
  simp [supportAtLeast, compatibleRivals]

/-- The support threshold counts distinct rivals with enough observed facts on one compatible cue. -/
theorem profile_supportAtLeast (memory : List (Association Role Value Response))
    (observed : Observation Role Value) (selected : Response) {threshold : Nat} (positive : 0 < threshold) :
    (profile memory observed selected).supportAtLeast threshold =
      (supportedResponses memory observed selected threshold).length := by
  unfold Profile.supportAtLeast profile
  rw [(List.mergeSort_perm _ _).countP_eq, List.countP_map, List.countP_eq_length_filter]
  apply List.Perm.length_eq
  apply (List.perm_ext_iff_of_nodup ((compatibleResponses_nodup _ _ _).filter _) (supportedResponses_nodup _ _ _ _)).mpr
  intro response
  simp only [List.mem_filter, Function.comp_apply, decide_eq_true_eq, le_responseSupport positive,
    mem_compatibleResponses, mem_supportedResponses]
  constructor
  · exact fun present => ⟨present.1.1, present.2⟩
  · rintro ⟨other, cue, learned, enough, agrees⟩
    exact ⟨⟨other, cue, learned, sharedFactCount_positive.mp (Nat.le_trans positive enough), agrees⟩,
      cue, learned, enough, agrees⟩

/-- Every compatible rival on a unary read has support one. -/
theorem profile_single_fact (memory : List (Association Role Value Response))
    (fact : Fact Role Value) (selected : Response) :
    let count := (factResponses memory fact selected).length
    profile memory [fact] selected =
      ⟨List.replicate (compatibleResponses memory [fact] selected).length 1, if 0 < count then [count] else []⟩ := by
  have supportOne : ∀ response ∈ compatibleResponses memory [fact] selected,
      responseSupport memory [fact] response = 1 := by
    intro response rival
    obtain ⟨_, cue, learned, shared, agrees⟩ := mem_compatibleResponses.mp rival
    have lower := (le_responseSupport (by decide : 0 < 1)).mpr
      ⟨cue, learned, sharedFactCount_positive.mpr shared, agrees⟩
    have upper : ¬ 2 ≤ responseSupport memory [fact] response := by
      intro tooMuch
      obtain ⟨cue, _, enough, _⟩ := (le_responseSupport (by decide : 0 < 2)).mp tooMuch
      have bound : sharedFactCount cue [fact] ≤ 1 := by
        simpa [sharedFactCount, distinct] using
          (List.countP_le_length (p := (· ∈ cue)) (l := distinct [fact]))
      omega
    omega
  unfold profile
  rw [List.map_congr_left supportOne, List.map_const']
  have sorted : (List.replicate (compatibleResponses memory [fact] selected).length 1).mergeSort =
      List.replicate (compatibleResponses memory [fact] selected).length 1 :=
    List.perm_replicate.mp (List.mergeSort_perm _ _)
  rw [sorted]
  simp only [distinct, List.not_mem_nil, ite_false, List.map_cons, List.map_nil, List.filter_cons,
    List.filter_nil, decide_eq_true_eq]
  split <;> simp

/-- Every quantified threshold counts distinct observations, including a repeated count at distinct facts. -/
theorem profile_atLeast (memory : List (Association Role Value Response))
    (observed : Observation Role Value) (selected : Response) {threshold : Nat} (positive : 0 < threshold) :
    (profile memory observed selected).atLeast threshold =
      (distinct observed).countP fun fact => threshold ≤ (factResponses memory fact selected).length := by
  unfold Profile.atLeast profile
  rw [(List.mergeSort_perm _ _).countP_eq, List.countP_filter, List.countP_map]
  congr 1
  funext fact
  simp only [Function.comp_apply]
  by_cases enough : threshold ≤ (factResponses memory fact selected).length
  · simp [enough, Nat.lt_of_lt_of_le positive enough]
  · simp [enough]

private theorem supportedResponses_subset {first second : List (Association Role Value Response)}
    (included : first ⊆ second) (observed : Observation Role Value) (selected : Response) (threshold : Nat) :
    supportedResponses first observed selected threshold ⊆ supportedResponses second observed selected threshold := by
  intro response present
  obtain ⟨other, cue, learned, enough, agrees⟩ := mem_supportedResponses.mp present
  exact mem_supportedResponses.mpr ⟨other, cue, included learned, enough, agrees⟩

private theorem factResponses_subset {first second : List (Association Role Value Response)}
    (included : first ⊆ second) (fact : Fact Role Value) (selected : Response) :
    factResponses first fact selected ⊆ factResponses second fact selected := by
  intro response present
  obtain ⟨other, cue, learned, supports⟩ := mem_factResponses.mp present
  exact mem_factResponses.mpr ⟨other, cue, included learned, supports⟩

/-- Adding acquired associations cannot decrease rivalry for a fixed observation and response. -/
theorem profile_monotone {first second : List (Association Role Value Response)}
    (included : first ⊆ second) (observed : Observation Role Value) (selected : Response) :
    (profile first observed selected).noMoreThan (profile second observed selected) := by
  constructor
  · intro threshold
    cases threshold with
    | zero =>
      simp only [Profile.supportAtLeast_zero, profile_compatibleRivals]
      exact (supportedResponses_nodup _ _ _ _).length_le_of_subset
        (supportedResponses_subset included observed selected 1)
    | succ threshold =>
      rw [profile_supportAtLeast _ _ _ (Nat.succ_pos _), profile_supportAtLeast _ _ _ (Nat.succ_pos _)]
      exact (supportedResponses_nodup _ _ _ _).length_le_of_subset
        (supportedResponses_subset included observed selected (threshold + 1))
  · intro threshold positive
    rw [profile_atLeast _ _ _ positive, profile_atLeast _ _ _ positive]
    apply List.countP_mono_left
    intro fact _ enough
    simp only [decide_eq_true_eq] at enough ⊢
    exact Nat.le_trans enough ((distinct_nodup _).length_le_of_subset (factResponses_subset included fact selected))

/-- The price of a fixed decision cannot decrease as its relation of acquired associations grows. -/
theorem price_monotone (law : Law) {first second : List (Association Role Value Response)}
    (included : first ⊆ second) (observed : Observation Role Value) (selected : Response) :
    law.price (profile first observed selected) ≤ law.price (profile second observed selected) :=
  law.monotone (profile_monotone included observed selected)

private theorem sorted_eq_of_perm {first second : List Nat} (same : first.Perm second)
    (firstSorted : first.Pairwise (· ≤ ·)) (secondSorted : second.Pairwise (· ≤ ·)) : first = second := by
  induction first generalizing second with
  | nil => exact List.nil_perm.mp same |>.symm
  | cons head rest inductionHypothesis =>
    cases second with
    | nil => exact (List.not_perm_cons_nil same).elim
    | cons other tail =>
      have headMember := same.mem_iff.mp (List.mem_cons_self (a := head) (l := rest))
      have otherMember := same.mem_iff.mpr (List.mem_cons_self (a := other) (l := tail))
      obtain ⟨headLower, restSorted⟩ := List.pairwise_cons.mp firstSorted
      obtain ⟨otherLower, tailSorted⟩ := List.pairwise_cons.mp secondSorted
      have headLe : head ≤ other := (List.mem_cons.mp otherMember).elim
        (fun equal => by simp [equal]) (headLower other)
      have otherLe : other ≤ head := (List.mem_cons.mp headMember).elim
        (fun equal => by simp [equal]) (otherLower head)
      obtain rfl := Nat.le_antisymm headLe otherLe
      rw [inductionHypothesis ((List.perm_cons head).mp same) restSorted tailSorted]

private theorem sort_eq_of_perm {first second : List Nat} (same : first.Perm second) :
    first.mergeSort = second.mergeSort := by
  apply sorted_eq_of_perm ((List.mergeSort_perm _ _).trans (same.trans (List.mergeSort_perm _ _).symm))
  all_goals
    apply List.Pairwise.imp (fun iff => of_decide_eq_true iff)
    exact List.pairwise_mergeSort (by simp; exact fun _ _ _ => Nat.le_trans)
      (by simp; exact Nat.le_total) _

private theorem count_eq_threshold_difference (counts : List Nat) (threshold : Nat) :
    counts.countP (fun count => threshold ≤ count) =
      counts.count threshold + counts.countP (fun count => threshold + 1 ≤ count) := by
  induction counts with
  | nil => rfl
  | cons head rest ih =>
    simp only [List.countP_cons, List.count_cons, ih, beq_iff_eq]
    by_cases same : head = threshold
    · subst head
      simp [show ¬ threshold + 1 ≤ threshold by omega]
      omega
    · by_cases lower : head < threshold
      · have notGe : ¬ threshold ≤ head := by omega
        have notGt : ¬ threshold + 1 ≤ head := by omega
        simp [same, notGe, notGt]
      · have greater : threshold + 1 ≤ head := by omega
        simp [same, greater, Nat.le_of_lt greater]
        omega

private theorem perm_of_thresholds {first second : List Nat}
    (same : ∀ threshold, first.countP (fun count => threshold ≤ count) =
      second.countP (fun count => threshold ≤ count)) : first.Perm second := by
  apply List.perm_iff_count.mpr
  intro threshold
  have equal := same threshold
  rw [count_eq_threshold_difference first threshold, count_eq_threshold_difference second threshold,
    same (threshold + 1)] at equal
  omega

/-- The threshold counts determine the complete anonymous profile at generated decisions. -/
theorem profile_eq_of_thresholds {OtherResponse : Type} [DecidableEq OtherResponse]
    {first : List (Association Role Value Response)} {second : List (Association Role Value OtherResponse)}
    {observed other : Observation Role Value} {selected : Response} {selectedOther : OtherResponse}
    (supports : ∀ threshold, 0 < threshold →
      (supportedResponses first observed selected threshold).length =
      (supportedResponses second other selectedOther threshold).length)
    (facts : ∀ threshold, 0 < threshold →
      (profile first observed selected).atLeast threshold = (profile second other selectedOther).atLeast threshold) :
    profile first observed selected = profile second other selectedOther := by
  have supportCounts : ∀ threshold, (profile first observed selected).supportAtLeast threshold =
      (profile second other selectedOther).supportAtLeast threshold := by
    intro threshold
    cases threshold with
    | zero => simpa [profile_compatibleRivals, compatibleResponses] using supports 1 (by decide)
    | succ threshold =>
      simpa only [profile_supportAtLeast _ _ _ (Nat.succ_pos _)] using supports _ (Nat.succ_pos threshold)
  have supportPerm := perm_of_thresholds supportCounts
  have individualNoZero {counts : List Nat} :
      (counts.filter (0 < ·)).countP (fun count => 0 ≤ count) =
        (counts.filter (0 < ·)).countP (fun count => 1 ≤ count) := by
    rw [List.countP_filter, List.countP_filter]
    congr 1
    funext count
    simp [Nat.succ_le_iff]
  have factCounts : ∀ threshold, (profile first observed selected).atLeast threshold =
      (profile second other selectedOther).atLeast threshold := by
    intro threshold
    cases threshold with
    | zero =>
      have atOne := facts 1 (by decide)
      simp only [Profile.atLeast, profile, (List.mergeSort_perm _ _).countP_eq] at atOne ⊢
      rwa [individualNoZero, individualNoZero]
    | succ threshold => exact facts _ (Nat.succ_pos threshold)
  have factPerm := perm_of_thresholds factCounts
  unfold profile at supportPerm factPerm ⊢
  have sortPerm {left right : List Nat} (same : left.mergeSort.Perm right.mergeSort) : left.mergeSort = right.mergeSort :=
    sort_eq_of_perm ((List.mergeSort_perm _ _).symm.trans (same.trans (List.mergeSort_perm _ _)))
  rw [sortPerm supportPerm, sortPerm factPerm]

/-- Reordering and duplicating associations or observation facts preserves the anonymous profile. -/
theorem profile_extensional {first second : List (Association Role Value Response)}
    {observed other : Observation Role Value} (sameMemory : ∀ association, association ∈ first ↔ association ∈ second)
    (sameFacts : ∀ fact, fact ∈ observed ↔ fact ∈ other) (selected : Response) :
    profile first observed selected = profile second other selected := by
  have factPerm : (distinct observed).Perm (distinct other) :=
    (List.perm_ext_iff_of_nodup (distinct_nodup _) (distinct_nodup _)).mpr (by simpa using sameFacts)
  apply profile_eq_of_thresholds
  · intro threshold _
    apply List.Perm.length_eq
    apply (List.perm_ext_iff_of_nodup (supportedResponses_nodup _ _ _ _) (supportedResponses_nodup _ _ _ _)).mpr
    have sharedCount (cue : Observation Role Value) :
        sharedFactCount cue observed = sharedFactCount cue other := factPerm.countP_eq _
    intro response
    simp only [mem_supportedResponses, sameMemory, sharedCount, Compatible, sameFacts]
  · intro threshold positive
    rw [profile_atLeast _ _ _ positive, profile_atLeast _ _ _ positive]
    have factCount (fact : Fact Role Value) :
        (factResponses first fact selected).length = (factResponses second fact selected).length := by
      apply List.Perm.length_eq
      apply (List.perm_ext_iff_of_nodup (factResponses_nodup _ _ _) (factResponses_nodup _ _ _)).mpr
      intro response
      simp only [mem_factResponses, sameMemory]
    simp only [factCount]
    exact factPerm.countP_eq _

end Construction

private def layerBill (g : Nat → Nat) (counts : List Nat) : Nat → Nat
  | 0 => 0
  | bound + 1 => layerBill g counts bound + (g (bound + 1) - g bound) * (counts.countP fun count => bound + 1 ≤ count)

private theorem sum_map_add (counts : List Nat) (first second : Nat → Nat) :
    (counts.map fun count => first count + second count).sum =
      (counts.map first).sum + (counts.map second).sum := by
  induction counts with
  | nil => rfl
  | cons head rest inductionHypothesis => simp only [List.map_cons, List.sum_cons, inductionHypothesis]; omega

private theorem sum_indicator (counts : List Nat) (threshold charge : Nat) :
    (counts.map fun count => if threshold ≤ count then charge else 0).sum =
      charge * (counts.countP fun count => threshold ≤ count) := by
  induction counts with
  | nil => simp
  | cons head rest inductionHypothesis =>
    by_cases enough : threshold ≤ head
    · simp [enough, inductionHypothesis, Nat.mul_add, Nat.add_comm]
    · simp [enough, inductionHypothesis]

private theorem layerBill_eq (g : Nat → Nat) (zero : g 0 = 0)
    (monotone : ∀ {a b}, a ≤ b → g a ≤ g b) (counts : List Nat) (bound : Nat) :
    layerBill g counts bound = (counts.map fun count => g (min count bound)).sum := by
  induction bound with
  | zero =>
    simp only [layerBill, Nat.min_zero, zero]
    induction counts with
    | nil => rfl
    | cons head rest inductionHypothesis => simpa using inductionHypothesis
  | succ bound inductionHypothesis =>
    rw [layerBill, inductionHypothesis, ← sum_indicator, ← sum_map_add]
    congr 1
    apply List.map_congr_left
    intro count _
    by_cases enough : bound + 1 ≤ count
    · have lower : bound ≤ count := by omega
      have gBound : g bound ≤ g (bound + 1) := monotone (Nat.le_succ bound)
      simp [enough, Nat.min_eq_right enough, Nat.min_eq_right lower]
      omega
    · have upper : count ≤ bound := by omega
      rw [ite_eq_right enough, Nat.add_zero, Nat.min_eq_left upper, Nat.min_eq_left (by omega)]

private theorem layerBill_le (g : Nat → Nat) {first second : List Nat}
    (thresholds : ∀ threshold, 0 < threshold →
      first.countP (fun count => threshold ≤ count) ≤ second.countP (fun count => threshold ≤ count))
    (bound : Nat) : layerBill g first bound ≤ layerBill g second bound := by
  induction bound with
  | zero => exact Nat.le_refl _
  | succ bound inductionHypothesis =>
    exact Nat.add_le_add inductionHypothesis (Nat.mul_le_mul_left _ (thresholds _ (Nat.succ_pos bound)))

private theorem mem_le_sum {count : Nat} {counts : List Nat} (member : count ∈ counts) :
    count ≤ counts.sum := by
  induction counts with
  | nil => simp at member
  | cons head rest inductionHypothesis =>
    rcases List.mem_cons.mp member with same | tail
    · subst head
      exact Nat.le_add_right _ _
    · exact Nat.le_trans (inductionHypothesis tail) (Nat.le_add_left _ _)

private theorem sum_monotone_of_thresholds (g : Nat → Nat) (zero : g 0 = 0)
    (monotone : ∀ {a b}, a ≤ b → g a ≤ g b) {first second : List Nat}
    (thresholds : ∀ threshold, 0 < threshold →
      first.countP (fun count => threshold ≤ count) ≤ second.countP (fun count => threshold ≤ count)) :
    (first.map g).sum ≤ (second.map g).sum := by
  let bound := first.sum + second.sum
  have clipped {counts : List Nat} (bounded : ∀ count ∈ counts, count ≤ bound) :
      (counts.map fun count => g (min count bound)) = counts.map g := by
    apply List.map_congr_left
    intro count member
    rw [Nat.min_eq_left (bounded count member)]
  have firstClipped := clipped (counts := first) fun count member =>
    Nat.le_trans (mem_le_sum member) (Nat.le_add_right _ _)
  have secondClipped := clipped (counts := second) fun count member =>
    Nat.le_trans (mem_le_sum member) (Nat.le_add_left _ _)
  have bounded := layerBill_le g thresholds bound
  rwa [layerBill_eq g zero monotone, layerBill_eq g zero monotone, firstClipped, secondClipped] at bounded

/-- Weight compatible rivals linearly and apply the same nondecreasing curve to every individual count. -/
def additiveLaw (r : Nat) (g : Nat → Nat) (_positive : 0 < r) (zero : g 0 = 0)
    (monotone : ∀ {a b}, a ≤ b → g a ≤ g b) : Law where
  price profile := r * profile.compatibleRivals + (profile.factRivals.map g).sum
  zero := by simp [Profile.compatibleRivals]
  monotone comparison :=
    Nat.add_le_add (Nat.mul_le_mul_left r (by simpa using comparison.1 0))
      (sum_monotone_of_thresholds g zero monotone comparison.2)

/-- Apply separate nondecreasing curves to each compatible support and each individual count. -/
def gradedLaw (support individual : Nat → Nat) (supportZero : support 0 = 0)
    (individualZero : individual 0 = 0)
    (supportMonotone : ∀ {a b}, a ≤ b → support a ≤ support b)
    (individualMonotone : ∀ {a b}, a ≤ b → individual a ≤ individual b) : Law where
  price profile := (profile.compatibleSupports.map support).sum + (profile.factRivals.map individual).sum
  zero := rfl
  monotone comparison := Nat.add_le_add
    (sum_monotone_of_thresholds support supportZero supportMonotone (fun threshold _ => comparison.1 threshold))
    (sum_monotone_of_thresholds individual individualZero individualMonotone comparison.2)

/-- Each compatible rival contributes one plus the cube of its positive support. -/
def cubicSupportLaw : Law :=
  gradedLaw (fun support => if support = 0 then 0 else 1 + support ^ 3) (fun _ => 0)
    rfl rfl (by
      intro lower upper le
      by_cases lowerZero : lower = 0
      · simp [lowerZero]
      · have upperNonzero : upper ≠ 0 := by omega
        simpa [lowerZero, upperNonzero] using Nat.pow_le_pow_left le 3)
    (fun _ => Nat.le_refl _)

/-- The total number of compatible rivals over the decisions of a fixed trace. -/
def traceCompatible (trace : List Profile) : Nat := (trace.map Profile.compatibleRivals).sum

private def traceFacts (trace : List Profile) : List Nat := trace.flatMap Profile.factRivals

/-- The number of observations in the trace with at least the given individual rival count. -/
def traceAtLeast (trace : List Profile) (threshold : Nat) : Nat :=
  (traceFacts trace).countP fun count => threshold ≤ count

/-- The trace's total interference under the same law at every decision. -/
def tracePrice (law : Law) (trace : List Profile) : Nat := (trace.map law.price).sum

private def traceSupports (trace : List Profile) : List Nat := trace.flatMap Profile.compatibleSupports

/-- The number of rival occurrences in the trace at the given compatible support threshold. -/
def traceSupportAtLeast (trace : List Profile) (threshold : Nat) : Nat :=
  (traceSupports trace).countP fun support => threshold ≤ support

private theorem trace_graded (support individual : Nat → Nat) (supportZero : support 0 = 0)
    (individualZero : individual 0 = 0)
    (supportMonotone : ∀ {a b}, a ≤ b → support a ≤ support b)
    (individualMonotone : ∀ {a b}, a ≤ b → individual a ≤ individual b) (trace : List Profile) :
    tracePrice (gradedLaw support individual supportZero individualZero supportMonotone individualMonotone) trace =
      ((traceSupports trace).map support).sum + ((traceFacts trace).map individual).sum := by
  induction trace with
  | nil => rfl
  | cons profile rest ih =>
    change ((profile.compatibleSupports.map support).sum + (profile.factRivals.map individual).sum) +
      tracePrice (gradedLaw support individual supportZero individualZero supportMonotone individualMonotone)
        rest = _
    rw [ih]
    simp [traceSupports, traceFacts]
    omega

private theorem sum_zero_curve (counts : List Nat) : (counts.map fun _ => 0).sum = 0 := by
  induction counts with
  | nil => rfl
  | cons head rest ih => simpa using ih

/-- All graded additive prices agree on the weak order of fixed traces exactly when
every positive compatible support threshold and every positive individual threshold do. -/
theorem trace_graded_le_iff (first second : List Profile) :
    (∀ (support individual : Nat → Nat) (supportZero : support 0 = 0) (individualZero : individual 0 = 0)
      (supportMonotone : ∀ {a b}, a ≤ b → support a ≤ support b)
      (individualMonotone : ∀ {a b}, a ≤ b → individual a ≤ individual b),
        tracePrice (gradedLaw support individual supportZero individualZero supportMonotone individualMonotone) first ≤
        tracePrice (gradedLaw support individual supportZero individualZero supportMonotone individualMonotone) second) ↔
      (∀ threshold, 0 < threshold → traceSupportAtLeast first threshold ≤ traceSupportAtLeast second threshold) ∧
        ∀ threshold, 0 < threshold → traceAtLeast first threshold ≤ traceAtLeast second threshold := by
  constructor
  · intro comparison
    have qualifyingStep (threshold : Nat) (positive : 0 < threshold) :
        (if threshold ≤ 0 then 1 else 0) = 0 ∧
          ∀ {a b : Nat}, a ≤ b → (if threshold ≤ a then 1 else 0) ≤ (if threshold ≤ b then 1 else 0) := by
      refine ⟨by simp [Nat.not_le_of_gt positive], ?_⟩
      intro a b le
      by_cases enough : threshold ≤ a
      · simp [enough, Nat.le_trans enough le]
      · simp [enough]
    constructor
    · intro threshold positive
      obtain ⟨zero, monotone⟩ := qualifyingStep threshold positive
      have charge := comparison (fun count => if threshold ≤ count then 1 else 0)
        (fun _ => 0) zero rfl monotone (fun _ => Nat.le_refl _)
      simpa only [trace_graded, sum_indicator, sum_zero_curve, Nat.one_mul, Nat.add_zero,
        traceSupportAtLeast] using charge
    · intro threshold positive
      obtain ⟨zero, monotone⟩ := qualifyingStep threshold positive
      have charge := comparison (fun _ => 0) (fun count => if threshold ≤ count then 1 else 0)
        rfl zero (fun _ => Nat.le_refl _) monotone
      simpa only [trace_graded, sum_indicator, sum_zero_curve, Nat.one_mul, Nat.zero_add, traceAtLeast] using charge
  · rintro ⟨supports, facts⟩ support individual supportZero individualZero supportMonotone individualMonotone
    rw [trace_graded, trace_graded]
    exact Nat.add_le_add (sum_monotone_of_thresholds support supportZero supportMonotone supports)
      (sum_monotone_of_thresholds individual individualZero individualMonotone facts)

private theorem trace_additive (r : Nat) (g : Nat → Nat) (positive : 0 < r) (zero : g 0 = 0)
    (monotone : ∀ {a b}, a ≤ b → g a ≤ g b) (trace : List Profile) :
    tracePrice (additiveLaw r g positive zero monotone) trace =
      r * traceCompatible trace + ((traceFacts trace).map g).sum := by
  induction trace with
  | nil => simp [tracePrice, traceCompatible, traceFacts]
  | cons current rest inductionHypothesis =>
    change (r * current.compatibleRivals + (current.factRivals.map g).sum) +
      tracePrice (additiveLaw r g positive zero monotone) rest = _
    rw [inductionHypothesis]
    simp [traceCompatible, traceFacts, Nat.mul_add]
    omega

/-- For fixed traces, all linear-compatible and nondecreasing individual prices agree on the weak order
exactly when the compatible total and every positive individual threshold do. -/
theorem trace_additive_le_iff (first second : List Profile) :
    (∀ (r : Nat) (g : Nat → Nat) (positive : 0 < r) (zero : g 0 = 0)
      (monotone : ∀ {a b}, a ≤ b → g a ≤ g b),
        tracePrice (additiveLaw r g positive zero monotone) first ≤
          tracePrice (additiveLaw r g positive zero monotone) second) ↔
      traceCompatible first ≤ traceCompatible second ∧
        ∀ threshold, 0 < threshold → traceAtLeast first threshold ≤ traceAtLeast second threshold := by
  constructor
  · intro comparison
    constructor
    · have linear := comparison 1 (fun _ => 0) (by decide) rfl (fun _ => Nat.le_refl _)
      rw [trace_additive, trace_additive] at linear
      simpa only [sum_zero_curve, Nat.add_zero, Nat.one_mul] using linear
    · intro threshold positive
      let scale := traceCompatible second + 1
      let step := fun count => if threshold ≤ count then scale else 0
      have stepZero : step 0 = 0 := by simp [step, Nat.not_le_of_gt positive]
      have stepMonotone {a b : Nat} (le : a ≤ b) : step a ≤ step b := by
        by_cases enough : threshold ≤ a
        · simp [step, enough, Nat.le_trans enough le]
        · simp [step, enough]
      have price := comparison 1 step (by decide) stepZero stepMonotone
      rw [trace_additive, trace_additive] at price
      simp only [step, sum_indicator, Nat.one_mul] at price
      change traceCompatible first + scale * traceAtLeast first threshold ≤
        traceCompatible second + scale * traceAtLeast second threshold at price
      apply Classical.byContradiction
      intro tooMany
      have strict : traceAtLeast second threshold + 1 ≤ traceAtLeast first threshold := by omega
      have weighted := Nat.mul_le_mul_left scale strict
      rw [Nat.mul_add, Nat.mul_one] at weighted
      unfold scale at weighted price
      omega
  · rintro ⟨compatible, thresholds⟩ r g positive zero monotone
    rw [trace_additive, trace_additive]
    exact Nat.add_le_add (Nat.mul_le_mul_left r compatible)
      (sum_monotone_of_thresholds g zero monotone thresholds)

end Ink.Overlap
