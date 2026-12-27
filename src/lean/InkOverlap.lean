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

/-- The distinct other responses suggested by some compatible cue sharing an observed fact. -/
def compatibleResponses (memory : List (Association Role Value Response))
    (observed : Observation Role Value) (selected : Response) : List Response :=
  distinct ((memory.filter fun learned =>
    learned.2 != selected && learned.1.any (· ∈ observed) && compatible learned.1 observed).map Prod.snd)

/-- The distinct other responses suggested by an individual observed fact. -/
def factResponses (memory : List (Association Role Value Response))
    (fact : Fact Role Value) (selected : Response) : List Response :=
  distinct ((memory.filter fun learned => learned.2 != selected && decide (fact ∈ learned.1)).map Prod.snd)

/-- Membership characterizes the compatible rival set by the existence of a supporting cue. -/
theorem mem_compatibleResponses {memory : List (Association Role Value Response)}
    {observed : Observation Role Value} {selected response : Response} :
    response ∈ compatibleResponses memory observed selected ↔
      response ≠ selected ∧ ∃ cue, (cue, response) ∈ memory ∧ Shares cue observed ∧ Compatible cue observed := by
  simp only [compatibleResponses, mem_distinct, List.mem_map, List.mem_filter, Bool.and_eq_true,
    bne_iff_ne, List.any_eq_true, decide_eq_true_eq, compatible_iff, Shares]
  constructor
  · rintro ⟨⟨cue, _⟩, ⟨learned, ⟨⟨other, shared⟩, agrees⟩⟩, rfl⟩
    exact ⟨other, cue, learned, shared, agrees⟩
  · rintro ⟨other, cue, learned, shared, agrees⟩
    exact ⟨(cue, response), ⟨learned, ⟨⟨other, shared⟩, agrees⟩⟩, rfl⟩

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

theorem compatibleResponses_nodup (memory : List (Association Role Value Response))
    (observed : Observation Role Value) (selected : Response) :
    (compatibleResponses memory observed selected).Nodup := distinct_nodup _

theorem factResponses_nodup (memory : List (Association Role Value Response))
    (fact : Fact Role Value) (selected : Response) :
    (factResponses memory fact selected).Nodup := distinct_nodup _

end Relations

/-- The anonymous counts for one decision. Positive individual counts are listed in increasing order. -/
structure Profile where
  compatibleRivals : Nat
  factRivals : List Nat
  deriving DecidableEq, Repr

/-- The number of individual facts with at least the specified number of rivals. -/
def Profile.atLeast (profile : Profile) (threshold : Nat) : Nat :=
  profile.factRivals.countP fun count => threshold ≤ count

/-- Coordinatewise comparison of compatible rivalry and all positive individual thresholds. -/
def Profile.noMoreThan (first second : Profile) : Prop :=
  first.compatibleRivals ≤ second.compatibleRivals ∧
    ∀ threshold, 0 < threshold → first.atLeast threshold ≤ second.atLeast threshold

/-- The common interference price accepts only anonymous counts. -/
structure Law where
  price : Profile → Nat
  zero : price ⟨0, []⟩ = 0
  monotone : ∀ {first second}, first.noMoreThan second → price first ≤ price second

/-- A calibration with no interference surcharge. -/
def zeroLaw : Law := ⟨fun _ => 0, rfl, fun _ => Nat.le_refl _⟩

section Construction

variable {Role Value Response : Type} [DecidableEq Role] [DecidableEq Value] [DecidableEq Response]

/-- The profile counts compatible rivals and collects the positive counts of distinct observed facts. -/
def profile (memory : List (Association Role Value Response))
    (observed : Observation Role Value) (selected : Response) : Profile :=
  ⟨(compatibleResponses memory observed selected).length,
    (((distinct observed).map fun fact => (factResponses memory fact selected).length).filter
      (0 < ·)).mergeSort⟩

/-- A unary read contributes its individual rival count exactly when it is positive. -/
theorem profile_single_fact (memory : List (Association Role Value Response))
    (fact : Fact Role Value) (selected : Response) :
    let count := (factResponses memory fact selected).length
    profile memory [fact] selected =
      ⟨(compatibleResponses memory [fact] selected).length, if 0 < count then [count] else []⟩ := by
  simp only [profile, distinct, List.not_mem_nil, ite_false, List.map_cons, List.map_nil, List.filter_cons,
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

private theorem compatibleResponses_subset {first second : List (Association Role Value Response)}
    (included : first ⊆ second) (observed : Observation Role Value) (selected : Response) :
    compatibleResponses first observed selected ⊆ compatibleResponses second observed selected := by
  intro response present
  obtain ⟨other, cue, learned, shared, agrees⟩ := mem_compatibleResponses.mp present
  exact mem_compatibleResponses.mpr ⟨other, cue, included learned, shared, agrees⟩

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
  · exact (distinct_nodup _).length_le_of_subset (compatibleResponses_subset included observed selected)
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

/-- Reordering and duplicating associations or observation facts preserves the anonymous profile. -/
theorem profile_extensional {first second : List (Association Role Value Response)}
    {observed other : Observation Role Value} (sameMemory : ∀ association, association ∈ first ↔ association ∈ second)
    (sameFacts : ∀ fact, fact ∈ observed ↔ fact ∈ other) (selected : Response) :
    profile first observed selected = profile second other selected := by
  have compatibleMembers : ∀ response,
      response ∈ compatibleResponses first observed selected ↔ response ∈ compatibleResponses second other selected := by
    intro response
    simp only [mem_compatibleResponses, Compatible, Shares, ← sameMemory, ← sameFacts]
  have factMembers (fact : Fact Role Value) : ∀ response,
      response ∈ factResponses first fact selected ↔ response ∈ factResponses second fact selected := by
    intro response
    simp only [mem_factResponses, ← sameMemory]
  have compatiblePerm : (compatibleResponses first observed selected).Perm (compatibleResponses second other selected) :=
    (List.perm_ext_iff_of_nodup (distinct_nodup _) (distinct_nodup _)).mpr compatibleMembers
  have factCount (fact : Fact Role Value) : (factResponses first fact selected).length =
      (factResponses second fact selected).length :=
    ((List.perm_ext_iff_of_nodup (distinct_nodup _) (distinct_nodup _)).mpr (factMembers fact)).length_eq
  have factPerm : (distinct observed).Perm (distinct other) :=
    (List.perm_ext_iff_of_nodup (distinct_nodup _) (distinct_nodup _)).mpr (by simpa using sameFacts)
  unfold profile
  rw [compatiblePerm.length_eq, List.map_congr_left (fun fact _ => factCount fact)]
  congr 1
  exact sort_eq_of_perm ((factPerm.map _).filter _)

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
  zero := by simp
  monotone comparison :=
    Nat.add_le_add (Nat.mul_le_mul_left r comparison.1) (sum_monotone_of_thresholds g zero monotone comparison.2)

/-- The total number of compatible rivals over the decisions of a fixed trace. -/
def traceCompatible (trace : List Profile) : Nat := (trace.map Profile.compatibleRivals).sum

private def traceFacts (trace : List Profile) : List Nat := trace.flatMap Profile.factRivals

/-- The number of observations in the trace with at least the given individual rival count. -/
def traceAtLeast (trace : List Profile) (threshold : Nat) : Nat :=
  (traceFacts trace).countP fun count => threshold ≤ count

/-- The trace's total interference under the same law at every decision. -/
def tracePrice (law : Law) (trace : List Profile) : Nat := (trace.map law.price).sum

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
      have zeroBill (counts : List Nat) : (counts.map fun _ => 0).sum = 0 := by
        induction counts with
        | nil => rfl
        | cons head rest inductionHypothesis => simpa using inductionHypothesis
      simpa only [zeroBill, Nat.add_zero, Nat.one_mul] using linear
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
