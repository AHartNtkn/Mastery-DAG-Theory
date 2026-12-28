import InkMultiplyLayout
import InkCodeExecution
import InkDAG
import InkInvestmentBound

/-! The adjacent worksheet's two-write product of any two digits, learned from two halves of the
multiplication table. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

namespace Grade4.InkStandingProduct

open Ink Ink.Control Ink.Control.Study InkDecimal SkillModel
open InkMultiply hiding displayOperands

private def half (upper : Bool) (recollection : Recollection limits) : Recollection limits :=
  {recollection with
    items := recollection.items.filter fun item =>
      ((List.range 10).any fun digit => item.2.head? == some (digitGlyph (Fin.ofNat 10 digit)) && decide (5 ≤ digit)) == upper
    cued := fun item member => recollection.cued item (List.mem_filter.mp member).1}

/-- The products whose first digit is at most 4, or at least 5. -/
def halfTable (upper : Bool) : Code limits :=
  .inferAt (half upper productLowFacts) (.inferAt (half upper productHighFacts) .stop)

/-- One half of the table as a skill. -/
abbrev part (upper : Bool) : Term limits := Term.ofCode (halfTable upper)

/-- The product of any two digits. -/
abbrev product : Term limits := Term.ofCode (writeProduct .adjacent)

private abbrev places : List (NewStep limits) := written product

private theorem places_distinct : places.Nodup := by
  show (written product).Nodup
  simp [product, writeProduct, Term.ofCode, Term.splice]

private theorem memorized : (things product).Nodup ∧ (things product).length = 200 := by decide +kernel

/-- From nothing, the product takes a step for each of its two writes and each of the 200 digits
that they recall. -/
theorem product_from_nothing {effort : Nat} (learns : LearnsAt [] product effort) : 202 ≤ effort := by
  have least := learns.floor noShortcut_nil (things product) memorized.1
    (fun _ held => ⟨recalls_iff.mpr held, by simp⟩) places places_distinct (List.Subset.refl _)
  rwa [memorized.2] at least

/-- That many steps are enough. -/
theorem product_learned_alone : LearnsAt [] product 202 := by
  have learns := LearnsAt.ofCode [] (writeProduct .adjacent) _ (List.Subset.refl _)
  rw [memorized.2] at learns
  exact learns

private abbrev uses (upper : Bool) : List (NewStep limits) :=
  [.use (half upper productLowFacts), .use (half upper productHighFacts)]

private theorem supplied (upper : Bool) (recollection : Recollection limits)
    (which : recollection = productLowFacts ∨ recollection = productHighFacts) :
    half upper recollection ∈ recollections (part upper) := by
  rcases which with rfl | rfl <;> simp [recollections, halfTable, Term.ofCode, Term.splice, instructions]

private theorem halves (upper : Bool) :
    pairings (half upper productLowFacts) ⊆ pairings productLowFacts ∧
    pairings (half upper productHighFacts) ⊆ pairings productHighFacts := by
  cases upper <;> constructor <;> decide +kernel

private theorem halves_cover (recollection : Recollection limits)
    (which : recollection = productLowFacts ∨ recollection = productHighFacts) :
    pairings recollection ⊆ pairings (half false recollection) ++ pairings (half true recollection) := by
  rcases which with rfl | rfl <;> decide +kernel

/-- With both halves mastered, the product takes six steps. For each of its two writes, one step says
that it comes next and two say to use the halves. -/
theorem product_after_halves {known : List (Term limits)} (mastered : ∀ upper, part upper ∈ known) :
    LearnsAt known product 6 := by
  refine ⟨places ++ uses false ++ uses true, ?_, rfl⟩
  have write (recollection : Recollection limits) (rest : Term limits)
      (which : recollection = productLowFacts ∨ recollection = productHighFacts)
      (told : .next (.inferAt recollection rest) ∈ places)
      (tail : Learns known (places ++ uses false ++ uses true) rest) :
      Learns known (places ++ uses false ++ uses true) (.inferAt recollection rest) := by
    refine .recollect (by simp [told]) [half false recollection, half true recollection] ?_ ?_ ?_ tail
    · intro source listed
      simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
      rcases listed with rfl | rfl
      · exact ⟨by rcases which with rfl | rfl <;> simp, _, mastered _, supplied _ _ which⟩
      · exact ⟨by rcases which with rfl | rfl <;> simp, _, mastered _, supplied _ _ which⟩
    · intro source listed
      simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
      rcases listed with rfl | rfl <;> rcases which with rfl | rfl <;>
        first | exact (halves _).1 | exact (halves _).2
    · intro pairing listed
      rcases List.mem_append.mp (halves_cover _ which listed) with held | held
      · exact .inr ⟨_, List.mem_cons_self, held⟩
      · exact .inr ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, held⟩
  exact write _ _ (.inl rfl) List.mem_cons_self
    (write _ _ (.inr rfl) (List.mem_cons_of_mem _ List.mem_cons_self) .stop)

private theorem half_counts (upper : Bool) :
    (things (part upper)).length = 100 ∧ ((things product).filter (· ∉ things (part upper))).length = 100 := by
  cases upper <;> decide +kernel

/-- Mastering either half alone saves at least 98 steps, so each half is a beneficial prerequisite. -/
theorem half_is_beneficial (upper : Bool) : DAG.Beneficial (part upper) product := by
  let fresh := (things product).filter (· ∉ things (part upper))
  refine ⟨[], 104, ⟨places ++ uses upper ++ fresh.map .recall, ?_, ?_⟩,
    fun _ learns => Nat.lt_of_lt_of_le (by decide) (product_from_nothing learns)⟩
  · have write (recollection : Recollection limits) (rest : Term limits)
        (which : recollection = productLowFacts ∨ recollection = productHighFacts)
        (told : .next (.inferAt recollection rest) ∈ places)
        (tail : Learns [part upper] (places ++ uses upper ++ fresh.map .recall) rest) :
        Learns [part upper] (places ++ uses upper ++ fresh.map .recall) (.inferAt recollection rest) := by
      have split : pairings recollection ⊆ fresh ++ pairings (half upper recollection) := by
        rcases which with rfl | rfl <;> cases upper <;> decide +kernel
      refine .recollect (by simp [told]) [half upper recollection] ?_ ?_ ?_ tail
      · intro source listed
        obtain rfl := List.mem_singleton.mp listed
        exact ⟨by rcases which with rfl | rfl <;> simp, _, List.mem_cons_self, supplied _ _ which⟩
      · intro source listed
        obtain rfl := List.mem_singleton.mp listed
        rcases which with rfl | rfl
        · exact (halves _).1
        · exact (halves _).2
      · intro pairing listed
        refine (List.mem_append.mp (split listed)).imp (fun new => ?_) fun held => ⟨_, List.mem_cons_self, held⟩
        exact List.mem_append_right _ (List.mem_map_of_mem new)
    exact write _ _ (.inl rfl) List.mem_cons_self
      (write _ _ (.inr rfl) (List.mem_cons_of_mem _ List.mem_cons_self) .stop)
  · rw [List.length_append, List.length_map, (half_counts upper).2]
    rfl

private theorem halves_differ : part false ≠ part true ∧ ∀ upper, part upper ≠ product := by
  have counted := memorized.2
  refine ⟨fun same => ?_, fun upper same => ?_⟩
  · have first : things (part false) ≠ things (part true) := by decide +kernel
    exact first (congrArg things same)
  · rw [← same, (half_counts upper).1] at counted
    cases counted

/-- The two halves are learned first, in either order, and then the product of any two digits. -/
def organization : DAG.Organization limits where
  vertices := [part false, part true, product]
  nodup := by simp [halves_differ.1, halves_differ.2]
  before first second := (∃ upper, first = part upper) ∧ second = product
  ends := by
    rintro _ _ ⟨⟨upper, rfl⟩, rfl⟩
    cases upper <;> simp
  irrefl := by
    rintro _ ⟨⟨upper, rfl⟩, same⟩
    exact halves_differ.2 upper same
  trans := by
    rintro _ _ _ ⟨_, rfl⟩ ⟨⟨upper, same⟩, _⟩
    exact (halves_differ.2 upper same.symm).elim

/-- Learning takes 210 steps in total and 102 for the hardest skill. -/
theorem prepares : DAG.Prepares organization ⟨210, 102⟩ := by
  classical
  have half (upper : Bool) (known : List (Term limits)) : LearnsAt known (part upper) 102 := by
    have learns := LearnsAt.ofCode known (halfTable upper) _ (List.Subset.refl _)
    rw [(half_counts upper).1] at learns
    exact learns
  refine ⟨fun term => if term = product then 6 else 102, fun term member => ?_, ?_⟩
  · change term ∈ [part false, part true, product] at member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · simpa only [halves_differ.2, ite_false] using half false _
    · simpa only [halves_differ.2, ite_false] using half true _
    · simpa only [ite_true] using product_after_halves fun upper =>
        (organization.mem_ancestors _ _).mpr ⟨⟨upper, rfl⟩, rfl⟩
  · simp [DAG.Organization.learning, organization, halves_differ.2]

/-- The operands at their adjacent sites, with a blank workspace. -/
def displayOperands (first second : Digit) : Board limits :=
  ⟨fun site => if site = multiplicandPort.val then some (digitGlyph first) else
    if site = multiplierPort.val then some (digitGlyph second) else none, (0, 0)⟩

/-- The input board with exactly the units and tens of the product written at their sites. -/
def writtenProduct (first second : Digit) : Board limits :=
  write (write (displayOperands first second) productLowFacts.target (digitGlyph (productLow first second)))
    productHighFacts.target (digitGlyph (productHigh first second))

private theorem evaluates : ∀ first second : Digit,
    Ink.eval 3 (writeProduct .adjacent) (displayOperands first second) =
      some ((writtenProduct first second, true), [Ink.lookup productLowFacts, Ink.lookup productHighFacts]) := by
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
  repeat' constructor

/-- Whatever else is mastered, every execution writes the two digits of the product in eight steps. -/
theorem performs (memory : Memory limits) (first second : Digit) :
    Finishes memory (State.start product (displayOperands first second)) ∧
    ∀ {trace output}, Run memory (State.start product (displayOperands first second)) trace
      (State.returned output true) → output = writtenProduct first second ∧ carryingOut trace = 8 := by
  obtain ⟨actual, path, physical⟩ := ofCode_execution (evaluates first second) memory []
  refine ⟨path.finishes (.submit _), fun ran => ?_⟩
  obtain ⟨rfl, rfl⟩ := path.only_return rfl ran
  refine ⟨rfl, ?_⟩
  have same := congrArg (fun charges => (charges.map Prod.fst).sum) physical
  simp only [List.map_map] at same
  exact Eq.trans same rfl

/-- The fixed 77 × 55 worksheet exercises the inline program in 468 ticks with
96 deposits. -/
theorem inline_multiplication_trace :
    ((Procedure.evaluate 1000 InkMultiply.program (InkMultiply.display (77, 55))).map
      (fun result => (result.1.2, (result.2.2.map Moment.ticks).sum, (result.2.2.map Moment.marks).sum))) =
      some (true, 468, 96) := by
  decide +kernel

end Grade4.InkStandingProduct
