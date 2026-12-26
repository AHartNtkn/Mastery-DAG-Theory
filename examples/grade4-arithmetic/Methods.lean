import Tasks
import Arithmetic

namespace Grade4.Methods

def add (input : Nat × Nat) : Nat := addColumns input.1 input.2 0
def subtract (input : SubtractInput) : Nat := subtractColumns input.val.1 input.val.2 0
def multiply (input : Nat × Nat) : Nat := multiplyColumns input.1 input.2
def divmod (input : DivmodInput) : Nat × Nat := longDivision input.1 input.2.val
def compareWhole (input : Nat × Nat) : Ordering := compareColumns input.1 input.2

theorem add_spec (input) : addCorrect input (add input) := by
  simp [addCorrect, add, addColumns_eq]

theorem subtract_spec (input) : subtractCorrect input (subtract input) := by
  have valid := input.property
  simp only [subtractCorrect, subtract, subtractColumns_eq _ _ 0 (by decide)
    (by simpa using valid), Nat.add_zero]
  omega

theorem multiply_spec (input) : multiplyCorrect input (multiply input) :=
  multiplyColumns_eq _ _

theorem divmod_spec (input) : divmodCorrect input (divmod input) :=
  longDivision_spec _ _ input.2.property

theorem compareWhole_spec (input) : compareCorrect input (compareWhole input) := by
  unfold compareWhole compareCorrect
  rw [compareColumns_eq, Nat.compare_eq_ite_lt]
  by_cases lt : input.1 < input.2
  · simp [lt]
  · by_cases gt : input.2 < input.1
    · simp [lt, gt]
    · simp [show input.1 = input.2 by omega]

/-- Split a numeral at the requested number of low decimal columns. -/
def splitPlaces (n : Nat) : Nat → Nat × Nat
  | 0 => (n, 0)
  | width + 1 =>
      let (higher, digit) := splitDigit n
      let (whole, remainder) := splitPlaces higher width
      (whole, appendDigit remainder digit)

/-- Append a specified number of zero columns. -/
def shiftPlaces (n : Nat) : Nat → Nat
  | 0 => n
  | width + 1 => appendDigit (shiftPlaces n width) 0

theorem shiftPlaces_eq (n width : Nat) :
    shiftPlaces n width = n * 10 ^ width := by
  induction width with
  | zero => simp [shiftPlaces]
  | succ width ih => simp [shiftPlaces, appendDigit, ih, Nat.pow_succ]; ac_rfl

theorem splitPlaces_eq (n width : Nat) :
    splitPlaces n width = (n / 10 ^ width, n % 10 ^ width) := by
  induction width generalizing n with
  | zero => simp [splitPlaces, Nat.mod_one]
  | succ width ih =>
    simp only [splitPlaces, ih, Nat.div_div_eq_div_mul, Nat.pow_succ]
    rw [Nat.mul_comm 10 (10 ^ width)]
    congr 1
    unfold appendDigit
    have qEq := Nat.div_add_mod (n / 10) (10 ^ width)
    have total : n = (10 ^ width * 10) * (n / 10 / 10 ^ width) +
        (10 * (n / 10 % 10 ^ width) + n % 10) := by
      calc
        n = 10 * (n / 10) + n % 10 := (Nat.div_add_mod _ _).symm
        _ = _ := by
          conv => lhs; rw [← qEq]
          rw [Nat.mul_add]
          ac_rfl
    have bound : 10 * (n / 10 % 10 ^ width) + n % 10 < 10 ^ width * 10 := by
      have h := Nat.mod_lt (n / 10) (Nat.pow_pos (by decide : 0 < 10) (n := width))
      omega
    conv => rhs; rw [total, Nat.mul_add_mod, Nat.mod_eq_of_lt bound]

/-- Keep the leading columns and round using the first discarded digit. -/
def roundToPlace (input : RoundToPlaceInput) : Nat :=
  let widthBelow := match input.2 with
    | .tens => 0
    | .hundreds => 1
    | .thousands => 2
  let (retained, leadingDiscarded) := splitDigit (splitPlaces input.1 widthBelow).1
  let rounded := if leadingDiscarded < 5 then retained else add (retained, 1)
  shiftPlaces rounded (widthBelow + 1)

theorem roundToPlace_spec (input) : roundToPlaceCorrect input (roundToPlace input) := by
  rcases input with ⟨n, place⟩
  unfold roundToPlaceCorrect
  cases place <;> dsimp only
  all_goals unfold RoundPlace.value
  all_goals simp [roundToPlace, splitPlaces_eq, shiftPlaces_eq, add, addColumns_eq, Nat.div_div_eq_div_mul]
  all_goals
    split
    · rw [ite_eq_right (by omega)]
      simp
    · rw [ite_eq_left (by omega)]

/-- Evaluate the two subexpressions before applying the operation at their parent. -/
def eval (e : Expr) : Nat :=
  match e with
  | .literal n => n
  | .add left right => add (eval left, eval right)
  | .subtract left right => subtractColumns (eval left) (eval right) 0
  | .multiply left right => multiply (eval left, eval right)
  | .divide left right => (longDivision (eval left) (eval right)).1

theorem eval_eq {e n} (derivation : Expr.Evaluates e n) : eval e = n := by
  induction derivation with
  | literal => rfl
  | add _ _ left right => simp [eval, add, addColumns_eq, left, right]
  | subtract _ _ valid left right =>
      simp [eval, left, right, subtractColumns_eq _ _ 0 (by decide) (by simpa using valid)]
  | multiply _ _ left right => simp [eval, multiply, multiplyColumns_eq, left, right]
  | divide _ _ pos exactness left right =>
      rw [eval, left, right, longDivision_eq _ _ pos, exactness]
      exact Nat.mul_div_cancel _ pos

def evalExpr (input : EvalExprInput) : Nat := eval input.val

theorem evalExpr_spec (input) : evalExprCorrect input (evalExpr input) := by
  obtain ⟨n, derivation⟩ := input.property
  change input.val.Evaluates (eval input.val)
  rw [eval_eq derivation]
  exact derivation

/-- Search for factor pairs from the outside in.
Each division tests the next small factor and gives its possible large partner.
Once the quotient is smaller than the trial divisor, all pairs have been tried. -/
def factorPairs (n trial : Nat) (remaining : Nat) : List Nat :=
  match remaining with
  | 0 => []
  | budget + 1 =>
      let (partner, remainder) := longDivision n trial
      if partner < trial then []
      else if remainder = 0 then
        if partner = trial then [trial]
        else trial :: (factorPairs n (trial + 1) budget ++ [partner])
      else factorPairs n (trial + 1) budget

theorem factorPairs_mem (n trial remaining d : Nat) (positive : 0 < trial)
    (covers : n < trial + remaining) (_hn : 0 < n) :
    d ∈ factorPairs n trial remaining ↔ ∃ e, n = d * e ∧ trial ≤ d ∧ trial ≤ e := by
  induction remaining generalizing trial with
  | zero =>
    simp only [factorPairs, List.not_mem_nil, false_iff]
    rintro ⟨e, prod, dl, el⟩
    have bound := Nat.le_mul_of_pos_right d (by omega : 0 < e)
    omega
  | succ budget ih =>
    have recur := ih (trial + 1) (by omega) (by omega)
    have spec := longDivision_spec n trial positive
    rw [factorPairs, longDivision_eq _ _ positive]
    dsimp only
    simp only [longDivision_eq _ _ positive] at spec
    obtain ⟨eqn, remainder⟩ := spec
    by_cases small : n / trial < trial
    · simp only [ite_eq_left small, List.not_mem_nil, false_iff]
      rintro ⟨e, prod, dl, el⟩
      have large := Nat.mul_le_mul dl el
      have lo := Nat.mul_le_mul_right trial (show n / trial + 1 ≤ trial by omega)
      rw [Nat.add_mul] at lo
      omega
    · rw [ite_eq_right small]
      by_cases exactFit : n % trial = 0
      · rw [ite_eq_left exactFit]
        have full : n = n / trial * trial := by omega
        by_cases equal : n / trial = trial
        · rw [ite_eq_left equal]
          simp only [List.mem_singleton]
          constructor
          · intro hd
            subst d
            exact ⟨trial, by simpa [equal] using full, Nat.le_refl _, Nat.le_refl _⟩
          · rintro ⟨e, prod, dl, el⟩
            by_cases ne : d = trial
            · exact ne
            have strict := Nat.mul_lt_mul_of_pos_right (show trial < d by omega) positive
            have large := Nat.mul_le_mul_left d el
            rw [equal] at full
            omega
        · rw [ite_eq_right equal]
          simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false, recur]
          constructor
          · rintro (hd | ⟨e, prod, dl, el⟩ | hd)
            · subst d
              exact ⟨n / trial, by simpa [Nat.mul_comm] using full, Nat.le_refl _, by omega⟩
            · exact ⟨e, prod, by omega, by omega⟩
            · subst d
              exact ⟨trial, full, by omega, Nat.le_refl _⟩
          · rintro ⟨e, prod, dl, el⟩
            by_cases left : d = trial
            · exact Or.inl left
            · by_cases right : e = trial
              · right; right
                rw [right] at prod
                exact Nat.mul_right_cancel positive (prod.symm.trans full)
              · exact Or.inr (Or.inl ⟨e, prod, by omega, by omega⟩)
      · rw [ite_eq_right exactFit, recur]
        constructor
        · rintro ⟨e, prod, dl, el⟩
          exact ⟨e, prod, by omega, by omega⟩
        · rintro ⟨e, prod, dl, el⟩
          have left : d ≠ trial := by
            intro h
            exact exactFit (Nat.dvd_iff_mod_eq_zero.mp ⟨e, by simpa [h] using prod⟩)
          have right : e ≠ trial := by
            intro h
            exact exactFit (Nat.dvd_iff_mod_eq_zero.mp ⟨d, by simpa [h, Nat.mul_comm] using prod⟩)
          exact ⟨e, prod, by omega, by omega⟩

theorem factorPairs_ordered (n trial remaining : Nat) (positive : 0 < trial)
    (covers : n < trial + remaining) (_hn : 0 < n) :
    (factorPairs n trial remaining).Pairwise (· < ·) := by
  induction remaining generalizing trial with
  | zero => simp [factorPairs]
  | succ budget ih =>
    have recur := ih (trial + 1) (by omega) (by omega)
    have spec := longDivision_spec n trial positive
    rw [factorPairs, longDivision_eq _ _ positive]
    dsimp only
    simp only [longDivision_eq _ _ positive] at spec
    obtain ⟨eqn, _⟩ := spec
    by_cases small : n / trial < trial
    · simp [small]
    · rw [ite_eq_right small]
      by_cases exactFit : n % trial = 0
      · rw [ite_eq_left exactFit]
        by_cases equal : n / trial = trial
        · simp [equal]
        · rw [ite_eq_right equal, List.pairwise_cons, List.pairwise_append]
          simp only [List.mem_append, List.mem_singleton, List.pairwise_singleton, true_and]
          refine ⟨?_, recur, ?_⟩
          · rintro d (hd | rfl)
            · have ⟨_, _, dl, _⟩ := (factorPairs_mem n (trial + 1) budget d
                (by omega) (by omega) _hn).1 hd
              omega
            · omega
          · intro d hd partner hp
            subst partner
            have ⟨e, prod, _, el⟩ := (factorPairs_mem n (trial + 1) budget d
                (by omega) (by omega) _hn).1 hd
            have step := Nat.mul_lt_mul_of_pos_left (show trial < e by omega)
              (show 0 < d from by have ⟨_, _, dl, _⟩ :=
                (factorPairs_mem n (trial + 1) budget d (by omega) (by omega) _hn).1 hd; omega)
            have compare : d * trial < (n / trial) * trial := by omega
            exact Nat.lt_of_mul_lt_mul_right compare
      · simpa [exactFit] using recur

def factors (input : FactorsInput) : List Nat := factorPairs input.val 1 input.val

theorem factors_spec (input) : factorsCorrect input (factors input) := by
  refine ⟨factorPairs_ordered _ _ _ (by decide) (by omega) input.property, ?_⟩
  intro d
  rw [factors, factorPairs_mem _ _ _ _ (by decide) (by omega) input.property]
  constructor
  · rintro ⟨e, prod, dl, _⟩
    exact ⟨by omega, ⟨e, prod⟩⟩
  · rintro ⟨dp, e, prod⟩
    have ep : 0 < e := by
      cases e with
      | zero => simp at prod; have := input.property; omega
      | succ => omega
    exact ⟨e, prod, dp, ep⟩

/-- A number at least two is prime exactly when it has no factor pair with both entries at least two. -/
def isPrime (input : PrimeInput) : Bool :=
  (factorPairs input.val 2 input.val).isEmpty

theorem isPrime_spec (input) : isPrimeCorrect input (isPrime input) := by
  unfold isPrimeCorrect isPrime
  constructor
  · intro empty d divides
    obtain ⟨e, prod⟩ := divides
    have hn := input.property
    by_cases left : d = 1
    · exact Or.inl left
    · by_cases right : e = 1
      · exact Or.inr (by simpa [right] using prod.symm)
      · have dp : 2 ≤ d := by cases d <;> simp_all <;> omega
        have ep : 2 ≤ e := by cases e <;> simp_all <;> omega
        have mem := (factorPairs_mem input.val 2 input.val d (by decide) (by omega)
          (by omega)).2 ⟨e, prod, dp, ep⟩
        simp_all
  · intro noProper
    cases h : factorPairs input.val 2 input.val with
    | nil => rfl
    | cons d ds =>
      have hn := input.property
      have mem : d ∈ factorPairs input.val 2 input.val := by simp [h]
      obtain ⟨e, prod, dp, ep⟩ := (factorPairs_mem input.val 2 input.val d
        (by decide) (by omega) (by omega)).1 mem
      obtain one | self := noProper d ⟨e, prod⟩
      · omega
      · have big := Nat.mul_lt_mul_of_pos_left (show 1 < e by omega) (show 0 < d by omega)
        rw [Nat.mul_one] at big
        omega

/-- Repeat Euclidean division until the remainder vanishes. -/
def gcdEuclidean (a b : Nat) : Nat :=
  if _h : b = 0 then a
  else gcdEuclidean b (longDivision a b).2
termination_by b
decreasing_by exact (longDivision_spec a b (by omega)).2

theorem gcdEuclidean_eq (a b : Nat) : gcdEuclidean a b = Nat.gcd a b := by
  rw [gcdEuclidean]
  split
  · simp_all
  · have hb : 0 < b := by omega
    rw [longDivision_eq _ _ hb, gcdEuclidean_eq]
    rw [Nat.gcd_comm a b, Nat.gcd_rec b a, Nat.gcd_comm]
termination_by b
decreasing_by exact Nat.mod_lt _ (by omega)

def gcd (input : GcdLcmInput) : Nat := gcdEuclidean input.1.val input.2.val

theorem gcd_spec (input) : gcdCorrect input (gcd input) := gcdEuclidean_eq _ _

/-- Divide the product by the greatest common divisor. -/
def lcm (input : GcdLcmInput) : Nat :=
  let a := input.1.val
  let b := input.2.val
  (longDivision (multiply (a, b)) (gcd input)).1

theorem lcm_spec (input) : lcmCorrect input (lcm input) := by
  unfold lcmCorrect lcm gcd
  dsimp only
  rw [gcdEuclidean_eq, longDivision_eq _ _ (Nat.gcd_pos_of_pos_right _ input.2.property)]
  simp [multiply, multiplyColumns_eq, Nat.lcm]


theorem gcdEuclidean_pos (a b : Nat) (hb : 0 < b) : 0 < gcdEuclidean a b := by
  rw [gcdEuclidean_eq]
  exact Nat.gcd_pos_of_pos_right a hb

/-- Divide both terms by their greatest common divisor. -/
def reduceFraction (input : FractionForm) : FractionForm :=
  let divisor := gcdEuclidean input.num input.den
  let num := (longDivision input.num divisor).1
  let den := (longDivision input.den divisor).1
  ⟨num, den, by
    dsimp only [den, divisor]
    rw [gcdEuclidean_eq, longDivision_eq _ _ (Nat.gcd_pos_of_pos_right _ input.den_pos)]
    exact Nat.div_pos (Nat.le_of_dvd input.den_pos (Nat.gcd_dvd_right _ _))
      (Nat.gcd_pos_of_pos_right _ input.den_pos)⟩

theorem reduceFraction_spec (input) : reduceFractionCorrect input (reduceFraction input) := by
  unfold reduceFractionCorrect FractionForm.ReducedValue
  let g := Nat.gcd input.num input.den
  have pos : 0 < g := Nat.gcd_pos_of_pos_right _ input.den_pos
  have numEq : input.num / g * g = input.num := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have denEq : input.den / g * g = input.den := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  simp only [reduceFraction]
  rw [gcdEuclidean_eq]
  rw [longDivision_eq input.num g pos, longDivision_eq input.den g pos]
  change (input.num / g).gcd (input.den / g) = 1 ∧
    input.num / g * input.den = input.num * (input.den / g)
  constructor
  · have eqn := Nat.gcd_mul_right (input.num / g) g (input.den / g)
    rw [numEq, denEq] at eqn
    apply Nat.mul_right_cancel pos
    simpa using eqn.symm
  · calc
      input.num / g * input.den = input.num / g * (input.den / g * g) := by rw [denEq]
      _ = (input.num / g * g) * (input.den / g) := by ac_rfl
      _ = input.num * (input.den / g) := by rw [numEq]

/-- Scale each numerator by the other fraction's denominator. -/
def crossProducts (left right : FractionForm) : Nat × Nat :=
  (multiply (left.num, right.den), multiply (right.num, left.den))

theorem crossProducts_eq (left right : FractionForm) :
    crossProducts left right = (left.num * right.den, right.num * left.den) := by
  simp [crossProducts, multiply, multiplyColumns_eq]

def compareFraction (input : FractionForm × FractionForm) : Ordering :=
  compareWhole (crossProducts input.1 input.2)

theorem compareFraction_spec (input) : compareFractionCorrect input (compareFraction input) := by
  rcases input with ⟨left, right⟩
  simpa [compareFractionCorrect, compareFraction, crossProducts_eq] using
    compareWhole_spec (left.num * right.den, right.num * left.den)

/-- Form an unreduced fraction over the product of the two denominators. -/
def overProduct (numerator : Nat) (left right : FractionForm) : FractionForm :=
  ⟨numerator, multiply (left.den, right.den), by
    simp only [multiply, multiplyColumns_eq]
    exact Nat.mul_pos left.den_pos right.den_pos⟩

def addFraction (input : FractionForm × FractionForm) : FractionForm :=
  let (left, right) := input
  reduceFraction (overProduct (add (crossProducts left right)) left right)

theorem addFraction_spec (input) : addFractionCorrect input (addFraction input) := by
  rcases input with ⟨left, right⟩
  unfold addFractionCorrect addFraction
  have h := reduceFraction_spec (overProduct (add (crossProducts left right)) left right)
  simpa [reduceFractionCorrect, add, crossProducts_eq, addColumns_eq, overProduct, multiply,
    multiplyColumns_eq] using h

def subtractFraction (input : SubtractFractionInput) : FractionForm :=
  let (left, right) := input.val
  let cross := crossProducts left right
  reduceFraction (overProduct (subtractColumns cross.1 cross.2 0) left right)

theorem subtractFraction_spec (input) : subtractFractionCorrect input (subtractFraction input) := by
  rcases input with ⟨⟨left, right⟩, order⟩
  unfold subtractFractionCorrect subtractFraction
  have h := reduceFraction_spec
    (overProduct (subtractColumns (crossProducts left right).1 (crossProducts left right).2 0) left right)
  simpa [reduceFractionCorrect, crossProducts_eq, subtractColumns_eq _ _ 0 (by decide)
    (by simpa using order), overProduct, multiply, multiplyColumns_eq] using h

def multiplyFractionWhole (input : FractionForm × Nat) : FractionForm :=
  reduceFraction ⟨multiply (input.1.num, input.2), input.1.den, input.1.den_pos⟩

theorem multiplyFractionWhole_spec (input) :
    multiplyFractionWholeCorrect input (multiplyFractionWhole input) := by
  unfold multiplyFractionWholeCorrect multiplyFractionWhole
  have h := reduceFraction_spec ⟨multiply (input.1.num, input.2), input.1.den, input.1.den_pos⟩
  simpa [reduceFractionCorrect, multiply, multiplyColumns_eq] using h


def improperToMixed (input : ImproperInput) : MixedForm :=
  let parts := longDivision input.val.num input.val.den
  ⟨parts.1, parts.2, input.val.den, by
    have qpos := Nat.div_pos input.property.2 input.val.den_pos
    simpa [parts, longDivision_eq _ _ input.val.den_pos] using qpos,
    input.property.1, (longDivision_spec _ _ input.val.den_pos).2⟩

theorem improperToMixed_spec (input) :
    improperToMixedCorrect input (improperToMixed input) :=
  ⟨rfl, (longDivision_spec _ _ input.val.den_pos).1⟩

/-- Join the whole groups and remaining parts over the original denominator. -/
def mixedToImproper (input : MixedForm) : FractionForm :=
  ⟨add (multiply (input.whole, input.den), input.rem), input.den, by have := input.den_ge; omega⟩

theorem mixedToImproper_spec (input) :
    mixedToImproperCorrect input (mixedToImproper input) := by
  simp [mixedToImproperCorrect, mixedToImproper, add, addColumns_eq, multiply, multiplyColumns_eq]

def fractionalWidth : DecimalScale → Nat
  | .tenths => 1
  | .hundredths => 2

theorem decimalScale_eq (scale : DecimalScale) : scale.value = 10 ^ fractionalWidth scale := by
  cases scale <;> rfl

/-- Put the decimal point before the last one or two columns. -/
def fractionToDecimal (input : DecimalFractionInput) : DecimalForm :=
  let parts := splitPlaces input.1 (fractionalWidth input.2)
  ⟨parts.1, input.2, ⟨parts.2, by
    dsimp only [parts]
    rw [splitPlaces_eq, decimalScale_eq]
    exact Nat.mod_lt _ (Nat.pow_pos (by decide))⟩⟩

theorem fractionToDecimal_spec (input) :
    fractionToDecimalCorrect input (fractionToDecimal input) := by
  refine ⟨rfl, ?_⟩
  simp only [fractionToDecimal, DecimalForm.numerator, splitPlaces_eq, ← decimalScale_eq]
  exact Nat.div_add_mod' _ _

/-- Join the whole and fractional parts as consecutive decimal columns. -/
def joinDecimal (input : DecimalForm) : Nat :=
  add (shiftPlaces input.whole (fractionalWidth input.scale), input.fractional.val)

theorem joinDecimal_eq (input : DecimalForm) : joinDecimal input = input.numerator := by
  simp [joinDecimal, DecimalForm.numerator, shiftPlaces_eq, ← decimalScale_eq, add, addColumns_eq]

def decimalToFraction (input : DecimalForm) : FractionForm :=
  reduceFraction ⟨joinDecimal input, input.scale.value, by cases input.scale <;> decide⟩

theorem decimalToFraction_spec (input) :
    decimalToFractionCorrect input (decimalToFraction input) := by
  have h := reduceFraction_spec ⟨joinDecimal input, input.scale.value,
    by cases input.scale <;> decide⟩
  simpa [reduceFractionCorrect, decimalToFractionCorrect, decimalToFraction, joinDecimal_eq] using h

/-- Align both decimals to hundredths by appending zeros. -/
def compareDecimal (input : DecimalForm × DecimalForm) : Ordering :=
  let left := input.1
  let right := input.2
  compareWhole (shiftPlaces (joinDecimal left) (2 - fractionalWidth left.scale),
    shiftPlaces (joinDecimal right) (2 - fractionalWidth right.scale))

theorem compareDecimal_spec (input) :
    compareDecimalCorrect input (compareDecimal input) := by
  rcases input with ⟨⟨lw, ls, lf⟩, ⟨rw, rs, rf⟩⟩
  have spec := compareWhole_spec
    (shiftPlaces (joinDecimal ⟨lw, ls, lf⟩) (2 - fractionalWidth ls),
      shiftPlaces (joinDecimal ⟨rw, rs, rf⟩) (2 - fractionalWidth rs))
  cases ls <;> cases rs <;>
    simp only [compareDecimalCorrect, compareDecimal, shiftPlaces_eq, joinDecimal_eq,
      DecimalForm.numerator, fractionalWidth, DecimalScale.value] at spec ⊢
  all_goals
    unfold compareCorrect at spec ⊢
    split at spec <;> simp_all <;> omega

/-- Extract a single base-ten column and restore its place. -/
def placeValue (input : PlaceValueInput) : Nat :=
  let width := match input.2 with
    | .ones => 0
    | .tens => 1
    | .hundreds => 2
    | .thousands => 3
    | .tenThousands => 4
    | .hundredThousands => 5
  shiftPlaces (splitDigit (splitPlaces input.1 width).1).2 width

theorem placeValue_spec (input) : placeValueCorrect input (placeValue input) := by
  rcases input with ⟨n, place⟩
  cases place <;> simp [placeValueCorrect, placeValue, Place.value, splitPlaces_eq, shiftPlaces_eq]

end Grade4.Methods
