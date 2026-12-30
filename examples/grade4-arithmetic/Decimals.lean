import Fractions

/-! Tasks with decimals. The digits of a decimal stand in one row. The point stands in another row, below the ones, so what follows it are tenths, or tenths and hundredths. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace Ink.Ledger

variable {phases : List (Nat × Phase)} [Distinct phases]

open Decimal Columns Columns.Mark Grade4

/-- How many digits come after the point. -/
def afterPoint : DecimalScale → Nat | .tenths => 1 | .hundredths => 2

theorem scale_value (scale : DecimalScale) : scale.value = 10 ^ afterPoint scale := by cases scale <;> rfl
theorem afterPoint_same {one other : DecimalScale} (same : afterPoint one = afterPoint other) : one = other := by cases one <;> cases other <;> first | rfl | cases same
theorem afterPoint_few (scale : DecimalScale) : 0 < afterPoint scale ∧ afterPoint scale < 3 := by cases scale <;> decide

/-- Which of two phases comes next. -/
def nameFor (scale : DecimalScale) (tenths hundredths : Nat) : Nat := match scale with | .tenths => tenths | .hundredths => hundredths

/-- A decimal is given by its digits and by where the point is. -/
theorem decimal_same : ∀ {one other : DecimalForm}, one.numerator = other.numerator → one.scale = other.scale → one = other
  | ⟨whole, .tenths, part⟩, ⟨whole', .tenths, part'⟩, same, _ => by
    simp only [DecimalForm.numerator, DecimalScale.value] at same
    have less : part.val < 10 := part.isLt
    have less' : part'.val < 10 := part'.isLt
    obtain rfl : whole = whole' := by omega
    obtain rfl : part = part' := Fin.ext (by omega)
    rfl
  | ⟨whole, .hundredths, part⟩, ⟨whole', .hundredths, part'⟩, same, _ => by
    simp only [DecimalForm.numerator, DecimalScale.value] at same
    have less : part.val < 100 := part.isLt
    have less' : part'.val < 100 := part'.isLt
    obtain rfl : whole = whole' := by omega
    obtain rfl : part = part' := Fin.ext (by omega)
    rfl

/-- The same page has the point in the same place. -/
theorem point_same {places places' name name' : Nat} {inputs others : List Nat} {marks marks' : List (Nat × Nat × Nat)} {row : Nat} {one other : DecimalScale} (is_ : formOf marks row = some (afterPoint one, point))
    (is_' : formOf marks' row = some (afterPoint other, point)) (pos : 0 < row) (few : row < 16) (free : atTop inputs row = none) (free' : atTop others row = none) (fits : 3 ≤ places) (fits' : 3 ≤ places')
    (same : (sheet places name inputs marks).at = (sheet places' name' others marks').at) : one = other := by
  have := congrFun same (-1 - afterPoint one, row)
  rw [sheet_mark is_ pos few free (by have := afterPoint_few one; omega) _ (by omega), sheet_mark is_' pos few free' (by have := afterPoint_few other; omega) _ (by omega), ite_eq_left rfl] at this
  split at this
  · exact afterPoint_same (by omega)
  · cases this

/-! From a decimal to a fraction. -/

def decimalQuestion : Question DecimalForm where
  name _ := 150
  inputs input := [input.numerator]
  marks input := [(2, afterPoint input.scale, point)]
  places input := width input.numerator + 3
  count := 1
  length_ _ := rfl
  few := by decide
  some_ _ := Nat.succ_pos _
  fits input := by simpa using Nat.lt_of_lt_of_le (lt_width _) (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ 3))
  same_ one other same page := decimal_same (by simpa using same) (point_same (row := 2) rfl rfl (by decide) (by decide) rfl rfl (by omega) (by omega) page)

def toFractionNotation : Notation DecimalForm FractionForm Mark := fractionAnswer decimalQuestion

theorem scale_pos (scale : DecimalScale) : 0 < scale.value := by cases scale <;> decide

theorem toFraction_right [Taught .decimalToFraction phases] [Taught .lowestTerms phases] [Taught .gcd phases] [Taught .longDivision phases] (input : DecimalForm) : ComesTo phases toFractionNotation input (reduced input.numerator input.scale.value (scale_pos _)) := by
  have some_ : 0 < width input.numerator + 3 := Nat.succ_pos _
  have large : 10 ^ 4 ≤ 10 ^ (width input.numerator + 3) := Nat.pow_le_pow_right (by decide) (by have := width_pos input.numerator; omega)
  have one : 10 * input.numerator < 10 ^ (width input.numerator + 3) := scaled_room (by omega) (lt_width _)
  have scale_ : input.scale.value ≤ 100 := by cases input.scale <;> decide
  have quotient := Nat.div_le_self input.numerator (Nat.gcd input.numerator input.scale.value)
  have quotient' := Nat.div_le_self input.scale.value (Nat.gcd input.numerator input.scale.value)
  refine .fraction (form := formOf [(1, input.numerator), (8, input.numerator), (9, input.scale.value), (10, input.numerator / Nat.gcd input.numerator input.scale.value), (11, input.scale.value / Nat.gcd input.numerator input.scale.value)])
    (verdict := formOf [(2, afterPoint input.scale, point)]) ?_ one_asked (fun _ _ => id) rfl rfl ?_ ?_
  · change Does phases (width input.numerator + 3) 150 [] [1, 2] _ _
    have rest : Does phases (width input.numerator + 3) lowest [] [1, 2, 8, 9] (formOf [(1, input.numerator), (8, input.numerator), (9, input.scale.value), (10, input.numerator / Nat.gcd input.numerator input.scale.value),
        (11, input.scale.value / Nat.gcd input.numerator input.scale.value)]) (formOf [(2, afterPoint input.scale, point)]) := by
      refine lowest_does some_ (scale_pos _) one (by omega) (by simp; omega) rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by simp) ?_
      simp only [List.forall_mem_singleton]
      exact ⟨Nat.succ_pos _, Nat.le_of_ble_eq_true rfl, rfl, by have := afterPoint_few input.scale; omega, by simp⟩
    /- One phase for each place of the point. -/
    have write_ : ∀ name, (phasesOf .decimalToFraction).lookup name = some { writes := [(8, .form 1), (9, .power (afterPoint input.scale))], goes := .on lowest } →
        Does phases (width input.numerator + 3) name [] [1, 2] (formOf [(1, input.numerator), (8, input.numerator), (9, input.scale.value), (10, input.numerator / Nat.gcd input.numerator input.scale.value),
          (11, input.scale.value / Nat.gcd input.numerator input.scale.value)]) (formOf [(2, afterPoint input.scale, point)]) := by
      intro name is_
      refine .on (numbers' := []) (sources := []) rest named (phase_of .decimalToFraction is_) nofun .nothing nofun rfl (Nat.zero_le _) .nil rfl ?_ rfl
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      exact ⟨⟨by decide, by decide, by decide, _, rfl, rfl, (by simp : 1 ∈ [1, 2]), by omega⟩, by decide, by decide, by decide, _, rfl, by rw [scale_value, ← Nat.one_mul (10 ^ _)]; rfl, trivial, by omega⟩
    refine .go (numbers' := []) (name' := nameFor input.scale 151 152) ?_ named (phase_of .decimalToFraction rfl) nofun .nothing nofun rfl (by decide) .nil
      ⟨by decide, by decide, by decide, afterPoint input.scale, rfl, by cases input.scale <;> decide⟩ rfl rfl
    cases is_ : input.scale with
    | tenths => rw [← is_, show nameFor input.scale 151 152 = 151 by rw [is_]; rfl]; exact write_ 151 (by rw [is_]; rfl)
    | hundredths => rw [← is_, show nameFor input.scale 151 152 = 152 by rw [is_]; rfl]; exact write_ 152 (by rw [is_]; rfl)
  · exact Nat.lt_of_le_of_lt quotient (show _ < 10 ^ (width input.numerator + 3) by omega)
  · exact Nat.lt_of_le_of_lt quotient' (show _ < 10 ^ (width input.numerator + 3) by omega)

theorem toFraction_correct (input : DecimalForm) : decimalToFractionCorrect input (reduced input.numerator input.scale.value (scale_pos _)) := reduced_right _ rfl

/-! From tenths or hundredths to a decimal. -/

/-- The top goes in row 1, and 10 or 100 goes in row 2. -/
def tenthsQuestion : Question DecimalFractionInput where
  name _ := 153
  inputs input := [input.1, input.2.value]
  places input := width input.1 + 3
  count := 2
  length_ _ := rfl
  few := by decide
  some_ _ := Nat.succ_pos _
  fits input := by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    refine ⟨Nat.lt_of_lt_of_le (lt_width _) (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ 3)), Nat.lt_of_lt_of_le (m := 10 ^ 3) (by cases input.2 <;> decide) (Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _))⟩
  same_ one other same _ := by
    simp only [List.cons.injEq, and_true] at same
    refine Prod.ext same.1 ?_
    revert same; cases one.2 <;> cases other.2 <;> simp [DecimalScale.value]

/-- The digits go in row 3, with zeros in front. The point goes in row 4. -/
def toDecimalNotation : Notation DecimalFractionInput DecimalForm Mark where
  question := tenthsQuestion.page
  words output := [number digit output.numerator, if output.scale = .tenths then [verdict point] else [], if output.scale = .hundredths then [verdict point] else []]
  pad := some (digit 0)
  line _ index column := if index = 0 then (-1 - (column : Int), 3) else (-1 - (index : Int) - column, 4)
  places input index := if index = 0 then tenthsQuestion.places input else 0
  questions_differ := tenthsQuestion.differ
  answers_differ {input one other page} first second := by
    have digits_ := total_once (fun same => by injection same) (Layout.shows_all.mp first 0 _ rfl) (Layout.shows_all.mp second 0 _ rfl)
    have point_ := write_once (Layout.shows_all.mp first 1 _ rfl) (Layout.shows_all.mp second 1 _ rfl)
    refine decimal_same digits_ ?_
    revert point_; cases one.scale <;> cases other.scale <;> simp [fill]

/-- The digits as a decimal. -/
def decimalOf (input : DecimalFractionInput) : DecimalForm := ⟨input.1 / input.2.value, input.2, ⟨input.1 % input.2.value, Nat.mod_lt _ (scale_pos _)⟩⟩

theorem decimalOf_correct (input : DecimalFractionInput) : fractionToDecimalCorrect input (decimalOf input) := ⟨rfl, Nat.div_add_mod' _ _⟩

theorem toDecimal_right [Taught .fractionToDecimal phases] (input : DecimalFractionInput) : ComesTo phases toDecimalNotation input (decimalOf input) := by
  have fits := tenthsQuestion.fits input
  obtain ⟨number, scale⟩ := input
  simp only [tenthsQuestion, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at fits
  have some_ : 0 < width number + 3 := Nat.succ_pos _
  have does : Does phases (width number + 3) 153 [] [1, 2] (formOf [(1, number), (2, scale.value), (3, number)]) (formOf [(4, afterPoint scale, point)]) := by
    refine .go (numbers' := [scale.value]) ?_ named (phase_of .fractionToDecimal rfl) nofun .nothing nofun rfl (by decide) (.cons ⟨rfl, (by simp : 2 ∈ [1, 2]), fits.2⟩ .nil) rfl rfl rfl
    have write_ : ∀ name, (phasesOf .fractionToDecimal).lookup name = some { writes := [(3, .form 1)], says := [(4, afterPoint scale, point)] } →
        Does phases (width number + 3) name [] [1, 2] (formOf [(1, number), (2, scale.value), (3, number)]) (formOf [(4, afterPoint scale, point)]) := by
      intro name is_
      refine .finish named (phase_of .fractionToDecimal is_) some_ nofun (by simpa using ⟨fits.1, fits.2, fits.1⟩) rfl rfl rfl ?_ ?_ (by rows) ?_ <;> simp only [List.forall_mem_singleton]
      · exact ⟨by decide, by decide, by decide, _, rfl, rfl, (by simp : 1 ∈ [1, 2]), fits.1⟩
      · exact ⟨Nat.succ_pos _, Nat.le_of_ble_eq_true rfl, rfl⟩
      · exact ⟨Nat.succ_pos _, Nat.le_of_ble_eq_true rfl, rfl, by have := afterPoint_few scale; omega, .inr (.head _)⟩
    refine .go (numbers' := []) (name' := nameFor scale 155 156) ?_ named (phase_of .fractionToDecimal rfl) (by simpa using fits.2) .nothing nofun rfl (by decide) .nil
      ⟨by decide, by omega, by decide, scale.value, rfl, by clear fits write_; cases scale <;> decide⟩ rfl rfl
    cases scale
    · exact write_ 155 rfl
    · exact write_ 156 rfl
  obtain ⟨run, follows, shown, settles, ended⟩ := tenthsQuestion.ends (input := (number, scale)) does two_asked no_marks
  refine ⟨run, follows, shown, settles, fun last ends => Layout.shows_all.mpr fun index word is_ => ?_⟩
  have numerator_ : (decimalOf (number, scale)).numerator = number := Nat.div_add_mod' _ _
  have said := (ended last ends).said 4 _ _ rfl
  have alone := (ended last ends).alone 4 _ _ rfl
  match index with
  | 0 =>
    cases is_
    rw [numerator_]
    change last.Shows (write _ (fill (some (digit 0)) (width number + 3) _))
    rw [write_total, Nat.max_eq_left (Nat.le_add_right _ 3)]
    exact (ended last ends).number 3 _ rfl
  | 1 =>
    cases is_
    refine shows_write.mpr fun place few => ?_
    cases scale
    · have few : place = 0 ∨ place = 1 := by simp [fill, decimalOf, toDecimalNotation] at few; omega
      rcases few with rfl | rfl
      · exact said
      · exact alone _ (by simp) (by simp [afterPoint])
    · have few : place = 0 := by simp [fill, decimalOf, toDecimalNotation] at few; omega
      subst few; exact alone _ (by simp) (by simp [afterPoint])
  | 2 =>
    cases is_
    refine shows_write.mpr fun place few => ?_
    cases scale
    · have few : place = 0 := by simp [fill, decimalOf, toDecimalNotation] at few; omega
      subst few; exact alone _ (by simp) (by simp [afterPoint])
    · have few : place = 0 ∨ place = 1 := by simp [fill, decimalOf, toDecimalNotation] at few; omega
      rcases few with rfl | rfl
      · exact said
      · exact alone _ (by simp) (by simp [afterPoint])
  | _ + 3 => cases is_

/-! Comparing decimals. -/

/-- The digits go in rows 1 and 2, and the points in rows 3 and 4. -/
def decimalsQuestion : Question (DecimalForm × DecimalForm) where
  name _ := 160
  inputs input := [input.1.numerator, input.2.numerator]
  marks input := [(3, afterPoint input.1.scale, point), (4, afterPoint input.2.scale, point)]
  places input := width (max input.1.numerator input.2.numerator) + 3
  count := 2
  length_ _ := rfl
  few := by decide
  some_ _ := Nat.succ_pos _
  fits input := by
    have : max input.1.numerator input.2.numerator < 10 ^ (width (max input.1.numerator input.2.numerator) + 3) := Nat.lt_of_lt_of_le (lt_width _) (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ 3))
    simp; omega
  same_ one other same page := by
    simp only [List.cons.injEq, and_true] at same
    exact Prod.ext (decimal_same same.1 (point_same (row := 3) rfl rfl (by decide) (by decide) rfl rfl (by omega) (by omega) page))
      (decimal_same same.2 (point_same (row := 4) rfl rfl (by decide) (by decide) rfl rfl (by omega) (by omega) page))

def compareDecimalNotation : Notation (DecimalForm × DecimalForm) Ordering Mark := decimalsQuestion.word 13 codeOf codeOf_same

/-- As many hundredths as a decimal has. -/
def hundredths (decimal : DecimalForm) : Nat := match decimal.scale with | .tenths => 10 * decimal.numerator | .hundredths => decimal.numerator

theorem hundredths_same (decimal : DecimalForm) : hundredths decimal * decimal.scale.value = decimal.numerator * 100 := by
  unfold hundredths; cases decimal.scale <;> simp only [DecimalScale.value] <;> omega

theorem compareDecimal_correct (input : DecimalForm × DecimalForm) : compareDecimalCorrect input (compare (hundredths input.1) (hundredths input.2)) := by
  obtain ⟨one, other⟩ := input
  have first := hundredths_same one
  have second := hundredths_same other
  have pos := Nat.mul_pos (scale_pos one.scale) (scale_pos other.scale)
  have same : compare (hundredths one) (hundredths other) = compare (one.numerator * other.scale.value) (other.numerator * one.scale.value) := by
    rw [← compare_scaled _ _ pos, ← compare_scaled (one.numerator * other.scale.value) _ (show 0 < 100 by decide)]
    congr 1
    · rw [← Nat.mul_assoc, first]; ac_rfl
    · rw [Nat.mul_comm one.scale.value, ← Nat.mul_assoc, second]; ac_rfl
  simp only [compareDecimalCorrect, same]
  exact compare_correct _ _

theorem compareDecimal_right [Taught .comparingDecimals phases] [Taught .comparing phases] (input : DecimalForm × DecimalForm) : ComesTo phases compareDecimalNotation input (compare (hundredths input.1) (hundredths input.2)) := by
  obtain ⟨one, other⟩ := input
  have some_ : 0 < width (max one.numerator other.numerator) + 3 := Nat.succ_pos _
  have large : 10 * max one.numerator other.numerator < 10 ^ (width (max one.numerator other.numerator) + 3) := scaled_room (by omega) (lt_width _)
  have fits : one.numerator < 10 ^ (width (max one.numerator other.numerator) + 3) ∧ other.numerator < 10 ^ (width (max one.numerator other.numerator) + 3) := by omega
  have few := afterPoint_few one.scale
  have few' := afterPoint_few other.scale
  refine .word (form := formOf [(1, one.numerator), (2, other.numerator)])
    (verdict := formOf [(13, 0, codeOf (compare (hundredths one) (hundredths other))), (3, afterPoint one.scale, point), (4, afterPoint other.scale, point)]) ?_ two_asked (fun row mark is_ => ?_) rfl
  rotate_left
  · match row with
    | 3 | 4 => exact is_
    | 0 | 1 | 2 => cases is_
    | row + 5 => cases is_
  change Does phases (width (max one.numerator other.numerator) + 3) 160 [] [1, 2, 3, 4] _ _
  have three : 3 ≤ width (max one.numerator other.numerator) + 3 := Nat.le_add_left _ _
  generalize width (max one.numerator other.numerator) + 3 = places at *
  have small : ∀ {decimal : DecimalForm}, 10 * decimal.numerator < 10 ^ places → hundredths decimal < 10 ^ places := fun {decimal} less => by unfold hundredths; split <;> omega
  have last : Does phases places cmpLook [hundredths one, hundredths other] [1, 2, 3, 4] (formOf [(1, one.numerator), (2, other.numerator)])
      (formOf [(13, 0, codeOf (compare (hundredths one) (hundredths other))), (3, afterPoint one.scale, point), (4, afterPoint other.scale, point)]) := by
    refine compare_does some_ (small (by omega)) (small (by omega)) nofun (by simpa using fits) (by simp) rfl ?_
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨⟨Nat.succ_pos _, Nat.le_of_ble_eq_true rfl, rfl, by omega, by simp⟩, Nat.succ_pos _, Nat.le_of_ble_eq_true rfl, rfl, by omega, by simp⟩
  /- The second decimal, when the first one has two digits after the point. -/
  have second : ∀ name source, (phasesOf .comparingDecimals).lookup name = some { next := keep [source, .reg 1], goes := .seen 4 point [(1, 163), (2, cmpLook)] } → ∀ first, first < 10 ^ places →
      Finds places [1, 2, 3, 4] (formOf [(1, one.numerator), (2, other.numerator)]) [first, other.numerator] none source (hundredths one) →
      Does phases places name [first, other.numerator] [1, 2, 3, 4] (formOf [(1, one.numerator), (2, other.numerator)])
        (formOf [(13, 0, codeOf (compare (hundredths one) (hundredths other))), (3, afterPoint one.scale, point), (4, afterPoint other.scale, point)]) := by
    intro name source is_ first first_ finds
    refine .go (numbers' := [hundredths one, other.numerator]) (name' := nameFor other.scale 163 cmpLook) ?_ named (phase_of .comparingDecimals is_) (by simp; omega) .nothing nofun rfl (Nat.le_of_ble_eq_true rfl)
      (.cons finds (.cons ⟨rfl, (by decide : 1 < 7), fits.2⟩ .nil)) ⟨by decide, by decide, (by decide : ([1, 2] : List Nat).Nodup), afterPoint other.scale, rfl, by cases other.scale <;> decide⟩ rfl rfl
    cases scale : other.scale with
    | hundredths =>
      have same : hundredths other = other.numerator := by rw [hundredths, scale]
      rw [← scale, show nameFor other.scale 163 cmpLook = cmpLook by rw [scale]; rfl]; rw [same] at last ⊢; exact last
    | tenths =>
      have same : hundredths other = 10 * other.numerator := by rw [hundredths, scale]
      rw [← scale, show nameFor other.scale 163 cmpLook = 163 by rw [scale]; rfl]
      exact .go last named (phase_of .comparingDecimals rfl) (by have := small (decimal := one) (by omega); simp; omega) .nothing nofun rfl (by decide)
        (.cons ⟨rfl, (by decide : 0 < 7), small (by omega)⟩ (.cons ⟨by rw [same]; rfl, (by decide : 1 < 7), small (by omega)⟩ .nil)) rfl rfl rfl
  refine .go (numbers' := [one.numerator, other.numerator]) (name' := nameFor one.scale 161 162) ?_ named (phase_of .comparingDecimals rfl) nofun .nothing nofun rfl (by decide)
    (.cons ⟨rfl, (by simp : 1 ∈ [1, 2, 3, 4]), fits.1⟩ (.cons ⟨rfl, (by simp : 2 ∈ [1, 2, 3, 4]), fits.2⟩ .nil)) ⟨by decide, by decide, by decide, afterPoint one.scale, rfl, by cases one.scale <;> decide⟩ rfl rfl
  cases scale : one.scale with
  | tenths =>
    have same : hundredths one = 10 * one.numerator := by rw [hundredths, scale]
    rw [← scale, show nameFor one.scale 161 162 = 161 by rw [scale]; rfl]
    exact second 161 _ rfl _ fits.1 ⟨by rw [same]; rfl, (by decide : 0 < 7), small (by omega)⟩
  | hundredths =>
    have same : hundredths one = one.numerator := by rw [hundredths, scale]
    rw [← scale, show nameFor one.scale 161 162 = 162 by rw [scale]; rfl]
    exact second 162 _ rfl _ fits.1 ⟨by rw [same]; rfl, (by decide : 0 < 7), small (by omega)⟩

end Ink.Ledger
