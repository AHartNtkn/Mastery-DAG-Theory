import InkFactorsPrime
import Methods

/-! Decoding the physically written decimal tracks of the factor search. -/

set_option autoImplicit false

namespace Grade4.InkFactors

open Ink Ink.Procedure Ink.Preparation InkDecimal InkBand InkDivide

theorem rowWidth_digits (board : Board limits) (x y : Int) (digits : List Digit) (fuel : Nat)
    (fits : digits.length ≤ fuel)
    (track : ∀ i : Nat, InkDecimal.read board (x+i) y = digits[i]?.map digitGlyph) :
    rowWidth board x y fuel = some digits.length := by
  induction digits generalizing x fuel with
  | nil =>
    have blank : InkDecimal.read board x y = none := by simpa using track 0
    cases fuel <;> simp [rowWidth, blank]
  | cons d tail ih =>
    cases fuel with
    | zero => simp at fits
    | succ fuel =>
      have first : InkDecimal.read board x y = some (digitGlyph d) := by simpa using track 0
      have rest (i : Nat) : InkDecimal.read board (x+1+i) y = tail[i]?.map digitGlyph := by
        simpa [Int.add_assoc, Int.add_comm (1 : Int)] using track (i+1)
      simp [rowWidth, first, ih (x+1) fuel (by simpa using fits) rest]

theorem readRow_digits (board : Board limits) (x y step : Int) (digits : List Digit)
    (track : ∀ i : Nat, InkDecimal.read board (x+(i : Int)*step) y = digits[i]?.map digitGlyph) :
    readRow board x y step digits.length = some (digitValue digits) := by
  induction digits generalizing x with
  | nil =>
    have blank : InkDecimal.read board x y = none := by simpa using track 0
    simp [readRow, blank, digitValue]
  | cons d tail ih =>
    have first : InkDecimal.read board x y = some (digitGlyph d) := by simpa using track 0
    have rest (i : Nat) : InkDecimal.read board (x+step+(i : Int)*step) y = tail[i]?.map digitGlyph := by
      simpa [Int.add_mul, Int.add_assoc, Int.add_comm step] using track (i+1)
    simp [readRow, first, ih (x+step) rest, digitValue, digitGlyph, glyph, d.isLt,
      Option.bind, bind, pure, guard]

/-- A non-pair worksheet row adds no values to either side of the list. -/
theorem readPairAt_absent (board : Board limits) (y : Int) (depth : Nat)
    (square : InkDecimal.read board (-1) (y+3) ≠ some (outcomeGlyph 2))
    (pair : InkDecimal.read board (-1) (y+3) ≠ some (outcomeGlyph 3)) :
    readPairAt board y depth = some (none, none) := by
  simp [readPairAt, square, pair]

/-- A complete pair row decodes into the numerals physically written at the two sides. -/
theorem readPairAt_present (board : Board limits) (y : Int) (depth : Nat)
    (trial quotient : List Digit) (square : Bool)
    (width : 0 < trial.length) (fits : trial.length ≤ depth) (same : quotient.length = trial.length)
    (marked : InkDecimal.read board (-1) (y+3) = some (outcomeGlyph (if square then 2 else 3)))
    (trialTrack : ∀ i : Nat, InkDecimal.read board i (y-2) = trial[i]?.map digitGlyph)
    (quotientTrack : LeftTrack board (y+1) quotient) :
    readPairAt board y depth =
      some (some (digitValue trial), if square then none else some (digitValue quotient)) := by
  have rWidth := rowWidth_digits board 0 (y-2) trial depth fits (by simpa using trialTrack)
  have small := readRow_digits board 0 (y-2) 1 trial (by simpa using trialTrack)
  have large := readRow_digits board (-2) (y+1) (-1) quotient (by
    intro i
    have row := quotientTrack i
    rw [show (-2 : Int) + (i : Int) * -1 = -2-(i : Int) by omega]
    exact row)
  have unequal : outcomeGlyph 3 ≠ outcomeGlyph 2 := by decide
  rw [same] at large
  cases square <;> simp [readPairAt, marked, rWidth, small, large, width,
    unequal, guard, bind, Option.bind, pure]

/-- Pair readout depends only on a marker and the two rows beside it. -/
theorem readPairAt_congr (input output : Board limits) (y : Int) (depth : Nat)
    (row : ∀ x v, v = y+3 ∨ v = y-2 ∨ v = y+1 →
      InkDecimal.read output x v = InkDecimal.read input x v) :
    readPairAt output y depth = readPairAt input y depth := by
  have width x fuel : rowWidth output x (y-2) fuel = rowWidth input x (y-2) fuel := by
    induction fuel generalizing x with
    | zero => simp [rowWidth, row _ _ (.inr (.inl rfl))]
    | succ fuel ih => simp [rowWidth, row _ _ (.inr (.inl rfl)), ih]
  have digits x v step fuel (ready : v = y-2 ∨ v = y+1) :
      readRow output x v step fuel = readRow input x v step fuel := by
    induction fuel generalizing x with
    | zero => simp [readRow, row _ _ (.inr ready)]
    | succ fuel ih => simp [readRow, row _ _ (.inr ready), ih]
  simp [readPairAt, row _ _ (.inl rfl), width, digits _ _ _ _ (.inl rfl), digits _ _ _ _ (.inr rfl)]

/-- Step through empty or nonfactor worksheet rows until the first pair mark. -/
theorem readPairs_skip (board : Board limits) (depth : Nat) (y : Int) (skip rest : Nat)
    (empty : ∀ i : Nat, i < skip → readPairAt board (y-i) depth = some (none,none)) :
    readPairs board y depth (skip+rest) = readPairs board (y-skip) depth rest := by
  induction skip generalizing y with
  | zero => simp
  | succ skip ih =>
    have first : readPairAt board y depth = some (none,none) := by simpa using empty 0 (by omega)
    have tail : ∀ i : Nat, i < skip → readPairAt board (y-1-i) depth = some (none,none) := by
      intro i below
      have shift : y-1-(i : Int) = y-((i+1 : Nat) : Int) := by omega
      rw [shift]
      exact empty (i+1) (by omega)
    rw [show skip+1+rest = skip+rest+1 by omega, readPairs, first]
    rw [show y-↑(skip+1) = y-1-↑skip by omega]
    simp [ih (y-1) tail, Option.bind, bind, pure]
    cases readPairs board (y-1-↑skip) depth rest <;> simp

/-- The row loaded for a new trial contains no outcome marks in its work area. -/
theorem noTrialMark {board : Board limits} {y : Int} {columns : Columns} {digits : List Digit}
    (ready : Band board y columns digits [] false) (v : Int) (small : v ≤ y+4)
    (mark : Fin 4) : InkDecimal.read board (-1) v ≠ some (outcomeGlyph mark) := by
  by_cases equal : v = y
  · subst v
    simp [ready.flagMark]
  · rw [ready.blank _ _ small (by unfold BandSlots; omega)]
    simp

/-- Split the arithmetic factor search across the same outside-in pair order as the worksheet. -/
def factorSides (n trial : Nat) : Nat → List Nat × List Nat
  | 0 => ([],[])
  | remaining+1 =>
    let quotient := n / trial
    let remainder := n % trial
    if quotient < trial then ([],[])
    else if remainder = 0 then
      if quotient = trial then ([trial],[])
      else
        let (small, large) := factorSides n (trial+1) remaining
        (trial :: small, large ++ [quotient])
    else factorSides n (trial+1) remaining

theorem factorSides_append (n trial remaining : Nat) (hp : 0 < trial) :
    (factorSides n trial remaining).1 ++ (factorSides n trial remaining).2 =
      Methods.factorPairs n trial remaining := by
  induction remaining generalizing trial with
  | zero => rfl
  | succ remaining ih =>
    simp only [factorSides, Methods.factorPairs, Methods.longDivision_eq _ _ hp]
    split
    · rfl
    · split
      · split
        · rfl
        · simp [← ih (trial+1) (by omega), List.append_assoc]
      · exact ih (trial+1) (by omega)

/-- Each successful factor search leaves a readable worksheet below its loaded band. -/
theorem factors_search_runs (input : Board limits) (y : Int) (columns : Columns)
    (digits : List Digit) (budget : Nat)
    (ready : Band input y columns digits [] false)
    (above : InkDecimal.read input 0 (y+7) = none)
    (fullWidth : digits.length = columns.length)
    (positive : 0 < inputValue Prod.snd columns)
    (padded : 10 * (digitValue digits.reverse+1) ≤ 10^columns.length)
    (trialFits : inputValue Prod.snd columns ≤ digitValue digits.reverse+1)
    (emptyRem : inputValue Prod.fst columns = 0)
    (covers : digitValue digits.reverse < inputValue Prod.snd columns + budget) :
    ∃ (output : Board limits) (actions : List (Action limits)) (bottom : Int),
      Runs factorsProgram input (output,true) actions ∧ output.pos = (0,bottom) ∧
      bottom + columns.length ≤ y ∧ bottom < y ∧
      (InkDecimal.read output (-1) (bottom+3) = some (outcomeGlyph 0) ∨
        InkDecimal.read output (-1) (bottom+3) = some (outcomeGlyph 2)) ∧
      (∀ depth ≥ columns.length,
        readPairs output y depth ((y-bottom).toNat+1) =
          some (factorSides (digitValue digits.reverse) (inputValue Prod.snd columns) budget)) ∧
      (∀ u v, y+4 < v → InkDecimal.read output u v = InkDecimal.read input u v) ∧
      (∀ v mark, y+3 < v → 14 ≤ mark.val → mark.val < 18 →
        InkDecimal.read output (-1) v = some mark → InkDecimal.read input (-1) v = some mark) := by
  let n := digitValue digits.reverse
  let trial := inputValue Prod.snd columns
  have active : sees input (.occupied unread) = true := by
    rw [ready.sees_unread]
    cases digits with
    | nil =>
      have noColumns : columns = [] := List.length_eq_zero_iff.mp (by simpa using fullWidth.symm)
      simp [noColumns, inputValue] at positive
    | cons d ds => rfl
  have widthPositive : 0 < columns.length := by
    cases columns <;> simp_all [inputValue]
  obtain ⟨output, first, level, q, r, ran, enough, below, eq, remBound, recorded, branch,
    ⟨td, qd, tdWidth, qdWidth, tdValue, qdValue, tdTrack, qdTrack⟩, oldRows, oldMarks⟩ :=
    searchStep_runs false input y columns digits ready above fullWidth positive padded trialFits emptyRem
  change n = q * trial + r at eq
  have eqMod : n % trial = r := by rw [eq, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt remBound]
  have eqDiv : n / trial = q := by
    have law := Nat.mod_add_div n trial
    rw [eqMod, Nat.mul_comm trial] at law
    apply Nat.eq_of_mul_eq_mul_right positive
    change (n / trial) * trial = q * trial
    omega
  let mark := arithmeticOutcome q trial r
  have written : InkDecimal.read output (-1) (level+3) = some (outcomeGlyph mark) := recorded
  have other (v : Int) (upper : v ≤ y) (away : v ≠ level) (depth : Nat) :
      readPairAt output v depth = some (none,none) := by
    apply readPairAt_absent
    · intro h
      exact noTrialMark ready _ (by omega) 2 (oldMarks _ _ (by omega) (by decide) (by decide) h)
    · intro h
      exact noTrialMark ready _ (by omega) 3 (oldMarks _ _ (by omega) (by decide) (by decide) h)
  have pair (d : Nat) (fit : columns.length ≤ d) (square : Bool)
      (kind : mark = if square then 2 else 3) :
      readPairAt output level d = some (some trial, if square then none else some q) := by
    simpa [tdValue, qdValue] using readPairAt_present output level d td qd square
      (by rwa [tdWidth]) (by rwa [tdWidth]) (qdWidth.trans tdWidth.symm)
      (by rw [← kind]; exact written) tdTrack qdTrack
  have cut (bottom : Int) (hb : bottom ≤ level) :
      (y-bottom).toNat + 1 = (y-level).toNat + ((level-bottom).toNat+1) := by omega
  have index : y - ((y-level).toNat : Int) = level := by omega
  have stop (stops : continues false mark ≠ 1) :
      ∃ actions, Runs factorsProgram input (output,true) actions ∧ output.pos = (0,level) := by
    have terminal : output.pos = (0,level) ∧ InkDecimal.read output (-2) level = none := by
      simpa [← show trial = inputValue Prod.snd columns from rfl, ← show mark = arithmeticOutcome q trial r from rfl,
        stops] using branch
    have off : sees output (.occupied unread) = false := by
      have blank : sample output unread = none := by
        simpa [sample, shift, terminal.1, InkDecimal.read] using terminal.2
      simp [sees, blank]
    obtain ⟨actions, total⟩ := repeat_step (.occupied unread) (searchStep false) active ⟨first,ran⟩
      (repeat_stop (.occupied unread) (searchStep false) output off)
    exact ⟨actions, total, terminal.1⟩
  cases budget with
  | zero =>
    have posT : 0 < trial := positive
    have N : n < trial := by simpa [n, trial] using covers
    have qZero : q = 0 := by simpa [eqDiv] using Nat.div_eq_of_lt N
    have small : q < trial := by omega
    have kind : mark = 0 := by simp [mark, arithmeticOutcome, small]
    obtain ⟨actions, ran, cursor⟩ := stop (by rw [kind]; decide)
    refine ⟨output, actions, level, ran, cursor, enough, below, .inl (kind ▸ written), ?_, oldRows, ?_⟩
    · intro depth fit
      rw [cut level (by omega), readPairs_skip _ _ _ _ _ (fun i hi => other _ (by omega) (by omega) _), index]
      have absent : readPairAt output level depth = some (none,none) := by
        have g : InkDecimal.read output (-1) (level+3) = some (outcomeGlyph 0) := kind ▸ written
        exact readPairAt_absent _ _ _ (by rw [g]; decide) (by rw [g]; decide)
      simp [readPairs, absent, factorSides, Option.bind, bind, pure]
    · intro v g upper low high h
      exact oldMarks _ _ (by omega) low high h
  | succ budget =>
    by_cases small : q < trial
    · have kind : mark = 0 := by simp [mark, arithmeticOutcome, small]
      obtain ⟨actions, ran, cursor⟩ := stop (by rw [kind]; decide)
      refine ⟨output, actions, level, ran, cursor, enough, below, .inl (kind ▸ written), ?_, oldRows, ?_⟩
      · intro depth fit
        rw [cut level (by omega), readPairs_skip _ _ _ _ _ (fun i hi => other _ (by omega) (by omega) _), index]
        have absent : readPairAt output level depth = some (none,none) := by
          have g : InkDecimal.read output (-1) (level+3) = some (outcomeGlyph 0) := kind ▸ written
          exact readPairAt_absent _ _ _ (by rw [g]; decide) (by rw [g]; decide)
        simp [readPairs, absent, factorSides, ← show n = digitValue digits.reverse from rfl,
          ← show trial = inputValue Prod.snd columns from rfl, eqDiv, small, Option.bind, bind, pure]
      · intro v g upper low high h
        exact oldMarks _ _ (by omega) low high h
    · by_cases square : r = 0 ∧ q = trial
      · have kind : mark = 2 := by simp [mark, arithmeticOutcome, square.1, square.2]
        obtain ⟨actions, ran, cursor⟩ := stop (by rw [kind]; decide)
        refine ⟨output, actions, level, ran, cursor, enough, below, .inr (kind ▸ written), ?_, oldRows, ?_⟩
        · intro depth fit
          rw [cut level (by omega), readPairs_skip _ _ _ _ _ (fun i hi => other _ (by omega) (by omega) _), index]
          simp [readPairs, pair depth fit true (by simpa using kind), factorSides,
            ← show n = digitValue digits.reverse from rfl, ← show trial = inputValue Prod.snd columns from rfl,
            eqDiv, eqMod, square.1, square.2, Option.bind, bind, pure]
        · intro v g upper low high h
          exact oldMarks _ _ (by omega) low high h
      · have more : continues false mark = 1 := by
          by_cases exactR : r = 0
          · have ne : q ≠ trial := fun h => square ⟨exactR,h⟩
            have kind : mark = 3 := by simp [mark, arithmeticOutcome, small, exactR, ne]
            rw [kind]
            decide
          · have kind : mark = 1 := by simp [mark, arithmeticOutcome, small, exactR]
            rw [kind]
            decide
        obtain ⟨fresh, next, separation, lower, loaded, nextAbove, width, clear, nextTrial⟩ :=
          (by simpa [← show trial = inputValue Prod.snd columns from rfl, ← show mark = arithmeticOutcome q trial r from rfl,
            more] using branch :
            ∃ (fresh : Columns) (next : Int), next+7 < level ∧ next < y ∧
              Band output next fresh digits [] false ∧ InkDecimal.read output 0 (next+7) = none ∧
              fresh.length = columns.length ∧ inputValue Prod.fst fresh = 0 ∧
              inputValue Prod.snd fresh = trial+1)
        have estimate := Nat.mul_le_mul_right trial (show 1 ≤ q by omega)
        rw [Nat.one_mul] at estimate
        obtain ⟨last, rest, bottom, finished, cursor, reaches, bottomBelow, final, decoded, oldAgain, marksAgain⟩ :=
          factors_search_runs output next fresh digits budget loaded nextAbove
            (by simpa [width] using fullWidth) (by omega) (by simpa [width] using padded)
            (by change inputValue Prod.snd fresh ≤ n+1; omega) clear
            (by change n < inputValue Prod.snd fresh + budget; change n < trial+(budget+1) at covers; omega)
        obtain ⟨actions, complete⟩ := repeat_step (.occupied unread) (searchStep false) active ⟨first,ran⟩ ⟨rest,finished⟩
        refine ⟨last, actions, bottom, complete, cursor, by omega, by omega, final, ?_, ?_, ?_⟩
        · intro depth fit
          have skipOld (i : Nat) (hi : i < (y-level).toNat) :
              readPairAt last (y-i) depth = some (none,none) := by
            rw [readPairAt_congr output last _ _ (fun u v allowed => oldAgain _ _ (by rcases allowed with h|h|h <;> omega))]
            exact other _ (by omega) (by omega) _
          rw [cut bottom (by omega), readPairs_skip _ _ _ _ _ skipOld, index]
          have remaining : (level-bottom).toNat = (level-1-next).toNat + ((next-bottom).toNat+1) := by omega
          have skipGap (i : Nat) (hi : i < (level-1-next).toNat) :
              readPairAt last (level-1-i) depth = some (none,none) := by
            apply readPairAt_absent
            · intro h
              exact noTrialMark ready _ (by omega) 2
                (oldMarks _ _ (by omega) (by decide) (by decide)
                  (marksAgain _ _ (by omega) (by decide) (by decide) h))
            · intro h
              exact noTrialMark ready _ (by omega) 3
                (oldMarks _ _ (by omega) (by decide) (by decide)
                  (marksAgain _ _ (by omega) (by decide) (by decide) h))
          have current := readPairAt_congr output last level depth
            (fun u v allowed => oldAgain _ _ (by rcases allowed with h|h|h <;> omega))
          rw [readPairs, remaining, readPairs_skip _ _ _ _ _ skipGap,
            show level-1-((level-1-next).toNat : Int) = next by omega, decoded depth (by omega), current]
          by_cases exactR : r = 0
          · have ne : q ≠ trial := fun h => square ⟨exactR,h⟩
            have kind : mark = 3 := by simp [mark, arithmeticOutcome, small, exactR, ne]
            rw [pair depth fit false (by simpa using kind)]
            simp [factorSides, ← show n = digitValue digits.reverse from rfl,
              ← show trial = inputValue Prod.snd columns from rfl, eqDiv, eqMod, small,
              exactR, ne, nextTrial, Option.bind, bind, pure]
          · have kind : mark = 1 := by simp [mark, arithmeticOutcome, small, exactR]
            have absent : readPairAt output level depth = some (none,none) := by
              have g : InkDecimal.read output (-1) (level+3) = some (outcomeGlyph 1) := kind ▸ written
              exact readPairAt_absent _ _ _ (by rw [g]; decide) (by rw [g]; decide)
            rw [absent]
            simp [factorSides, ← show n = digitValue digits.reverse from rfl,
              ← show trial = inputValue Prod.snd columns from rfl, eqDiv, eqMod, small,
              exactR, nextTrial, Option.bind, bind, pure]
        · intro u v far
          rw [oldAgain _ _ (by omega), oldRows _ _ far]
        · intro v g far low high h
          exact oldMarks _ _ (by omega) low high (marksAgain _ _ (by omega) low high h)
termination_by budget

/-- The frozen factor-listing contract is solved by the written ordered pairs. -/
theorem solves_factors_on_worksheet (input : FactorsInput) (original : Board limits)
    (cursor : original.pos = (0,0))
    (workspace : ∀ u v : Int, v ≤ 4 ∨ (u,v) = (0,7) →
      InkDecimal.read original u v = InkDecimal.read (displayFactors input) u v) :
    ∃ output actions answer, Runs factorsProgram original (output,true) actions ∧
      readFactors output = some answer ∧ factorsCorrect input answer := by
  obtain ⟨cols, digits, loaded, blank, width, left, right, zero, padded⟩ :=
    display_initialSearch input.val 1
  have loadedOriginal := loaded.on_worksheet (original := original) cursor
    (fun u v low => workspace u v (.inl (by omega)))
  have blankOriginal : InkDecimal.read original 0 7 = none :=
    (workspace 0 7 (.inr rfl)).trans blank
  obtain ⟨output, actions, bottom, ran, cursor, reaches, below, final, decoded, _, _⟩ :=
    factors_search_runs original 0 cols digits input.val loadedOriginal blankOriginal width
      (by simp [right]) (by simpa [left] using padded) (by simp [right,left]) zero (by rw [left,right]; omega)
  have depth : cols.length ≤ (-bottom).toNat := by omega
  have written := decoded (-bottom).toNat depth
  simp only [Int.zero_sub, left, right] at written
  refine ⟨output, actions, Methods.factors input, ran, ?_, Methods.factors_spec input⟩
  have finalMark : ∃ mark, InkDecimal.read output (-1) (bottom+3) = some mark ∧
      (mark = outcomeGlyph 0 ∨ mark = outcomeGlyph 2) := by
    rcases final with h | h
    · exact ⟨_,h,.inl rfl⟩
    · exact ⟨_,h,.inr rfl⟩
  obtain ⟨mark, found, valid⟩ := finalMark
  simp [readFactors, cursor, below, found, valid, written, guard, bind, Option.bind, pure,
    Methods.factors, factorSides_append input.val 1 input.val (by decide)]

theorem solves_factors (input : FactorsInput) :
    ∃ output actions answer, Runs factorsProgram (displayFactors input) (output,true) actions ∧
      readFactors output = some answer ∧ factorsCorrect input answer := by
  exact solves_factors_on_worksheet input (displayFactors input) rfl (fun _ _ _ => rfl)

end Grade4.InkFactors
