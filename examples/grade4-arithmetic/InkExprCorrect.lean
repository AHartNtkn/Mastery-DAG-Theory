import InkExpr
import InkExprSheetStep
import InkExprHorizontalCorrect
import InkExprProductCorrect
import InkExprDivisionCorrect

/-! A fixed charged Ink procedure solves every admissible expression. -/

set_option autoImplicit false
set_option maxHeartbeats 6000000

namespace Grade4.InkExpr

open Ink Ink.Procedure Ink.Preparation InkDecimal InkBand

private theorem operatorTransition {width index lhs rhs a b c : Nat}
    {tokens rest : List Token} {kept : Stack} {board : Board limits} {kind : Operator}
    (positiveWidth : 0 < width) (leftFits : a < 10^width) (rightFits : b < 10^width)
    (resultFits : c < 10^width) (room : 10*b ≤ 10^width) (applies : Applies kind a b c)
    (s : Worksheet width tokens index ((rhs,b)::(lhs,a)::kept) (.operator kind::rest) board) :
    ∃ output actions, Runs (stepToken handler) board (output,true) actions ∧
      Worksheet width tokens (index+1) ((index,c)::kept) rest output := by
  let atX := anchor width index
  let removed : Stack := [(rhs,b),(lhs,a)]
  have kernel : ∃ output actions, Runs (handler kind) board (output,true) actions ∧
      WrittenToken board output width index removed c := by
    have cue := s.binaryCue
    obtain ⟨older,prior,inRange⟩ := cue.positions
    have blankResult (i : Nat) (hi : i ≤ width) : board.ink (atX+(i : Int),2) = none := by
      rw [s.future index i (by omega) hi]
      have within : (i : Int) < pitch width := by simp [pitch]; omega
      obtain ⟨lo, number, column⟩ := anchor_coordinate width index (i : Int) (by omega) within
      have atToken : tokens[index]? = some (.operator kind) := s.nextToken.1
      simp [displayTokens, Int.not_lt.mpr lo, number, column, atToken]
    have leftFrame (p : Site) (h : ∀ j ∈ removed.map Prod.fst, ¬ SourceMarks width j width p) :
        ¬ SourceMarks width lhs width p := h lhs (by simp [removed])
    have rightFrame (p : Site) (h : ∀ j ∈ removed.map Prod.fst, ¬ SourceMarks width j width p) :
        ¬ SourceMarks width rhs width p := h rhs (by simp [removed])
    have outsideHorizontal (p : Site) (off : ¬ PanelSpace width index p) :
        (p.2 ≠ 17 ∧ p.2 ≠ 2 ∧ (p.2 < 19 ∨ 24 < p.2)) ∨ p.1 < atX ∨
          atX+(width : Int) < p.1 := by
      unfold PanelSpace at off
      dsimp [atX]
      omega
    have avoidGather (p : Site) (source value : Nat) (h : ¬ SourceMarks width source width p)
        (off : ¬ PanelSpace width index p) (y : Int) (height : 13 ≤ y) :
        ¬ gatheredSites width source (paddedDigits value width) atX y p := by
      unfold gatheredSites
      rw [paddedDigits_length]
      rintro (popped | copied | placed)
      · exact h (Or.inl popped)
      · exact h (Or.inr copied)
      · unfold PanelSpace at off
        dsimp [atX] at *
        omega
    have horizontalBlank (u v : Int) (lo : atX-1 ≤ u) (hv : 17 ≤ v) (_ : v ≤ 24) :
        board.ink (u,v) = none :=
      s.freshPanel u v (by dsimp [atX] at *; omega) (Or.inr (by omega))
    have toWritten (subtract : Bool) (valid : if subtract then b ≤ a else a+b < 10^width) :
        ∃ output actions, Runs (addSubtract subtract) board (output,true) actions ∧
          WrittenToken board output width index removed (if subtract then a-b else a+b) := by
      obtain ⟨output, actions, ran, atAnchor, row, popped, frame⟩ :=
        addSubtract_runs subtract cue leftFits rightFits valid horizontalBlank blankResult
      refine ⟨output,actions,ran,⟨atAnchor,row,?_,?_⟩⟩
      · intro j hj
        have found : j = rhs ∨ j = lhs := by simpa [removed] using hj
        exact popped j (by omega) (by omega)
      · intro p avoid off
        exact frame p (avoidGather p lhs a (leftFrame p avoid) off 20 (by decide))
          (avoidGather p rhs b (rightFrame p avoid) off (addendHeight false subtract)
            (by cases subtract <;> decide))
          (outsideHorizontal p off)
    cases applies with
    | add => exact toWritten false resultFits
    | subtract valid => exact toWritten true valid
    | multiply =>
      obtain ⟨out, steps, ran, atAnchor, row, popped, frame⟩ :=
        multiply_runs cue positiveWidth rightFits resultFits
          (fun u v lo hi => s.freshPanel u v (by dsimp [atX] at *; omega) (Or.inr (by omega)))
          (s.freshPanel atX 13 (by dsimp [atX]; omega) (Or.inr (by omega))) blankResult
      refine ⟨out,steps,ran,⟨atAnchor,row,?_,?_⟩⟩
      · intro i hi
        have found : i = rhs ∨ i = lhs := by simpa [removed] using hi
        exact popped i (by omega) (by omega)
      · intro p avoid off
        apply frame p (leftFrame p avoid) (rightFrame p avoid)
        unfold PanelSpace at off
        dsimp [atX]
        omega
    | divide positive exactDiv =>
      obtain ⟨out, steps, ran, atAnchor, row, popped, frame⟩ :=
        divide_runs cue positiveWidth leftFits rightFits positive room exactDiv
          (fun u v lo hi => s.freshPanel u v lo (Or.inl hi)) blankResult
      refine ⟨out,steps,ran,⟨atAnchor,row,?_,?_⟩⟩
      · intro i hi
        have found : i = rhs ∨ i = lhs := by simpa [removed] using hi
        exact popped i (by omega) (by omega)
      · intro p avoid off
        apply frame p (leftFrame p avoid) (rightFrame p avoid)
        unfold PanelSpace at off
        dsimp [atX]
        omega
  obtain ⟨output, actions, ran, ready⟩ := kernel
  have selected : Token.operator kind ∈ tokenCases := by cases kind <;> simp [tokenCases]
  exact completeToken_runs handler (removed := removed) s ran ready selected rfl rfl

private theorem literalTransition {width index value : Nat} {tokens rest : List Token}
    {kept : Stack} {board : Board limits}
    (s : Worksheet width tokens index kept (.literal value::rest) board) :
    ∃ output actions, Runs (stepToken handler) board (output,true) actions ∧
      Worksheet width tokens (index+1) ((index,value)::kept) rest output := by
  have written : WrittenToken board board width index [] value := by
    refine ⟨s.cursor,?_,by simp,fun _ _ _ => rfl⟩
    intro i hi
    rw [s.future index i (by omega) hi]
    have belowPitch : (i : Int) < pitch width := by simp [pitch]; omega
    rw [display_literal_cell width index i tokens value s.nextToken.1 belowPitch,
      paddedDigits_get, Option.map_ite]
  exact completeToken_runs handler (removed := []) s (show Runs .stop board (board,true) [] from ⟨1,[],rfl⟩)
    written (by simp [tokenCases]) (show tokenGlyph (.literal value) = tokenGlyph (.literal 0) from rfl) rfl


/-- Changes in row five cannot alter the initial expression worksheet invariant. -/
theorem initialWorksheet_of_offRowFive (width : Nat) (tokens : List Token) (board : Board limits)
    (cursor : board.pos = (displayTokens width tokens).pos)
    (same : ∀ x y : Int, y ≠ 5 → board.ink (x,y) = (displayTokens width tokens).ink (x,y)) :
    Worksheet width tokens 0 [] tokens board := by
  have initial := initialWorksheet width tokens
  refine ⟨initial.bound, initial.suffix, cursor.trans initial.cursor, ?_, ?_, ?_, ?_,
    initial.ordered, initial.earlier, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · intro i within
      rw [same _ _ (by decide)]
      exact initial.rail.token i within
    · intro i within dx positive small
      rw [same _ _ (by decide)]
      exact initial.rail.gapCell i within dx positive small
  · intro j
    rw [same _ _ (by decide)]
    exact initial.routing j
  · intro j
    rw [same _ _ (by decide)]
    exact initial.completed j
  · intro j
    rw [same _ _ (by decide)]
    exact initial.popped j
  · intro entry present i within
    rw [same _ _ (by decide)]
    exact initial.values entry present i within
  · intro j i within available
    rw [same _ _ (by decide)]
    exact initial.uncopied j i within available
  · intro j i future within
    rw [same _ _ (by decide)]
    exact initial.future j i future within
  · intro j
    rw [same _ _ (by decide)]
    exact initial.before j
  · intro u v lower high
    rw [same _ _ (by omega)]
    exact initial.freshPanel u v lower high

/-- Reading the result depends on the cursor and row two. -/
theorem readout_eq_of_row (board other : Board limits) (position : other.pos = board.pos)
    (row : ∀ x : Int, other.ink (x,2) = board.ink (x,2)) :
    readout other = readout board := by
  have backward (fuel : Nat) : ∀ (x : Int) (acc : Nat),
      readBackward other x acc fuel = readBackward board x acc fuel := by
    induction fuel with
    | zero => intro x acc; rfl
    | succ fuel ih => intro x acc; simp only [readBackward, row, ih]
  by_cases atRow : board.pos.2 = 2
  · have cursor : other.ink board.pos = board.ink board.pos := by
      have pair : (board.pos.1, 2) = board.pos := Prod.ext rfl atRow.symm
      exact pair ▸ row board.pos.1
    simp only [readout, position, cursor, row, backward]
  · simp [readout, position, atRow, guard, bind, Option.bind, failure]

/-- The written expression procedure depends on the initial worksheet invariant. -/
theorem solves_evalExpr_from (input : EvalExprInput) (start : Board limits)
    (initial : Worksheet (worksheetWidth input.val) (postorder input.val) 0 []
      (postorder input.val) start) :
    ∃ output actions answer, Runs program start (output,true) actions ∧
      readout output = some answer ∧ evalExprCorrect input answer := by
  obtain ⟨value, evaluates⟩ := input.property
  let tokens := postorder input.val
  let exponent := literalWidths tokens
  let width := worksheetWidth input.val
  have widthEq : width = exponent+1 := by simp [width, worksheetWidth, exponent, tokens, Nat.add_comm]
  have positive : 0 < width := by omega
  have walk := postorder_walk (w := exponent) evaluates (Nat.le_refl exponent) 0 []
  have finished : StackWalk exponent 0 [] tokens tokens.length [(tokens.length-1,value)] := by
    simpa [tokens] using walk
  have capacity (n : Nat) (fits : n < 10^exponent) : n < 10^width := by
    rw [widthEq]
    exact Nat.lt_of_lt_of_le fits (Nat.pow_le_pow_right (by decide) (by omega))
  have divisorRoom (n : Nat) (fits : n < 10^exponent) : 10*n ≤ 10^width := by
    rw [widthEq, Nat.pow_succ, Nat.mul_comm (10^exponent) 10]
    exact Nat.mul_le_mul_left _ (Nat.le_of_lt fits)
  obtain ⟨ending, front, evaluated, state⟩ :=
    checkedStackWalk finished handler (Worksheet width tokens)
      (fun _ _ _ _ _ s => s.seesPending) (fun _ _ _ s => s.seesEnd)
      (fun _ _ _ _ _ _ s => literalTransition s)
      (fun _ _ _ a b c kind _ _ _ aFits bFits cFits op s =>
        operatorTransition positive (capacity a aFits) (capacity b bFits) (capacity c cFits)
          (divisorRoom b bFits) op s)
      start initial
  let endIndex := tokens.length-1
  have lengthPositive : 0 < tokens.length := by
    have present := postorder_nonempty input.val
    exact List.length_pos_iff.mpr present
  have indexEq : endIndex+1 = tokens.length := by dsimp [endIndex]; omega
  let little := paddedDigits value width
  let digits := little.reverse
  have length : digits.length = width := by simp [digits,little]
  have written (i : Nat) (hi : i ≤ width) :
      ending.ink (anchor width endIndex+(i : Int),2) = little[i]?.map digitGlyph :=
    state.values (endIndex,value) (by simp [endIndex]) i hi
  have row (i : Nat) (hi : i ≤ digits.length) :
      ending.ink (anchor width endIndex+(digits.length : Int)-1-(i : Int),2) =
        digits[i]?.map digitGlyph := by
    by_cases inside : i < width
    · let j := width-1-i
      have atDigit : anchor width endIndex+(digits.length : Int)-1-(i : Int) =
          anchor width endIndex+(j : Int) := by rw [length]; dsimp [j]; omega
      have mirror : digits[i]? = little[j]? :=
        List.getElem?_reverse' (show i+j+1 = little.length by simp [little]; dsimp [j]; omega)
      rw [atDigit, mirror]
      exact written j (by dsimp [j]; omega)
    · have before : anchor width endIndex+(digits.length : Int)-1-(i : Int) = anchor width endIndex-1 := by
        rw [length]
        omega
      rw [before, state.before, List.getElem?_eq_none (by omega)]
      rfl
  have after : ending.ink (anchor width endIndex+(digits.length : Int),2) = none := by
    rw [length, written width (by omega), List.getElem?_eq_none (by simp [little])]
    rfl
  have nonempty : digits ≠ [] := by
    intro empty
    rw [empty] at length
    simp at length
    omega
  obtain ⟨output, tail, selected, read⟩ :=
    selectResult_runs ending width endIndex tokens digits nonempty state.rail (by omega)
      (by rw [indexEq]; exact state.cursor) row after
  obtain ⟨actions, ran⟩ := runs_then ⟨front,evaluated⟩ ⟨tail,selected⟩
  have small := capacity value (evaluates_capacity evaluates)
  exact ⟨output,actions,value,ran,
    read.trans (congrArg some (paddedDigits_reverse_value value width small)),evaluates⟩

/-- One fixed Ink program computes the frozen exact-natural expression task. -/
theorem solves_evalExpr (input : EvalExprInput) :
    ∃ output actions answer, Runs program (display input) (output,true) actions ∧
      readout output = some answer ∧ evalExprCorrect input answer :=
  solves_evalExpr_from input (display input) (initialWorksheet _ _)

end Grade4.InkExpr
