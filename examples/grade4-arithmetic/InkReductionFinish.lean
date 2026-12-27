import InkReductionSecondSetup

/-! Finish the second division and read both answer rows. -/

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace Grade4.InkReduction
open Ink Ink.Procedure Ink.Preparation InkDecimal InkBand
open InkDivide (DivisionRegion walkBy_runs inputValue_map)
open InkGcd (seq scan)

/-- The written denominator is read beside the previously written numerator. -/
theorem finishReduction_runs (input : Board limits) (top : Int) (denominator gcd numeratorQ : List Digit)
    (entry : SecondSetupEntry input top denominator gcd numeratorQ)
    (positiveGcd : 0 < digitValue gcd) (positiveDen : 0 < digitValue denominator)
    (fits : 10 * digitValue gcd ≤ 10 ^ gcd.length)
    (divides : digitValue gcd ∣ digitValue denominator) :
    ∃ out actions result,
      Runs (append divideDenominator saveDenominator) input (out,true) actions ∧
      readReduced out = some result ∧ result.num = digitValue numeratorQ ∧
      result.den * digitValue gcd = digitValue denominator := by
  let w := (gcd.length : Int)
  let head := 4*w+16
  let landing := 5*w+21
  let columns : Columns := gcd.map (fun d => (0,d))
  have zeros (row : List Digit) : digitValue (row.map fun _ => (0 : Digit)) = 0 := by
    induction row with
    | nil => rfl
    | cons d tail ih => simp [digitValue,ih]
  have first : inputValue Prod.fst columns = 0 := by
    simpa [inputValue_map,columns,List.map_map,Function.comp_def] using zeros gcd
  have second : inputValue Prod.snd columns = digitValue gcd := by
    simp [inputValue_map,columns,List.map_map,Function.comp_def]
  have address : head+w+5=landing := by dsimp [head,landing]; omega
  have before : head+w+4=landing-1 := by omega
  obtain ⟨staged,front,setup,ready⟩ :=
    stageDenominator_runs input top denominator gcd numeratorQ entry
  obtain ⟨saved,tail,level,denominatorQ,carried,pos,_,qWidth,value,stored,gap,_,frame⟩ :=
    stageThenRecover_runs staged top head columns denominator.reverse ready.cursor
      (by simpa [columns] using ready.loaded) (by simp [columns,entry.denominatorWidth])
      (by simpa [entry.denominatorWidth] using entry.positiveWidth) first
      (by rwa [second]) (by simpa [second,columns] using fits)
      (by simpa [second] using divides) (by simpa [columns] using ready.margin)
  have width : denominatorQ.length = gcd.length := by simpa [columns] using qWidth
  have quotientEq : digitValue denominatorQ * digitValue gcd = digitValue denominator := by
    simpa [second] using value
  have quotientPositive : 0 < digitValue denominatorQ := by
    by_cases zero : digitValue denominatorQ = 0
    · simp [zero] at quotientEq
      omega
    · omega
  have upper (i : Nat) (within : i ≤ gcd.length) :
      saved.ink (landing+(i : Int),top+6) = numeratorQ[i]?.map digitGlyph := by
    rw [frame _ _ (Or.inr (by omega)) (by unfold QuotientFerryWrites; omega) (by omega)]
    exact ready.upper i within
  have upperGap : saved.ink (landing-1,top+6) = none := by
    rw [frame _ _ (Or.inr (by omega)) (by unfold QuotientFerryWrites; omega) (by omega)]
    simpa [landing,show 5*w+21-1=5*w+20 by omega] using ready.upperGap
  have lower (i : Nat) (within : i ≤ gcd.length) :
      saved.ink (landing+(i : Int),top+5) = denominatorQ[i]?.map digitGlyph := by
    have read := stored i (by rwa [width])
    simp only [columns,List.length_map] at read
    change saved.ink (head+w+5+(i : Int),top+5) = _ at read
    rwa [address] at read
  have lowerGap : saved.ink (landing-1,top+5) = none := by
    simp only [columns,List.length_map] at gap
    change saved.ink (head+w+4,top+5) = none at gap
    rwa [before] at gap
  obtain ⟨start,a,crossed,inkA,posA⟩ := walkBy_runs east 2 saved
  have atStart : start.pos = (landing,top+5) := by
    rw [posA,pos]
    simp [shift,columns]
    exact address
  obtain ⟨out,b,scanned,posB,inkB⟩ :=
    scanEast_runs start landing (top+5) (landing+w) (offset 0 0) atStart (by dsimp [w]; omega)
      (fun u lo hi => by
        let i := (u-landing).toNat
        have addr : u = landing+(i : Int) := by dsimp [i]; omega
        have within : i ≤ gcd.length := by dsimp [i,w] at *; omega
        change (start.ink (u+0,top+5+0)).isSome = _
        rw [Int.add_zero,Int.add_zero,inkA,addr,lower i within]
        by_cases inside : i < denominatorQ.length
        · rw [List.getElem?_eq_getElem inside]
          simp [show landing+(i : Int) < landing+w by dsimp [w]; omega]
        · rw [List.getElem?_eq_none (by omega)]
          simp [show ¬ landing+(i : Int) < landing+w by dsimp [w]; omega])
  obtain ⟨actions,ran⟩ := runs_then ⟨front,setup⟩ (runs_then ⟨tail,carried⟩
    (runs_then ⟨a,crossed⟩ ⟨b,scanned⟩))
  have stable := inkB.trans inkA
  let pairs : Columns := (numeratorQ.zip denominatorQ).reverse
  have nas : (pairs.map Prod.fst).reverse = numeratorQ := by
    simp [pairs,List.map_reverse,List.map_fst_zip,width,entry.quotientWidth]
  have das : (pairs.map Prod.snd).reverse = denominatorQ := by
    simp [pairs,List.map_reverse,List.map_snd_zip,width,entry.quotientWidth]
  have pWidth : pairs.length = gcd.length := by
    simp [pairs,width,entry.quotientWidth]
  have upRow (i : Nat) (within : i ≤ pairs.length) :
      InkDecimal.read out (landing+w-1-(i : Int)) (top+5+1) =
        pairs[i]?.map (digitGlyph ∘ Prod.fst) := by
    change out.ink (landing+w-1-(i : Int),top+5+1) = _
    rw [stable,show top+5+1=top+6 by omega]
    by_cases inside : i < pairs.length
    · let j := gcd.length-1-i
      have address : landing+w-1-(i : Int)=landing+(j : Int) := by dsimp [j,w]; omega
      have index : j < numeratorQ.length := by
        dsimp [j]
        rw [entry.quotientWidth]
        omega
      have mapEq : pairs.map Prod.fst = numeratorQ.reverse := by
        rw [← nas,List.reverse_reverse]
      have atIndex := congrArg (fun row : List Digit => row[i]?.map digitGlyph) mapEq
      have rev : numeratorQ.reverse[i]? = numeratorQ[j]? :=
        List.getElem?_reverse' (by rw [entry.quotientWidth]; dsimp [j]; omega)
      rw [rev] at atIndex
      rw [address,upper j (by dsimp [j]; omega)]
      simpa only [List.getElem?_map,Option.map_map] using atIndex.symm
    · have eq : i = gcd.length := by omega
      rw [eq,show landing+w-1-(gcd.length : Int)=landing-1 by dsimp [w]; omega,upperGap,
        List.getElem?_eq_none (by omega)]
      rfl
  have downRow (i : Nat) (within : i ≤ pairs.length) :
      InkDecimal.read out (landing+w-1-(i : Int)) (top+5) =
        pairs[i]?.map (digitGlyph ∘ Prod.snd) := by
    change out.ink (landing+w-1-(i : Int),top+5) = _
    rw [stable]
    by_cases inside : i < pairs.length
    · let j := gcd.length-1-i
      have address : landing+w-1-(i : Int)=landing+(j : Int) := by dsimp [j,w]; omega
      have index : j < denominatorQ.length := by
        dsimp [j]
        rw [width]
        omega
      have mapEq : pairs.map Prod.snd = denominatorQ.reverse := by
        rw [← das,List.reverse_reverse]
      have atIndex := congrArg (fun row : List Digit => row[i]?.map digitGlyph) mapEq
      have rev : denominatorQ.reverse[i]? = denominatorQ[j]? :=
        List.getElem?_reverse' (by rw [width]; dsimp [j]; omega)
      rw [rev] at atIndex
      rw [address,lower j (by dsimp [j]; omega)]
      simpa only [List.getElem?_map,Option.map_map] using atIndex.symm
    · have eq : i = gcd.length := by omega
      rw [eq,show landing+w-1-(gcd.length : Int)=landing-1 by dsimp [w]; omega,lowerGap,
        List.getElem?_eq_none (by omega)]
      rfl
  have upperBlank : InkDecimal.read out (landing+w) (top+5+1) = none := by
    change out.ink (landing+w,top+5+1) = _
    rw [stable,show top+5+1=top+6 by omega,upper gcd.length (by omega),
      List.getElem?_eq_none (show numeratorQ.length ≤ gcd.length by simp [entry.quotientWidth])]
    rfl
  have lowerBlank : InkDecimal.read out (landing+w) (top+5) = none := by
    change out.ink (landing+w,top+5) = _
    rw [stable,lower gcd.length (by omega),List.getElem?_eq_none (show denominatorQ.length ≤ gcd.length by simp [width])]
    rfl
  have decoded := readReduced_correct out (landing+w) (top+5) pairs posB
    (by rw [pWidth]; dsimp [landing,w]; omega) (by dsimp [landing,w]; omega)
    upperBlank lowerBlank upRow downRow (by simpa [das] using quotientPositive)
  refine ⟨out,actions,⟨digitValue numeratorQ,digitValue denominatorQ,quotientPositive⟩,
    ?_,by simpa only [nas,das] using decoded,rfl,quotientEq⟩
  simpa [divideDenominator,saveDenominator,seq,append_assoc,append_stop,append] using ran

end Grade4.InkReduction
