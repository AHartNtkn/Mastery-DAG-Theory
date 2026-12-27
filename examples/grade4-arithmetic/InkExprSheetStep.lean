import InkExprSheet
import InkExprMotion

/-! Preserve the physical stack invariant after a charged token transition. -/

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace Grade4.InkExpr

open Ink Ink.Procedure Ink.Preparation InkDecimal InkBand

structure WrittenToken (input output : Board limits) (width index : Nat)
    (removed : Stack) (value : Nat) : Prop where
  cursor : output.pos = (anchor width index,0)
  valueRow : ∀ i ≤ width, output.ink (anchor width index+(i : Int),2) =
    (paddedDigits value width)[i]?.map digitGlyph
  pops : ∀ j ∈ removed.map Prod.fst, (output.ink (anchor width j,-2)).isSome
  frame : ∀ p, (∀ j ∈ removed.map Prod.fst, ¬ SourceMarks width j width p) →
    ¬ PanelSpace width index p → output.ink p = input.ink p

theorem completeToken_runs (operator : Operator → Code limits) {width index value : Nat}
    {tokens remaining : List Token} {removed kept : Stack} {input written : Board limits}
    {actual selected : Token} {prefixCode : Code limits} {actions : List (Action limits)}
    (s : Worksheet width tokens index (removed ++ kept) (actual::remaining) input)
    (prefixRun : Runs prefixCode input (written,true) actions)
    (state : WrittenToken input written width index removed value)
    (selectedMem : selected ∈ tokenCases) (sameGlyph : tokenGlyph actual = tokenGlyph selected)
    (code : handleToken operator selected = append prefixCode finish) :
    ∃ output actions, Runs (stepToken operator) input (output,true) actions ∧
      Worksheet width tokens (index+1) ((index,value)::kept) remaining output := by
  obtain ⟨tokenHere, rest, within⟩ := s.nextToken
  have oldAt (j : Nat) (found : j ∈ removed.map Prod.fst) : j < index := by
    obtain ⟨entry, mem, rfl⟩ := List.mem_map.mp found
    exact s.earlier entry (List.mem_append.mpr (Or.inl mem))
  have keptAt (entry : Nat × Nat) (found : entry ∈ kept) : entry.1 < index :=
    s.earlier entry (List.mem_append.mpr (Or.inr found))
  have keptBelow (j k : Nat) (h₁ : j ∈ kept.map Prod.fst) (h₂ : k ∈ removed.map Prod.fst) : j < k := by
    obtain ⟨later, hk, rfl⟩ := List.mem_map.mp h₂
    obtain ⟨earlier, hj, rfl⟩ := List.mem_map.mp h₁
    exact (List.pairwise_append.mp s.ordered).2.2 later hk earlier hj
  have smallPitch : 2*(width : Int)+(width : Int)+3 < pitch width := by simp [pitch]; omega
  have isolated (p : Site) (offRows : p.2 ≠ -2 ∧ p.2 ≠ 3) :
      ∀ j ∈ removed.map Prod.fst, ¬ SourceMarks width j width p := by
    intro j _
    rintro (h|h)
    · exact offRows.1 (congrArg Prod.snd h)
    · exact offRows.2 h.1
  have unaffected (p : Site) (lo : -10 < p.2) (hi : p.2 < 13) (notValue : p.2 ≠ 2)
      (other : p.2 ≠ -2 ∧ p.2 ≠ 3) : written.ink p = input.ink p := by
    exact state.frame p (isolated p other) (by unfold PanelSpace; omega)
  have doneBlank : sample written donePort = none := by
    have h := s.completed index
    simpa [sample, state.cursor, shift,
      unaffected (anchor width index,-1) (by dsimp; omega) (by dsimp; omega)
        (by dsimp; omega) (by dsimp; omega)] using h
  obtain ⟨finished, finalAction, finishRun, finishPos, finishInk⟩ :=
    writeLocal_runs written donePort 1 (anchor width index,-1) (by simp [state.cursor,shift])
      (by simpa [sample, state.cursor, shift] using doneBlank)
  have finishOff (p : Site) (notDone : p.2 ≠ -1) : finished.ink p = written.ink p :=
    (finishInk p).trans (ite_eq_right (fun eq => notDone (congrArg Prod.snd eq)))
  have rail' : Rail finished width tokens := s.rail.congr (fun u => by
    rw [finishOff _ (by dsimp; omega)]
    exact unaffected (u,0) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega))
  have tokenSeen : sample input instruction = some (tokenGlyph selected) := by
    simpa [sample, s.cursor, shift, tokenHere, show index ≠ tokens.length by omega, sameGlyph]
      using s.rail.token index (by omega)
  have routing (j : Nat) : finished.ink (anchor width j,1) =
      if j < tokens.length then some 17 else none := by
    rw [finishOff _ (by dsimp; omega),
      unaffected _ (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)]
    exact s.routing j
  obtain ⟨full, handled⟩ := runs_then ⟨actions,prefixRun⟩ ⟨finalAction,finishRun⟩
  obtain ⟨output, trace, advanced, atNext, same⟩ := stepToken_runs operator selected selectedMem tokenSeen
    (by rwa [code]) rail' within (finishPos.trans state.cursor) (by simpa [within] using routing index)
  have fromWritten (p : Site) (notDone : p.2 ≠ -1) : output.ink p = written.ink p :=
    (congrFun same p).trans (finishOff p notDone)
  have preserved (p : Site) (notDone : p.2 ≠ -1)
      (sources : ∀ j ∈ removed.map Prod.fst, ¬ SourceMarks width j width p)
      (panel : ¬ PanelSpace width index p) : output.ink p = input.ink p :=
    (fromWritten p notDone).trans (state.frame p sources panel)
  refine ⟨output,trace,advanced,⟨by omega,rest,atNext,rail'.congr (fun x => congrFun same (x,0)),
    fun j => (congrFun same (anchor width j,1)).trans (routing j), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro j
    rw [same, finishInk]
    by_cases current : j = index
    · subst j
      simp
    · have different : anchor width j ≠ anchor width index := by
        by_cases before : j < index
        · have strict := anchor_strict width before; omega
        · have strict := anchor_strict width (show index < j by omega); omega
      have earlier : j < index+1 ↔ j < index := by omega
      rw [ite_eq_right (by simp [different]),
        unaffected _ (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)]
      simpa only [earlier] using s.completed j
  · intro j
    by_cases retired : j ∈ removed.map Prod.fst
    · have noKeep : j ∉ kept.map Prod.fst := by
        intro h
        have bad := keptBelow j j h retired
        omega
      have old := oldAt j retired
      rw [fromWritten _ (by dsimp; omega)]
      simpa [show j ≠ index by omega, show j < index+1 by omega, noKeep] using state.pops j retired
    · have safe : ∀ i ∈ removed.map Prod.fst, ¬ SourceMarks width i width (anchor width j,-2) := by
        intro i hi
        rintro (h | h)
        · have distinct : j ≠ i := fun eq => retired (eq ▸ hi)
          have eq := congrArg Prod.fst h
          dsimp at eq
          by_cases earlier : j < i
          · have strict := anchor_strict width earlier; omega
          · have strict := anchor_strict width (show i < j by omega); omega
        · simp at h
      rw [preserved _ (by dsimp; omega) safe (by unfold PanelSpace; dsimp; omega), s.popped]
      by_cases atIndex : j = index
      · subst j
        simp
      · have sameBefore : j < index ↔ j < index+1 := by omega
        have first : j ∈ (removed ++ kept).map Prod.fst ↔ j ∈ kept.map Prod.fst := by
          rw [List.map_append, List.mem_append]
          simp [retired]
        have last : j ∈ ((index,value)::kept).map Prod.fst ↔ j ∈ kept.map Prod.fst := by
          simp only [List.map_cons, List.mem_cons, atIndex, false_or]
        simp only [first, last, sameBefore]
  · refine List.pairwise_cons.mpr ⟨fun entry mem => keptAt entry mem, ?_⟩
    exact (List.pairwise_append.mp s.ordered).2.1
  · intro entry mem
    rcases List.mem_cons.mp mem with rfl | older
    · simp
    · have earlier := keptAt entry older
      omega
  · intro entry mem i hi
    rcases List.mem_cons.mp mem with rfl | older
    · rw [fromWritten _ (by dsimp; omega)]
      exact state.valueRow i hi
    · have before := anchor_separate width (keptAt entry older)
      rw [preserved _ (by dsimp; omega) (isolated _ (by dsimp; omega)) (by unfold PanelSpace; dsimp; omega)]
      exact s.values entry (List.mem_append.mpr (Or.inr older)) i hi
  · intro j i hi eligible
    have sources : ∀ k ∈ removed.map Prod.fst, ¬ SourceMarks width k width (anchor width j+(i : Int),3) := by
      intro k hk
      rintro (bad | mark)
      · have wrong := congrArg Prod.snd bad
        dsimp at wrong
        omega
      · dsimp at mark
        rcases eligible with future | live
        · have later := oldAt k hk
          have apart := anchor_separate width (show k < j by omega)
          omega
        · rcases List.mem_cons.mp live with rfl | keptLive
          · have apart := anchor_separate width (oldAt k hk)
            omega
          · have apart := anchor_separate width (keptBelow _ _ keptLive hk)
            omega
    rw [preserved _ (by dsimp; omega) sources (by unfold PanelSpace; dsimp; omega)]
    apply s.uncopied j i hi
    rcases eligible with future | live
    · exact Or.inl (by omega)
    · rcases List.mem_cons.mp live with rfl | keptLive
      · exact Or.inl (by omega)
      · exact Or.inr (by rw [List.map_append, List.mem_append]; exact Or.inr keptLive)
  · intro j i before hi
    have gap := anchor_separate width (show index < j by omega)
    rw [preserved _ (by dsimp; omega) (isolated _ (by dsimp; omega)) (by unfold PanelSpace; dsimp; omega)]
    exact s.future j i (by omega) hi
  · intro j
    have gap : anchor width j-1 < anchor width index ∨ anchor width index+2*(width : Int) < anchor width j-1 := by
      by_cases after : index < j
      · have relation := anchor_separate width after
        omega
      · by_cases same : j = index
        · rw [same]
          omega
        · have relation := anchor_separate width (show j < index by omega)
          omega
    rw [preserved _ (by dsimp; omega) (isolated _ (by dsimp; omega)) (by unfold PanelSpace; dsimp; omega)]
    exact s.before j
  · intro u v beyond height
    have period := anchor_succ width index
    have over : anchor width index+2*(width : Int) < u := by omega
    rw [preserved _ (by dsimp; omega) (isolated _ (by dsimp; omega)) (by unfold PanelSpace; dsimp; omega)]
    exact s.freshPanel u v (by omega) height

end Grade4.InkExpr
