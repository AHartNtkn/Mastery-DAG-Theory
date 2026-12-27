import InkObservation

/-! Observable answer obligations force reads regardless of the acquired procedures. -/

set_option autoImplicit false

namespace Ink.Control

open SkillModel

variable {limits : Limits} {memory : Memory limits} {prices : Weights} {law : Overlap.Law}

/-- Ink at a site measured from the input cursor. -/
def relativeInk (input output : Board limits) (site : Site) : Option (Glyph limits) :=
  output.ink (shift input.pos site)

/-- Final cursor displacement from the initial cursor. -/
def relativeExit (input output : Board limits) : Site :=
  (output.pos.1 - input.pos.1, output.pos.2 - input.pos.2)

/-- A reply can be observed by its relative exit and the glyphs at specified relative sites. -/
def relativeReply (sites : List Site) (input output : Board limits) :
    Site × List (Option (Glyph limits)) :=
  (relativeExit input output, sites.map (relativeInk input output))

private theorem relativeReply_eq {sites : List Site} {input other output replayed : Board limits}
    (exit : ∀ site, output.pos = shift input.pos site → replayed.pos = shift other.pos site)
    (ink : ∀ site ∈ sites, relativeInk input output site = relativeInk other replayed site) :
    relativeReply sites input output = relativeReply sites other replayed := by
  have position := exit (output.pos.1 - input.pos.1, output.pos.2 - input.pos.2)
    (Prod.ext (by simp [shift]; omega) (by simp [shift]; omega))
  have first := congrArg Prod.fst position
  have second := congrArg Prod.snd position
  change replayed.pos.1 = other.pos.1 + (output.pos.1 - input.pos.1) at first
  change replayed.pos.2 = other.pos.2 + (output.pos.2 - input.pos.2) at second
  refine Prod.ext ?_ (List.map_congr_left ink)
  unfold relativeReply relativeExit
  exact Prod.ext (by dsimp; omega) (by dsimp; omega)

private theorem Guarantees.some_submission {input : Board limits} {passed : Board limits → Effort → Prop}
    (guaranteed : Guarantees prices law memory input passed) :
    ∃ trace output, Submitted memory input trace output := by
  obtain ⟨entry, learned, installed, finished⟩ := guaranteed.1
  obtain ⟨trace, output, ran⟩ := finished.some_submission
  exact ⟨trace, output, entry, learned, installed, ran⟩

/-- Each submission has one relative reply attainable with the same trace on
all valid inputs agreeing on a sufficient set of sites and the designated answer sites. -/
theorem Submitted.supports_reply {valid : Board limits → Prop}
    {accepts : Board limits → Board limits → Prop} {input output : Board limits}
    {answerSites : List Site} {trace : Trace}
    (solves : ∀ board, valid board → Guarantees prices law memory board (fun reply _ => accepts board reply))
    (submitted : Submitted memory input trace output) :
    ∃ support : List Site, support.length ≤ (trace.map Interval.ticks).sum ∧
      ∀ other, valid other →
        (∀ site ∈ support, relativeInk input input site = relativeInk other other site) →
        (∀ site ∈ answerSites, relativeInk input input site = relativeInk other other site) →
        ∃ replayed, Submitted memory other trace replayed ∧ accepts other replayed ∧
          relativeReply answerSites input output = relativeReply answerSites other replayed := by
  obtain ⟨sampled, paid, replay⟩ := submitted.replay
  refine ⟨sampled, paid, ?_⟩
  intro other validOther agreesOnSupport agreesOnAnswers
  obtain ⟨replayed, submittedOther, exit, ink⟩ := replay other agreesOnSupport
  exact ⟨replayed, submittedOther, (solves other validOther).2 trace replayed submittedOther,
    relativeReply_eq exit fun site observed => ink site (agreesOnAnswers site observed)⟩

/-- At a sensitive site, changing only that initial cell admits a valid alternative
whose accepted replies are disjoint when observed at the agreed answer sites and exit. -/
def SensitiveAt (valid : Board limits → Prop) (accepts : Board limits → Board limits → Prop)
    (answerSites : List Site) (input : Board limits) (changed : Site) : Prop :=
  ∃ other, valid other ∧
    (∀ site, site ≠ changed → relativeInk input input site = relativeInk other other site) ∧
    (∀ site ∈ answerSites, relativeInk input input site = relativeInk other other site) ∧
    ∀ output replayed, accepts input output → accepts other replayed →
      relativeReply answerSites input output ≠ relativeReply answerSites other replayed

/-- Every submission on this input pays at least one physical tick per distinct sensitive site. -/
theorem Submitted.ticks_ge_sensitive_sites {valid : Board limits → Prop}
    {accepts : Board limits → Board limits → Prop} {input output : Board limits}
    {answerSites sensitiveSites : List Site} {trace : Trace}
    (solves : ∀ board, valid board → Guarantees prices law memory board (fun reply _ => accepts board reply))
    (validInput : valid input) (distinct : sensitiveSites.Nodup)
    (sensitive : ∀ site ∈ sensitiveSites, SensitiveAt valid accepts answerSites input site)
    (submitted : Submitted memory input trace output) :
    sensitiveSites.length ≤ (trace.map Interval.ticks).sum := by
  obtain ⟨sampled, paid, replay⟩ := submitted.supports_reply (answerSites := answerSites) solves
  apply Nat.le_trans (distinct.length_le_of_subset ?_) paid
  intro changed required
  apply Classical.byContradiction
  intro unread
  obtain ⟨other, validOther, agreesElsewhere, agreesOnAnswers, disjoint⟩ := sensitive changed required
  obtain ⟨replayed, _, accepted, same⟩ := replay other validOther
    (fun site observed => agreesElsewhere site (fun equal => unread (equal ▸ observed))) agreesOnAnswers
  exact disjoint output replayed ((solves input validInput).2 trace output submitted) accepted same

/-- Valid boards with the same initial ink in cursor coordinates cannot require
disjoint relative replies. On blank boards, changing the absolute starting cursor alone
cannot force disjoint relative replies. A decoder can still inspect the absolute final cursor. -/
theorem no_guarantees_of_relative_reply_conflict {accepts : Board limits → Board limits → Prop}
    {input other : Board limits} {answerSites : List Site}
    (agrees : ∀ site, relativeInk input input site = relativeInk other other site)
    (disjoint : ∀ output replayed, accepts input output → accepts other replayed →
      relativeReply answerSites input output ≠ relativeReply answerSites other replayed) :
    ¬ (Guarantees prices law memory input (fun reply _ => accepts input reply) ∧
       Guarantees prices law memory other (fun reply _ => accepts other reply)) := by
  rintro ⟨first, second⟩
  have solves : ∀ board, board = input ∨ board = other →
      Guarantees prices law memory board (fun reply _ => accepts board reply) := by
    rintro board (rfl | rfl)
    · exact first
    · exact second
  obtain ⟨trace, output, submitted⟩ := first.some_submission
  obtain ⟨_, _, replay⟩ := submitted.supports_reply (answerSites := answerSites) solves
  obtain ⟨replayed, _, accepted, same⟩ := replay other (Or.inr rfl) (fun site _ => agrees site)
    (fun site _ => agrees site)
  exact disjoint output replayed (first.2 trace output submitted) accepted same

/-- If a mark can be arbitrarily far away, an exit convention reporting whether
the board is blank cannot be guaranteed by a finite submission on an empty board. -/
theorem no_unbounded_blank_test (glyph : Glyph limits) :
    ¬ (∀ board : Board limits,
      ((∀ site, board.ink site = none) ∨
        ∃ mark, ∀ site, board.ink site = if site = mark then some glyph else none) →
      Guarantees prices law memory board
        (fun reply _ => relativeExit board reply = (0, 0) ↔ ∀ site, board.ink site = none)) := by
  intro solves
  let blank : Board limits := ⟨fun _ => none, (0, 0)⟩
  have blankness : ∀ site, blank.ink site = none := fun _ => rfl
  have guaranteed := solves blank (Or.inl blankness)
  obtain ⟨trace, output, submitted⟩ := guaranteed.some_submission
  obtain ⟨support, _, replay⟩ := submitted.supports_reply (answerSites := []) solves
  let far : Site := (Int.ofNat ((support.map fun site => site.1.natAbs).max?.getD 0 + 1), 0)
  have outside : far ∉ support := by
    intro present
    have bounded := List.le_max?_getD_of_mem (k := 0)
      (List.mem_map_of_mem (f := fun site : Site => site.1.natAbs) present)
    exact Nat.not_succ_le_self _ bounded
  let marked : Board limits := ⟨fun site => if site = far then some glyph else none, (0, 0)⟩
  obtain ⟨replayed, _, accepted, same⟩ := replay marked (Or.inr ⟨far, fun _ => rfl⟩) (by
    intro site sampled
    have different : site ≠ far := fun equal => outside (equal ▸ sampled)
    simp [relativeInk, blank, marked, shift, different]) (by simp)
  have stayed : relativeExit blank output = (0, 0) :=
    (guaranteed.2 trace output submitted).2 blankness
  have stayedOther : relativeExit marked replayed = (0, 0) :=
    (congrArg Prod.fst same).symm.trans stayed
  have absent := accepted.mp stayedOther far
  simp [marked] at absent

end Ink.Control
