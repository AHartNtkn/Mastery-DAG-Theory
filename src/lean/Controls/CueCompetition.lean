import IdealExtension
import InkMachine

/-! Cue competition on an unbounded strip of As followed by one or more Bs. -/

set_option autoImplicit false

namespace CueCompetition

open Ink SkillModel Contracts Comparison SkillCost

/-- Two glyphs and a four-site lookahead. -/
def limits : Limits := ⟨2, 4, 2, 2⟩

/-- Unit prices except for five ticks per rival per visit. -/
def price : Weights := ⟨1, 1, 1, 1, 5, by decide⟩

/-- Counts of As and of Bs beyond the first B. -/
abbrev Input := Nat × Nat

/-- Strip programs. -/
abbrev Program := Code limits

/-- Mastery of strip programs. -/
abbrev State := MasteryState Program

/-- Both checkpoints use the same cue. -/
abbrev Course := Curriculum Program Unit

private def glyphA : Glyph limits := ⟨0, by decide⟩
private def glyphB : Glyph limits := ⟨1, by decide⟩

/-- Mount the strip at the origin with the cursor in the specified column. -/
def board (word : Input) (column : Nat) : Board limits where
  ink site :=
    if 0 ≤ site.1 ∧ site.2 = 0 ∧ site.1.toNat ≤ word.1 + word.2 then
      some (if site.1.toNat < word.1 then glyphA else glyphB)
    else none
  pos := (column, 0)

private def east : UnitStep := ⟨(1, 0), by decide⟩
private def here : Offset limits := ⟨(0, 0), by decide⟩
private def guardA : Sensor limits := .isGlyph here glyphA

/-- Move one site east without testing the word. -/
def eastMove : Program := .move east .stop

/-- Walk east while the cursor sees A. -/
def general : Program := .sweep guardA eastMove .stop

private def scanTrace : Nat → Trace Program
  | 0 => [test guardA eastMove]
  | count + 1 => test guardA eastMove :: (inside guardA eastMove [walk] ++
      resumeAt guardA eastMove :: scanTrace count)

private def ahead (distance : Fin 5) : Offset limits := ⟨((distance.val : Int), 0), by
  simp [limits]
  omega⟩

private def stride : Nat → Program
  | 0 => general
  | count + 1 => .move east (stride count)

/-- Check the last site of a proposed stride before skipping to the ordinary sweep. -/
def shortcut (distance : Fin 5) : Program :=
  .require (.isGlyph (ahead distance) glyphA) (stride (distance.val + 1))

private theorem advance (word : Input) (column : Nat) :
    {board word column with pos := shift (board word column).pos east.val} = board word (column + 1) := by
  simp [board, shift, east]

private theorem sees_A (word : Input) (column : Nat) :
    sees (board word column) guardA = true ↔ column < word.1 := by
  have different : glyphB ≠ glyphA := by decide
  simp [guardA, sees, sample, board, shift, here, different]
  omega

private theorem sweep_eval (word : Input) (count column : Nat) (remaining : word.1 - column = count) :
    eval (count + 2) general (board word column) =
      some ((board word (max column word.1), true), scanTrace count) := by
  induction count generalizing column with
  | zero =>
    have endRun : ¬ sees (board word column) guardA = true := by rw [sees_A]; omega
    rw [show max column word.1 = column by omega]
    simp [general, eval, endRun, scanTrace]
  | succ count earlier =>
    have visible := (sees_A word column).mpr (by omega)
    have child := earlier (column + 1) (by omega)
    rw [show max (column + 1) word.1 = max column word.1 by omega] at child
    change eval (count + 2 + 1) (.sweep guardA eastMove .stop) _ = _
    rw [eval, ite_eq_left visible]
    have moved : eval (count + 2) eastMove (board word column) =
        some ((board word (column + 1), true), [walk]) := by
      simp [eastMove, eval, advance]
    unfold general at child
    simp only [moved, bind, Option.bind, pure, child, scanTrace, ↓reduceIte]

private theorem run_stride (word : Input) (count column : Nat) :
    ∃ fuel, eval fuel (stride count) (board word column) =
      some ((board word (max (column + count) word.1), true),
        List.replicate count walk ++ scanTrace (word.1 - (column + count))) := by
  induction count generalizing column with
  | zero => exact ⟨_, by simpa [stride] using sweep_eval word _ column rfl⟩
  | succ count earlier =>
    obtain ⟨fuel, bound⟩ := earlier (column + 1)
    rw [show column + 1 + count = column + count.succ by omega] at bound
    exact ⟨fuel + 1, by simp [stride, eval, advance, bound, List.replicate_succ]⟩

private theorem lookahead (word : Input) (distance : Fin 5) (column : Nat) :
    sample (board word column) (ahead distance) = some glyphA ↔ column + distance.val < word.1 := by
  have different : glyphB ≠ glyphA := by decide
  simp [sample, board, shift, ahead, different]
  omega

private theorem run_general_at (word : Input) (column : Nat) :
    fire (machine limits) general (board word column) =
      some ((board word (max column word.1), true), scanTrace (word.1 - column)) := by
  apply (fire_iff _ (lawful limits) _ _ _ _).mpr
  exact ⟨_, sweep_eval word _ column rfl⟩

private theorem run_general (word : Input) :
    fire (machine limits) general (board word 0) = some ((board word word.1, true), scanTrace word.1) := by
  simpa using run_general_at word 0

private theorem hit (word : Input) (distance : Fin 5) (bound : distance.val < word.1) :
    fire (machine limits) (shortcut distance) (board word 0) =
      some ((board word word.1, true), probe (.isGlyph (ahead distance) glyphA) ::
        (List.replicate (distance.val + 1) walk ++ scanTrace (word.1 - (distance.val + 1)))) := by
  apply (fire_iff _ (lawful limits) _ _ _ _).mpr
  obtain ⟨fuel, run⟩ := run_stride word (distance.val + 1) 0
  rw [Nat.zero_add, Nat.max_eq_right bound] at run
  exact ⟨fuel + 1, by simp [shortcut, eval, sees, lookahead, bound, run]⟩

private theorem miss_at (word : Input) (distance : Fin 5) (column : Nat)
    (bound : word.1 ≤ column + distance.val) :
    fire (machine limits) (shortcut distance) (board word column) =
      some ((board word column, false), [probe (.isGlyph (ahead distance) glyphA)]) := by
  apply (fire_iff _ (lawful limits) _ _ _ _).mpr
  exact ⟨1, by simp [shortcut, eval, sees, lookahead, Nat.not_lt.mpr bound]⟩

private theorem miss (word : Input) (distance : Fin 5) (bound : word.1 ≤ distance.val) :
    fire (machine limits) (shortcut distance) (board word 0) =
      some ((board word 0, false), [probe (.isGlyph (ahead distance) glyphA)]) := by
  exact miss_at word distance 0 (by simpa using bound)

private theorem scan_ticks (count : Nat) :
    ((scanTrace count).map Moment.ticks).sum = 4 * count + 2 := by
  induction count with
  | zero => rfl
  | succ count earlier =>
    simp [scanTrace, inside, suspend, test, walk, resumeAt] at earlier ⊢
    omega

private theorem same_support (word other : Input) (width : word.1 + word.2 = other.1 + other.2)
    (site : Site) :
    ((board word 0).ink site).isSome = ((board other 0).ink site).isSome := by
  simp only [board, width]
  split <;> rfl

private def pairGuard : Program :=
  .require (.isGlyph here glyphA) (.require (.isGlyph (ahead 1) glyphA) eastMove)

/-- Equal occupancy can give different commitments after two glyph tests. -/
theorem two_probes :
    (∀ site, ((board (2, 0) 0).ink site).isSome = ((board (1, 1) 0).ink site).isSome) ∧
    fire (machine limits) pairGuard (board (2, 0) 0) =
      some ((board (2, 0) 1, true), [probe (.isGlyph here glyphA), probe (.isGlyph (ahead 1) glyphA), walk]) ∧
    fire (machine limits) pairGuard (board (1, 1) 0) =
      some ((board (1, 1) 0, false), [probe (.isGlyph here glyphA), probe (.isGlyph (ahead 1) glyphA)]) := by
  exact ⟨same_support _ _ rfl, (fire_iff _ (lawful limits) _ _ _ _).mpr ⟨4, rfl⟩,
    (fire_iff _ (lawful limits) _ _ _ _).mpr ⟨4, rfl⟩⟩

/-- Find the site of the first B. -/
def task : Task Input Site :=
  ⟨⟨(0, 0)⟩, fun word answer => answer = ((word.1 : Int), 0), fun _ => ⟨_, rfl⟩⟩

/-- Read only the resulting cursor position. -/
def port : Port task (Board limits) (Board limits) := ⟨fun word => board word 0, Board.pos⟩

/-- The labels of the two checkpoints on the strip task. -/
inductive Checkpoint where
  | first
  | second

/-- Both checkpoints test the same word problem. -/
def tasks (_ : Checkpoint) := task

/-- Both checkpoints use the same strip. -/
def ports (checkpoint : Checkpoint) : Port (tasks checkpoint) (Board limits) (Board limits) := port

private def cue (_ : Checkpoint) : Unit := ()
private def start (_ : Unit) : State := fun _ => False

/-- Compile from empty mastery at both checkpoints. -/
noncomputable def candidate (course : Course) := toPortCandidate (machine limits) price course cue ports start

/-- Checked operations exposed to the comparison judge. -/
noncomputable abbrev ops (course : Course) := compile (candidate course)

private theorem distinct : Function.Injective shortcut := by
  intro first second same
  simp [shortcut, ahead] at same
  omega

private def lessons (distances : List (Fin 5)) (unique : distances.Nodup) (junk : Bool) : Course where
  vertices := general :: distances.map shortcut ++ (if junk then [eastMove] else [])
  nodup := by
    have mapped : (distances.map shortcut).Nodup :=
      List.Pairwise.map _ (fun _ _ different same => different (distinct same)) unique
    cases junk <;> simp [List.nodup_append, mapped]
    all_goals simp [general, eastMove, shortcut]
  before prior target := prior = general ∧ ∃ distance ∈ distances, target = shortcut distance
  ends := by
    rintro _ _ ⟨rfl, distance, member, rfl⟩
    exact ⟨List.mem_append_left _ List.mem_cons_self,
      List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_map_of_mem member))⟩
  irrefl := by simp [general, shortcut]
  trans _ _ _ first second := ⟨first.1, second.2⟩
  indexed _ program := program = general ∨ ∃ distance ∈ distances, program = shortcut distance
  indexed_mem := by
    rintro _ _ (rfl | ⟨distance, member, rfl⟩)
    · exact List.mem_append_left _ List.mem_cons_self
    · exact List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_map_of_mem member))

/-- Only the ordinary sweep. -/
def base := lessons [] (by decide) false

/-- One five-site shortcut after the ordinary sweep. -/
def quick := lessons [4] (by decide) false

/-- A second shortcut saves only one tick on a hit. -/
def extra := lessons [4, 0] (by decide) false

/-- Three shortcuts, with or without an independent unindexed movement lesson. -/
def crowded (junk : Bool) := lessons [4, 0, 1] (by decide) junk

/-- The early checkpoint after learning only the sweep. -/
def halfway : State := gain (start ()) general

/-- The independent lesson costs one tick and has no binding or load. -/
theorem junk_cost (state : State) :
    study (machine limits) price state eastMove = ⟨1, 0, 0⟩ := by
  rfl

/-- Rival counts include the selected entry but exclude the independent lesson. -/
theorem sizes :
    rivalCount base () (full base.toMasteryDAG) = 1 ∧ rivalCount quick () halfway = 1 ∧
    rivalCount quick () (full quick.toMasteryDAG) = 2 ∧
    rivalCount extra () (full extra.toMasteryDAG) = 3 ∧
    ∀ junk, rivalCount (crowded junk) () (full (crowded junk).toMasteryDAG) = 4 := by
  simp [rivalCount, rivals, base, quick, extra, crowded, full, lessons, halfway,
    gain, start, general, eastMove, shortcut]

private def ticks (trace : Trace Program) := (trace.map Moment.ticks).sum
private def slots (trace : Trace Program) :=
  trace.foldr (fun moment peak => max (price.slot * moment.shared) peak) 0

private theorem scan_cost (count : Nat) :
    slots (scanTrace count) = 1 ∧ ((scanTrace count).map Moment.marks).sum = 0 := by
  induction count with
  | zero => exact ⟨rfl, rfl⟩
  | succ count earlier =>
    simp [slots, scanTrace, inside, suspend, test, walk, resumeAt, price] at earlier ⊢
    omega

/-- Assessment with one live slot and no marks or study. -/
def bill (time : Nat) : SkillCost := ⟨0, 0, time, 1, 0⟩

/-- Time for trying the five-site shortcut before the ordinary sweep. -/
def fastTime (word : Input) :=
  if 4 < word.1 then 4 * word.1 + 2 - 8 else 4 * word.1 + 2 + 12

private theorem plain_call {course : Course} {state : State} {checkpoint : Checkpoint}
    (licensed : Licensed course () state [[general]]) (word : Input) :
    (ops course).call state checkpoint [[general]] word =
      some (bill (4 * word.1 + 2 + 5 * (rivalCount course () state - 1))) := by
  have played : play (machine limits) [[general]] (board word 0) =
      some (board word word.1, scanTrace word.1, [general]) := by
    simp [play, attempt, run_general]
  apply (exact_toPortCandidate_call (machine limits) price course cue ports start).mpr
  refine ⟨licensed, _, _, _, played, rfl, ?_⟩
  have live := execution_live_eq_slots price licensed played
  change (SkillModel.measure _ price state (scanTrace word.1)).live = slots _ at live
  simp [assessCost, bill, cue, live, scan_ticks, (scan_cost _).1, (scan_cost _).2]
  simp [price]

/-- Compared with the sweep alone, this method saves eight ticks on a hit and adds twelve on a miss. -/
theorem fast_call {checkpoint : Checkpoint} (word : Input) :
    (ops quick).call (full quick.toMasteryDAG) checkpoint [[shortcut 4, general]] word =
      some (bill (fastTime word)) := by
  have licensed : Licensed quick () (full quick.toMasteryDAG) [[shortcut 4, general]] :=
    ⟨(ideal_closed _).full, by simp [Available, full, quick, lessons]⟩
  apply (exact_toPortCandidate_call (machine limits) price quick cue ports start).mpr
  have checked (trace : Trace Program) (visits : List Program)
      (played : play (machine limits) [[shortcut 4, general]] (board word 0) =
        some (board word word.1, trace, visits))
      (time : ticks trace + 5 * visits.length = fastTime word)
      (live : slots trace = 1) (marks : (trace.map Moment.marks).sum = 0) :
      bill (fastTime word) = assessCost (machine limits) price quick () (full quick.toMasteryDAG) trace visits := by
    have load := (execution_live_eq_slots price licensed played).trans live
    change (SkillModel.measure _ price (full quick.toMasteryDAG) trace).live = 1 at load
    simp [assessCost, bill, load, marks, sizes.2.2.1, ← time, ticks]
    simp [price]
  obtain ⟨live, marks⟩ := scan_cost word.1
  by_cases long : 4 < word.1
  · have played := hit word 4 long
    refine ⟨licensed, board word word.1, probe (.isGlyph (ahead 4) glyphA) ::
      (List.replicate 5 walk ++ scanTrace (word.1 - 5)), [shortcut 4], ?_, rfl, ?_⟩
    · simp [ports, port, play, attempt, played, show (4 : Fin 5).val = 4 from rfl]
    · apply checked _ _ (by simp [play, attempt, played, show (4 : Fin 5).val = 4 from rfl])
      · simp [ticks, probe, walk, scan_ticks, fastTime, long]
        omega
      · have tail := (scan_cost (word.1 - 5)).1
        simp [slots, probe, walk, price, List.replicate_succ] at tail ⊢
        omega
      · simp [probe, walk, (scan_cost _).2]
  · have played := miss word 4 (by omega)
    refine ⟨licensed, board word word.1, probe (.isGlyph (ahead 4) glyphA) ::
      scanTrace word.1, [shortcut 4, general], ?_, rfl, ?_⟩
    · simp [ports, port, play, attempt, played, run_general]
    · apply checked _ _ (by simp [play, attempt, played, run_general])
      · simp [ticks, probe, scan_ticks, fastTime, long]
        omega
      · simp [slots, probe, price] at live ⊢
        omega
      · simp [probe, marks]

-- Only the first queue can save time relative to the sweep. Further work is nonnegative.
private def StartsFast (method : Method Program) :=
  method.head?.bind List.head? = some (shortcut 4)

private def Saving (word : Input) (work visits : Nat) (head : Option Program) (state : State) :=
  (4 * word.1 + 2 + (if visits = 1 then 0 else 2) ≤ work ∧ (visits = 1 → head = some general)) ∨
  ∃ distance : Fin 5, state (shortcut distance) ∧ head ≠ some general ∧ distance.val < word.1 ∧
    4 * word.1 + 2 ≤ work + 3 * distance.val + 1 ∧
    (visits = 1 → head = some (shortcut distance))

private theorem queue_bound {state : State} {queue : List Program} {word : Input}
    {output trace visits}
    (choices : ∀ program ∈ queue, state program ∧
      (program = general ∨ ∃ distance, program = shortcut distance))
    (ran : attempt (machine limits) queue (board word 0) = some (output, trace, visits)) :
    (∃ moment ∈ trace, 1 ≤ moment.shared) ∧ 1 ≤ visits.length ∧
      Saving word (ticks trace) visits.length queue.head? state := by
  induction queue generalizing trace visits with
  | nil => cases ran
  | cons program rest earlier =>
    obtain ⟨known, rfl | ⟨distance, rfl⟩⟩ := choices program List.mem_cons_self
    · simp [attempt, run_general] at ran
      obtain ⟨_, rfl, rfl⟩ := ran
      refine ⟨⟨test guardA eastMove, ?_, Nat.le_refl _⟩, Nat.le_refl _,
        Or.inl ⟨by simp [ticks, scan_ticks], fun _ => rfl⟩⟩
      cases word.1 <;> simp [scanTrace]
    · by_cases short : distance.val < word.1
      · simp [attempt, hit word distance short] at ran
        obtain ⟨_, rfl, rfl⟩ := ran
        refine ⟨⟨_, List.mem_cons_self, Nat.le_refl _⟩, Nat.le_refl _,
          Or.inr ⟨distance, known, by simp [shortcut, general], short, ?_, fun _ => rfl⟩⟩
        simp [ticks, probe, walk, List.sum_append, scan_ticks]
        omega
      · rw [attempt, miss word distance (by omega)] at ran
        cases tail : attempt (machine limits) rest (board word 0) with
        | none => simp [tail] at ran
        | some result =>
          obtain ⟨finish, events, tried⟩ := result
          simp [tail] at ran
          obtain ⟨rfl, rfl, rfl⟩ := ran
          obtain ⟨_, positive, fallback⟩ :=
            earlier (fun item member => choices item (List.mem_cons_of_mem _ member)) tail
          refine ⟨⟨_, List.mem_cons_self, Nat.le_refl _⟩, by simp, ?_⟩
          change Saving word (2 + ticks events) (tried.length + 1) _ _
          rcases fallback with ⟨slow, _⟩ | ⟨index, learned, _, short, slow, _⟩
          · exact Or.inl ⟨by split <;> omega, by omega⟩
          · exact Or.inr ⟨index, learned, by simp [shortcut, general], short, by omega, by omega⟩

variable {distances : List (Fin 5)} {unique : distances.Nodup} {junk : Bool}
  {state : State} {checkpoint : Checkpoint} {method : Method Program} {word : Input} {charge : SkillCost}

private theorem call_bound
    (called : (ops (lessons distances unique junk)).call state checkpoint method word = some charge) :
    Licensed (lessons distances unique junk) () state method ∧ 1 ≤ charge.live ∧
    ∃ work visits : Nat, 1 ≤ visits ∧
      work + 5 * (rivalCount (lessons distances unique junk) () state - 1) * visits ≤ charge.time ∧
      Saving word work visits (method.head?.bind List.head?) state := by
  obtain ⟨licensed, output, trace, visits, played, _, rfl⟩ :=
    (exact_toPortCandidate_call (machine limits) price (lessons distances unique junk) cue ports start).mp called
  refine ⟨licensed, ?_⟩
  cases method with
  | nil => exact (licensed.2.1 rfl).elim
  | cons queue rest =>
    rw [play] at played
    obtain ⟨⟨middle, events, tried⟩, first, next⟩ := Option.bind_eq_some_iff.mp played
    obtain ⟨⟨_, tail, remaining⟩, _, same⟩ := Option.bind_eq_some_iff.mp next
    cases same
    have choices := (licensed.2.2 queue List.mem_cons_self).2
    obtain ⟨⟨moment, member, shared⟩, positive, saving⟩ :=
      queue_bound (word := word) (state := state) (fun program inside => by
        obtain ⟨known, indexed⟩ := choices program inside
        exact ⟨known, indexed.imp_right fun ⟨distance, _, equal⟩ => ⟨distance, equal⟩⟩) first
    refine ⟨?_, ticks events, tried.length, positive, ?_, saving⟩
    · have bound := (live_le_iff (machine limits) price state (events ++ tail) _).mp
        (Nat.le_refl _) moment (List.mem_append_left _ member)
      exact Nat.le_trans (Nat.le_trans (by simpa [price] using shared :
        1 ≤ price.slot * moment.shared) (Nat.le_add_right _ _)) bound
    · simp only [assessCost, cue, price, Nat.one_mul, ticks, List.map_append, List.sum_append,
        List.length_append]
      exact Nat.add_le_add (Nat.le_add_right _ _) (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))

private theorem state_bound
    (called : (ops (lessons distances unique junk)).call state checkpoint method word = some charge) :
    1 ≤ charge.live ∧ 4 * word.1 + 2 + 5 * (rivalCount (lessons distances unique junk) ()
      state - 1) ≤
      charge.time + (if word.1 = 0 ∨ distances = [] then 0 else 13) := by
  obtain ⟨licensed, live, work, visits, positive, bound, saving⟩ := call_bound called
  refine ⟨live, ?_⟩
  have tax := Nat.mul_le_mul_left
    (5 * (rivalCount (lessons distances unique junk) () state - 1))
    positive
  rw [Nat.mul_one] at tax
  rcases saving with ⟨slow, _⟩ | ⟨distance, member, _, short, slow, _⟩
  · split <;> omega
  · have nonempty : distances ≠ [] := by
      rintro rfl
      have vertex := licensed.1.1 _ member
      cases junk <;> simp [lessons, general, shortcut, eastMove] at vertex
    simp only [nonempty, or_false]
    split <;> omega

private def trim (source : State) : State :=
  fun program => source program ∧ program ∈ quick.vertices

open Classical in
private noncomputable def selectMethod (_ : Checkpoint) (source : Method Program) : Method Program :=
  if StartsFast source then [[shortcut 4, general]] else [[general]]

private theorem head_known (licensed : Licensed extra () state method) :
    state general ∧
    (StartsFast method → state (shortcut 4)) ∧
    (method.head?.bind List.head? = some general ∨ StartsFast method ∨ state (shortcut 0)) := by
  cases method with
  | nil => exact (licensed.2.1 rfl).elim
  | cons queue rest =>
    obtain ⟨nonempty, offered⟩ := licensed.2.2 queue List.mem_cons_self
    cases queue with
    | nil => exact (nonempty rfl).elim
    | cons first tail =>
      obtain ⟨known, indexed⟩ := offered first List.mem_cons_self
      have fast (starts : StartsFast ((first :: tail) :: rest)) : state (shortcut 4) :=
        (show first = shortcut 4 from Option.some.inj starts) ▸ known
      rcases indexed with rfl | ⟨distance, member, rfl⟩
      · exact ⟨known, fast, Or.inl rfl⟩
      · refine ⟨licensed.1.2 _ _ ⟨rfl, distance, member, rfl⟩ known, fast, Or.inr ?_⟩
        simp at member
        rcases member with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr known

private theorem shortcut_choice (ideal : Ideal extra.toMasteryDAG state)
    {distance : Fin 5} (known : state (shortcut distance)) :
    distance.val = 4 ∧ state (shortcut 4) ∨ distance.val = 0 ∧ state (shortcut 0) := by
  have member := ideal.1 _ known
  simp [extra, lessons, show shortcut distance ≠ general by simp [shortcut, general]] at member
  rcases member with same | same
  · have equal := distinct same
    subst distance
    exact Or.inl ⟨rfl, known⟩
  · have equal := distinct same
    subst distance
    exact Or.inr ⟨rfl, known⟩

private theorem trim_call (called : (ops extra).call state checkpoint method word = some charge) :
    ∃ target, (ops quick).call (trim state) checkpoint (selectMethod checkpoint method) word = some target ∧
      SkillCost.le target charge := by
  classical
  obtain ⟨licensed, live, work, visits, positive, bound, saving⟩ :=
    call_bound (distances := [4, 0]) (unique := by decide) (junk := false) called
  obtain ⟨sweep, fast, head⟩ := head_known licensed
  change work + 5 * (rivalCount extra () state - 1) * visits ≤ charge.time at bound
  have count : rivalCount extra () state =
      1 + (if state (shortcut 4) then 1 else 0) + (if state (shortcut 0) then 1 else 0) := by
    by_cases far : state (shortcut 4) <;> by_cases near : state (shortcut 0) <;>
      simp [rivalCount, rivals, extra, lessons, sweep, far, near]
  rw [count] at bound
  have completed (far : state (shortcut 4)) : trim state = full quick.toMasteryDAG := by
    funext program
    apply propext
    simp only [trim, full, and_iff_right_iff_imp]
    intro member
    simp [quick, lessons] at member
    rcases member with rfl | rfl <;> assumption
  unfold selectMethod
  split
  · rename_i starts
    have far := fast starts
    rw [completed far]
    refine ⟨_, fast_call word, Nat.zero_le _, Nat.zero_le _, ?_, live, Nat.zero_le _⟩
    change fastTime word ≤ _
    unfold fastTime
    simp only [far, ↓reduceIte] at bound
    unfold StartsFast at starts
    rcases saving with ⟨slow, first⟩ | ⟨distance, learned, _, short, slow, first⟩
    · have many : visits ≠ 1 := fun one => by cases starts.symm.trans (first one)
      simp only [many, ↓reduceIte] at slow
      split at bound <;> split <;> omega
    · have single : visits = 1 → distance.val = 4 := by
        intro one
        rw [distinct (Option.some.inj ((first one).symm.trans starts))]
        rfl
      rcases shortcut_choice licensed.1 learned with ⟨_, _⟩ | ⟨_, near⟩
      · split at bound <;> split <;> omega
      · simp only [near, ↓reduceIte] at bound
        split <;> omega
  · rename_i slowHead
    have normal : Licensed quick () (trim state) [[general]] := by
      refine ⟨⟨fun _ known => known.2, ?_⟩, ?_⟩
      · rintro _ _ ⟨rfl, _⟩ _
        exact ⟨sweep, List.mem_cons_self⟩
      · simp [Available, trim, quick, lessons, sweep]
    refine ⟨_, plain_call normal word, Nat.zero_le _, Nat.zero_le _, ?_, live, Nat.zero_le _⟩
    change 4 * word.1 + 2 + 5 * (rivalCount quick () (trim state) - 1) ≤ _
    have trimmed : rivalCount quick () (trim state) = 1 + (if state (shortcut 4) then 1 else 0) := by
      by_cases far : state (shortcut 4) <;> simp [rivalCount, rivals, trim, quick, lessons, sweep, far]
    rw [trimmed]
    rcases saving with ⟨slow, _⟩ | ⟨distance, learned, notGeneral, short, slow, first⟩
    · split at bound <;> split at bound <;> simp_all only [↓reduceIte] <;> omega
    · have near := (head.resolve_left notGeneral).resolve_left slowHead
      simp only [near, ↓reduceIte] at bound
      rcases shortcut_choice licensed.1 learned with ⟨four, far⟩ | ⟨zero, _⟩
      · have many : visits ≠ 1 := by
          intro one
          apply slowHead
          rw [show distance = 4 from Fin.ext four] at first
          exact first one
        simp only [far, ↓reduceIte] at bound ⊢
        omega
      · split at bound <;> simp_all only [↓reduceIte] <;> omega

private theorem fresh_sweep
    (ideal : Ideal (lessons distances unique junk).toMasteryDAG state) (fresh : ¬ state general) :
    study (machine limits) price state general = ⟨5, 2, 0⟩ := by
  have none : ¬ easy (machine limits) state general := by
    rintro ⟨program, known, moment, member, direct⟩
    rcases List.mem_append.mp (ideal.1 _ known) with primary | other
    · rcases List.mem_cons.mp primary with rfl | shortcutMem
      · exact fresh known
      obtain ⟨distance, index, rfl⟩ := List.mem_map.mp shortcutMem
      exact fresh (ideal.2 _ _ ⟨rfl, distance, index, rfl⟩ known)
    · cases junk <;> simp at other
      subst program
      have equal : moment = walk := List.mem_singleton.mp member
      subst moment
      cases direct
  simp only [general, eastMove, machine] at none
  simp [study, SkillModel.measure, machine, momentLive, momentWork, general, eastMove, outline,
    inside, suspend, test, resumeAt, walk, price, cold, demand, descriptionSize, none, List.eraseDups,
    List.eraseDupsBy, List.eraseDupsBy.loop]

private theorem fresh_four (ideal : Ideal extra.toMasteryDAG state) (sweep : state general)
    (fresh : ¬ state (shortcut 4)) : study (machine limits) price state (shortcut 4) = ⟨12, 2, 0⟩ := by
  have known : easy (machine limits) state general :=
    ⟨general, sweep, test guardA eastMove, List.mem_cons_self, rfl⟩
  have none : ¬ easy (machine limits) state (.require (.isGlyph (ahead 4) glyphA) .stop) := by
    rintro ⟨program, learned, moment, member, direct⟩
    have source := ideal.1 _ learned
    simp [extra, lessons] at source
    rcases source with rfl | rfl | rfl
    · simp [machine, general, eastMove, outline, inside, suspend] at member
      grind [test, walk, resumeAt]
    · exact fresh learned
    · simp [machine, shortcut, stride, general, eastMove, outline, inside, suspend] at member
      rcases member with rfl | rfl | rfl | rfl | rfl <;>
        simp [test, walk, resumeAt, probe, ahead] at direct
      omega
  simp only [general, eastMove, machine] at known none
  simp [study, SkillModel.measure, machine, momentLive, momentWork, shortcut, stride, general, eastMove,
    outline, inside, suspend, test, resumeAt, probe, walk, price, cold, demand, descriptionSize, none, known,
    List.eraseDups, List.eraseDupsBy, List.eraseDupsBy.loop]

/-- The sweep has one unfamiliar binding and one shared slot at entry. -/
theorem general_study : study (machine limits) price (start ()) general = ⟨5, 2, 0⟩ := by
  simp [study, SkillModel.measure, momentWork, momentLive, machine, price, general, eastMove,
    outline, test, inside, suspend, walk, resumeAt, cold, demand, descriptionSize, easy, start,
    List.eraseDups, List.eraseDupsBy, List.eraseDupsBy.loop]

/-- The shortcut adds a probe and five movements to an already familiar sweep. -/
theorem shortcut_study : study (machine limits) price halfway (shortcut 4) = ⟨12, 2, 0⟩ := by
  simp [study, SkillModel.measure, momentWork, momentLive, machine, price, shortcut, stride,
    general, eastMove, outline, test, inside, suspend,
    walk, resumeAt, probe, cold, demand, descriptionSize, easy, halfway, gain, start,
    List.eraseDups, List.eraseDupsBy, List.eraseDupsBy.loop]

private theorem halfway_ideal : Ideal quick.toMasteryDAG halfway := by
  exact ⟨by simp [halfway, gain, start, quick, lessons], fun _ _ prior _ => Or.inr prior.1⟩

private theorem firstLesson :
    (ops quick).learn (start ()) general = some (halfway, ⟨5, 2, 0, 0, 0⟩) := by
  apply (exact_toPortCandidate_learn (machine limits) price quick cue ports start).mpr
  refine ⟨_, ⟨by simp [Ideal, start], ⟨List.mem_cons_self, id, ?_⟩, rfl, rfl⟩, ?_⟩
  · rintro _ ⟨_, _, _, same⟩
    cases same
  · rw [general_study]
    rfl

private theorem secondLesson :
    (ops quick).learn halfway (shortcut 4) = some (full quick.toMasteryDAG, ⟨12, 2, 0, 0, 0⟩) := by
  apply (exact_toPortCandidate_learn (machine limits) price quick cue ports start).mpr
  refine ⟨_, ⟨halfway_ideal, ⟨List.mem_cons_of_mem _ List.mem_cons_self, ?_, ?_⟩, ?_, rfl⟩, ?_⟩
  · simp [halfway, gain, start, general, shortcut]
  · exact fun _ prior => Or.inr prior.1
  · funext program
    simp [full, halfway, gain, start, quick, lessons]
  · rw [shortcut_study]
    rfl

private theorem quick_ready {Continuation : Type} {cap : Nat} (enough : 2 ≤ cap)
    (demand : Demand Checkpoint Continuation) (plan : Prescription Program (fun _ => Method Program) demand) :
    Ready orderedCost peakBound (ops quick) () cap demand plan := by
  apply (ready_iff_front_fits (machine limits) price quick cue ports start () (by simp [Ideal, start])
    cap demand plan).mpr
  intro program state _ _ front
  rcases (show program = general ∨ program = shortcut 4 by
      simpa [quick, lessons] using front.1) with rfl | rfl
  · have fits : Fits (machine limits) price (start ()) general cap := by
      rw [Fits, general_study]
      exact enough
    exact Nat.le_trans (measure_antitone (machine limits) price
      (earlier := start ()) (later := state) (fun _ known => known.elim) _).2 fits
  · have grows : ∀ program, halfway program → state program := by
      rintro program (known | rfl)
      · cases known
      · exact front.2.2 general ⟨rfl, 4, List.mem_cons_self, rfl⟩
    have fits : Fits (machine limits) price halfway (shortcut 4) cap := by
      rw [Fits, shortcut_study]
      exact enough
    exact Nat.le_trans (measure_antitone (machine limits) price grows _).2 fits

/-- Two checkpoints on the same task. -/
def sequenceTest : Demand Checkpoint Unit :=
  .node (· = .first) ⟨.first, rfl⟩ (fun _ _ _ => True) (fun _ _ _ _ => .terminal .second)

/-- Test the sweep immediately and add the shortcut before the second checkpoint. -/
def sequencePlan : Prescription Program (fun _ => Method Program) sequenceTest :=
  ([general], fun _ _ => [[general]], fun _ _ _ _ =>
    ([shortcut 4], fun _ _ => [[shortcut 4, general]], fun _ _ _ impossible => impossible.elim))

/-- Bound cumulative study and time separately after each input in the public history. -/
def deadline : Limit SkillCost (fun _ => Input) sequenceTest :=
  fun _ log charge => match log with
    | [⟨.first, first⟩] => charge.investment ≤ 5 ∧ charge.time ≤ 4 * first.1 + 2
    | [⟨.first, first⟩, ⟨.second, last⟩] =>
      charge.investment ≤ 17 ∧ charge.time ≤ 4 * first.1 + 2 + fastTime last
    | _ => False

/-- Both deadlines are downward closed for the populated cohort. -/
theorem sequence_admitted : Admitted orderedCost (fun _ : Unit => True) sequenceTest deadline := by
  refine ⟨⟨(), trivial⟩, ?_⟩
  intro position history charge smaller bound met
  unfold deadline at *
  split at met <;> try contradiction
  all_goals exact ⟨Nat.le_trans bound.1 met.1, Nat.le_trans bound.2.2.1 met.2⟩

/-- Every prescribed lesson fits at every reachable frontier under cap two. -/
theorem sequence_ready : Ready orderedCost peakBound (ops quick) () 2 sequenceTest sequencePlan := by
  exact quick_ready (Nat.le_refl _) _ _

/-- The early sweep pays no competition and the second checkpoint meets the joint budget. -/
theorem sequence_passes : Pass orderedCost peakBound (view := id) (ops quick)
    (fun _ => True) sequenceTest deadline (some 2) := by
  have early (word : Input) :
      (ops quick).call halfway .first [[general]] word = some (bill (4 * word.1 + 2)) := by
    have licensed : Licensed quick () halfway [[general]] :=
      ⟨halfway_ideal, by simp [Available, halfway, gain, quick, lessons]⟩
    simpa [sizes.2.1] using plain_call licensed word
  rintro _ _
  refine ⟨sequencePlan, ?_⟩
  rintro ⟨⟨⟩, _⟩ _
  let initial : SkillCost := ⟨5, 2, 0, 0, 0⟩
  refine ⟨⟨halfway, initial, ?_, ?_⟩, ?_⟩
  · change Study orderedCost (ops quick) [general] (start ()) zero = _
    rw [study_cons, firstLesson]
    rfl
  · rintro _ rfl first
    refine ⟨_, early first, ⟨⟨Nat.le_refl _, ?_⟩, ?_⟩, ?_⟩
    · simp [orderedCost, add, bill, initial]
    · rintro _ same
      cases same
      exact Nat.le_refl _
    · intro branch offered
      let charged := add initial (bill (4 * first.1 + 2))
      let total := add charged ⟨12, 2, 0, 0, 0⟩
      refine ⟨full quick.toMasteryDAG, total, ?_, ?_⟩
      · change Study orderedCost (ops quick) [shortcut 4] halfway charged = _
        rw [study_cons, secondLesson]
        rfl
      · rintro _ rfl last
        refine ⟨_, fast_call last, ⟨⟨Nat.le_refl _, ?_⟩, ?_⟩, fun _ impossible => impossible.elim⟩
        · simp [orderedCost, add, total, charged, initial, bill]
        · rintro _ same
          cases same
          exact Nat.le_refl _
  · rintro _ same
    cases same
    exact sequence_ready

open Classical in
private noncomputable def keepLesson (lesson : Program) : List Program :=
  if lesson ∈ quick.vertices then [lesson] else []

private theorem trim_learn {lesson : Program} {successor : State} {paid current : SkillCost}
    (learned : (ops extra).learn state lesson = some (successor, paid))
    (smaller : SkillCost.le current charge) :
    ∃ total, Study orderedCost (ops quick) (keepLesson lesson) (trim state) current =
      some (trim successor, total) ∧ SkillCost.le total (add charge paid) := by
  classical
  obtain ⟨_, ⟨ideal, front, rfl, rfl⟩, rfl⟩ :=
    (exact_toPortCandidate_learn (machine limits) price extra cue ports start).mp learned
  have after : trim (gain state lesson) =
      if lesson ∈ quick.vertices then gain (trim state) lesson else trim state := by
    funext program
    split <;> simp [trim, gain] <;> grind
  rw [after]
  unfold keepLesson
  split
  · rename_i kept
    have targetIdeal : Ideal quick.toMasteryDAG (trim state) := by
      refine ⟨fun _ known => known.2, ?_⟩
      rintro _ target ⟨rfl, index, member, rfl⟩ known
      exact ⟨ideal.2 _ _ ⟨rfl, index, by simp_all, rfl⟩ known.1, List.mem_cons_self⟩
    have targetFront : Front quick.toMasteryDAG (trim state) lesson := by
      refine ⟨kept, fun known => front.2.1 known.1, ?_⟩
      rintro _ ⟨rfl, index, member, rfl⟩
      exact ⟨front.2.2 _ ⟨rfl, index, by simp_all, rfl⟩, List.mem_cons_self⟩
    have same : study (machine limits) price (trim state) lesson =
        study (machine limits) price state lesson := by
      simp [quick, lessons] at kept
      rcases kept with rfl | rfl
      · exact (fresh_sweep targetIdeal targetFront.2.1).trans (fresh_sweep ideal front.2.1).symm
      · have sweep := front.2.2 general ⟨rfl, 4, by simp, rfl⟩
        have equal : trim state = halfway := by
          funext program
          simp [trim, halfway, quick, lessons, gain, start]
          have fresh := front.2.1
          grind [general, shortcut]
        rw [equal, shortcut_study, fresh_four ideal sweep front.2.1]
    have step : (ops quick).learn (trim state) lesson = some (gain (trim state) lesson,
        studyCharge (study (machine limits) price state lesson)) :=
      (exact_toPortCandidate_learn (machine limits) price quick cue ports start).mpr
        ⟨_, ⟨targetIdeal, targetFront, rfl, rfl⟩, congrArg studyCharge same.symm⟩
    refine ⟨_, ?_, orderedCost.add_le_add smaller (orderedCost.le_refl _)⟩
    rw [study_cons, step]
    rfl
  · exact ⟨current, rfl, orderedCost.le_trans smaller (orderedCost.le_add_left _ _)⟩

private theorem sweep_paid {course : Course} (shape : course = lessons distances unique junk)
    {syllabus : List Program} {after : State} {total : SkillCost}
    (studied : Study orderedCost (ops course) syllabus state charge = some (after, total))
    (fresh : ¬ state general) (known : after general) :
    SkillCost.le ⟨5, 2, 0, 0, 0⟩ total := by
  subst course
  induction syllabus generalizing state charge with
  | nil => cases studied; exact (fresh known).elim
  | cons lesson rest earlier =>
    rw [study_cons] at studied
    obtain ⟨⟨_, _⟩, learned, tail⟩ := Option.bind_eq_some_iff.mp studied
    obtain ⟨_, ⟨ideal, _, rfl, rfl⟩, rfl⟩ :=
      (exact_toPortCandidate_learn (machine limits) price _ cue ports start).mp learned
    by_cases same : general = lesson
    · subst lesson
      rw [fresh_sweep ideal fresh] at tail
      exact orderedCost.le_trans (orderedCost.le_add_right _ _) (study_le _ _ tail)
    · exact earlier (state := gain state lesson) (fun gained => gained.elim fresh same) tail

/-- All inhabited, downward tests with unrestricted checkpoints, branches and optional caps. -/
def allTests {Continuation : Type} (cohort : Unit → Prop) (demand : Demand Checkpoint Continuation)
    (limit : Limit SkillCost (fun _ => Input) demand) (_ : Option Nat) : Prop :=
  Admitted orderedCost cohort demand limit

private theorem minimum_cap {Continuation : Type} {cohort : Unit → Prop}
    {demand : Demand Checkpoint Continuation} {limit : Limit SkillCost (fun _ => Input) demand}
    {cap : Nat} (occupied : ∃ entry, cohort entry)
    (passing : Pass orderedCost peakBound (view := id) (ops extra) cohort demand limit (some cap)) :
    2 ≤ cap := by
  obtain ⟨⟨⟩, member⟩ := occupied
  obtain ⟨plan, works⟩ := passing () ⟨(), member, rfl⟩
  cases demand with
  | node tags live next child =>
    obtain ⟨tag, offered⟩ := live
    obtain ⟨mastered, paid, studied, calls⟩ := (works ⟨(), member⟩ rfl).1
    obtain ⟨cost, called, ⟨_, fits⟩, _⟩ := calls tag offered (0, 0)
    have licensed := ((exact_toPortCandidate_call (machine limits) price extra cue ports start).mp called).1
    have lower := sweep_paid (course := extra) (distances := [4, 0]) (unique := by decide)
      (junk := false) rfl studied (fun impossible => impossible) (head_known licensed).1
    exact peakBound.fits_le (orderedCost.le_trans lower (orderedCost.le_add_left _ _)) (fits cap rfl)

/-- Project away the one-site shortcut and simulate every test at no higher cost. -/
theorem quick_dominates_extra {Continuation : Type} :
    PortDominates orderedCost peakBound (view := id) (candidate quick) (candidate extra)
      (allTests (Continuation := Continuation)) := by
  rintro ⟨cohort, demand, limit, cap⟩ ⟨valid, passing⟩
  refine ⟨valid, ?_⟩
  apply pass_transport_blocks orderedCost peakBound (view := id)
    (sourceOps := ops extra) (targetOps := ops quick) (lessonBlock := keepLesson)
    (relatedStates := fun source target => target = trim source)
    (chargeRel := SkillCost.le) (within := fun _ => True)
    (fun _ => task.inhabited) selectMethod
  · intros; trivial
  · intros; trivial
  · intro position log charge smaller below accepted
    exact ⟨valid.2 position log below accepted.1,
      fun bound equal => peakBound.fits_le below (accepted.2 bound equal)⟩
  · exact orderedCost.add_le_add
  · rintro source _ lesson successor paid charge current rfl learned _ below
    obtain ⟨total, studied, cheaper⟩ := trim_learn learned below
    exact ⟨_, total, studied, rfl, cheaper⟩
  · rintro source _ tag method input paid rfl called _
    exact trim_call called
  · intro entry _
    funext program
    change False = (False ∧ _)
    simp
  · exact orderedCost.le_refl _
  · intro observation occupied plan plays entry member observed cap equal
    have enough := minimum_cap (demand := demand) (limit := limit) (cap := cap)
      valid.1 (equal ▸ passing)
    exact (ready_iff_safeFrom orderedCost peakBound _).mp (quick_ready enough _ _)
  · exact passing

/-- The single sweep pays four ticks per A and two for the terminal test. -/
theorem base_call (word : Input) :
    (ops base).call (full base.toMasteryDAG) checkpoint [[general]] word =
      some (bill (4 * word.1 + 2)) := by
  have licensed : Licensed base () (full base.toMasteryDAG) [[general]] :=
    ⟨(ideal_closed _).full, by simp [Available, full, base, lessons]⟩
  simpa [sizes.1] using plain_call licensed word

private theorem quick_study :
    Study orderedCost (ops quick) [general, shortcut 4] (start ()) zero =
      some (full quick.toMasteryDAG, ⟨17, 2, 0, 0, 0⟩) := by
  rw [study_cons, firstLesson]
  change Study orderedCost (ops quick) [shortcut 4] halfway (add zero ⟨5, 2, 0, 0, 0⟩) = _
  rw [study_cons, secondLesson]
  rfl

variable {Continuation : Type} {cohort : Unit → Prop} {cap : Option Nat}
  {course : Course} {syllabus : List Program} {investment : Nat} {time : Input → Nat}

private theorem terminal_pass
    (studied : Study orderedCost (ops course) syllabus (start ()) zero =
      some (full course.toMasteryDAG, ⟨investment, 2, 0, 0, 0⟩))
    (runs : ∀ input, (ops course).call (full course.toMasteryDAG) .second method input =
      some (bill (time input)))
    (safe : ∀ {bound : Nat}, 2 ≤ bound → ∀ (demand : Demand Checkpoint Continuation) plan,
      Ready orderedCost peakBound (ops course) () bound demand plan)
    {limit : Limit SkillCost (fun _ => Input) (Demand.terminal (Continuation := Continuation) Checkpoint.second)}
    (within : ∀ input, limit .root [⟨.second, input⟩] (add ⟨investment, 2, 0, 0, 0⟩ (bill (time input))) ∧
      ∀ bound, cap = some bound → 2 ≤ bound) :
    Pass orderedCost peakBound (view := id) (ops course) cohort (.terminal .second) limit cap := by
  rintro _ _
  refine ⟨(syllabus, fun _ _ => method, fun _ _ _ impossible => impossible.elim), ?_⟩
  rintro ⟨⟨⟩, _⟩ _
  refine ⟨⟨_, _, studied, ?_⟩, fun bound same => safe ((within (0, 0)).2 bound same) _ _⟩
  rintro _ rfl input
  exact ⟨_, runs input, within input, fun _ impossible => impossible.elim⟩

/-- At full mastery, three extra cue entries cost at least two ticks more than the sweep alone. -/
theorem crowded_slower (junk : Bool)
    (called : (ops (crowded junk)).call (full (crowded junk).toMasteryDAG) checkpoint method word =
      some charge) :
    1 ≤ charge.live ∧ 4 * word.1 + 2 + 2 ≤ charge.time := by
  obtain ⟨live, time⟩ := state_bound (distances := [4, 0, 1]) (unique := by decide)
    (junk := junk) called
  change 4 * word.1 + 2 + 5 * (rivalCount (crowded junk) () (full (crowded junk).toMasteryDAG) - 1)
    ≤ charge.time + _ at time
  rw [sizes.2.2.2.2] at time
  exact ⟨live, by split at time <;> omega⟩

/-- With a leading B and two extra mastered cue entries, every successful call costs at least twelve ticks. -/
theorem extra_full_leading_B (tail : Nat)
    (called : (ops extra).call (full extra.toMasteryDAG) checkpoint method (0, tail) = some charge) :
    12 ≤ charge.time := by
  have time := (state_bound (distances := [4, 0]) (unique := by decide) (junk := false) called).2
  change 2 + 5 * (rivalCount extra () (full extra.toMasteryDAG) - 1) ≤ charge.time at time
  simpa [sizes.2.2.2.1] using time

private theorem gap (other : Course)
    (studied : Study orderedCost (ops course) syllabus (start ()) zero =
      some (full course.toMasteryDAG, ⟨investment, 2, 0, 0, 0⟩))
    (runs : ∀ input, (ops course).call (full course.toMasteryDAG) .second method input =
      some (bill (time input)))
    (safe : ∀ {bound : Nat}, 2 ≤ bound → ∀ (demand : Demand Checkpoint Continuation) plan,
      Ready orderedCost peakBound (ops course) () bound demand plan)
    (witness : Input) (slower : ∀ state method charge,
      (ops other).call state .second method witness = some charge → time witness < charge.time) :
    ¬ PortDominates orderedCost peakBound (view := id) (candidate other) (candidate course)
      (allTests (Continuation := Continuation)) := by
  intro reverse
  let deadline : Limit SkillCost (fun _ => Input) (Demand.terminal (Continuation := Continuation) Checkpoint.second) :=
    fun _ log charge => log = [⟨.second, witness⟩] → charge.time ≤ time witness
  have valid : allTests (fun _ => True) _ deadline (some 2) :=
    ⟨⟨(), trivial⟩, fun _ _ _ _ below passed same => Nat.le_trans below.2.2.1 (passed same)⟩
  have passed : Pass orderedCost peakBound (view := id) (ops course)
      (fun _ => True) _ deadline (some 2) := by
    apply terminal_pass studied runs safe
    intro input
    constructor
    · intro same
      have equal : input = witness :=
        congrArg (fun item : Sigma (fun _ : Checkpoint => Input) => item.2) (List.cons.inj same).1
      simp [add, bill, equal]
    · rintro _ same
      cases same
      exact Nat.le_refl _
  obtain ⟨plan, works⟩ := (reverse ⟨_, _, deadline, some 2⟩ ⟨valid, passed⟩).2 () ⟨(), trivial, rfl⟩
  obtain ⟨state, paid, _, calls⟩ := (works ⟨(), trivial⟩ rfl).1
  obtain ⟨charge, called, accepted, _⟩ := calls .second rfl witness
  exact Nat.not_le_of_lt (slower _ _ _ called)
    (Nat.le_trans (Nat.le_add_left charge.time paid.time) (accepted.1 rfl))

private theorem strict {first second : Course}
    {tests : (Unit → Prop) → (demand : Demand Checkpoint Continuation) →
      Limit SkillCost (fun _ => Input) demand → Option Nat → Prop}
    (forward : PortDominates orderedCost peakBound (view := id) (candidate first) (candidate second) tests)
    (gap : ¬ PortDominates orderedCost peakBound (view := id) (candidate second) (candidate first) tests) :
    PortStrictDominates orderedCost peakBound (view := id) (candidate first) (candidate second) tests := by
  refine ⟨forward, ?_⟩
  apply Classical.byContradiction
  intro noGap
  exact gap fun test passed => Classical.byContradiction fun failed => noGap ⟨test, passed, failed⟩

/-- Five leading As admit the shortcut under a deadline the sweep alone cannot meet. -/
theorem base_does_not_dominate_quick :
    ¬ PortDominates orderedCost peakBound (view := id) (candidate base) (candidate quick)
      (allTests (Continuation := Continuation)) := by
  apply gap (time := fastTime) _ quick_study fast_call quick_ready (5, 0)
  intro state method charge called
  have bound := (state_bound (distances := []) (unique := by decide) (junk := false) called).2
  simp at bound
  change 14 < charge.time
  omega

private theorem lessons_retrieval :
    InheritsRetrieval (fun (_ : Unit) program => program ≠ eastMove)
      (lessons distances unique junk) := by
  intro _ program
  change (program = general ∨ ∃ distance ∈ distances, program = shortcut distance) ↔
    program ∈ general :: distances.map shortcut ++ (if junk then [eastMove] else []) ∧
      program ≠ eastMove
  constructor
  · rintro (rfl | ⟨distance, member, rfl⟩)
    · exact ⟨List.mem_append_left _ List.mem_cons_self, by simp [general, eastMove]⟩
    · exact ⟨List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_map_of_mem member)),
        by simp [shortcut, eastMove]⟩
  · rintro ⟨member, different⟩
    rcases List.mem_append.mp member with primary | independent
    · rcases List.mem_cons.mp primary with rfl | shortcutMem
      · exact Or.inl rfl
      · obtain ⟨distance, index, rfl⟩ := List.mem_map.mp shortcutMem
        exact Or.inr ⟨distance, index, rfl⟩
    · cases junk <;> simp_all

private theorem extend_shortcuts {earlier later : List (Fin 5)}
    {earlierUnique : earlier.Nodup} {laterUnique : later.Nodup}
    (includes : ∀ distance ∈ earlier, distance ∈ later) :
    PortDominates orderedCost peakBound (view := id)
      (candidate (lessons later laterUnique junk))
      (candidate (lessons earlier earlierUnique false))
      (allTests (Continuation := Continuation)) := by
  apply portDominates_of_idealExtension (machine limits) price cue ports start
    (retrievable := fun _ program => program ≠ eastMove)
  · intro program member
    have old : program = general ∨ ∃ distance ∈ earlier, program = shortcut distance := by
      simpa [lessons, List.mem_map, eq_comm] using member
    rcases old with rfl | ⟨distance, previous, rfl⟩
    · exact List.mem_append_left _ List.mem_cons_self
    · exact List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_map_of_mem (includes _ previous)))
  · intro program member prior
    have old : program = general ∨ ∃ distance ∈ earlier, program = shortcut distance := by
      simpa [lessons, List.mem_map, eq_comm] using member
    rcases old with rfl | ⟨distance, previous, rfl⟩
    · simp [lessons, general, shortcut]
    · have added := includes _ previous
      simp only [lessons]
      constructor
      · intro relation
        exact ⟨relation.1, distance, previous, rfl⟩
      · intro relation
        exact ⟨relation.1, distance, added, rfl⟩
  · exact lessons_retrieval
  · exact lessons_retrieval
  · intro entry
    exact ⟨fun _ known => known.elim, fun _ _ _ known => known.elim⟩

/-- The five-site shortcut strictly improves the sweep curriculum over admitted tests. -/
theorem quick_over_base :
    PortStrictDominates orderedCost peakBound (view := id) (candidate quick) (candidate base)
      (allTests (Continuation := Continuation)) := by
  apply strict _ base_does_not_dominate_quick
  exact extend_shortcuts (earlier := []) (later := [4]) (by simp)

/-- Keeping the one-site shortcut preserves every admitted test the smaller curriculum passes. -/
theorem extra_dominates_quick :
    PortDominates orderedCost peakBound (view := id) (candidate extra) (candidate quick)
      (allTests (Continuation := Continuation)) := by
  exact extend_shortcuts (earlier := [4]) (later := [4, 0]) (by simp +contextual)

/-- The three-shortcut curriculum keeps the strict advantage of the five-site shortcut. -/
theorem crowded_over_base (junk : Bool) :
    PortStrictDominates orderedCost peakBound (view := id) (candidate (crowded junk)) (candidate base)
      (allTests (Continuation := Continuation)) := by
  have includes : PortDominates orderedCost peakBound (view := id)
      (candidate (crowded junk)) (candidate quick) (allTests (Continuation := Continuation)) :=
    extend_shortcuts (earlier := [4]) (later := [4, 0, 1]) (by simp +contextual)
  apply strict
  · intro test passed
    exact includes test (quick_over_base.1 test passed)
  · intro reverse
    exact base_does_not_dominate_quick fun test passed => reverse test (includes test passed)

namespace Rival

private def farA : Sensor limits := .isGlyph (ahead 4) glyphA

/-- Advance five columns without intermediate probes. -/
def skip5 : Program := .move east (.move east (.move east (.move east eastMove)))

/-- Sweep over whole blocks of five As and then scan the remainder one site at a time. -/
def twoSweeps : Program := .sweep farA skip5 general

/-- Both loops belong to one indexed lesson. -/
def single : Course where
  vertices := [twoSweeps]
  nodup := by simp
  before _ _ := False
  ends := by simp
  irrefl := by simp
  trans := by simp
  indexed _ program := program = twoSweeps
  indexed_mem := by simp

private theorem sweep_blocks (word : Input) (blocks column tail : Nat)
    (small : tail < 5) (length : word.1 = column + 5 * blocks + tail) :
    ∃ fuel trace, eval fuel twoSweeps (board word column) = some ((board word word.1, true), trace) ∧
      (trace.map Moment.ticks).sum = 8 * blocks + 4 * tail + 4 := by
  have visible (position : Nat) :
      sees (board word position) farA = true ↔ position + 4 < word.1 := by
    simp [sees, farA, lookahead]
    rfl
  induction blocks generalizing column with
  | zero =>
    have ran := sweep_eval word tail column (by omega)
    rw [Nat.max_eq_right (show column ≤ word.1 by omega)] at ran
    have stop : ¬ sees (board word column) farA = true := by rw [visible]; omega
    refine ⟨tail + 3, test farA skip5 :: scanTrace tail, ?_, ?_⟩
    · simp [twoSweeps, eval, stop, ran]
    · simp [test, scan_ticks]
      omega
  | succ blocks earlier =>
    obtain ⟨fuel, trace, ran, ticks⟩ := earlier (column + 5) (by omega)
    have moved : eval 6 skip5 (board word column) =
        some ((board word (column + 5), true), [walk, walk, walk, walk, walk]) := by
      simp [skip5, eastMove, eval, board, shift, east]
      omega
    have body := eval_stable (show 6 ≤ fuel + 6 by omega) moved
    have rest := eval_stable (show fuel ≤ fuel + 6 by omega) ran
    refine ⟨fuel + 6 + 1, test farA skip5 :: (inside farA skip5 [walk, walk, walk, walk, walk] ++
      resumeAt farA skip5 :: trace), ?_, ?_⟩
    · unfold twoSweeps at rest ⊢
      rw [eval, ite_eq_left ((visible column).mpr (by omega))]
      simp only [body, bind, Option.bind, pure, ↓reduceIte, rest]
    · simp [test, inside, suspend, walk, resumeAt, ticks]
      omega

/-- The two loops count as a single cue entry after learning the lesson. -/
theorem one_entry : rivalCount single () (full single.toMasteryDAG) = 1 := by
  simp [rivalCount, rivals, single, full]

/-- The licensed two-sweep method solves every word and pays only its physical tick bill. -/
theorem solves_without_competition (weights : Weights) :
    Solves (machine limits) task port [[twoSweeps]] ∧
    ∀ word, ∃ trace, play (machine limits) [[twoSweeps]] (port.display word) =
        some (board word word.1, trace, [twoSweeps]) ∧
      (assessCost (machine limits) weights single () (full single.toMasteryDAG) trace [twoSweeps]).time =
        weights.tick * (8 * (word.1 / 5) + 4 * (word.1 % 5) + 4) := by
  have licensed : Licensed single () (full single.toMasteryDAG) [[twoSweeps]] := by
    simp [Licensed, Ideal, Available, single, full]
  refine (and_iff_right_of_imp ?_).mpr ?_
  · intro billed word
    obtain ⟨trace, played, _⟩ := billed word
    exact ⟨_, trace, _, played, rfl⟩
  intro word
  obtain ⟨fuel, trace, ran, ticks⟩ :=
    sweep_blocks word (word.1 / 5) 0 (word.1 % 5) (by omega) (by omega)
  have fired := (fire_iff _ (lawful limits) _ _ _ _).mpr ⟨fuel, ran⟩
  have played : play (machine limits) [[twoSweeps]] (port.display word) =
      some (board word word.1, trace, [twoSweeps]) := by
    change play _ _ (board word 0) = _
    simp [play, attempt, fired]
  exact ⟨trace, played, by rw [(no_competition_iff weights licensed played).mpr one_entry, ticks]⟩

end Rival

end CueCompetition

namespace CueCompetition.Staging

open SkillModel Ink

/-- A binary input with room for a copy and its complement. -/
@[reducible] def panel : Limits := ⟨2, 1, 2, 2⟩

/-- Copy the bit at the cursor to the left. -/
def copyTable : Table panel where
  target := ⟨(-1, 0), by decide⟩
  inputs := [⟨(0, 0), by decide⟩]
  rows := [(0, [0]), (1, [1])]
  ordered := by decide
  distinct := by decide
  small := by decide
  bounded := by decide
  proper := by decide

/-- Write the complement of the bit at the cursor to the right. -/
def flipTable : Table panel where
  target := ⟨(1, 0), by decide⟩
  inputs := copyTable.inputs
  rows := [(0, [1]), (1, [0])]
  ordered := by decide
  distinct := by decide
  small := by decide
  bounded := by decide
  proper := by decide

/-- Practice the copy alone. -/
def writeFirst : Code panel := .inferAt copyTable .stop

/-- Practice the complement alone. -/
def writeSecond : Code panel := .inferAt flipTable .stop

/-- Combine both inferences in one retrievable program. -/
def writeBoth : Code panel := .inferAt copyTable writeSecond

/-- Require both individual lessons and index only their composition. -/
def staged : Curriculum (Code panel) Unit where
  vertices := [writeFirst, writeSecond, writeBoth]
  nodup := by
    have distinct : copyTable ≠ flipTable := fun same =>
      (by decide : copyTable.target ≠ flipTable.target) (congrArg Table.target same)
    simp [writeFirst, writeBoth, writeSecond, distinct]
  before prior target := (prior = writeFirst ∨ prior = writeSecond) ∧ target = writeBoth
  ends := by rintro _ _ ⟨first | second, rfl⟩ <;> simp_all
  irrefl := by simp [writeFirst, writeBoth, writeSecond]
  trans _ _ _ earlier later := ⟨earlier.1, later.2⟩
  indexed _ program := program = writeBoth
  indexed_mem := by simp

/-- The state reached after both prerequisites and before the composite lesson. -/
def prepared : MasteryState (Code panel) := fun program => staged.before program writeBoth

/-- The two prerequisites strictly reduce both study work and peak for the composite. -/
theorem study_transfer (weights : Weights) :
    let fresh := study (machine panel) weights (fun _ => False) writeBoth
    let trained := study (machine panel) weights prepared writeBoth
    trained.work < fresh.work ∧ trained.live < fresh.live := by
  have coldTable (table : Table panel) (many : 1 < table.rows.length) :
      cold (machine panel) (fun _ => False) (.inferAt table .stop) = table.rows.length :=
    (demand_unfamiliar _ _ (by simp [easy])).trans (Nat.max_eq_right (Nat.le_of_lt many))
  have first := coldTable copyTable (by decide)
  have second := coldTable flipTable (by decide)
  have copyFree : cold (machine panel) prepared writeFirst = 0 :=
    cold_eq_zero_of_easy _ ⟨writeFirst, ⟨Or.inl rfl, rfl⟩, _, List.mem_cons_self, rfl⟩
  have flipFree : cold (machine panel) prepared writeSecond = 0 :=
    cold_eq_zero_of_easy _ ⟨writeSecond, ⟨Or.inr rfl, rfl⟩, _, List.mem_cons_self, rfl⟩
  unfold writeFirst at copyFree
  unfold writeSecond at flipFree
  simp [study, SkillModel.measure, momentWork, momentLive,
    show (machine panel).outline = outline from rfl, writeBoth, writeSecond, outline, lookup,
    List.eraseDups, List.eraseDupsBy, List.eraseDupsBy.loop, first, second, copyFree, flipFree,
    show copyTable.rows.length = 2 from rfl, show flipTable.rows.length = 2 from rfl,
    show copyTable.inputs.length = 1 from rfl, show flipTable.inputs.length = 1 from rfl]
  have positive := weights.positive
  omega

/-- At graduation the two practice lessons contribute no competing entries. -/
theorem one_entry : rivalCount staged () (full staged.toMasteryDAG) = 1 := by
  simp [rivalCount, rivals, full, staged, writeFirst, writeSecond, writeBoth]

/-- Either input bit yields both outputs at exactly six physical ticks and no rival charge. -/
theorem writes_both (weights : Weights) (bit : Glyph panel) :
    let input : Board panel := ⟨fun site => if site = (0, 0) then some bit else none, (0, 0)⟩
    ∃ output trace, play (machine panel) [[writeBoth]] input = some (output, trace, [writeBoth]) ∧
      output.ink (-1, 0) = some bit ∧ output.ink (1, 0) = some (1 - bit) ∧
      (assessCost (machine panel) weights staged () (full staged.toMasteryDAG) trace [writeBoth]).time =
        weights.tick * 6 := by
  intro input
  have licensed : Licensed staged () (full staged.toMasteryDAG) [[writeBoth]] := by
    exact ⟨⟨fun _ member => member, fun _ _ prior _ => (staged.ends _ _ prior).1⟩,
      by simp [Available, full, staged]⟩
  have run : ∃ output, eval 3 writeBoth input = some ((output, true), outline writeBoth) ∧
      output.ink (-1, 0) = some bit ∧ output.ink (1, 0) = some (1 - bit) := by
    have bound : bit.val < 2 := bit.isLt
    have casesBit : bit = 0 ∨ bit = 1 := by
      rcases (show bit.val = 0 ∨ bit.val = 1 by omega) with zero | one
      · exact Or.inl (Fin.ext zero)
      · exact Or.inr (Fin.ext one)
    rcases casesBit with rfl | rfl <;> exact ⟨_, rfl, rfl, rfl⟩
  obtain ⟨output, ran, copied, flipped⟩ := run
  have played : play (machine panel) [[writeBoth]] input =
      some (output, outline writeBoth, [writeBoth]) := by
    have fired := (fire_iff _ (lawful panel) _ _ _ _).mpr ⟨3, ran⟩
    simp [play, attempt, fired]
  exact ⟨output, _, played, copied, flipped,
    (no_competition_iff weights licensed played).mpr one_entry⟩

end CueCompetition.Staging
