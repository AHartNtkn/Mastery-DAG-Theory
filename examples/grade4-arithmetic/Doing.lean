import Following

/-! Showing that a task is done right takes only its numbers.

`Does` says that from here on, a phase with these numbers in its frame leads to this finished form. A phase that stops shows it (`Does.stop`), and a phase that
goes on needs it for the next one (`Does.step`). So a task that goes round in a loop is shown to come out right by an induction that is only about numbers.
`Does.ends` then says that the learner gets there, whatever is done first. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace Ink.Ledger

open Decimal Columns Columns.Mark Together

/-- Copy these numbers to the next frame, in this order. -/
def keep (sources : List Source) : List (Nat × Source) := sources.zipIdx.map fun (source, index) => (index, source)

/-- The numbers in a frame, in their order. -/
def held (numbers : List Nat) (index : Nat) : Option Nat := numbers[index]?

/-- What it takes to find it. -/
def Source.There (filled : List Nat) : Source → Prop
  | .form row => row ∈ filled
  | .reg index | .tenfold index | .tenth index | .ones index | .worth _ index | .above _ index => index < 7
  | .fixed value => value < 10
  | _ => True

/-- The number can be found in a frame with these numbers and this result, when these rows at the top are filled. -/
structure Finds (places : Nat) (filled : List Nat) (form : Nat → Option Nat) (numbers : List Nat) (result : Option Nat) (source : Source) (number : Nat) : Prop where
  is_ : source.value (held numbers) result form = some number
  there : source.There filled
  small : number < 10 ^ places

theorem Finds.finds {places : Nat} {filled : List Nat} {form : Nat → Option Nat} {numbers : List Nat} {result : Option Nat} {source : Source} {number : Nat}
    (finds : Finds places filled form numbers result source number) {run : Run} {turn : Nat} (places_ : run.places = places) (regs : run.regs turn = held numbers)
    (result_ : (run.calculation turn).map (·.result) = result) (form_ : run.form = form) (ready : ∀ row ∈ filled, run.given row ∨ run.when row < turn) :
    run.Finds turn source number := by
  refine ⟨by rw [Run.value, regs, result_, form_]; exact finds.is_, ?_, places_ ▸ finds.small⟩
  have := finds.there
  cases source <;> first | exact this | exact ready _ this

theorem Finds.any {places : Nat} {filled : List Nat} {form : Nat → Option Nat} {numbers : List Nat} {result result' : Option Nat} {source : Source} {number : Nat}
    (finds : Finds places filled form numbers result source number) (no : source ≠ .result) : Finds places filled form numbers result' source number := by
  refine ⟨?_, finds.there, finds.small⟩
  have := finds.is_
  cases source <;> first | exact this | exact absurd rfl no

/-- This holds for each of the first and what it goes with. -/
inductive Each {First Second : Type} (holds : First → Second → Prop) : List First → List Second → Prop
  | nil : Each holds [] []
  | cons {one : First} {other : Second} {first : List First} {second : List Second} : holds one other → Each holds first second → Each holds (one :: first) (other :: second)

theorem Each.length_eq {First Second : Type} {holds : First → Second → Prop} {first : List First} {second : List Second} (each : Each holds first second) : first.length = second.length := by
  induction each with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem Each.get {First Second : Type} {holds : First → Second → Prop} {first : List First} {second : List Second} (each : Each holds first second) :
    ∀ {index : Nat} {one : First}, first[index]? = some one → ∃ other, second[index]? = some other ∧ holds one other := by
  induction each with
  | nil => intro _ _ is_; cases is_
  | cons both _ ih =>
    intro index one is_
    cases index with
    | zero => cases is_; exact ⟨_, rfl, both⟩
    | succ index => exact ih is_

/-- What the calculation in a frame results in. -/
inductive Works (finds : Source → Nat → Prop) : Option (Kind × Source × Source) → Option Nat → Prop
  | nothing : Works finds none none
  | add {one other : Source} {first second : Nat} : one ≠ .result → other ≠ .result → finds one first → finds other second → Works finds (some (.adds, one, other)) (some (first + second))
  | take {one other : Source} {first second : Nat} : one ≠ .result → other ≠ .result → finds one first → finds other second → second ≤ first →
      Works finds (some (.takes, one, other)) (some (first - second))
  | times {one other : Source} {first second : Nat} : one ≠ .result → other ≠ .result → finds one first → finds other second → second < 10 →
      Works finds (some (.times, one, other)) (some (first * second))

/-- The text at some point: what is read, what is still to be read, and what will be written until the end. -/
structure Tape where
  past : List Letter := []
  queue : List Letter := []
  todo : List Letter := []

def Tape.all (tape : Tape) : List Letter := tape.past ++ (tape.queue ++ tape.todo)

/-- With these numbers in the frame of this phase and these rows filled, the work ends with this form and this text. -/
def Does (phases : List (Nat × Phase)) (places name : Nat) (numbers : List Nat) (filled : List Nat) (form : Nat → Option Nat) (verdict : Nat → Option (Nat × Nat)) (tape : Tape := {}) : Prop :=
  ∃ run : Run, run.places = places ∧ run.name 0 = name ∧ run.regs 0 = held numbers ∧ run.given = (· ∈ filled) ∧ run.form = form ∧ run.verdict = verdict ∧
    (run.text = tape.all ∧ run.reads 0 = tape.past.length ∧ run.writes 0 = tape.past.length + tape.queue.length) ∧ run.Follows phases

/-- What a phase does to the text. -/
inductive Tape.Goes (places : Nat) (numbers : List Nat) : Option Put → Bool → Tape → Tape → Prop
  | stay {tape : Tape} : Goes places numbers none false tape tape
  | read {letter : Letter} {past queue todo : List Letter} : Goes places numbers none true ⟨past, letter :: queue, todo⟩ ⟨past ++ [letter], queue, todo⟩
  | put {put : Put} {letter : Letter} {past queue todo : List Letter} : (past ≠ [] ∨ queue ≠ []) → put.Says places (held numbers) letter →
      Goes places numbers (some put) false ⟨past, queue, letter :: todo⟩ ⟨past, queue ++ [letter], todo⟩
  | both {put : Put} {letter letter' : Letter} {past queue todo : List Letter} : put.Says places (held numbers) letter' →
      Goes places numbers (some put) true ⟨past, letter :: queue, letter' :: todo⟩ ⟨past ++ [letter], queue ++ [letter'], todo⟩

theorem Tape.Goes.same {places : Nat} {numbers : List Nat} {puts : Option Put} {reads : Bool} {tape tape' : Tape} (goes : Tape.Goes places numbers puts reads tape tape') :
    tape'.all = tape.all ∧ tape'.past.length = tape.past.length + (if reads then 1 else 0) ∧
      tape'.past.length + tape'.queue.length = tape.past.length + tape.queue.length + (if puts.isSome then 1 else 0) ∧
      ∀ put, puts = some put → 0 < tape.past.length + tape.queue.length ∧ ∃ letter, tape.all[tape.past.length + tape.queue.length]? = some letter ∧ put.Says places (held numbers) letter := by
  have get : ∀ (past queue todo : List Letter) (letter : Letter), (past ++ (queue ++ letter :: todo))[past.length + queue.length]? = some letter := fun past queue todo letter => by simp
  cases goes with
  | stay => exact ⟨rfl, rfl, rfl, nofun⟩
  | read => refine ⟨by simp [Tape.all], by simp, by simp; omega, nofun⟩
  | put some_ says =>
    refine ⟨by simp [Tape.all], by simp, by simp; omega, ?_⟩
    rintro _ ⟨⟩
    exact ⟨by rcases some_ with some_ | some_ <;> have := List.length_pos_iff.mpr some_ <;> simp only <;> omega, _, get _ _ _ _, says⟩
  | @both _ letter letter' past queue todo says =>
    refine ⟨by simp [Tape.all], by simp, by simp; omega, ?_⟩
    rintro _ ⟨⟩
    exact ⟨by simp only [List.length_cons]; omega, _, get _ (letter :: queue) _ _, says⟩

/-- Every phase has its own name. -/
def Named (phases : List (Nat × Phase)) : Prop := (phases.map (·.1)).Nodup

theorem Named.only : ∀ {phases : List (Nat × Phase)}, Named phases → ∀ {name : Nat} {one other : Phase}, (name, one) ∈ phases → (name, other) ∈ phases → other = one
  | [], _, _, _, _, member, _ => by cases member
  | (name', what) :: phases, named, name, one, other, first, second => by
    rw [Named, List.map_cons, List.nodup_cons] at named
    rcases List.mem_cons.mp first with first | first <;> rcases List.mem_cons.mp second with second | second
    · cases first; cases second; rfl
    · cases first; exact absurd (List.mem_map.mpr ⟨_, second, rfl⟩) named.1
    · cases second; exact absurd (List.mem_map.mpr ⟨_, first, rfl⟩) named.1
    · exact Named.only named.2 first second

section Doing

variable {phases : List (Nat × Phase)} {places name : Nat} {what : Phase} {numbers : List Nat} {result : Option Nat} {filled : List Nat} {form : Nat → Option Nat} {verdict : Nat → Option (Nat × Nat)} {tape tape' : Tape}

/-- The calculation on the page, for these numbers. -/
theorem Works.calculation (some_ : 0 < places) {finds : Source → Nat → Prop} (small : ∀ source number, finds source number → number < 10 ^ places) {op : Option (Kind × Source × Source)}
    (works : Works finds op result) (fits : ∀ number, result = some number → number < 10 ^ places) : ∃ calculation : Option Calculation, calculation.map (·.result) = result ∧
      Asked places finds op calculation := by
  cases works with
  | nothing => exact ⟨none, rfl, trivial⟩
  | @add one other first second no no' finds finds' =>
    exact ⟨some (.add ⟨first, second, places, width_le some_ (small _ _ finds), width_le some_ (small _ _ finds')⟩), rfl, rfl, rfl, no, no', finds, finds', fits _ rfl⟩
  | @times one other first second no no' finds finds' few =>
    exact ⟨some (.scale ⟨first, second, places, few, some_, small _ _ finds, fits _ rfl⟩), rfl, rfl, rfl, no, no', finds, finds', fits _ rfl⟩
  | @take one other first second no no' finds finds' less =>
    exact ⟨some (.take ⟨first, second, less, places, width_le some_ (small _ _ finds)⟩), rfl, rfl, rfl, no, no', finds, finds', fits _ rfl⟩

/-- The work is over. -/
theorem Does.stop (named : Named phases) (known : (name, what) ∈ phases) (some_ : 0 < places) (held_ : ∀ number ∈ numbers, number < 10 ^ places)
    (small : ∀ row number, form row = some number → number < 10 ^ places)
    (works : Works (Finds places filled form numbers none) what.op result) (fits : ∀ number, result = some number → number < 10 ^ places)
    (goes : what.goes = .stop) (next : what.next = [])
    (writes : ∀ row source, (row, source) ∈ what.writes → 0 < row ∧ row < 16 ∧ row ∉ filled ∧ ∃ number, form row = some number ∧ Finds places filled form numbers result source number)
    (says : ∀ row mark, (row, mark) ∈ what.says → 0 < row ∧ row < 16 ∧ verdict row = some mark)
    (written : ∀ row, form row ≠ none → 0 < row ∧ row < 16 ∧ (row ∈ filled ∨ ∃ source, (row, source) ∈ what.writes))
    (said : ∀ row mark, verdict row = some mark → 0 < row ∧ row < 16 ∧ form row = none ∧ mark.1 < places ∧ (row ∈ filled ∨ (row, mark) ∈ what.says))
    (puts : what.puts = none) (done : tape.todo = []) : Does phases places name numbers filled form verdict tape := by
  obtain ⟨calculation, is_, op⟩ := works.calculation some_ (fun _ _ finds => finds.small) fits
  refine ⟨⟨places, 0, fun _ => name, fun _ => what, fun _ => held numbers, fun _ => calculation, form, verdict, (· ∈ filled), fun _ => 0,
    tape.all, fun _ => tape.past.length, fun _ => tape.past.length + tape.queue.length, fun _ => 0⟩, rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl⟩, ?_⟩
  constructor
  case some_ => exact some_
  case known => exact fun _ _ => known
  case only => exact fun _ _ _ => named.only known
  case fits => exact fun index number is_ => held_ _ (List.mem_of_getElem? is_)
  case small => exact small
  case next => intro _ less; cases less
  case from_ => intro _ less; cases less
  case goes => intro _ less; cases less
  case stops => exact ⟨goes, next⟩
  case op =>
    intro _ _
    show Asked places _ what.op calculation
    cases op' : what.op <;> cases calculation <;> rw [op'] at op
    · trivial
    · exact op
    · exact op
    · exact ⟨op.1, op.2.1, op.2.2.1, op.2.2.2.1, (op.2.2.2.2.1.any op.2.2.1).finds rfl rfl rfl rfl fun _ => .inl, (op.2.2.2.2.2.1.any op.2.2.2.1).finds rfl rfl rfl rfl fun _ => .inl, op.2.2.2.2.2.2⟩
  case writes => exact fun _ _ row source member =>
    let ⟨some_, few, new, number, is', finds⟩ := writes row source member
    ⟨some_, few, new, number, is', finds.finds rfl rfl (is_ ▸ rfl) rfl fun _ => .inl⟩
  case says => exact fun _ _ => says
  case written => exact fun row there =>
    let ⟨some_, few, or_⟩ := written row there
    ⟨some_, few, or_.imp id fun there => ⟨Nat.le_refl _, there⟩⟩
  case said => exact fun row value there =>
    let ⟨some_, few, none_, fits, or_⟩ := said row value there
    ⟨some_, few, none_, fits, or_.imp id fun member => ⟨Nat.le_refl _, member⟩⟩
  case reads => intro _ less; cases less
  case writer => intro _ less; cases less
  case puts => intro _ _ put is_; exact absurd (puts.symm.trans is_) nofun
  case asked => simp [Tape.all, done]
  case wrote => intro index less; exact .inl (by simpa [Tape.all, done] using less)

/-- The work of this run, after one more frame at the beginning. -/
def after (name : Nat) (what : Phase) (numbers : List Nat) (calculation : Option Calculation) (filled : List Nat) (written : List Nat) (tape : Tape) (rest : Run) : Run where
  places := rest.places
  last := rest.last + 1
  name | 0 => name | turn + 1 => rest.name turn
  what | 0 => what | turn + 1 => rest.what turn
  regs | 0 => held numbers | turn + 1 => rest.regs turn
  calculation | 0 => calculation | turn + 1 => rest.calculation turn
  form := rest.form
  verdict := rest.verdict
  given := (· ∈ filled)
  when row := if row ∈ written then 0 else rest.when row + 1
  text := rest.text
  reads | 0 => tape.past.length | turn + 1 => rest.reads turn
  writes | 0 => tape.past.length + tape.queue.length | turn + 1 => rest.writes turn
  wrote index := if index < rest.writes 0 then 0 else rest.wrote index + 1

/-- One phase, and then the rest of the work, with these numbers in the next frame. -/
theorem Does.step {name' : Nat} {sources : List Source} {numbers' : List Nat} (rest : Does phases places name' numbers' (filled ++ what.writes.map (·.1)) form verdict tape')
    (named : Named phases) (known : (name, what) ∈ phases) (held_ : ∀ number ∈ numbers, number < 10 ^ places)
    (works : Works (Finds places filled form numbers none) what.op result) (fits : ∀ number, result = some number → number < 10 ^ places)
    (next : what.next = keep sources) (few : sources.length ≤ 7) (found : Each (Finds places filled form numbers result) sources numbers')
    (goes : match what.goes with
      | .stop => False
      | .on next => name' = next
      | .compared next => ∃ one other, numbers[0]? = some one ∧ numbers[1]? = some other ∧ name' = next (compare one other)
      | .back index table place => index < 7 ∧ place < places ∧ (table.map (·.1)).Nodup ∧ ∃ number, numbers[index]? = some number ∧ (digitOf number place, name') ∈ table
      | .seen row value table => row < 16 ∧ row ∈ filled ∧ (table.map (·.1)).Nodup ∧ ∃ place, verdict row = some (place, value) ∧ (place, name') ∈ table
      | .read table => (table.map (·.1)).Nodup ∧ ∃ letter rest, tape.queue = letter :: rest ∧ (letter, name') ∈ table)
    (writes : ∀ row source, (row, source) ∈ what.writes → 0 < row ∧ row < 16 ∧ row ∉ filled ∧ ∃ number, form row = some number ∧ Finds places filled form numbers result source number)
    (says : what.says = []) (moves : tape.Goes places numbers what.puts what.reads tape') : Does phases places name numbers filled form verdict tape := by
  obtain ⟨run, rfl, rfl, regs, given_, rfl, rfl, ⟨text, reads_, writes_⟩, follows⟩ := rest
  obtain ⟨all_, past_, long_, put_⟩ := moves.same
  rw [all_] at text
  rw [past_] at reads_
  rw [long_] at writes_
  have given_ : run.given = fun row => row ∈ filled ∨ row ∈ what.writes.map (·.1) := by rw [given_]; funext row; exact propext List.mem_append
  obtain ⟨calculation, is_, op⟩ := works.calculation follows.some_ (fun _ _ finds => finds.small) fits
  have before : ∀ {turn source number}, run.Finds turn source number → (after name what numbers calculation filled (what.writes.map (·.1)) tape run).Finds (turn + 1) source number := by
    intro turn source number ⟨is_, there, small⟩
    refine ⟨is_, ?_, small⟩
    cases source <;> try exact there
    rename_i row
    simp only [Run.Ready, given_, after] at there ⊢
    split
    · exact .inr (Nat.succ_pos _)
    · rename_i new
      rcases there with (there | there) | there
      · exact .inl there
      · exact absurd there new
      · exact .inr (Nat.succ_lt_succ there)
  have here : ∀ {source number result'}, calculation.map (·.result) = result' → Finds run.places filled run.form numbers result' source number →
      (after name what numbers calculation filled (what.writes.map (·.1)) tape run).Finds 0 source number := fun is' finds => finds.finds rfl rfl is' rfl fun _ => .inl
  have get : ∀ {index source}, (index, source) ∈ what.next → index < 7 ∧ ∃ number, held numbers' index = some number ∧ Finds run.places filled run.form numbers result source number := by
    intro index source member
    rw [next] at member
    obtain ⟨⟨_, _⟩, member, same⟩ := List.mem_map.mp member
    cases same
    have at_ := List.mem_zipIdx_iff_getElem?.mp member
    obtain ⟨number, is', finds⟩ := found.get at_
    have := (List.getElem?_eq_some_iff.mp at_).1
    exact ⟨by omega, number, is', finds⟩
  refine ⟨after name what numbers calculation filled (what.writes.map (·.1)) tape run, rfl, rfl, rfl, rfl, rfl, rfl, ⟨text, rfl, rfl⟩, ?_⟩
  constructor
  case some_ => exact follows.some_
  case known => exact fun | 0, _ => known | turn + 1, less => follows.known turn (Nat.le_of_succ_le_succ less)
  case only => exact fun | 0, _, _ => named.only known | turn + 1, less, other => follows.only turn (Nat.le_of_succ_le_succ less) other
  case fits => exact fun index number is_ => held_ _ (List.mem_of_getElem? is_)
  case small => exact follows.small
  case next => 
    intro turn less index source member
    cases turn with
    | zero =>
      obtain ⟨few, number, is', finds⟩ := get member
      exact ⟨few, number, by rw [← is', ← regs]; rfl, here is_ finds⟩
    | succ turn =>
      obtain ⟨few, number, is', finds⟩ := follows.next turn (Nat.lt_of_succ_lt_succ less) index source member
      exact ⟨few, number, is', before finds⟩
  case from_ => 
    intro turn less index number is'
    cases turn with
    | zero =>
      have is' : held numbers' index = some number := by rw [← regs]; exact is'
      have same := found.length_eq
      have inside := (List.getElem?_eq_some_iff.mp is').1
      exact ⟨sources[index], by
        show _ ∈ what.next
        rw [next]
        exact List.mem_map.mpr ⟨(sources[index], index), List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem (by omega)), rfl⟩⟩
    | succ turn => exact follows.from_ turn (Nat.lt_of_succ_lt_succ less) index number is'
  case goes => 
    intro turn less
    cases turn with
    | zero =>
      show match what.goes with
        | .stop => _ | .on next => _ | .compared next => _ | .back index table place => _ | .seen row value table => _ | .read table => _
      split <;> rename_i is_ <;> rw [is_] at goes
      · exact goes
      · exact goes
      · exact goes
      · exact goes
      · exact ⟨goes.1, .inl goes.2.1, goes.2.2⟩
      · obtain ⟨once, letter, rest, queue, member⟩ := goes
        refine ⟨by simp only [after, queue, List.length_cons]; omega, once, letter, ?_, member⟩
        simp only [after, text, Tape.all, queue]; simp
    | succ turn =>
      have := follows.goes turn (Nat.lt_of_succ_lt_succ less)
      show match (run.what turn).goes with
        | .stop => _ | .on next => _ | .compared next => _ | .back index table place => _ | .seen row value table => _ | .read table => _
      split <;> rename_i is_ <;> rw [is_] at this
      · exact this
      · exact this
      · exact this
      · exact this
      · refine ⟨this.1, ?_, this.2.2⟩
        have ready := this.2.1
        rw [given_] at ready
        simp only [after]
        split
        · exact .inr (Nat.succ_pos _)
        · rename_i new
          rcases ready with (old | now_) | less
          · exact .inl old
          · exact absurd now_ new
          · exact .inr (Nat.succ_lt_succ less)
      · exact this
  case stops => exact follows.stops
  case op => 
    intro turn less
    cases turn with
    | zero =>
      show Asked run.places _ what.op calculation
      cases op' : what.op <;> cases calculation <;> rw [op'] at op
      · trivial
      · exact op
      · exact op
      · exact ⟨op.1, op.2.1, op.2.2.1, op.2.2.2.1, here rfl (op.2.2.2.2.1.any op.2.2.1), here rfl (op.2.2.2.2.2.1.any op.2.2.2.1), op.2.2.2.2.2.2⟩
    | succ turn =>
      have := follows.op turn (Nat.le_of_succ_le_succ less)
      show Asked run.places _ (run.what turn).op (run.calculation turn)
      generalize (run.what turn).op = op, run.calculation turn = calculation at this ⊢
      cases op <;> cases calculation
      · trivial
      · exact this
      · exact this
      · exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2.1, before this.2.2.2.2.1, before this.2.2.2.2.2.1, this.2.2.2.2.2.2⟩
  case writes => 
    intro turn less row source member
    cases turn with
    | zero =>
      obtain ⟨some_, few, new, number, is', finds⟩ := writes row source member
      exact ⟨some_, few, new, number, is', here is_ finds⟩
    | succ turn =>
      obtain ⟨some_, few, new, number, is', finds⟩ := follows.writes turn (Nat.le_of_succ_le_succ less) row source member
      exact ⟨some_, few, fun old => new (by rw [given_]; exact .inl old), number, is', before finds⟩
  case says =>
    intro turn less row value member
    cases turn with
    | zero => rw [show ((after name what numbers calculation filled (what.writes.map (·.1)) tape run).what 0).says = [] from says] at member; cases member
    | succ turn => exact follows.says turn (Nat.le_of_succ_le_succ less) row value member
  case written =>
    intro row there
    obtain ⟨some_, few, or_⟩ := follows.written row there
    refine ⟨some_, few, ?_⟩
    simp only [after]
    split
    · rename_i member
      obtain ⟨⟨_, source⟩, there_, rfl⟩ := List.mem_map.mp member
      exact .inr ⟨Nat.zero_le _, source, there_⟩
    · rename_i new
      rw [given_] at or_
      rcases or_ with (old | now_) | ⟨less, there⟩
      · exact .inl old
      · exact absurd now_ new
      · exact .inr ⟨Nat.succ_le_succ less, there⟩
  case said =>
    intro row value there
    obtain ⟨some_, few, none_, fits, or_⟩ := follows.said row value there
    refine ⟨some_, few, none_, fits, ?_⟩
    have new : row ∉ what.writes.map (·.1) := by
      intro member
      obtain ⟨⟨_, source⟩, there_, rfl⟩ := List.mem_map.mp member
      obtain ⟨_, _, _, _, is', _⟩ := writes _ source there_
      rw [is'] at none_; cases none_
    simp only [after]
    rw [ite_eq_right new]
    rw [given_] at or_
    rcases or_ with (old | now_) | ⟨less, member⟩
    · exact .inl old
    · exact absurd now_ new
    · exact .inr ⟨Nat.succ_le_succ less, member⟩
  case reads =>
    intro turn less
    cases turn with
    | zero => exact reads_
    | succ turn => exact follows.reads turn (Nat.lt_of_succ_lt_succ less)
  case writer =>
    intro turn less
    cases turn with
    | zero => exact writes_
    | succ turn => exact follows.writer turn (Nat.lt_of_succ_lt_succ less)
  case puts =>
    intro turn less put is'
    cases turn with
    | zero =>
      obtain ⟨some_, letter, there, says⟩ := put_ put is'
      exact ⟨some_, letter, by simp only [after, text]; exact there, says⟩
    | succ turn => exact follows.puts turn (Nat.le_of_succ_le_succ less) put is'
  case asked => 
    have := follows.asked
    simp only [after]; omega
  case wrote =>
    intro index inside
    rcases follows.wrote index inside with less | ⟨made, at_, puts⟩
    · by_cases old : index < tape.past.length + tape.queue.length
      · exact .inl old
      · refine .inr ?_
        simp only [after, less, ite_true]
        rw [writes_] at less
        split at less
        · exact ⟨Nat.zero_le _, by omega, by assumption⟩
        · omega
    · by_cases less : index < run.writes 0
      · by_cases old : index < tape.past.length + tape.queue.length
        · exact .inl old
        · refine .inr ?_
          simp only [after, less, ite_true]
          rw [writes_] at less
          split at less
          · exact ⟨Nat.zero_le _, by omega, by assumption⟩
          · omega
      · refine .inr ?_
        simp only [after, less, ite_false]
        exact ⟨Nat.succ_le_succ made, at_, puts⟩

/-- One phase that writes nothing at the top. -/
theorem Does.go {name' : Nat} {sources : List Source} {numbers' : List Nat} (rest : Does phases places name' numbers' filled form verdict tape)
    (named : Named phases) (known : (name, what) ∈ phases) (held_ : ∀ number ∈ numbers, number < 10 ^ places)
    (works : Works (Finds places filled form numbers none) what.op result) (fits : ∀ number, result = some number → number < 10 ^ places)
    (next : what.next = keep sources) (few : sources.length ≤ 7) (found : Each (Finds places filled form numbers result) sources numbers')
    (goes : match what.goes with
      | .stop => False
      | .on next => name' = next
      | .compared next => ∃ one other, numbers[0]? = some one ∧ numbers[1]? = some other ∧ name' = next (compare one other)
      | .back index table place => index < 7 ∧ place < places ∧ (table.map (·.1)).Nodup ∧ ∃ number, numbers[index]? = some number ∧ (digitOf number place, name') ∈ table
      | .seen row value table => row < 16 ∧ row ∈ filled ∧ (table.map (·.1)).Nodup ∧ ∃ place, verdict row = some (place, value) ∧ (place, name') ∈ table
      | .read table => (table.map (·.1)).Nodup ∧ ∃ letter rest, tape.queue = letter :: rest ∧ (letter, name') ∈ table)
    (writes : what.writes = []) (says : what.says = []) (puts : what.puts = none := by rfl) (reads : what.reads = false := by rfl) : Does phases places name numbers filled form verdict tape :=
  .step (by rw [writes, List.map_nil, List.append_nil]; exact rest) named known held_ works fits next few found goes (by rw [writes]; nofun) says (by rw [puts, reads]; exact .stay)

/-- One phase that reads or writes in the text and writes nothing at the top. -/
theorem Does.tell {name' : Nat} {sources : List Source} {numbers' : List Nat} (rest : Does phases places name' numbers' filled form verdict tape')
    (named : Named phases) (known : (name, what) ∈ phases) (held_ : ∀ number ∈ numbers, number < 10 ^ places)
    (works : Works (Finds places filled form numbers none) what.op result) (fits : ∀ number, result = some number → number < 10 ^ places)
    (next : what.next = keep sources) (few : sources.length ≤ 7) (found : Each (Finds places filled form numbers result) sources numbers')
    (goes : match what.goes with
      | .stop => False
      | .on next => name' = next
      | .compared next => ∃ one other, numbers[0]? = some one ∧ numbers[1]? = some other ∧ name' = next (compare one other)
      | .back index table place => index < 7 ∧ place < places ∧ (table.map (·.1)).Nodup ∧ ∃ number, numbers[index]? = some number ∧ (digitOf number place, name') ∈ table
      | .seen row value table => row < 16 ∧ row ∈ filled ∧ (table.map (·.1)).Nodup ∧ ∃ place, verdict row = some (place, value) ∧ (place, name') ∈ table
      | .read table => (table.map (·.1)).Nodup ∧ ∃ letter rest, tape.queue = letter :: rest ∧ (letter, name') ∈ table)
    (writes : what.writes = []) (says : what.says = []) (moves : tape.Goes places numbers what.puts what.reads tape') : Does phases places name numbers filled form verdict tape :=
  .step (by rw [writes, List.map_nil, List.append_nil]; exact rest) named known held_ works fits next few found goes (by rw [writes]; nofun) says moves

/-- One phase that also writes numbers at the top. -/
theorem Does.on {name' : Nat} {sources : List Source} {numbers' : List Nat} (rest : Does phases places name' numbers' (filled ++ what.writes.map (·.1)) form verdict tape)
    (named : Named phases) (known : (name, what) ∈ phases) (held_ : ∀ number ∈ numbers, number < 10 ^ places)
    (works : Works (Finds places filled form numbers none) what.op result) (fits : ∀ number, result = some number → number < 10 ^ places)
    (next : what.next = keep sources) (few : sources.length ≤ 7) (found : Each (Finds places filled form numbers result) sources numbers')
    (goes : what.goes = .on name') (writes : ∀ item ∈ what.writes, 0 < item.1 ∧ item.1 < 16 ∧ item.1 ∉ filled ∧ ∃ number, form item.1 = some number ∧ Finds places filled form numbers result item.2 number)
    (says : what.says = []) (puts : what.puts = none := by rfl) (reads : what.reads = false := by rfl) : Does phases places name numbers filled form verdict tape :=
  .step rest named known held_ works fits next few found (by rw [goes]) (fun row source member => writes (row, source) member) says (by rw [puts, reads]; exact .stay)

/-- These numbers, or marks, are at the top in the end. -/
def formOf {Value : Type} (rows : List (Nat × Value)) (row : Nat) : Option Value := rows.lookup row

theorem mem_of_lookup {Value : Type} : ∀ {rows : List (Nat × Value)} {row : Nat} {value : Value}, rows.lookup row = some value → (row, value) ∈ rows
  | (row', value') :: rows, row, value, is_ => by
    rw [List.lookup_cons] at is_
    by_cases same : row = row'
    · subst same; simp at is_; subst is_; exact .head _
    · rw [show (row == row') = false by simpa using same] at is_; exact .tail _ (mem_of_lookup is_)

theorem formOf_small {rows : List (Nat × Nat)} (small : ∀ item ∈ rows, item.2 < 10 ^ places) (row number : Nat) (is_ : formOf rows row = some number) : number < 10 ^ places :=
  small _ (mem_of_lookup is_)

/-- The last phase, which writes the rest of the answer at the top. Every row there is filled once. -/
theorem Does.finish {rows : List (Nat × Nat)} {marks : List (Nat × Nat × Nat)} (named : Named phases) (known : (name, what) ∈ phases) (some_ : 0 < places) (held_ : ∀ number ∈ numbers, number < 10 ^ places) (small : ∀ item ∈ rows, item.2 < 10 ^ places)
    (op : what.op = none) (goes : what.goes = .stop) (next : what.next = [])
    (writes : ∀ item ∈ what.writes, 0 < item.1 ∧ item.1 < 16 ∧ item.1 ∉ filled ∧ ∃ number, formOf rows item.1 = some number ∧ Finds places filled (formOf rows) numbers none item.2 number)
    (says : ∀ item ∈ what.says, 0 < item.1 ∧ item.1 < 16 ∧ formOf marks item.1 = some item.2)
    (every : ∀ row ∈ rows.map (·.1), 0 < row ∧ row < 16 ∧ row ∈ filled ++ what.writes.map (·.1))
    (every' : ∀ item ∈ marks, 0 < item.1 ∧ item.1 < 16 ∧ formOf rows item.1 = none ∧ item.2.1 < places ∧ (item.1 ∈ filled ∨ item ∈ what.says))
    (puts : what.puts = none := by rfl) (done : tape.todo = [] := by rfl) : Does phases places name numbers filled (formOf rows) (formOf marks) tape := by
  refine .stop named known some_ held_ (formOf_small small) (result := none) (by rw [op]; exact .nothing) nofun goes next (fun row source member => writes (row, source) member) (fun row mark member => says (row, mark) member) (fun row there => ?_)
    (fun row mark is_ => every' _ (mem_of_lookup is_)) puts done
  obtain ⟨number, is_⟩ := Option.ne_none_iff_exists'.mp there
  obtain ⟨low, high, member⟩ := every row (List.mem_map.mpr ⟨_, mem_of_lookup is_, rfl⟩)
  refine ⟨low, high, (List.mem_append.mp member).imp id fun member => ?_⟩
  obtain ⟨item, inside, rfl⟩ := List.mem_map.mp member
  exact ⟨item.2, inside⟩

end Doing

/-! The question. -/

/-- The numbers of the question are in the first rows under the line. -/
def atTop (inputs : List Nat) : Nat → Option Nat
  | 0 => none
  | row + 1 => inputs[row]?

/-- The text of the question, and its notes under the first letter and after the last one. -/
def printedText (text : List Letter) (x y : Int) : Option Mark :=
  if y = 0 then (text[(x - 8).toNat]?).map (·.mark)
  else if text ≠ [] ∧ (y = 16 ∧ x = 8 + text.length ∨ y = 20 ∧ x = 8) then some head else none

/-- What is printed at a square. -/
def printed (places name : Nat) (inputs : List Nat) (marks : List (Nat × Nat × Nat)) (text : List Letter) (site : Site) : Option Mark :=
  if 8 ≤ site.1 ∧ 0 ≤ site.2 then printedText text site.1 site.2
  else if site = (0, 16) then some (phase name)
  else if -places - 1 ≤ site.1 ∧ site.1 ≤ 0 ∧ site.2 = 0 then if site.1 = 0 then some edge else if site.1 = -places - 1 then some corner else some line
  else if -places ≤ site.1 ∧ site.1 < 0 ∧ 0 < site.2 ∧ site.2 < 16 then match atTop inputs site.2.toNat with
    | some number => some (digit (digitOf number (-1 - site.1).toNat))
    | none => (formOf marks site.2.toNat).bind fun mark => if site.1 = -1 - mark.1 then some (verdict mark.2) else none
  else none

/-- A page with these numbers, room for numbers with this many digits, and this text. -/
def sheet (places name : Nat) (inputs : List Nat) (marks : List (Nat × Nat × Nat)) (text : List Letter := []) : Page Mark :=
  (((List.range (places + 2)).flatMap fun (x : Nat) => (List.range 17).map fun (y : Nat) => (-(x : Int), (y : Int))) ++
      (List.range (text.length + 1)).flatMap fun (x : Nat) => [((8 + x : Int), (0 : Int)), (8 + x, 16), (8 + x, 20)]).filterMap fun site =>
    (printed places name inputs marks text site).map fun mark => (site, mark)

variable {text : List Letter}

theorem sheet_at (places name : Nat) (inputs : List Nat) (marks : List (Nat × Nat × Nat)) : (sheet places name inputs marks text).at = printed places name inputs marks text := by
  funext ⟨x, y⟩
  rw [sheet, Page.at_built]
  split
  · rfl
  · rename_i outside
    symm
    rw [List.mem_append, not_or] at outside
    by_cases far : 8 ≤ x ∧ 0 ≤ y
    · refine Classical.byContradiction fun there => outside.2 (List.mem_flatMap.mpr ⟨(x - 8).toNat, ?_⟩)
      rw [printed, ite_eq_left far, printedText] at there
      simp only [List.mem_range, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false]
      split at there
      · have : (x - 8).toNat < text.length := Classical.byContradiction fun more => there (by rw [List.getElem?_eq_none (by omega)]; rfl)
        omega
      · split at there
        · rename_i at_; have := at_.2; omega
        · exact absurd rfl there
    refine Classical.byContradiction fun there => outside.1 (List.mem_flatMap.mpr ⟨(-x).toNat, ?_, List.mem_map.mpr ⟨y.toNat, ?_, ?_⟩⟩)
    all_goals
      have : -places - 1 ≤ x ∧ x ≤ 0 ∧ 0 ≤ y ∧ y < 17 := by
        rw [printed, ite_eq_right far] at there
        simp only [Prod.mk.injEq] at there
        grind
    · exact List.mem_range.mpr (by omega)
    · exact List.mem_range.mpr (by omega)
    · exact Prod.ext (by simp only; omega) (by simp only; omega)

theorem printed_near {places name : Nat} {inputs : List Nat} {marks : List (Nat × Nat × Nat)} {x y : Int} (near : x < 8) : printed places name inputs marks text (x, y) = printed places name inputs marks [] (x, y) := by
  have not_ : ¬ (8 ≤ x ∧ 0 ≤ y) := by omega
  simp only [printed, not_, ite_false]

/-- The page is the question that the run starts from. -/
theorem sheet_shown {run : Run} {phases : List (Nat × Phase)} (follows : run.Follows phases) {inputs : List Nat} {marks : List (Nat × Nat × Nat)} (given_ : ∀ row, run.given row ↔ atTop inputs row ≠ none ∨ formOf marks row ≠ none)
    (form : ∀ row number, atTop inputs row = some number → run.form row = some number) (verdict_ : ∀ row mark, formOf marks row = some mark → run.form row = none ∧ run.verdict row = some mark)
    {todo : List Letter} (text_ : run.text = text ++ todo) (reads : run.reads 0 = 0) (writes : run.writes 0 = text.length) :
    (sheet run.places (run.name 0) inputs marks text).at = run.shown := by
  rw [sheet_at]
  funext ⟨x, y⟩
  by_cases far : 8 ≤ x
  · have none_ : text = [] → run.text = [] := fun none_ => Classical.byContradiction fun some_ => by
      have := Run.text_starts follows some_; rw [writes, none_] at this; cases this
    unfold Run.shown
    by_cases low : 0 ≤ y
    · rw [printed, ite_eq_left ⟨far, low⟩, printedText]
      by_cases zero : y = 0
      · subst zero
        rw [ite_eq_left rfl]
        by_cases inside : (x - 8).toNat < text.length
        · rw [ite_eq_left (.inr (.inr (.inr ⟨far, .inl ⟨rfl, by simp only; omega⟩⟩)))]
          have right_ : run.final (x, 0) = run.side x 0 := by unfold Run.final; exact ite_eq_left ⟨far, low⟩
          rw [right_, Run.side, ite_eq_left rfl, text_, List.getElem?_append_left inside]
        · rw [List.getElem?_eq_none (by omega), ite_eq_right]
          · rfl
          · rintro (⟨_, wide⟩ | ⟨pos, _⟩ | same | ⟨_, ⟨_, less⟩ | same | same⟩)
            · simp only at wide; omega
            · simp only at pos; omega
            · cases same
            · simp only at less; omega
            · cases same
            · cases same
      · rw [ite_eq_right zero]
        by_cases note : y = 16 ∨ y = 20
        · rw [ite_eq_left (c := run.Printed (x, y)) (.inr (.inr (.inr ⟨far, .inr note⟩)))]
          have right_ : run.final (x, y) = run.side x y := by unfold Run.final; exact ite_eq_left ⟨far, low⟩
          rw [right_, Run.side, ite_eq_right zero]
          have turn_ : ((y - 16) / 18).toNat = 0 := by omega
          simp only [turn_, writes, reads]
          by_cases empty : text = []
          · rw [ite_eq_right (c := text ≠ [] ∧ _) fun both => both.1 empty, ite_eq_left (c := run.text = [] ∨ y < 16) (.inl (none_ empty))]
          · have some_ : run.text ≠ [] := by rw [text_]; simp [empty]
            rw [ite_eq_right (c := run.text = [] ∨ y < 16) (by simp only [some_, false_or]; omega)]
            by_cases at_ : y = 16 ∧ x = 8 + text.length ∨ y = 20 ∧ x = 8
            · rw [ite_eq_left (c := text ≠ [] ∧ _) ⟨empty, at_⟩, ite_eq_left (c := 0 ≤ run.last ∧ _) ⟨Nat.zero_le _, by omega⟩]
            · rw [ite_eq_right (c := text ≠ [] ∧ _) fun both => at_ both.2, ite_eq_right (c := 0 ≤ run.last ∧ _) fun both => at_ (by omega)]
        · rw [ite_eq_right (by omega), ite_eq_right]
          rintro (⟨same, _⟩ | ⟨_, _, near, _⟩ | same | ⟨_, ⟨same, _⟩ | same⟩)
          · exact zero same
          · simp only at near; omega
          · cases same; omega
          · exact zero same
          · exact note same
    · rw [printed, ite_eq_right (by simp only; omega), ite_eq_right (by simp only [Prod.mk.injEq]; omega), ite_eq_right (by simp only; omega), ite_eq_right (by simp only; omega), ite_eq_right]
      rintro (⟨same, _⟩ | ⟨pos, _⟩ | same | ⟨_, ⟨same, _⟩ | same | same⟩)
      · simp only at same; omega
      · simp only at pos; omega
      · cases same; omega
      all_goals simp only at same; omega
  unfold Run.shown
  rw [printed_near (by omega)]
  have near : ¬ (8 ≤ x ∧ 0 ≤ y) := fun both => far both.1
  split
  · rename_i printed_
    rcases printed_ with ⟨same, wide⟩ | ⟨some_, few, _, given⟩ | same | ⟨far', _⟩
    · simp only at same wide; subst same
      have := Run.final_top (run := run) (x := x) (row := 0) wide (by omega)
      simp only [Int.natCast_zero] at this
      rw [this]
      rw [printed, ite_eq_right near]
      simp [Run.top, wide]
    · simp only at some_ few given
      have row : ((y.toNat : Nat) : Int) = y := by omega
      by_cases inside : run.Inside x
      · have := Run.final_top (run := run) (x := x) (row := y.toNat) (by omega) (by omega)
        rw [row] at this
        rw [this, Run.top, ite_eq_right (by omega), ite_eq_left inside, printed, ite_eq_right near, ite_eq_right (by simp only [Prod.mk.injEq]; omega), ite_eq_right (by simp only; omega),
          ite_eq_left (by simp only; omega)]
        simp only
        cases is_ : atTop inputs y.toNat with
        | some number => rw [form _ _ is_]; rfl
        | none =>
          obtain ⟨mark, is'⟩ := Option.ne_none_iff_exists'.mp (((given_ _).mp given).resolve_left (by simp [is_]))
          rw [(verdict_ _ _ is').1, (verdict_ _ _ is').2, is']
      · rw [printed, ite_eq_right near, ite_eq_right (by simp only [Prod.mk.injEq]; omega), ite_eq_right (by simp only; omega), ite_eq_right (by simp only; omega)]
        unfold Run.final
        rw [ite_eq_right near]
        split
        · rfl
        · first | rw [ite_eq_left (by simp only; omega)] | skip
          rw [Run.top, ite_eq_right (by simp only; omega), ite_eq_right inside]
    · cases same
      exact (ite_eq_right near).trans ((ite_eq_left rfl).trans (Run.phase_at (run := run) (turn := 0) (x := 0) (Nat.zero_le _) (by omega)).symm)
    · exact absurd far' far
  · rename_i not_
    simp only [Run.Printed, not_or, not_and] at not_
    rw [printed, ite_eq_right near, ite_eq_right not_.2.2.1, ite_eq_right (by simp only; intro here; exact not_.1 here.2.2 here.1 here.2.1)]
    split
    · rename_i here
      simp only at here
      have := not_.2.1 here.2.2.1 here.2.2.2 (by omega)
      rw [given_, not_or, Classical.not_not, Classical.not_not] at this
      simp only [this.1, this.2]; rfl
    · rfl

/-- What the page shows in the end: every number of the form in its row, and the other marks, each alone in its row. -/
structure Ended (places : Nat) (form : Nat → Option Nat) (verdict : Nat → Option (Nat × Nat)) (text : List Letter) (last : Page Mark) : Prop where
  number : ∀ row value, form row = some value → last.Shows (inRow digit (fun column => (-1 - (column : Int), (row : Int))) places value)
  said : ∀ row place value, verdict row = some (place, value) → last.at (-1 - place, (row : Int)) = some (Mark.verdict value)
  alone : ∀ row place value, verdict row = some (place, value) → ∀ x : Int, x < 8 → x ≠ -1 - place → last.at (x, (row : Int)) = none
  text : ∀ index : Nat, last.at (8 + (index : Int), 0) = (text[index]?).map (·.mark)

/-- The first frame has no numbers yet. Work with a text starts from a page with a text. -/
def Run.Begins (run : Run) (page : Page Mark) : Prop := (∀ index, run.regs 0 index = none) ∧ (run.text ≠ [] → page.at (8, 0) ≠ none)

/-- Work through these phases starts from this page, and in the end the page shows what it should. -/
theorem Does.ends {phases : List (Nat × Phase)} {places name : Nat} {inputs : List Nat} {marks : List (Nat × Nat × Nat)} {form : Nat → Option Nat} {verdict : Nat → Option (Nat × Nat)}
    {filled : List Nat} {todo : List Letter} (does : Does phases places name [] filled form verdict ⟨[], text, todo⟩) (every : ∀ row, row ∈ filled ↔ atTop inputs row ≠ none ∨ formOf marks row ≠ none)
    (same : ∀ row number, atTop inputs row = some number → form row = some number) (same' : ∀ row mark, formOf marks row = some mark → verdict row = some mark) :
    ∃ run : Run, run.Follows phases ∧ (sheet places name inputs marks text).at = run.shown ∧ run.Begins (sheet places name inputs marks text) ∧
      ∀ last : Page Mark, last.at = run.final → Ended places form verdict (text ++ todo) last := by
  obtain ⟨run, rfl, rfl, regs, given_, rfl, rfl, ⟨text_, reads, writes⟩, follows⟩ := does
  have text_ : run.text = text ++ todo := text_
  have question := sheet_shown follows (text := text) (fun row => by rw [given_]; exact every row) same (fun row mark is_ => ⟨(follows.said row mark (same' _ _ is_)).2.2.1, same' _ _ is_⟩) text_ reads (by simpa using writes)
  refine ⟨run, follows, question, ⟨fun index => by rw [regs]; rfl, fun some_ => ?_⟩, fun last ends => ⟨fun row value is_ => ?_, fun row place value is_ => ?_, fun row place value is_ x near off => ?_, fun index => ?_⟩⟩
  · have started := Run.text_starts follows some_
    rw [writes] at started
    have some_ : 0 < text.length := by simpa using started
    rw [sheet_at, printed, ite_eq_left (by decide), printedText, ite_eq_left rfl]
    simp [List.getElem?_eq_getElem some_]
  · obtain ⟨some_, few, _⟩ := follows.written row (by simp [is_])
    refine shows_row.mpr fun column few' => ?_
    rw [ends]
    split
    · rename_i less
      have := (Run.form_at follows (x := -1 - column) (by omega) is_).1
      rw [this, Run.write, show (-1 - (-1 - (column : Int))).toNat = column by omega]
    · rw [Run.final_top (by omega) few, Run.top, ite_eq_right (by omega), ite_eq_right (by omega)]
  · obtain ⟨some_, few, none_, fits, _⟩ := follows.said row _ is_
    simp only at fits
    rw [ends, Run.final_top (by omega) few, Run.top, ite_eq_right (by omega), ite_eq_left (by omega), none_, is_, Option.bind_some, ite_eq_left rfl]
  · obtain ⟨some_, few, none_, _⟩ := follows.said row _ is_
    rw [ends]
    by_cases wide : run.Wide x
    · rw [Run.final_top wide few, Run.top, ite_eq_right (by omega), none_, is_]; simp [off]
    · cases here : run.final (x, (row : Int)) with
      | none => rfl
      | some mark => exact absurd (Run.final_some here near).1 wide
  · rw [ends]; unfold Run.final Run.side
    rw [ite_eq_left (by simp only; omega), ite_eq_left rfl, text_]
    simp only [show (8 + (index : Int) - 8).toNat = index by omega]

/-! Tasks. -/

/-- Work through these phases leads from this question to this answer. Whoever knows the rules that it uses always gets there (`ComesTo.settles`). -/
def ComesTo {Input Output : Type} (phases : List (Nat × Phase)) (written : Notation Input Output Mark) (input : Input) (output : Output) : Prop :=
  ∃ run : Run, run.Follows phases ∧ (written.question input).at = run.shown ∧ run.Begins (written.question input) ∧ ∀ last : Page Mark, last.at = run.final → last.Shows (written.toLayout.answer input output)

/-- Work can go through the same phases when more of them are known. -/
theorem Run.Follows.wider {run : Run} {phases more : List (Nat × Phase)} (follows : run.Follows phases) (named : Named more) (wider : ∀ entry ∈ phases, entry ∈ more) : run.Follows more :=
  { follows with
    known := fun turn made => wider _ (follows.known turn made)
    only := fun turn made _ other => named.only (wider _ (follows.known turn made)) other }

/-- Knowing the rules that the work uses is enough, and it doesn't matter which other rules for phases are known. -/
theorem ComesTo.settles {Input Output : Type} {phases more : List (Nat × Phase)} {written : Notation Input Output Mark} {input : Input} {output : Output} (comes : ComesTo phases written input output)
    (named : Named more) (wider : ∀ entry ∈ phases, entry ∈ more) {all : List (Step Mark)} (has : ∀ step, Uses phases ((written.question input).at (8, 0) ≠ none) step → step ∈ all) (only : ∀ step ∈ all, step ∈ rules more) :
    ∃ final needs, Settles all (written.question input) final needs ∧ ∀ last : Page Mark, last.at = final → last.Shows (written.toLayout.answer input output) := by
  obtain ⟨run, follows, shown, ⟨first, text⟩, ends⟩ := comes
  exact ⟨_, _, run.settles follows (follows.wider named wider) (fun step uses => has step (uses.more text)) only first shown, ends⟩

theorem sheet_shows {places name : Nat} {inputs : List Nat} {marks : List (Nat × Nat × Nat)} {index number : Nat} (few : index < 15) (is_ : inputs[index]? = some number) :
    (sheet places name inputs marks text).Shows (inRow digit (fun column => (-1 - (column : Int), (index : Int) + 1)) places number) := by
  refine shows_row.mpr fun column few' => ?_
  rw [sheet_at, printed, ite_eq_right (by simp only; omega), ite_eq_right (by simp only [Prod.mk.injEq]; omega), ite_eq_right (by simp only; omega)]
  by_cases less : column < places
  · rw [ite_eq_left (by simp only; omega), ite_eq_left less]
    simp only [show ((index : Int) + 1).toNat = index + 1 by omega, atTop, is_, show (-1 - (-1 - (column : Int))).toNat = column by omega]
  · rw [ite_eq_right (by simp only; omega), ite_eq_right less]

/-- The same page can't have two questions on it. -/
theorem sheet_once {places places' name name' : Nat} {inputs others : List Nat} {marks marks' : List (Nat × Nat × Nat)} {text text' : List Letter} (few : inputs.length ≤ 15) (same_ : inputs.length = others.length) (fits : ∀ number ∈ inputs, number < 10 ^ places)
    (fits' : ∀ number ∈ others, number < 10 ^ places') (some_ : 0 < places) (some_' : 0 < places') (same : (sheet places name inputs marks text).at = (sheet places' name' others marks' text').at) : inputs = others := by
  refine List.ext_getElem same_ fun index less less' => ?_
  have one := sheet_shows (places := places) (name := name) (marks := marks) (text := text) (Nat.lt_of_lt_of_le less few) (List.getElem?_eq_getElem less)
  have other := sheet_shows (places := places') (name := name') (marks := marks') (text := text') (Nat.lt_of_lt_of_le less few) (List.getElem?_eq_getElem less')
  simp only [Page.Shows, same] at one
  exact (row_once (stop := none) (fun same => by injection same) (fun _ => nofun) (width_le some_ (fits _ (List.getElem_mem _))) (width_le some_' (fits' _ (List.getElem_mem _))) one other).1

/-- A mark that is printed can be read. -/
theorem sheet_mark {places name : Nat} {inputs : List Nat} {marks : List (Nat × Nat × Nat)} {row place value : Nat} (is_ : formOf marks row = some (place, value)) (pos : 0 < row) (few : row < 16) (free : atTop inputs row = none) (fits : place < places) (x : Int) (near : x < 8 := by omega) :
    (sheet places name inputs marks text).at (x, row) = if x = -1 - place then some (verdict value) else none := by
  rw [sheet_at, printed, ite_eq_right (by simp only; omega), ite_eq_right (by simp only [Prod.mk.injEq]; omega), ite_eq_right (by simp only; omega)]
  simp only [Int.toNat_natCast, free, is_, Option.bind_some]
  by_cases at_ : x = -1 - place
  · rw [ite_eq_left (by omega)]
  · rw [ite_eq_right at_]; split <;> rfl

/-- An answer is there when each of its words is there. -/
theorem _root_.Ink.Layout.shows_all {Input Output : Type} {layout : Layout Input Output Mark} {input : Input} {output : Output} {page : Page Mark} : page.Shows (layout.answer input output) ↔
    ∀ index word, (layout.words output)[index]? = some word → page.Shows (write (layout.line input index) (fill layout.pad (layout.places input index) word)) := by
  simp only [Page.Shows, Layout.answer, List.mem_flatMap]
  constructor
  · intro shows index word is_ square member
    exact shows square ⟨(word, index), List.mem_zipIdx_iff_getElem?.mpr is_, member⟩
  · rintro shows square ⟨⟨word, index⟩, member, inside⟩
    exact shows index word (List.mem_zipIdx_iff_getElem?.mp member) square inside

/-- The rows of the question. -/
def rowsOf (count : Nat) : List Nat := (List.range count).map (· + 1)

theorem mem_rowsOf (inputs : List Nat) (row : Nat) : row ∈ rowsOf inputs.length ↔ atTop inputs row ≠ none := by
  cases row with
  | zero => simp [rowsOf, atTop]
  | succ row => simp [rowsOf, atTop]

theorem mem_marks {Value : Type} : ∀ {rows : List (Nat × Value)} {row : Nat}, row ∈ rows.map (·.1) ↔ formOf rows row ≠ none
  | [], _ => by simp [formOf]
  | (row', value) :: rows, row => by
    rw [List.map_cons, List.mem_cons, formOf, List.lookup_cons]
    by_cases same : row = row'
    · simp [same]
    · rw [show (row == row') = false by simpa using same]; simp only [same, false_or]; exact mem_marks

/-- The numbers of the question, one under the other below the line, with room for numbers of this many digits. There can be other marks in the rows below. The note at the start says what is asked. -/
structure Question (Input : Type) where
  name : Input → Nat
  inputs : Input → List Nat
  marks : Input → List (Nat × Nat × Nat) := fun _ => []
  text : Input → List Letter := fun _ => []
  places : Input → Nat
  count : Nat
  length_ : ∀ input, (inputs input).length = count
  few : count ≤ 15
  some_ : ∀ input, 0 < places input
  fits : ∀ input, ∀ number ∈ inputs input, number < 10 ^ places input
  same_ : ∀ one other, inputs one = inputs other → (sheet (places one) (name one) (inputs one) (marks one) (text one)).at = (sheet (places other) (name other) (inputs other) (marks other) (text other)).at → one = other

namespace Question

variable {Input : Type} (question : Question Input)

def page (input : Input) : Page Mark := sheet (question.places input) (question.name input) (question.inputs input) (question.marks input) (question.text input)

theorem differ {one other : Input} (same : (question.page one).at = (question.page other).at) : one = other :=
  question.same_ _ _ (sheet_once (by rw [question.length_]; exact question.few) (by rw [question.length_, question.length_]) (question.fits one) (question.fits other) (question.some_ one) (question.some_ other) same) same

/-- The rows that are filled from the start. -/
def filled (input : Input) : List Nat := rowsOf question.count ++ (question.marks input).map (·.1)

/-- The note at the start can be read off the page. -/
theorem _root_.Ink.Ledger.sheet_name {places places' name name' : Nat} {inputs others : List Nat} {marks marks' : List (Nat × Nat × Nat)} {text text' : List Letter}
    (same : (sheet places name inputs marks text).at = (sheet places' name' others marks' text').at) : name = name' := by
  have := congrFun same (0, 16)
  simp only [sheet_at, printed, show ¬ (8 ≤ (0 : Int) ∧ 0 ≤ (16 : Int)) by omega, ite_false, ite_true, Option.some.injEq, phase.injEq] at this
  exact this

/-- The text at the start can be read off the page. -/
theorem _root_.Ink.Ledger.sheet_text {places places' name name' : Nat} {inputs others : List Nat} {marks marks' : List (Nat × Nat × Nat)} {text text' : List Letter}
    (same : (sheet places name inputs marks text).at = (sheet places' name' others marks' text').at) : text = text' := by
  refine List.ext_getElem? fun index => ?_
  have := congrFun same (8 + (index : Int), 0)
  rw [sheet_at, sheet_at, printed, printed, ite_eq_left (by simp only; omega), ite_eq_left (by simp only; omega), printedText, printedText, ite_eq_left rfl, ite_eq_left rfl] at this
  simp only [show (8 + (index : Int) - 8).toNat = index by omega] at this
  cases one : text[index]? <;> cases other : text'[index]? <;> rw [one, other] at this <;> first | rfl | cases this | (injection this with this; rw [Letter.same this])

variable {Output : Type}

/-- The answer is a few numbers, in the rows from this one on. -/
def numbers (row : Nat) {answers : Nat} (results : Output → List Nat) (lengths : ∀ output, (results output).length = answers)
    (same : ∀ one other, results one = results other → one = other) : Notation Input Output Mark where
  question := question.page
  words output := (results output).map (number digit)
  pad := some (digit 0)
  line _ index column := (-1 - (column : Int), ((row + index : Nat) : Int))
  places input _ := question.places input
  questions_differ := question.differ
  answers_differ {input one other page} first second := by
    refine same _ _ (List.ext_getElem (by rw [lengths, lengths]) fun index less less' => ?_)
    have one := Layout.shows_all.mp first index _ (by rw [List.getElem?_map, List.getElem?_eq_getElem less]; rfl)
    have other := Layout.shows_all.mp second index _ (by rw [List.getElem?_map, List.getElem?_eq_getElem less']; rfl)
    exact total_once (fun same => by injection same) one other

/-- The answer is one mark in this row, such as yes or no. -/
def word (row : Nat) (code : Output → Nat) (same : ∀ one other, code one = code other → one = other) : Notation Input Output Mark where
  question := question.page
  words output := [[Mark.verdict (code output)]]
  line _ _ column := (-1 - (column : Int), (row : Int))
  questions_differ := question.differ
  answers_differ first second := by
    have := write_once (Layout.reads_one first rfl) (Layout.reads_one second rfl)
    simp only [fill, Option.map_none, Option.getD_none, List.append_nil, List.cons.injEq, Mark.verdict.injEq, and_true] at this
    exact same _ _ this

/-- The answer goes on after the text of the question. -/
def written (letters : Output → List Letter) (same : ∀ one other, letters one = letters other → one = other) : Notation Input Output Mark where
  question := question.page
  words output := [(letters output).map (·.mark)]
  line input _ place := (8 + ((question.text input).length : Int) + place, 0)
  questions_differ := question.differ
  answers_differ first second := by
    have := write_once (Layout.reads_one first rfl) (Layout.reads_one second rfl)
    simp only [fill, Option.map_none, Option.getD_none, List.append_nil] at this
    exact same _ _ ((List.map_inj_right fun _ _ => Letter.same).mp this)

end Question

section Comes

variable {Input Output : Type} {phases : List (Nat × Phase)} {question : Question Input} {row : Nat} {input : Input} {output : Output} {form : Nat → Option Nat} {verdict : Nat → Option (Nat × Nat)} {todo : List Letter}

theorem Question.ends (does : Does phases (question.places input) (question.name input) [] (question.filled input) form verdict ⟨[], question.text input, todo⟩) (asked : ∀ row number, atTop (question.inputs input) row = some number → form row = some number)
    (asked' : ∀ row mark, formOf (question.marks input) row = some mark → verdict row = some mark) : ∃ run : Run, run.Follows phases ∧ (question.page input).at = run.shown ∧
      run.Begins (question.page input) ∧ ∀ last : Page Mark, last.at = run.final → Ended (question.places input) form verdict (question.text input ++ todo) last :=
  does.ends (fun row => by rw [Question.filled, List.mem_append, ← question.length_ input, mem_rowsOf, mem_marks]) asked asked'

/-- The numbers of the finished form are the answer, whatever is written in the text on the way. -/
theorem ComesTo.numbers_after {answers : Nat} {results : Output → List Nat} {lengths : ∀ output, (results output).length = answers} {same : ∀ one other, results one = results other → one = other}
    (does : Does phases (question.places input) (question.name input) [] (question.filled input) form verdict ⟨[], question.text input, todo⟩) (asked : ∀ row number, atTop (question.inputs input) row = some number → form row = some number)
    (asked' : ∀ row mark, formOf (question.marks input) row = some mark → verdict row = some mark)
    (answer : ∀ index number, (results output)[index]? = some number → form (row + index) = some number ∧ number < 10 ^ question.places input) :
    ComesTo phases (question.numbers row results lengths same) input output := by
  obtain ⟨run, follows, shown, begins, ended⟩ := question.ends does asked asked'
  refine ⟨run, follows, shown, begins, fun last ends => Layout.shows_all.mpr fun index word is_ => ?_⟩
  simp only [Question.numbers, List.getElem?_map] at is_
  obtain ⟨value, is', rfl⟩ := Option.map_eq_some_iff.mp is_
  obtain ⟨there, small⟩ := answer index value is'
  simp only [Question.numbers]
  rw [write_total, Nat.max_eq_left (width_le (question.some_ input) small)]
  exact (ended last ends).number _ _ there

/-- The numbers of the finished form are the answer. -/
theorem ComesTo.numbers {answers : Nat} {results : Output → List Nat} {lengths : ∀ output, (results output).length = answers} {same : ∀ one other, results one = results other → one = other}
    (does : Does phases (question.places input) (question.name input) [] (question.filled input) form verdict ⟨[], question.text input, []⟩) (asked : ∀ row number, atTop (question.inputs input) row = some number → form row = some number)
    (asked' : ∀ row mark, formOf (question.marks input) row = some mark → verdict row = some mark)
    (answer : ∀ index number, (results output)[index]? = some number → form (row + index) = some number ∧ number < 10 ^ question.places input) :
    ComesTo phases (question.numbers row results lengths same) input output :=
  .numbers_after does asked asked' answer

/-- The mark in the finished form is the answer. -/
theorem ComesTo.word {code : Output → Nat} {same : ∀ one other, code one = code other → one = other}
    (does : Does phases (question.places input) (question.name input) [] (question.filled input) form verdict ⟨[], question.text input, []⟩) (asked : ∀ row number, atTop (question.inputs input) row = some number → form row = some number)
    (asked' : ∀ row mark, formOf (question.marks input) row = some mark → verdict row = some mark)
    (answer : verdict row = some (0, code output)) : ComesTo phases (question.word row code same) input output := by
  obtain ⟨run, follows, shown, begins, ended⟩ := question.ends does asked asked'
  refine ⟨run, follows, shown, begins, fun last ends => Layout.shows_one rfl (shows_write.mpr fun place few => ?_)⟩
  have few : place = 0 ∨ place = 1 := by simp [fill, Question.word] at few; omega
  rcases few with rfl | rfl
  · exact (ended last ends).said _ _ _ answer
  · exact (ended last ends).alone _ _ _ answer _ (by simp) (by simp)

/-- What is written after the text of the question is the answer. -/
theorem ComesTo.written {letters : Output → List Letter} {same : ∀ one other, letters one = letters other → one = other}
    (does : Does phases (question.places input) (question.name input) [] (question.filled input) form verdict ⟨[], question.text input, letters output⟩) (asked : ∀ row number, atTop (question.inputs input) row = some number → form row = some number)
    (asked' : ∀ row mark, formOf (question.marks input) row = some mark → verdict row = some mark) : ComesTo phases (question.written letters same) input output := by
  obtain ⟨run, follows, shown, begins, ended⟩ := question.ends does asked asked'
  refine ⟨run, follows, shown, begins, fun last ends => Layout.shows_one rfl (shows_write.mpr fun place _ => ?_)⟩
  have := (ended last ends).text ((question.text input).length + place)
  rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left] at this
  simp only [Question.written, fill, Option.map_none, Option.getD_none, List.append_nil, List.getElem?_map]
  rw [← this]; congr 1; simp only [Prod.mk.injEq, and_true]; omega

end Comes

end Ink.Ledger
