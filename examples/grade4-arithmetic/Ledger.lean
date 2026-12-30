import Dividing
import Calculating
import Adding
import Blocks

/-! Calculations one below the other.

Many tasks take several calculations. All of them are written in the same columns, with the units on the right. The numbers of the question stand at the top, under a
line, and results are written there too. From anywhere in a column, the learner can look up to the line and find these numbers again. Below, the work goes on in frames of
18 rows. A note at the start of a frame says what to do. A frame has the numbers that change on the way, and at most one addition, subtraction or multiplication by one digit. The notes and
numbers of the next frame come from this one.

Beside the calculations there can be a line of text, for what can have any length, such as an expression or a list. The learner reads it from left to right and writes on at its end. In every frame, one
note stands under the square to be read next, and one under the next blank.

What a task is made of is written as a list of phases. For each phase it says which numbers to calculate with, which numbers go on, what comes next, and what to write
under the line. `settles` proves once and for all that the work follows the phases. For a new task, only the numbers have to be thought about. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace Ink.Ledger

open Decimal Columns Columns.Mark Together

/-! The phases. -/

/-- What can stand in the text: digits and signs. -/
inductive Letter where
  | digit (value : Nat)
  | sign (value : Nat)
deriving DecidableEq

def Letter.mark : Letter → Mark
  | .digit value => .digit value
  | .sign value => .verdict value

theorem Letter.same {one other : Letter} (same : one.mark = other.mark) : one = other := by
  cases one <;> cases other <;> cases same <;> rfl

/-- Where a number comes from. -/
inductive Source where
  /-- One of the numbers of this frame. The first two are compared. -/
  | reg (index : Nat)
  /-- The result of the calculation in this frame. -/
  | result
  /-- A number under the line at the top. -/
  | form (row : Nat)
  /-- A number of this frame with a zero at the end, or without its last digit. -/
  | tenfold (index : Nat)
  | tenth (index : Nat)
  /-- A number of one digit that is always the same. -/
  | fixed (value : Nat)
  /-- Only the last digit of a number. -/
  | ones (index : Nat)
  /-- What the digit at this place is worth: the digit with zeros after it. -/
  | worth (place index : Nat)
  /-- A number with zeros in all places below this one. -/
  | above (place index : Nat)
  /-- 10, 100 and so on, with this many zeros. -/
  | power (place : Nat)
deriving DecidableEq

inductive Then where
  | stop
  | on (name : Nat)
  /-- It depends on which of the first two numbers is larger. -/
  | compared (name : Ordering → Nat)
  /-- A digit of this number says which phase comes next. A step of another task uses this to go back to that task. -/
  | back (index : Nat) (table : List (Nat × Nat)) (place : Nat := 0)
  /-- It depends on the column in which this mark stands in this row at the top, such as the point of a decimal. -/
  | seen (row value : Nat) (table : List (Nat × Nat))
  /-- It depends on the letter that is read in the text. -/
  | read (table : List (Letter × Nat))

/-- What to write at the end of the text. -/
inductive Put where
  | letter (letter : Letter)
  /-- One digit of a number. The marker is 1, 10, 100 and so on, and its 1 shows which digit. -/
  | digit (marker index : Nat)

structure Phase where
  /-- Whether to add, to take away or to multiply, and the two numbers. -/
  op : Option (Kind × Source × Source) := none
  /-- The numbers of the next frame. -/
  next : List (Nat × Source) := []
  /-- Numbers to write under the line at the top. -/
  writes : List (Nat × Source) := []
  /-- Marks to write there that aren't numbers: the row, the place in that row, and which mark. -/
  says : List (Nat × Nat × Nat) := []
  /-- One more mark for the text. -/
  puts : Option Put := none
  /-- Whether to go on to the next mark of the text afterwards. -/
  reads : Bool := false
  goes : Then := .stop

/-! The rules. -/

/-- A square at a known distance, or a square in this row under the line at the top, in this column or the one beside it. -/
inductive Place where
  | near (x y : Int)
  | top (x : Int) (row : Nat)

def Place.path : Place → Path
  | .near x y => walk (reach (x, y)) (x, y)
  | .top x row => walk (reach (x, 0)) (x, 0) ++ .last .up :: List.replicate row (.beside .level .on)

def Place.site (from_ : Site) : Place → Site
  | .near x y => shift from_ (x, y)
  | .top x row => (from_.1 + x, row)

/-- A rule for a column of a frame that begins with this note. -/
def anchored (name : Nat) (looks : List (Place × Mark)) (target : Place) (mark : Mark) : Step Mark :=
  along (([], some (phase name)) :: looks.map fun look => (look.1.path, some look.2)) target.path mark

/-- The row of a number in its frame. Row 3 has the notes for comparing. -/
def rowOf (index : Nat) : Int := if index < 2 then index + 1 else index + 3

/-- How to find a digit of this number. -/
def Source.looks : Source → List (List (Place × Mark) × Nat)
  | .reg index => (List.range 10).map fun value => ([(.near 0 (rowOf index), digit value)], value)
  | .result => (List.range 10).map fun value => ([(.near 0 16, digit value)], value)
  | .form row => (List.range 10).map fun value => ([(.top 0 row, digit value)], value)
  | .tenfold index => ([(.top 1 0, edge)], 0) :: (List.range 10).map fun value => ([(.near 1 (rowOf index), digit value)], value)
  | .tenth index => ([(.top (-1) 0, corner)], 0) :: (List.range 10).map fun value => ([(.near (-1) (rowOf index), digit value)], value)
  | .fixed value => [([(.top 1 0, edge)], value), ([(.top 1 0, line)], 0)]
  | .ones index => ([(.top 1 0, line)], 0) :: (List.range 10).map fun value => ([(.top 1 0, edge), (.near 0 (rowOf index), digit value)], value)
  | .worth place index => below place ++ ([(.top (place + 1) 0, line)], 0) :: (List.range 10).map fun value => ([(.top (place + 1) 0, edge), (.near 0 (rowOf index), digit value)], value)
  | .above place index => below place ++ (List.range 10).flatMap fun value => [edge, line].map fun end_ => ([(.top (place + 1) 0, end_), (.near 0 (rowOf index), digit value)], value)
  | .power place => below place ++ [([(.top (place + 1) 0, line)], 0), ([(.top (place + 1) 0, edge)], 1)]
where
  /-- Zeros in the places below this one. -/
  below (place : Nat) : List (List (Place × Mark) × Nat) := (List.range place).map fun (far : Nat) => ([(.top (far + 1) 0, edge)], 0)

def copy (name : Nat) (source : Source) (target : Place) : List (Step Mark) :=
  source.looks.map fun (looks, value) => anchored name ((.top 0 0, line) :: looks) target (digit value)

/-- The note stands over every column. In front of the numbers, the learner notes that nothing differs so far. -/
def begin_ (name : Nat) : List (Step Mark) :=
  [anchored name [(.top (-1) 0, line)] (.near (-1) 0) (phase name), anchored name [(.top (-1) 0, corner)] (.near (-1) 0) (phase name),
    anchored name [(.top 0 0, corner)] (.near 0 3) (noted .eq)]

/-- Write down both numbers, go over them from the left, and then write the sign. -/
def setUp (name : Nat) : Option (Kind × Source × Source) → List (Step Mark)
  | none => []
  | some (kind, first, second) => anchored name [(.top 0 0, corner)] (.near 0 17) ready ::
      anchored name [(.top 0 0, edge), (.near (-1) 17, ready)] (.near 0 13) (signOf kind) :: (copy name first (.near 0 13) ++ copy name second (.near 0 14))

def goOn (name : Nat) : Then → List (Step Mark)
  | .stop => []
  | .on next => [anchored name [(.top 0 0, edge)] (.near 0 18) (phase next)]
  | .compared next => [.lt, .eq, .gt].map fun which => anchored name [(.top 0 0, edge), (.near (-1) 3, noted which)] (.near 0 18) (phase (next which))
  | .back index table place => table.map fun (value, next) => anchored name [(.top 0 0, edge), (.near (-1 - place) (rowOf index), digit value)] (.near 0 18) (phase next)
  | .seen row value table => table.map fun (place, next) => anchored name [(.top 0 0, edge), (.top (-1 - place) row, verdict value)] (.near 0 18) (phase next)
  | .read _ => []

def numberRules (name : Nat) (what : Phase) : List (Step Mark) :=
  begin_ name ++ setUp name what.op ++ goOn name what.goes ++ (what.next.flatMap fun (index, source) => copy name source (.near 0 (18 + rowOf index))) ++
    (what.writes.flatMap fun (row, source) => copy name source (.top 0 row)) ++ what.says.map fun (row, place, value) => anchored name [(.top 0 0, edge)] (.top (-1 - place) row) (verdict value)

/-! The text. Its first mark is a few squares to the right of the line at the top. The note for reading is in row 4 of a frame, and the note for writing is in row 0. -/

/-- To the note for reading, from the right end of a frame. -/
def reader : Path := walk (reach (0, 4)) (0, 4) ++ [.last .right]
def writer : Path := [.last .right]

/-- To the first blank of the text: go up beside it. -/
def slot : Path := writer ++ [.beside .back .level, .last .up, .beside .on .level]

def tracing (name : Nat) (sees : List (Path × Mark)) (target : Path) (mark : Mark) : Step Mark :=
  along (([], some (phase name)) :: sees.map fun look => (look.1, some look.2)) target mark

/-- The letters that this can be. -/
def Put.letters : Put → List Letter
  | .letter one => [one]
  | .digit _ _ => (List.range 10).map .digit

def Put.rules (name : Nat) : Put → List (Step Mark)
  | .letter one => [tracing name [((Place.top 0 0).path, edge), (writer, head)] slot one.mark]
  | .digit marker index => (List.range 10).map fun value =>
      tracing name [((Place.near 0 (rowOf marker)).path, Mark.digit 1), ((Place.near 0 (rowOf index)).path, Mark.digit value), (writer, head)] slot (Mark.digit value)

/-- The note for writing goes on once the mark is there. -/
def carryWriter (name : Nat) : Option Put → List (Step Mark)
  | none => [tracing name [((Place.top 0 0).path, edge), (writer, head)] (writer ++ walk (reach (0, 18)) (0, 18)) head]
  | some put => put.letters.map fun letter =>
      tracing name [((Place.top 0 0).path, edge), (writer, head), (writer ++ [.last .up], letter.mark)] (writer ++ walk (reach (1, 18)) (1, 18)) head

def carryReader (name : Nat) (reads : Bool) : Step Mark :=
  let far : Int := if reads then 1 else 0
  tracing name [((Place.top 0 0).path, edge), (reader, head)] (reader ++ walk (reach (far, 18)) (far, 18)) head

def readOn (name : Nat) : Then → List (Step Mark)
  | .read table => table.map fun (letter, next) => tracing name [((Place.top 0 0).path, edge), (reader, head), (reader ++ [.last .up], letter.mark)] (Place.near 0 18).path (phase next)
  | _ => []

def textRules (name : Nat) (what : Phase) : List (Step Mark) :=
  (what.puts.map (·.rules name)).getD [] ++ readOn name what.goes ++ match what.goes with
    | .stop => []
    | _ => carryReader name what.reads :: carryWriter name what.puts

def phaseRules (name : Nat) (what : Phase) : List (Step Mark) := numberRules name what ++ textRules name what

/-- Going over the two numbers of a calculation. -/
def goingOver : List (Step Mark) := (List.range 10).flatMap fun first => (List.range 10).map fun second =>
  see [((0, 0), some ready), ((1, -4), some (digit first)), ((1, -3), some (digit second))] (1, 0) ready

/-- The first two numbers of a frame are compared from the left. As long as nothing differs, look at the next two digits. -/
def compareDigits (top bottom : Nat) : Step Mark := see [((0, 0), some (noted .eq)), ((1, -2), some (digit top)), ((1, -1), some (digit bottom))] (1, 0) (noted (compare top bottom))
/-- Once a digit differs, it stays decided. The other digits don't matter. -/
def decided (which : Ordering) (top : Nat) : Step Mark := see [((0, 0), some (noted which)), ((1, -2), some (digit top))] (1, 0) (noted which)

def comparing : List (Step Mark) := ((List.range 10).flatMap fun top => (List.range 10).map fun bottom => compareDigits top bottom) ++
  [.lt, .gt].flatMap fun which => (List.range 10).map fun top => decided which top

/-- What is new in work that goes through these phases. -/
def working (phases : List (Nat × Phase)) : List (Step Mark) := (phases.flatMap fun (name, what) => phaseRules name what) ++ goingOver

def rules (phases : List (Nat × Phase)) : List (Step Mark) := working phases ++ comparing ++ calculating

/-- The phase whose note this rule writes, if it writes one. -/
def leads (step : Step Mark) : Option Nat := match step.does with | .write _ (.mark (phase name)) => some name | _ => none

/-- The rules for this calculation. Adding 1, 10, 100 and so on takes only a part of column addition. -/
def opRules : Kind × Source × Source → List (Step Mark)
  | (.adds, _, .fixed 1) | (.adds, _, .power _) => addingOne
  | (kind, _, _) => kindRules kind

/-- The rules that are really used in work that goes only through these phases. A rule that goes on to a phase that isn't listed is left out, and so are the rules for the text if there isn't any. -/
inductive Uses (phases : List (Nat × Phase)) (text : Prop) : Step Mark → Prop
  | phase {name : Nat} {what : Phase} {step : Step Mark} : (name, what) ∈ phases → step ∈ numberRules name what → (∀ next, leads step = some next → ∃ other, (next, other) ∈ phases) → Uses phases text step
  | text {name : Nat} {what : Phase} {step : Step Mark} : text → (name, what) ∈ phases → step ∈ textRules name what → (∀ next, leads step = some next → ∃ other, (next, other) ∈ phases) → Uses phases text step
  | compares {name : Nat} {what : Phase} {source : Source} {step : Step Mark} : (name, what) ∈ phases → (1, source) ∈ what.next → step ∈ comparing → Uses phases text step
  | goes_over {name : Nat} {what : Phase} {step : Step Mark} : (name, what) ∈ phases → what.op ≠ none → step ∈ goingOver → Uses phases text step
  | calculates {name : Nat} {what : Phase} {op : Kind × Source × Source} {step : Step Mark} : (name, what) ∈ phases → what.op = some op → step ∈ opRules op → Uses phases text step

theorem Uses.more {phases : List (Nat × Phase)} {text text' : Prop} {step : Step Mark} (uses : Uses phases text step) (more : text → text') : Uses phases text' step := by
  cases uses with
  | phase known member next => exact .phase known member next
  | text some_ known member next => exact .text (more some_) known member next
  | compares known two member => exact .compares known two member
  | goes_over known op member => exact .goes_over known op member
  | calculates known op member => exact .calculates known op member

theorem copy_leads {name : Nat} {source : Source} {target : Place} : ∀ step ∈ copy name source target, leads step = none := by
  intro step member
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp member; rfl

/-! How the work goes. -/

/-- The phases that the work goes through, with the numbers in each frame, and what stands under the line in the end. -/
structure Run where
  /-- How many digits every number has. -/
  places : Nat
  last : Nat
  name : Nat → Nat
  what : Nat → Phase
  regs : Nat → Nat → Option Nat
  calculation : Nat → Option Calculation
  form : Nat → Option Nat
  /-- A mark in a row without a number: its place and which mark it is. -/
  verdict : Nat → Option (Nat × Nat)
  /-- The rows that belong to the question. -/
  given : Nat → Prop
  /-- The frame in which a row is written. -/
  when : Nat → Nat
  /-- The whole text in the end. There is none if this is empty. -/
  text : List Letter := []
  /-- Which mark of the text is read, and which is written, in each frame. -/
  reads : Nat → Nat := fun _ => 0
  writes : Nat → Nat := fun _ => 0
  /-- The frame in which a mark of the text is written. -/
  wrote : Nat → Nat := fun _ => 0

namespace Run

variable (run : Run)

/-- The number that this stands for in a frame with these numbers and this result. -/
def _root_.Ink.Ledger.Source.value (regs : Nat → Option Nat) (result : Option Nat) (form : Nat → Option Nat) : Source → Option Nat
  | .reg index => regs index
  | .result => result
  | .form row => form row
  | .tenfold index => (regs index).map (10 * ·)
  | .tenth index => (regs index).map (· / 10)
  | .fixed value => some value
  | .ones index => (regs index).map (· % 10)
  | .worth place index => (regs index).map fun number => digitOf number place * 10 ^ place
  | .above place index => (regs index).map fun number => number / 10 ^ place * 10 ^ place
  | .power place => some (1 * 10 ^ place)

/-- The number that this stands for, in this frame. -/
def value (turn : Nat) (source : Source) : Option Nat := source.value (run.regs turn) ((run.calculation turn).map (·.result)) run.form

/-- The number can be found while working on this frame. -/
def Ready (turn : Nat) : Source → Prop
  | .form row => run.given row ∨ run.when row < turn
  | .reg index | .tenfold index | .tenth index | .ones index | .worth _ index | .above _ index => index < 7
  | .fixed value => value < 10
  | _ => True

/-- The number is there, and it can be found. -/
def Finds (turn : Nat) (source : Source) (number : Nat) : Prop := run.value turn source = some number ∧ run.Ready turn source ∧ number < 10 ^ run.places

/-- The calculation in a frame is the one that its phase asks for. -/
def _root_.Ink.Ledger.Asked (places : Nat) (finds : Source → Nat → Prop) : Option (Kind × Source × Source) → Option Calculation → Prop
  | none, none => True
  | some (kind, one, other), some calculation => calculation.kind = kind ∧ calculation.places = places ∧ one ≠ .result ∧ other ≠ .result ∧
      finds one calculation.first ∧ finds other calculation.second ∧ calculation.result < 10 ^ places
  | _, _ => False

/-- This is the mark to write, with these numbers in the frame. -/
def _root_.Ink.Ledger.Put.Says (places : Nat) (regs : Nat → Option Nat) : Put → Letter → Prop
  | .letter letter, other => other = letter
  | .digit marker index, letter => marker < 7 ∧ index < 7 ∧ ∃ place number, place < places ∧ regs marker = some (10 ^ place) ∧ regs index = some number ∧ letter = .digit (digitOf number place)

/-- From here on, the work follows these phases. -/
structure Follows (phases : List (Nat × Phase)) : Prop where
  some_ : 0 < run.places
  known : ∀ turn ≤ run.last, (run.name turn, run.what turn) ∈ phases
  only : ∀ turn ≤ run.last, ∀ other, (run.name turn, other) ∈ phases → other = run.what turn
  fits : ∀ index number, run.regs 0 index = some number → number < 10 ^ run.places
  small : ∀ row number, run.form row = some number → number < 10 ^ run.places
  next : ∀ turn < run.last, ∀ index source, (index, source) ∈ (run.what turn).next → index < 7 ∧ ∃ number, run.regs (turn + 1) index = some number ∧ run.Finds turn source number
  from_ : ∀ turn < run.last, ∀ index number, run.regs (turn + 1) index = some number → ∃ source, (index, source) ∈ (run.what turn).next
  goes : ∀ turn < run.last, match (run.what turn).goes with
    | .stop => False
    | .on next => run.name (turn + 1) = next
    | .compared next => ∃ one other, run.regs turn 0 = some one ∧ run.regs turn 1 = some other ∧ run.name (turn + 1) = next (compare one other)
    | .back index table place => index < 7 ∧ place < run.places ∧ (table.map (·.1)).Nodup ∧ ∃ number, run.regs turn index = some number ∧ (digitOf number place, run.name (turn + 1)) ∈ table
    | .seen row value table => row < 16 ∧ (run.given row ∨ run.when row < turn) ∧ (table.map (·.1)).Nodup ∧ ∃ place, run.verdict row = some (place, value) ∧ (place, run.name (turn + 1)) ∈ table
    | .read table => run.reads turn < run.writes turn ∧ (table.map (·.1)).Nodup ∧ ∃ letter, run.text[run.reads turn]? = some letter ∧ (letter, run.name (turn + 1)) ∈ table
  stops : (run.what run.last).goes = .stop ∧ (run.what run.last).next = []
  op : ∀ turn ≤ run.last, Asked run.places (run.Finds turn) (run.what turn).op (run.calculation turn)
  writes : ∀ turn ≤ run.last, ∀ row source, (row, source) ∈ (run.what turn).writes → 0 < row ∧ row < 16 ∧ ¬ run.given row ∧ ∃ number, run.form row = some number ∧ run.Finds turn source number
  says : ∀ turn ≤ run.last, ∀ row mark, (row, mark) ∈ (run.what turn).says → 0 < row ∧ row < 16 ∧ run.verdict row = some mark
  written : ∀ row, run.form row ≠ none → 0 < row ∧ row < 16 ∧ (run.given row ∨ run.when row ≤ run.last ∧ ∃ source, (row, source) ∈ (run.what (run.when row)).writes)
  said : ∀ row mark, run.verdict row = some mark → 0 < row ∧ row < 16 ∧ run.form row = none ∧ mark.1 < run.places ∧ (run.given row ∨ run.when row ≤ run.last ∧ (row, mark) ∈ (run.what (run.when row)).says)
  reads : ∀ turn < run.last, run.reads (turn + 1) = run.reads turn + if (run.what turn).reads then 1 else 0
  writer : ∀ turn < run.last, run.writes (turn + 1) = run.writes turn + if (run.what turn).puts.isSome then 1 else 0
  puts : ∀ turn ≤ run.last, ∀ put, (run.what turn).puts = some put → 0 < run.writes turn ∧ ∃ letter, run.text[run.writes turn]? = some letter ∧ put.Says run.places (run.regs turn) letter
  asked : run.writes 0 ≤ run.text.length
  wrote : ∀ index < run.text.length, index < run.writes 0 ∨ run.wrote index ≤ run.last ∧ run.writes (run.wrote index) = index ∧ (run.what (run.wrote index)).puts.isSome

/-! The finished page. -/

/-- The columns between the margins. -/
abbrev Inside (x : Int) : Prop := -run.places ≤ x ∧ x < 0
abbrev Wide (x : Int) : Prop := -run.places - 1 ≤ x ∧ x ≤ 0

def write (x : Int) (number : Nat) : Option Mark := some (digit (digitOf number (-1 - x).toNat))

def top (x : Int) (row : Nat) : Option Mark :=
  if row = 0 then if x = 0 then some edge else if x = -run.places - 1 then some corner else some line
  else if run.Inside x then match run.form row with
    | some number => write x number
    | none => (run.verdict row).bind fun mark => if x = -1 - mark.1 then some (Mark.verdict mark.2) else none
  else none

def frame (turn : Nat) (x row : Int) : Option Mark :=
  if row = 0 then some (phase (run.name turn))
  else if row = 3 ∧ x = -run.places - 1 then some (noted .eq)
  else if row = 1 ∨ row = 2 then if run.Inside x then (run.regs turn (row.toNat - 1)).bind (write x) else none
  else if 5 ≤ row ∧ row ≤ 9 then if run.Inside x then (run.regs turn (row.toNat - 3)).bind (write x) else none
  else if row = 3 then if run.Inside x then match run.regs turn 0, run.regs turn 1 with
      | some one, some other => some (noted (compare (one / 10 ^ (-1 - x).toNat) (other / 10 ^ (-1 - x).toNat)))
      | _, _ => none
    else none
  else if row = 17 then if x < 0 ∧ (run.calculation turn).isSome then some ready else none
  else if row = 4 then none
  else (run.calculation turn).bind (·.final (x, row - 13))

/-- A square of a frame. -/
def spot (turn : Nat) (x row : Int) : Site := (x, 16 + 18 * (turn : Int) + row)

/-- The text and its notes. -/
def side (x y : Int) : Option Mark :=
  if y = 0 then (run.text[(x - 8).toNat]?).map (·.mark)
  else if run.text = [] ∨ y < 16 then none
  else let turn := ((y - 16) / 18).toNat
    if turn ≤ run.last ∧ ((y - 16) % 18 = 0 ∧ x = 8 + run.writes turn ∨ (y - 16) % 18 = 4 ∧ x = 8 + run.reads turn) then some head else none

def final (site : Site) : Option Mark :=
  if 8 ≤ site.1 ∧ 0 ≤ site.2 then run.side site.1 site.2
  else if ¬ run.Wide site.1 ∨ site.2 < 0 then none
  else if site.2 < 16 then run.top site.1 site.2.toNat
  else let turn := ((site.2 - 16) / 18).toNat
    if turn ≤ run.last then run.frame turn site.1 ((site.2 - 16) % 18) else none

/-- What is printed: the line at the top, the numbers of the question, the first note, and the text of the question with its notes. -/
def Printed (site : Site) : Prop := (site.2 = 0 ∧ run.Wide site.1) ∨ (0 < site.2 ∧ site.2 < 16 ∧ site.1 < 8 ∧ run.given site.2.toNat) ∨ site = (0, 16) ∨
  (8 ≤ site.1 ∧ (site.2 = 0 ∧ site.1 < 8 + run.writes 0 ∨ site.2 = 16 ∨ site.2 = 20))

/-- The squares for the two numbers of a calculation. -/
def Number (turn : Nat) (other : Site) : Prop := ∃ x row, other = spot turn x row ∧ run.Inside x ∧ (row = 13 ∨ row = 14)

/-- Before the sign is written, both numbers are there. Everything else in the calculation comes after the sign. The note for writing comes after the mark before it. -/
def needs (site other : Site) : Prop := (∃ turn ≤ run.last, 0 < turn ∧ run.text ≠ [] ∧ site = spot turn (8 + run.writes turn) 0 ∧ other = (7 + (run.writes turn : Int), 0)) ∨ ∃ turn ≤ run.last, (run.calculation turn).isSome ∧
  ((∃ x x' row, site = spot turn x 17 ∧ other = spot turn x' row ∧ run.Inside x' ∧ x' ≤ x ∧ (row = 13 ∨ row = 14)) ∨
    (∃ x row, site = spot turn x row ∧ 10 ≤ row ∧ row ≤ 16 ∧ ¬ (run.Inside x ∧ (row = 13 ∨ row = 14)) ∧
      (run.Number turn other ∨ ¬ (x = 0 ∧ row = 13) ∧ other = spot turn 0 13)))

section Final

variable {run} {turn : Nat} {x y row : Int}

theorem spot_same {turn' : Nat} {x' row' : Int} (low : 0 ≤ row) (high : row < 18) (low' : 0 ≤ row') (high' : row' < 18) (same : spot turn x row = spot turn' x' row') :
    turn = turn' ∧ x = x' ∧ row = row' := by
  simp only [spot, Prod.mk.injEq] at same; omega

theorem spot_of (low : 16 ≤ y) : ∃ turn row, (x, y) = spot turn x row ∧ 0 ≤ row ∧ row < 18 :=
  ⟨((y - 16) / 18).toNat, (y - 16) % 18, by simp only [spot, Prod.mk.injEq, true_and]; omega, by omega, by omega⟩

theorem near_site {far : Int} : Place.site (spot turn x 0) (.near far row) = spot turn (x + far) row := by
  simp only [Place.site, shift, spot, Int.add_zero]

theorem final_top {row : Nat} (wide : run.Wide x) (few : row < 16) : run.final (x, row) = run.top x row := by
  unfold final
  rw [ite_eq_right (by simp only; omega), ite_eq_right (by simp only; omega), ite_eq_left (by simp only; omega)]
  rfl

theorem final_spot (made : turn ≤ run.last) (wide : run.Wide x) (low : 0 ≤ row) (high : row < 18) : run.final (spot turn x row) = run.frame turn x row := by
  have one : ((16 + 18 * (turn : Int) + row - 16) / 18).toNat = turn := by omega
  have two : (16 + 18 * (turn : Int) + row - 16) % 18 = row := by omega
  unfold final spot
  simp only [one, two]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left made]

/-- In the text and its notes, there are only letters and heads. -/
theorem side_some {site : Site} {mark : Mark} (here : run.final site = some mark) (far : 8 ≤ site.1) :
    (site.2 = 0 ∧ ∃ letter, run.text[(site.1 - 8).toNat]? = some letter ∧ mark = letter.mark) ∨
      (run.text ≠ [] ∧ mark = head ∧ ∃ turn ≤ run.last, site = spot turn (8 + run.writes turn) 0 ∨ site = spot turn (8 + run.reads turn) 4) := by
  obtain ⟨x, y⟩ := site
  simp only at far ⊢
  unfold final at here
  split at here
  · unfold side at here
    simp only at here
    split at here
    · obtain ⟨letter, is_, rfl⟩ := Option.map_eq_some_iff.mp here
      exact .inl ⟨by assumption, letter, is_, rfl⟩
    · split at here
      · cases here
      · rename_i some_
        simp only [not_or] at some_
        split at here
        · rename_i at_
          cases here
          refine .inr ⟨some_.1, rfl, _, at_.1, at_.2.imp ?_ ?_⟩ <;> rintro ⟨_, same⟩ <;> simp only [spot, Prod.mk.injEq] <;> omega
        · cases here
  · rename_i low
    simp only at low
    rw [ite_eq_left (.inr (by simp only; omega))] at here; cases here

/-- Marks that aren't in the text. -/
def _root_.Ink.Ledger.Outside (mark : Mark) : Prop := mark ≠ head ∧ ∀ letter : Letter, mark ≠ letter.mark

theorem near_of {site : Site} {mark : Mark} (here : run.final site = some mark) (outside : Outside mark) : site.1 < 8 :=
  Int.not_le.mp fun far => by
    rcases side_some here far with ⟨_, letter, _, is_⟩ | ⟨_, is_, _⟩
    · exact outside.2 _ is_
    · exact outside.1 is_

macro "no_letter" : term => `(⟨nofun, fun letter => by cases letter <;> nofun⟩)

/-- Beside a frame, only the rows with the notes for the text are used. -/
theorem near_spot {turn : Nat} {x row : Int} {mark : Mark} (here : run.final (spot turn x row) = some mark) (low : 0 < row) (high : row < 18) (free : row ≠ 4) : x < 8 :=
  Int.not_le.mp fun far => by
    rcases side_some here far with ⟨same, _⟩ | ⟨_, _, turn', _, same | same⟩ <;> simp only [spot, Prod.mk.injEq] at same <;> omega

/-- Every other mark is either under the line at the top or in a frame. -/
theorem final_some {site : Site} {mark : Mark} (here : run.final site = some mark) (near : site.1 < 8) : run.Wide site.1 ∧
    ((∃ row : Nat, row < 16 ∧ site.2 = row ∧ run.top site.1 row = some mark) ∨
      ∃ turn row, turn ≤ run.last ∧ site = spot turn site.1 row ∧ 0 ≤ row ∧ row < 18 ∧ run.frame turn site.1 row = some mark) := by
  obtain ⟨x, y⟩ := site
  unfold final at here
  rw [ite_eq_right (by simp only at near ⊢; omega)] at here
  split at here
  · cases here
  · rename_i wide
    simp only at wide here ⊢
    refine ⟨by omega, ?_⟩
    split at here
    · exact .inl ⟨y.toNat, by omega, by omega, here⟩
    · split at here
      · exact .inr ⟨_, (y - 16) % 18, by assumption, by simp only [spot, Prod.mk.injEq, true_and]; omega, by omega, by omega, here⟩
      · cases here

theorem frame_cases {mark : Mark} (low : 0 ≤ row) (high : row < 18) (here : run.frame turn x row = some mark) :
    (row = 0 ∧ mark = phase (run.name turn)) ∨ (row = 3 ∧ x = -run.places - 1 ∧ mark = noted .eq) ∨
    (∃ index < 7, row = rowOf index ∧ run.Inside x ∧ ∃ number, run.regs turn index = some number ∧ mark = digit (digitOf number (-1 - x).toNat)) ∨
    (row = 3 ∧ run.Inside x ∧ ∃ first second, run.regs turn 0 = some first ∧ run.regs turn 1 = some second ∧
      mark = noted (compare (first / 10 ^ (-1 - x).toNat) (second / 10 ^ (-1 - x).toNat))) ∨
    (row = 17 ∧ x < 0 ∧ (run.calculation turn).isSome ∧ mark = ready) ∨
    (10 ≤ row ∧ row ≤ 16 ∧ ∃ calculation, run.calculation turn = some calculation ∧ calculation.final (x, row - 13) = some mark) := by
  have get : ∀ {index : Nat}, index < 7 → row = rowOf index → run.Inside x → (run.regs turn index).bind (write x) = some mark →
      ∃ index < 7, row = rowOf index ∧ run.Inside x ∧ ∃ number, run.regs turn index = some number ∧ mark = digit (digitOf number (-1 - x).toNat) := by
    intro index few at_ inside here
    obtain ⟨number, is_, here⟩ := Option.bind_eq_some_iff.mp here
    cases here; exact ⟨index, few, at_, inside, number, is_, rfl⟩
  unfold frame at here
  split at here
  · cases here; exact .inl ⟨by assumption, rfl⟩
  split at here
  · rename_i at_; cases here; exact .inr (.inl ⟨at_.1, at_.2, rfl⟩)
  split at here
  · split at here
    · exact .inr (.inr (.inl (get (by omega) (by simp only [rowOf]; split <;> omega) (by assumption) here)))
    · cases here
  split at here
  · split at here
    · exact .inr (.inr (.inl (get (by omega) (by simp only [rowOf]; split <;> omega) (by assumption) here)))
    · cases here
  split at here
  · split at here
    · split at here
      · cases here; exact .inr (.inr (.inr (.inl ⟨by assumption, by assumption, _, _, by assumption, by assumption, rfl⟩)))
      · cases here
    · cases here
  split at here
  · split at here
    · rename_i is_; cases here; exact .inr (.inr (.inr (.inr (.inl ⟨by assumption, is_.1, is_.2, rfl⟩))))
    · cases here
  split at here
  · cases here
  · obtain ⟨calculation, is_, here⟩ := Option.bind_eq_some_iff.mp here
    exact .inr (.inr (.inr (.inr (.inr ⟨by omega, by omega, calculation, is_, here⟩))))

theorem top_cases {row : Nat} {mark : Mark} (here : run.top x row = some mark) :
    (row = 0 ∧ (x = 0 ∧ mark = edge ∨ x ≠ 0 ∧ x = -run.places - 1 ∧ mark = corner ∨ x ≠ 0 ∧ x ≠ -run.places - 1 ∧ mark = line)) ∨
    (0 < row ∧ run.Inside x ∧ ((∃ number, run.form row = some number ∧ mark = digit (digitOf number (-1 - x).toNat)) ∨
      run.form row = none ∧ ∃ place value, run.verdict row = some (place, value) ∧ x = -1 - place ∧ mark = Mark.verdict value)) := by
  unfold top at here
  split at here
  · refine .inl ⟨by assumption, ?_⟩
    split at here
    · cases here; exact .inl ⟨by assumption, rfl⟩
    · split at here
      · cases here; exact .inr (.inl ⟨by assumption, by assumption, rfl⟩)
      · cases here; exact .inr (.inr ⟨by assumption, by assumption, rfl⟩)
  · split at here
    · refine .inr ⟨by omega, by assumption, ?_⟩
      split at here
      · cases here; exact .inl ⟨_, by assumption, rfl⟩
      · obtain ⟨⟨place, value⟩, is_, here⟩ := Option.bind_eq_some_iff.mp here
        split at here
        · cases here; exact .inr ⟨by assumption, place, value, is_, by assumption, rfl⟩
        · cases here
    · cases here

/-- Which marks are only in one place. -/
theorem of_phase {site : Site} {name : Nat} (here : run.final site = some (phase name)) : ∃ turn ≤ run.last, site = spot turn site.1 0 ∧ run.Wide site.1 ∧ name = run.name turn := by
  obtain ⟨wide, ⟨row, _, _, here⟩ | ⟨turn, row, made, at_, low, high, here⟩⟩ := final_some here (near_of here no_letter)
  · rcases top_cases here with ⟨_, ⟨_, is_⟩ | ⟨_, _, is_⟩ | ⟨_, _, is_⟩⟩ | ⟨_, _, ⟨_, _, is_⟩ | ⟨_, _, _, _, _, is_⟩⟩ <;> cases is_
  · rcases frame_cases low high here with ⟨rfl, is_⟩ | ⟨_, _, is_⟩ | ⟨_, _, _, _, _, _, is_⟩ | ⟨_, _, _, _, _, _, is_⟩ | ⟨_, _, _, is_⟩ | ⟨_, _, _, _, here⟩
    · cases is_; exact ⟨turn, made, at_, wide, rfl⟩
    all_goals first | cases is_ | exact (Calculation.only here).elim

theorem of_noted {site : Site} {which : Ordering} (here : run.final site = some (noted which)) : ∃ turn ≤ run.last, site = spot turn site.1 3 ∧
    (site.1 = -run.places - 1 ∧ which = .eq ∨ run.Inside site.1 ∧
      ∃ first second, run.regs turn 0 = some first ∧ run.regs turn 1 = some second ∧ which = compare (first / 10 ^ (-1 - site.1).toNat) (second / 10 ^ (-1 - site.1).toNat)) := by
  obtain ⟨wide, ⟨row, _, _, here⟩ | ⟨turn, row, made, at_, low, high, here⟩⟩ := final_some here (near_of here no_letter)
  · rcases top_cases here with ⟨_, ⟨_, is_⟩ | ⟨_, _, is_⟩ | ⟨_, _, is_⟩⟩ | ⟨_, _, ⟨_, _, is_⟩ | ⟨_, _, _, _, _, is_⟩⟩ <;> cases is_
  · rcases frame_cases low high here with ⟨rfl, is_⟩ | ⟨rfl, left_, is_⟩ | ⟨_, _, _, _, _, _, is_⟩ | ⟨rfl, inside, first, second, one, two, is_⟩ | ⟨_, _, _, is_⟩ | ⟨_, _, _, _, here⟩
    · cases is_
    · cases is_; exact ⟨turn, made, at_, .inl ⟨left_, rfl⟩⟩
    · cases is_
    · cases is_; exact ⟨turn, made, at_, .inr ⟨inside, first, second, one, two, rfl⟩⟩
    all_goals first | cases is_ | exact (Calculation.only here).elim

theorem of_ready {site : Site} (here : run.final site = some ready) : ∃ turn ≤ run.last, site = spot turn site.1 17 ∧ run.Wide site.1 ∧ site.1 < 0 ∧ (run.calculation turn).isSome := by
  obtain ⟨wide, ⟨row, _, _, here⟩ | ⟨turn, row, made, at_, low, high, here⟩⟩ := final_some here (near_of here no_letter)
  · rcases top_cases here with ⟨_, ⟨_, is_⟩ | ⟨_, _, is_⟩ | ⟨_, _, is_⟩⟩ | ⟨_, _, ⟨_, _, is_⟩ | ⟨_, _, _, _, _, is_⟩⟩ <;> cases is_
  · rcases frame_cases low high here with ⟨rfl, is_⟩ | ⟨rfl, left_, is_⟩ | ⟨_, _, _, _, _, _, is_⟩ | ⟨rfl, _, _, _, _, _, is_⟩ | ⟨rfl, left_, some_, is_⟩ | ⟨_, _, _, _, here⟩
    · cases is_
    · cases is_
    · cases is_
    · cases is_
    · exact ⟨turn, made, at_, wide, left_, some_⟩
    · exact (Calculation.only here).elim

/-- A mark of a calculation. -/
theorem of_own {site : Site} {mark : Mark} {row' : Int} (own : Calculation.own mark = some row') (here : run.final site = some mark) : ∃ turn ≤ run.last, ∃ row, site = spot turn site.1 row ∧
    10 ≤ row ∧ row ≤ 16 ∧ ∃ calculation, run.calculation turn = some calculation ∧ calculation.final (site.1, row - 13) = some mark := by
  obtain ⟨wide, ⟨row, _, _, here⟩ | ⟨turn, row, made, at_, low, high, here⟩⟩ := final_some here (near_of here ⟨fun same => by (rw [same] at own; cases own), fun letter same => by (rw [same] at own; cases letter <;> cases own)⟩)
  · rcases top_cases here with ⟨_, ⟨_, is_⟩ | ⟨_, _, is_⟩ | ⟨_, _, is_⟩⟩ | ⟨_, _, ⟨_, _, is_⟩ | ⟨_, _, _, _, _, is_⟩⟩ <;> cases is_ <;> cases own
  · rcases frame_cases low high here with ⟨rfl, is_⟩ | ⟨rfl, left_, is_⟩ | ⟨_, _, _, _, _, _, is_⟩ | ⟨rfl, _, _, _, _, _, is_⟩ | ⟨rfl, left_, some_, is_⟩ | ⟨low, high, calculation, is_, here⟩
    · cases is_; cases own
    · cases is_; cases own
    · cases is_; cases own
    · cases is_; cases own
    · cases is_; cases own
    · exact ⟨turn, made, row, at_, low, high, calculation, is_, here⟩

/-! What stands in the squares of a frame. -/

theorem phase_at (made : turn ≤ run.last) (wide : run.Wide x) : run.final (spot turn x 0) = some (phase (run.name turn)) := by
  rw [final_spot made wide (by omega) (by omega)]; simp [frame]

theorem reg_at {index : Nat} (made : turn ≤ run.last) (wide : run.Wide x) (few : index < 7) :
    run.final (spot turn x (rowOf index)) = if run.Inside x then (run.regs turn index).bind (write x) else none := by
  rw [final_spot made wide (by simp only [rowOf]; split <;> omega) (by simp only [rowOf]; split <;> omega)]
  match index, few with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ => simp [frame, rowOf]

theorem noted_at {first second : Nat} (made : turn ≤ run.last) (inside : run.Inside x) (one : run.regs turn 0 = some first) (two : run.regs turn 1 = some second) :
    run.final (spot turn x 3) = some (noted (compare (first / 10 ^ (-1 - x).toNat) (second / 10 ^ (-1 - x).toNat))) := by
  rw [final_spot made (by omega) (by omega) (by omega)]
  have off : x ≠ -(run.places : Int) - 1 := by omega
  simp [frame, one, two, off, inside]

/-- In front of the numbers, nothing differs. -/
theorem front_at (made : turn ≤ run.last) : run.final (spot turn (-run.places - 1) 3) = some (noted .eq) := by
  rw [final_spot made (by omega) (by omega) (by omega)]; simp [frame]

theorem ready_at (made : turn ≤ run.last) (some_ : (run.calculation turn).isSome) (left_ : -run.places - 1 ≤ x) (right_ : x < 0) : run.final (spot turn x 17) = some ready := by
  rw [final_spot made (by omega) (by omega) (by omega)]; simp [frame, some_, right_]

theorem calculation_at {calculation : Calculation} (made : turn ≤ run.last) (is_ : run.calculation turn = some calculation) (same : calculation.places = run.places) {site : Site} (block : InBlock site.2) :
    run.final (shift (spot turn 0 13) site) = calculation.final site := by
  obtain ⟨x, y⟩ := site
  have at_ : shift (spot turn 0 13) (x, y) = spot turn x (13 + y) := by simp only [shift, spot, Prod.mk.injEq]; omega
  simp only at block
  rw [at_]
  by_cases wide : run.Wide x
  · rw [final_spot made wide (by omega) (by omega)]
    unfold frame
    repeat rw [ite_eq_right (by omega)]
    rw [is_, Option.bind_some, show 13 + y - 13 = y by omega]
  · have : run.final (spot turn x (13 + y)) = none := by
      cases here : run.final (spot turn x (13 + y)) with
      | none => rfl
      | some mark =>
        by_cases far : 8 ≤ x
        · rcases side_some here far with ⟨same, _⟩ | ⟨_, _, turn', _, same | same⟩ <;> simp only [spot, Prod.mk.injEq] at same <;> omega
        · exact absurd (final_some here (by simp only [spot]; omega)).1 wide
    rw [this]
    refine (Classical.byContradiction fun some_ => ?_)
    have := Calculation.inside (Ne.symm some_); omega

end Final

/-! On the way to the finished page. -/

open Classical in
/-- The question. -/
noncomputable def shown (site : Site) : Option Mark := if run.Printed site then run.final site else none

/-- The page on the way to the finished one. -/
abbrev Going (now : Site → Option Mark) : Prop := Partway run.shown run.final run.needs now

section Looking

variable {run} {now : Page Mark} (going_ : run.Going now.at)
include going_

omit going_ in
theorem shown_at {site : Site} (printed : run.Printed site) : run.shown site = run.final site := by unfold shown; exact ite_eq_left printed

theorem is_there {site : Site} {mark : Mark} (printed : run.Printed site) (belongs : run.final site = some mark) : now.at site = some mark :=
  going_.kept _ _ ((shown_at printed).trans belongs)

omit going_ in
theorem line_some {x : Int} (wide : run.Wide x) : ∃ mark, run.final (x, 0) = some mark := by
  have := final_top (run := run) (x := x) (row := 0) wide (by omega)
  simp only [Int.natCast_zero] at this
  rw [this]; simp only [top, ite_true]; repeat' split
  all_goals exact ⟨_, rfl⟩

/-- There is nothing above the line and the text. -/
theorem nothing_above {x y : Int} (less : y < 0) : now.at (x, y) = none := by
  cases here : now.at (x, y) with
  | none => rfl
  | some mark => have := going_.right _ _ here; unfold final at this; rw [ite_eq_right (by simp only; omega), ite_eq_left (.inr less)] at this; cases this

theorem up_there {x y : Int} (wide : run.Wide x) (low : 0 < y) : (Goes.last .up).to now (x, y) = some (x, 0) := by
  obtain ⟨mark, belongs⟩ := line_some wide
  refine up_last.mpr ⟨0, low, rfl, by rw [is_there going_ (.inl ⟨rfl, wide⟩) belongs]; simp, fun other less => nothing_above going_ less⟩

theorem nothing {x y : Int} (near : x < 8) (wide : ¬ run.Wide x) : now.at (x, y) = none := by
  cases here : now.at (x, y) with
  | none => rfl
  | some mark => exact absurd (final_some (going_.right _ _ here) near).1 wide

theorem up_nothing {x y : Int} (near : x < 8) (wide : ¬ run.Wide x) : (Goes.last .up).to now (x, y) = none := by
  refine Option.eq_none_iff_forall_ne_some.mpr fun site found => ?_
  obtain ⟨top, _, rfl, there, _⟩ := up_last.mp found
  exact there (nothing going_ near wide)

omit going_ in
theorem to_append (here : Site) : ∀ (first second : Path), Path.to now here (first ++ second) = Path.to now (Path.to now here first) second
  | [], _ => rfl
  | _ :: later, second => by simp only [List.cons_append, Path.to]; exact to_append _ later second

omit going_ in
theorem mark_append (here : Site) : ∀ (first : Path) {second : Path}, second ≠ [] → Path.mark now here (first ++ second) = Path.mark now (Path.to now here first) second
  | [], _, _ => rfl
  | [goes], next :: second, _ => rfl
  | _ :: next :: later, second, some_ => by
    simp only [List.cons_append, Path.mark, Path.to]
    exact mark_append _ (next :: later) some_

omit going_ in
theorem down_far : ∀ row : Nat, Path.far (List.replicate row (.beside .level .on)) = some (0, (row : Int))
  | 0 => rfl
  | row + 1 => by
    rw [List.replicate_succ, Path.far, down_far row]; simp only [Option.map_some, shift, Side.value, Option.some.injEq, Prod.mk.injEq]; omega

/-- A way leads to its square. -/
theorem place_to {from_ : Site} {place : Place} (low : 0 < from_.2) (good : ∀ x row, place = .top x row → run.Wide (from_.1 + x)) : place.path.to now from_ = place.site from_ := by
  cases place with
  | near x y => exact Path.to_far now (walk_far rfl) from_
  | top x row =>
    simp only [Place.path, Place.site]
    rw [to_append, Path.to_far now (walk_far rfl), Path.to, shift, up_there going_ (good _ _ rfl) (by simpa using low), Option.getD_some, Path.to_far now (down_far row)]
    simp [shift]

/-- At the end of a way, the learner sees what is in its square. -/
theorem place_mark {from_ : Site} {place : Place} (low : 0 < from_.2) (close : ∀ far row, place = .top far row → from_.1 + far < 8) : place.path.mark now from_ = now.at (place.site from_) := by
  cases place with
  | near x y => exact Path.mark_far now (walk_far rfl) from_
  | top x row =>
    simp only [Place.path, Place.site]
    rw [mark_append _ _ (List.cons_ne_nil _ _), Path.to_far now (walk_far rfl)]
    simp only [shift, Int.add_zero]
    by_cases wide : run.Wide (from_.1 + x)
    · cases row with
      | zero => simp only [List.replicate_zero, Path.mark, up_there going_ wide low]; rfl
      | succ row =>
        rw [List.replicate_succ, Path.mark, ← List.replicate_succ, up_there going_ wide low, Option.getD_some, Path.mark_far now (down_far _)]
        · simp [shift]
        · simp
    · have near : from_.1 + x < 8 := close _ _ rfl
      rw [nothing going_ near wide]
      cases row with
      | zero => simp only [List.replicate_zero, Path.mark, up_nothing (y := from_.2) going_ near wide]; rfl
      | succ row =>
        rw [List.replicate_succ, Path.mark, ← List.replicate_succ, up_nothing (y := from_.2) going_ near wide, Option.getD_none, Path.mark_far now (down_far _)]
        · simp only [shift, Int.add_zero]; exact nothing going_ near wide
        · simp

/-- A mark that isn't in the text can only be seen in the columns of the numbers. -/
theorem place_seen {from_ : Site} {place : Place} {mark : Mark} (low : 0 < from_.2) (near : ∀ far row, place = .top far row → from_.1 + far < 8 ∨ Outside mark)
    (seen : place.path.mark now from_ = some mark) : now.at (place.site from_) = some mark := by
  by_cases close : ∀ far row, place = .top far row → from_.1 + far < 8
  · exact (place_mark going_ low close).symm.trans seen
  · simp only [Classical.not_forall] at close
    obtain ⟨far, row, same, close⟩ := close
    subst same
    have never := (near far row rfl).resolve_left close
    have far_ : ∀ {path : Path} {here : Site}, 8 ≤ here.1 → (∀ goes ∈ path, goes = .last .up ∨ goes = .beside .level .on) → path.mark now here = some mark → False := by
      intro path
      induction path with
      | nil => exact fun far _ seen => absurd (near_of (going_.right _ _ seen) never) (by omega)
      | cons goes rest ih =>
        intro here far only seen
        have keeps : ∀ site, goes.to now here = some site → site.1 = here.1 := by
          intro site found
          rcases only _ (.head _) with rfl | rfl
          · obtain ⟨_, _, rfl, _⟩ := up_last.mp found; rfl
          · cases found; simp [Side.value]
        cases rest with
        | nil =>
          obtain ⟨site, found, seen⟩ := Option.bind_eq_some_iff.mp seen
          exact absurd (near_of (going_.right _ _ seen) never) (by have := keeps _ found; omega)
        | cons next rest =>
          refine ih (here := (goes.to now here).getD here) ?_ (fun goes member => only _ (.tail _ member)) seen
          cases found : goes.to now here with
          | none => exact far
          | some site => have := keeps _ found; simp only [Option.getD_some]; omega
    simp only [Place.path] at seen
    rw [mark_append _ _ (List.cons_ne_nil _ _), Path.to_far now (walk_far rfl)] at seen
    exact (far_ (by simp only [shift]; omega) (fun goes member => by simp at member; exact member.imp id (·.2)) seen).elim

/-! Finding the way in the text. -/

/-- A letter that is the last mark up in its column stands in the text. -/
theorem letter_up {x y : Int} {letter : Letter} (far : 8 ≤ x) (seen : (Path.mark now (x, y) [.last .up]) = some letter.mark) :
    now.at (x, 0) = some letter.mark ∧ run.text[(x - 8).toNat]? = some letter := by
  obtain ⟨site, found, seen⟩ := Option.bind_eq_some_iff.mp seen
  obtain ⟨top, _, rfl, _⟩ := up_last.mp found
  rcases side_some (going_.right _ _ seen) far with ⟨same, letter', is_, same'⟩ | ⟨_, is_, _⟩
  · simp only at same is_; subst same
    exact ⟨seen, by rw [Letter.same same']; exact is_⟩
  · cases letter <;> cases is_

theorem text_up {x y : Int} (low : 0 < y) (there : now.at (x, 0) ≠ none) : (Goes.last .up).to now (x, y) = some (x, 0) :=
  up_last.mpr ⟨0, low, rfl, there, fun _ less => nothing_above going_ less⟩

omit going_ in
theorem writer_final (some_ : run.text ≠ []) {turn : Nat} (made : turn ≤ run.last) : run.final (spot turn (8 + run.writes turn) 0) = some head := by
  have one : ((16 + 18 * (turn : Int) + 0 - 16) / 18).toNat = turn := by omega
  have two : (16 + 18 * (turn : Int) + 0 - 16) % 18 = 0 := by omega
  unfold final spot
  rw [ite_eq_left (by simp only; omega), side, ite_eq_right (by omega), ite_eq_right (by simp only [some_, false_or]; omega)]
  simp only [one, two]
  rw [ite_eq_left ⟨made, .inl ⟨trivial, trivial⟩⟩]

omit going_ in
theorem reader_final (some_ : run.text ≠ []) {turn : Nat} (made : turn ≤ run.last) : run.final (spot turn (8 + run.reads turn) 4) = some head := by
  have one : ((16 + 18 * (turn : Int) + 4 - 16) / 18).toNat = turn := by omega
  have two : (16 + 18 * (turn : Int) + 4 - 16) % 18 = 4 := by omega
  unfold final spot
  rw [ite_eq_left (by simp only; omega), side, ite_eq_right (by omega), ite_eq_right (by simp only [some_, false_or]; omega)]
  simp only [one, two]
  rw [ite_eq_left ⟨made, .inr ⟨trivial, trivial⟩⟩]

omit going_ in
theorem text_final {index : Nat} {letter : Letter} (is_ : run.text[index]? = some letter) : run.final (8 + index, 0) = some letter.mark := by
  unfold final
  rw [ite_eq_left (by simp only; omega), side, ite_eq_left rfl]
  simp only [show (8 + (index : Int) - 8).toNat = index by omega, is_, Option.map_some]

omit going_ in
/-- In these rows of a frame, every head is a note for the text. -/
theorem of_head {turn : Nat} {x row : Int} (here : run.final (spot turn x row) = some head) (low : 0 ≤ row) (high : row < 18) :
    turn ≤ run.last ∧ run.text ≠ [] ∧ (row = 0 ∧ x = 8 + run.writes turn ∨ row = 4 ∧ x = 8 + run.reads turn) := by
  by_cases far : 8 ≤ x
  · rcases side_some here far with ⟨_, letter, _, is_⟩ | ⟨some_, _, turn', made, same | same⟩
    · cases letter <;> cases is_
    · obtain ⟨rfl, rfl, rfl⟩ := spot_same low high (by omega) (by omega) same
      exact ⟨made, some_, .inl ⟨rfl, rfl⟩⟩
    · obtain ⟨rfl, rfl, rfl⟩ := spot_same low high (by omega) (by omega) same
      exact ⟨made, some_, .inr ⟨rfl, rfl⟩⟩
  · obtain ⟨_, ⟨row', _, _, here⟩ | ⟨turn, row, made, at_, low, high, here⟩⟩ := final_some here (by simp only [spot]; omega)
    · rcases top_cases here with ⟨_, ⟨_, is_⟩ | ⟨_, _, is_⟩ | ⟨_, _, is_⟩⟩ | ⟨_, _, ⟨_, _, is_⟩ | ⟨_, _, _, _, _, is_⟩⟩ <;> cases is_
    · rcases frame_cases low high here with ⟨rfl, is_⟩ | ⟨_, _, is_⟩ | ⟨_, _, _, _, _, _, is_⟩ | ⟨_, _, _, _, _, _, is_⟩ | ⟨_, _, _, is_⟩ | ⟨_, _, _, _, here⟩
      all_goals first | cases is_ | exact (Calculation.only here).elim

/-- Going to the right end of such a row, the learner gets to its note. -/
theorem to_head {turn : Nat} {x row : Int} (low : 0 ≤ row) (high : row < 18) (seen : Path.mark now (spot turn x row) [.last .right] = some head) :
    turn ≤ run.last ∧ run.text ≠ [] ∧ now.at (spot turn (8 + if row = 0 then run.writes turn else run.reads turn) row) = some head ∧
      (Goes.last .right).to now (spot turn x row) = some (spot turn (8 + if row = 0 then run.writes turn else run.reads turn) row) := by
  obtain ⟨site, found, seen⟩ := Option.bind_eq_some_iff.mp seen
  obtain ⟨far, _, rfl, _⟩ := right_last.mp found
  obtain ⟨made, some_, at_⟩ := of_head (turn := turn) (x := far) (row := row) (going_.right _ _ seen) low high
  have : far = 8 + ((if row = 0 then run.writes turn else run.reads turn : Nat) : Int) := by rcases at_ with ⟨zero, at_⟩ | ⟨four, at_⟩ <;> split <;> omega
  subst this
  exact ⟨made, some_, seen, found⟩

theorem head_last {turn : Nat} {x row : Int} (near : x < 8) (low : 0 ≤ row) (high : row < 18)
    (there : now.at (spot turn (8 + if row = 0 then run.writes turn else run.reads turn) row) = some head) :
    (Goes.last .right).to now (spot turn x row) = some (spot turn (8 + if row = 0 then run.writes turn else run.reads turn) row) := by
  refine right_last.mpr ⟨_, by omega, rfl, by simp only [spot] at there; rw [there]; simp, fun other more => ?_⟩
  cases here : now.at (other, 16 + 18 * (turn : Int) + row) with
  | none => rfl
  | some mark =>
    rcases side_some (going_.right _ _ here) (by simp only; omega) with ⟨same, _⟩ | ⟨_, rfl, _⟩
    · simp only at same; omega
    · obtain ⟨_, _, at_⟩ := of_head (turn := turn) (x := other) (row := row) (going_.right _ _ here) low high
      rcases at_ with ⟨zero, at_⟩ | ⟨four, at_⟩ <;> split at more <;> omega

end Looking

/-- The places of these looks are either close by or have a mark that is never in the text. -/
def Close (looks : List (Place × Mark)) : Prop := ∀ look ∈ looks, ∀ far row, look.1 = .top far row → far < 8 ∨ Outside look.2

macro "near_looks" : tactic => `(tactic| (
  simp only [Close, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, reduceCtorEq, Place.top.injEq, and_imp]
  repeat' first | trivial | apply And.intro | (intro far row same same'; subst same; first | exact .inl (by omega) | exact .inr no_letter)))

macro "near_there" : tactic => `(tactic| (
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, reduceCtorEq, Place.top.injEq, and_imp]
  repeat' first | trivial | apply And.intro | (intro far row same same'; subst same; omega)))

section Rules

variable {run} {page : Page Mark} (question : page.at = run.shown)
include question

/-- What a rule that goes by the note over its column may do. -/
theorem anchored_right {name : Nat} {looks : List (Place × Mark)} {target : Place} {mark : Mark} (close : Close looks)
    (right : ∀ now : Page Mark, run.Going now.at → ∀ turn ≤ run.last, ∀ x, run.Wide x → name = run.name turn →
      (∀ look ∈ looks, now.at (look.1.site (spot turn x 0)) = some look.2) →
      (∀ far row, target = .top far row → run.Wide (x + far)) ∧ run.final (target.site (spot turn x 0)) = some mark ∧
        ∀ other, run.needs (target.site (spot turn x 0)) other → now.at other ≠ none) :
    (anchored name looks target mark).StaysRight page run.final run.needs := by
  intro now going_ act can
  rw [question] at going_
  obtain ⟨place, seen, empty, rfl⟩ := (along_acts (List.mem_cons_self)).mp can
  have here : now.at place = some (phase name) := seen _ (.head _)
  obtain ⟨turn, made, at_, wide, is_⟩ := of_phase (going_.right _ _ here)
  have low : 0 < place.2 := by rw [at_]; simp only [spot]; omega
  have := right now going_ turn made place.1 wide is_ fun look member => by
    rw [← at_]
    exact place_seen going_ low (fun far row same => (close look member far row same).imp (fun _ => by omega) id) (seen (look.1.path, some look.2) (.tail _ (List.mem_map.mpr ⟨look, member, rfl⟩)))
  rw [← at_] at this
  obtain ⟨good, belongs, ready⟩ := this
  rw [place_to going_ low good] at empty ⊢
  exact ⟨_, _, rfl, empty, belongs, ready⟩

omit question in
/-- A copied number is looked for close by. -/
theorem source_close {source : Source} {looks : List (Place × Mark)} {value : Nat} (member : (looks, value) ∈ source.looks) : Close ((.top 0 0, line) :: looks) := by
  have below : ∀ {place : Nat}, (looks, value) ∈ Source.looks.below place → Close ((.top 0 0, line) :: looks) := by
    intro place member
    obtain ⟨_, _, same⟩ := List.mem_map.mp member
    cases same; near_looks
  cases source <;> simp only [Source.looks, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap, List.mem_map, List.mem_range, Prod.mk.injEq] at member
  case reg | result | form => obtain ⟨_, _, rfl, rfl⟩ := member; near_looks
  case tenfold | tenth | ones => rcases member with ⟨rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩ <;> near_looks
  case fixed => rcases member with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> near_looks
  case worth => rcases member with member | ⟨rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩ <;> first | exact below member | near_looks
  case above => rcases member with member | ⟨_, _, _, which, rfl, rfl⟩ <;> first | exact below member | (rcases which with rfl | rfl <;> near_looks)
  case power => rcases member with member | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> first | exact below member | near_looks

/-- What a rule for the text may do. -/
theorem tracing_right {name : Nat} {sees : List (Path × Mark)} {target : Path} {mark : Mark}
    (right : ∀ now : Page Mark, run.Going now.at → ∀ turn ≤ run.last, ∀ x, run.Wide x → name = run.name turn → (∀ look ∈ sees, look.1.mark now (spot turn x 0) = some look.2) →
      run.final (target.to now (spot turn x 0)) = some mark ∧ ∀ other, run.needs (target.to now (spot turn x 0)) other → now.at other ≠ none) :
    (tracing name sees target mark).StaysRight page run.final run.needs := by
  intro now going_ act can
  rw [question] at going_
  obtain ⟨place, seen, empty, rfl⟩ := (along_acts (List.mem_cons_self)).mp can
  obtain ⟨turn, made, at_, wide, is_⟩ := of_phase (going_.right _ _ (seen _ (.head _)))
  have := right now going_ turn made place.1 wide is_ fun look member => by
    rw [← at_]; exact seen (look.1, some look.2) (.tail _ (List.mem_map.mpr ⟨look, member, rfl⟩))
  rw [← at_] at this
  exact ⟨_, _, rfl, empty, this.1, this.2⟩

omit question in
theorem tracing_goes {all : List (Step Mark)} {now : Page Mark} {name turn : Nat} {x : Int} {sees : List (Path × Mark)} {target : Path} {mark : Mark}
    (known : tracing name sees target mark ∈ all) (here : now.at (spot turn x 0) = some (phase name)) (seen : ∀ look ∈ sees, look.1.mark now (spot turn x 0) = some look.2)
    (empty : now.at (target.to now (spot turn x 0)) = none) : ∃ step ∈ all, step.acts ⟨now, []⟩ ≠ [] :=
  ⟨_, known, List.ne_nil_of_mem ((along_acts (List.mem_cons_self)).mpr ⟨spot turn x 0, List.forall_mem_cons.mpr ⟨here, fun look member => by
    obtain ⟨other, inside, rfl⟩ := List.mem_map.mp member; exact seen _ inside⟩, empty, rfl⟩)⟩

omit question in
/-- When such a rule can be used. -/
theorem anchored_goes {all : List (Step Mark)} {now : Page Mark} (going_ : run.Going now.at) {turn : Nat} {x : Int} {looks : List (Place × Mark)} {target : Place} {mark : Mark}
    (known : anchored (run.name turn) looks target mark ∈ all) (here : now.at (spot turn x 0) = some (phase (run.name turn)))
    (seen : ∀ look ∈ looks, now.at (look.1.site (spot turn x 0)) = some look.2) (good : ∀ far row, target = .top far row → run.Wide (x + far))
    (empty : now.at (target.site (spot turn x 0)) = none) (near : ∀ look ∈ looks, ∀ far row, look.1 = .top far row → x + far < 8 := by near_there) : ∃ step ∈ all, step.acts ⟨now, []⟩ ≠ [] := by
  have low : 0 < (spot turn x 0).2 := by simp only [spot]; omega
  refine ⟨_, known, List.ne_nil_of_mem ((along_acts (List.mem_cons_self)).mpr ⟨spot turn x 0, List.forall_mem_cons.mpr ⟨here, fun look member => ?_⟩, ?_, rfl⟩)⟩
  · obtain ⟨other, inside, rfl⟩ := List.mem_map.mp member
    exact (place_mark going_ low fun far row same => near _ inside far row same).trans (seen _ inside)
  · rw [place_to going_ low good]; exact empty

end Rules

/-! Numbers and their digits. -/

theorem digit_tenfold (number place : Nat) : digitOf (10 * number) (place + 1) = digitOf number place := by
  unfold digitOf; rw [Nat.pow_succ, Nat.mul_comm (10 ^ place), Nat.mul_div_mul_left _ _ (by decide)]

theorem digit_tenth (number place : Nat) : digitOf (number / 10) place = digitOf number (place + 1) := by
  unfold digitOf; rw [Nat.pow_succ, Nat.mul_comm, ← Nat.div_div_eq_div_mul]

theorem digit_beyond {value : Nat} (few : value < 10) (place : Nat) : digitOf value (place + 1) = 0 := by
  unfold digitOf; rw [Nat.div_eq_of_lt (Nat.lt_of_lt_of_le few (by rw [Nat.pow_succ]; have := Nat.pow_pos (n := place) (show 0 < 10 by decide); omega))]

theorem digit_first {value : Nat} (few : value < 10) : digitOf value 0 = value := by simp [digitOf, Nat.mod_eq_of_lt few]

theorem digit_ones (value : Nat) : digitOf value 0 = value % 10 := by simp [digitOf]

theorem digit_low (number : Nat) {place under : Nat} (less : under < place) : digitOf (number * 10 ^ place) under = 0 := by
  obtain ⟨more, rfl⟩ := Nat.exists_eq_add_of_lt less
  unfold digitOf
  rw [show number * 10 ^ (under + more + 1) = 10 ^ under * (10 * (number * 10 ^ more)) by simp only [Nat.pow_succ, Nat.pow_add]; ac_rfl, Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide)), Nat.mul_mod_right]

theorem digit_high (number place more : Nat) : digitOf (number * 10 ^ place) (place + more) = digitOf number more := by
  unfold digitOf; rw [Nat.pow_add, ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel _ (Nat.pow_pos (by decide))]

theorem digit_at_place (number place : Nat) : digitOf (number * 10 ^ place) place = digitOf number 0 := digit_high number place 0

theorem digit_from (number place more : Nat) : digitOf (number / 10 ^ place) more = digitOf number (place + more) := by
  unfold digitOf; rw [Nat.pow_add, ← Nat.div_div_eq_div_mul]

/-- An order for the work. The notes of a frame come first, from the right, then the numbers, then what goes from the left, the sign, the calculation and what is written at the top. -/
abbrev wide : Nat := run.places + 2
def base (turn : Nat) : Nat := 6 * run.wide * turn

open Classical in
noncomputable def rank (site : Site) : Nat :=
  if 8 ≤ site.1 ∧ site.2 = 0 then if site.1 < 8 + run.writes 0 then 0 else run.base (run.wrote (site.1 - 8).toNat) + 5 * run.wide
  else if 8 ≤ site.1 then run.base ((site.2 - 16) / 18).toNat
  else if site.2 < 16 then if site.2 ≤ 0 ∨ run.given site.2.toNat then 0 else run.base (run.when site.2.toNat) + 5 * run.wide
  else run.base ((site.2 - 16) / 18).toNat +
    let row := (site.2 - 16) % 18
    if row = 0 then (-site.1).toNat
    else if row = 3 ∨ row = 17 then 2 * run.wide + (site.1 + run.places + 1).toNat
    else if row < 10 then run.wide
    else if run.Inside site.1 ∧ (row = 13 ∨ row = 14) then run.wide + 1
    else if site.1 = 0 ∧ row = 13 then 3 * run.wide
    else 4 * run.wide

theorem base_less {one other : Nat} (less : one < other) : run.base one + 6 * run.wide ≤ run.base other := by
  have := Nat.mul_le_mul_left (6 * run.wide) (Nat.succ_le_of_lt less)
  rw [Nat.mul_succ] at this; exact this

theorem rank_spot (turn : Nat) (x row : Int) (low : 0 ≤ row) (high : row < 18) (near : x < 8 := by omega) : run.rank (spot turn x row) = run.base turn +
    if row = 0 then (-x).toNat
    else if row = 3 ∨ row = 17 then 2 * run.wide + (x + run.places + 1).toNat
    else if row < 10 then run.wide
    else if run.Inside x ∧ (row = 13 ∨ row = 14) then run.wide + 1
    else if x = 0 ∧ row = 13 then 3 * run.wide
    else 4 * run.wide := by
  have one : ((16 + 18 * (turn : Int) + row - 16) / 18).toNat = turn := by omega
  have two : (16 + 18 * (turn : Int) + row - 16) % 18 = row := by omega
  unfold rank spot
  simp only [one, two]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

theorem rank_text (index : Nat) : run.rank (8 + (index : Int), 0) = if index < run.writes 0 then 0 else run.base (run.wrote index) + 5 * run.wide := by
  have one : (8 ≤ 8 + (index : Int)) = True := by simp; omega
  have two : (8 + (index : Int) < 8 + (run.writes 0 : Int)) = (index < run.writes 0) := by simp
  have three : (8 + (index : Int) - 8).toNat = index := by omega
  simp only [rank, one, two, three, ite_true, and_true]

theorem rank_note (turn : Nat) (x row : Int) (low : 0 ≤ row) (high : row < 18) (far : 8 ≤ x) : run.rank (spot turn x row) = run.base turn := by
  have one : ((16 + 18 * (turn : Int) + row - 16) / 18).toNat = turn := by omega
  unfold rank spot
  simp only [one]
  rw [ite_eq_right (by omega), ite_eq_left (by omega)]

theorem rank_line (x : Int) (near : x < 8 := by omega) : run.rank (x, 0) = 0 := by simp [rank, Int.not_le.mpr near]

/-- A number at the top is there in time. -/
theorem rank_form {x : Int} {row turn : Nat} (few : row < 16) (ready : run.given row ∨ run.when row < turn) (near : x < 8 := by omega) : run.rank (x, row) ≤ run.base turn := by
  unfold rank
  simp only [Int.toNat_natCast]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
  split
  · exact Nat.zero_le _
  · have := run.base_less (ready.resolve_left (by simp_all)); omega

section Sources

variable {run} {phases : List (Nat × Phase)} (follows : run.Follows phases)
include follows

theorem Follows.regs_small {turn index number : Nat} (made : turn ≤ run.last) (is_ : run.regs turn index = some number) : number < 10 ^ run.places := by
  cases turn with
  | zero => exact follows.fits index number is_
  | succ turn =>
    obtain ⟨source, member⟩ := follows.from_ turn (by omega) index number is_
    obtain ⟨_, other, same, _, _, small⟩ := follows.next turn (by omega) index source member
    cases same.symm.trans is_; exact small

theorem Follows.places_same {turn : Nat} {calculation : Calculation} (made : turn ≤ run.last) (is_ : run.calculation turn = some calculation) : calculation.places = run.places := by
  have := follows.op turn made
  rw [is_] at this
  unfold Asked at this
  split at this
  · simp_all
  · rename_i same; cases same; exact this.2.1
  · exact this.elim

theorem form_at {x : Int} {row number : Nat} (inside : run.Inside x) (is_ : run.form row = some number) : run.final (x, row) = write x number ∧ row < 16 := by
  obtain ⟨some_, few, _⟩ := follows.written row (by simp [is_])
  refine ⟨?_, few⟩
  rw [final_top (by omega) few, top, ite_eq_right (show ¬ row = 0 by omega), ite_eq_left inside, is_]

/-- Whoever finds the marks of a number reads the right digit. -/
theorem source_right {turn number value : Nat} {x : Int} {source : Source} {looks : List (Place × Mark)} (made : turn ≤ run.last) (inside : run.Inside x)
    (finds : run.Finds turn source number) (member : (looks, value) ∈ source.looks) (seen : ∀ look ∈ looks, run.final (look.1.site (spot turn x 0)) = some look.2) :
    value = digitOf number (-1 - x).toNat := by
  obtain ⟨is_, ready, _⟩ := finds
  have near_ : ∀ {far row : Int}, Place.site (spot turn x 0) (.near far row) = spot turn (x + far) row := near_site
  have read : ∀ {one other : Nat} {x' : Int}, write x' one = some (digit other) → other = digitOf one (-1 - x').toNat := fun same => by cases same; rfl
  have line_ : ∀ {x' : Int} {mark : Mark}, run.final (x', 0) = some mark → Outside mark → x' = 0 ∧ mark = edge ∨ x' ≠ 0 ∧ x' = -run.places - 1 ∧ mark = corner ∨ x' ≠ 0 ∧ x' ≠ -run.places - 1 ∧ mark = line := by
    intro x' mark here outside_
    obtain ⟨wide, _⟩ := final_some here (near_of here outside_)
    have here := (final_top (run := run) (row := 0) wide (by omega)).symm.trans here
    rcases top_cases here with ⟨_, is_⟩ | ⟨some_, _⟩
    · exact is_
    · omega
  have reg_ : ∀ {index other : Nat} {x' : Int}, index < 7 → run.final (spot turn x' (rowOf index)) = some (digit other) → run.Inside x' ∧ ∃ number, run.regs turn index = some number ∧ other = digitOf number (-1 - x').toNat := by
    intro index other x' few here
    have wide : run.Wide x' := (final_some here (near_spot here (by simp only [rowOf]; split <;> omega) (by simp only [rowOf]; split <;> omega) (by simp only [rowOf]; split <;> omega))).1
    rw [reg_at made wide few] at here
    split at here
    · obtain ⟨number, is_, here⟩ := Option.bind_eq_some_iff.mp here
      exact ⟨by assumption, number, is_, read here⟩
    · cases here
  have below_ : ∀ {place : Nat}, (looks, value) ∈ Source.looks.below place → (∀ look ∈ looks, run.final (look.1.site (spot turn x 0)) = some look.2) → (-1 - x).toNat < place ∧ value = 0 := by
    intro place member seen
    obtain ⟨far, less, same⟩ := List.mem_map.mp member
    cases same
    have here := seen _ (.head _)
    simp only [Place.site, spot] at here
    have := List.mem_range.mp less
    rcases line_ here no_letter with ⟨_, _⟩ | ⟨_, _, is_⟩ | ⟨_, _, is_⟩
    · exact ⟨by omega, rfl⟩
    · cases is_
    · cases is_
  have here_ : ∀ place : Nat, run.final (Place.site (spot turn x 0) (.top (place + 1) 0)) = some edge → (-1 - x).toNat = place := by
    intro place here
    simp only [Place.site, spot] at here
    rcases line_ here no_letter with ⟨_, _⟩ | ⟨_, _, is_⟩ | ⟨_, _, is_⟩ <;> first | omega | cases is_
  have far_ : ∀ place : Nat, run.final (Place.site (spot turn x 0) (.top (place + 1) 0)) = some line → ∃ more, (-1 - x).toNat = place + (more + 1) := by
    intro place here
    simp only [Place.site, spot] at here
    have := (final_some here (near_of here no_letter)).1
    rcases line_ here no_letter with ⟨_, is_⟩ | ⟨_, _, is_⟩ | ⟨_, _, is_⟩
    · cases is_
    · cases is_
    · exact ⟨(-2 - x).toNat - place, by omega⟩
  cases source with
  | reg index =>
    simp only [Source.looks, List.mem_map, List.mem_range, Prod.mk.injEq] at member
    obtain ⟨_, _, rfl, rfl⟩ := member
    have here := seen _ (.head _)
    rw [near_, Int.add_zero] at here
    obtain ⟨_, number', is', same⟩ := reg_ ready here
    cases is'.symm.trans is_; exact same
  | result =>
    simp only [Source.looks, List.mem_map, List.mem_range, Prod.mk.injEq] at member
    obtain ⟨_, _, rfl, rfl⟩ := member
    have here := seen _ (.head _)
    obtain ⟨calculation, is', rfl⟩ := Option.map_eq_some_iff.mp is_
    have same := follows.places_same made is'
    have := calculation_at (site := (x, 3)) made is' same (by simp only; omega)
    rw [calculation.answer (by omega) (by omega)] at this
    have at_ : shift (spot turn 0 13) (x, 3) = Place.site (spot turn x 0) (.near 0 16) := by simp only [Place.site, shift, spot, Prod.mk.injEq]; omega
    rw [at_, here] at this; cases this; rfl
  | form row =>
    simp only [Source.looks, List.mem_map, List.mem_range, Prod.mk.injEq] at member
    obtain ⟨_, _, rfl, rfl⟩ := member
    have here := seen _ (.head _)
    simp only [Place.site, spot, Int.add_zero] at here
    exact read ((form_at follows inside is_).1.symm.trans here)
  | tenfold index =>
    obtain ⟨number', is', rfl⟩ := Option.map_eq_some_iff.mp is_
    simp only [Source.looks, List.mem_cons, List.mem_map, List.mem_range, Prod.mk.injEq] at member
    rcases member with ⟨rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩
    · have here := seen _ (.head _)
      simp only [Place.site, spot] at here
      have : x + 1 = 0 := by rcases line_ here no_letter with ⟨zero, _⟩ | ⟨_, _, is_⟩ | ⟨_, _, is_⟩ <;> first | exact zero | cases is_
      rw [show (-1 - x).toNat = 0 by omega]; simp [digitOf]
    · have here := seen _ (.head _)
      rw [near_] at here
      obtain ⟨inside', other, is'', same⟩ := reg_ ready here
      cases is''.symm.trans is'
      rw [same, show (-1 - x).toNat = (-1 - (x + 1)).toNat + 1 by omega, digit_tenfold]
  | tenth index =>
    obtain ⟨number', is', rfl⟩ := Option.map_eq_some_iff.mp is_
    simp only [Source.looks, List.mem_cons, List.mem_map, List.mem_range, Prod.mk.injEq] at member
    rcases member with ⟨rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩
    · have here := seen _ (.head _)
      simp only [Place.site, spot] at here
      have : x + -1 = -run.places - 1 := by rcases line_ here no_letter with ⟨_, is_⟩ | ⟨_, left_, _⟩ | ⟨_, _, is_⟩ <;> first | exact left_ | cases is_
      have small := follows.regs_small made is'
      rw [digit_tenth, show (-1 - x).toNat + 1 = run.places by omega, digitOf, Nat.div_eq_of_lt small]
    · have here := seen _ (.head _)
      rw [near_] at here
      obtain ⟨inside', other, is'', same⟩ := reg_ ready here
      cases is''.symm.trans is'
      rw [same, show (-1 - (x + -1)).toNat = (-1 - x).toNat + 1 by omega, digit_tenth]
  | fixed value' =>
    have ready : value' < 10 := ready
    have same_ : value' = number := Option.some.inj is_
    rw [same_] at ready member
    simp only [Source.looks, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at member
    rcases member with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> have here := seen _ (.head _) <;> simp only [Place.site, spot] at here <;> rcases line_ here no_letter with ⟨at_, is_⟩ | ⟨off, at_, is_⟩ | ⟨off, _, is_⟩
    all_goals first | cases is_ | skip
    · rw [show (-1 - x).toNat = 0 by omega, digit_first ready]
    · rw [show (-1 - x).toNat = (-1 - (x + 1)).toNat + 1 by omega, digit_beyond ready]
  | ones index =>
    obtain ⟨number', is', rfl⟩ := Option.map_eq_some_iff.mp is_
    simp only [Source.looks, List.mem_cons, List.mem_map, List.mem_range, Prod.mk.injEq] at member
    rcases member with ⟨rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩ <;> have here := seen _ (.head _) <;> simp only [Place.site, spot] at here <;> rcases line_ here no_letter with ⟨at_, is_⟩ | ⟨off, at_, is_⟩ | ⟨off, _, is_⟩
    all_goals first | cases is_ | skip
    · rw [show (-1 - x).toNat = (-1 - (x + 1)).toNat + 1 by omega, digit_beyond (Nat.mod_lt _ (by decide))]
    · have here := seen _ (.tail _ (.head _))
      rw [near_, Int.add_zero] at here
      obtain ⟨_, other, is'', same⟩ := reg_ ready here
      cases is''.symm.trans is'
      rw [same, show (-1 - x).toNat = 0 by omega, digit_first (Nat.mod_lt _ (by decide)), digit_ones]
  | worth place index =>
    obtain ⟨number', is', rfl⟩ := Option.map_eq_some_iff.mp is_
    simp only [Source.looks, List.mem_append, List.mem_cons, List.mem_map, List.mem_range, Prod.mk.injEq] at member
    rcases member with member | ⟨rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩
    · obtain ⟨less, is_⟩ := below_ member seen
      rw [is_, digit_low _ less]
    · obtain ⟨more, is_⟩ := far_ _ (seen _ (.head _))
      rw [is_, digit_high, digit_beyond (digit_lt _ _)]
    · have at_ := here_ _ (seen _ (.head _))
      have here := seen _ (.tail _ (.head _))
      rw [near_, Int.add_zero] at here
      obtain ⟨_, other, is'', same⟩ := reg_ ready here
      cases is''.symm.trans is'
      rw [same, at_, digit_at_place, digit_first (digit_lt _ _)]
  | above place index =>
    obtain ⟨number', is', rfl⟩ := Option.map_eq_some_iff.mp is_
    simp only [Source.looks, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap, List.mem_map, List.mem_range, Prod.mk.injEq] at member
    rcases member with member | ⟨_, _, end_, which, rfl, rfl⟩
    · obtain ⟨less, is_⟩ := below_ member seen
      rw [is_, digit_low _ less]
    · have at_ : ∃ more, (-1 - x).toNat = place + more := by
        rcases which with rfl | rfl
        · exact ⟨0, here_ _ (seen _ (.head _))⟩
        · obtain ⟨more, is_⟩ := far_ _ (seen _ (.head _)); exact ⟨_, is_⟩
      obtain ⟨more, at_⟩ := at_
      have here := seen _ (.tail _ (.head _))
      rw [near_, Int.add_zero] at here
      obtain ⟨_, other, is'', same⟩ := reg_ ready here
      cases is''.symm.trans is'
      rw [same, at_, digit_high, digit_from]
  | power place =>
    cases is_
    simp only [Source.looks, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at member
    rcases member with member | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · obtain ⟨less, is_⟩ := below_ member seen
      rw [is_, digit_low _ less]
    · obtain ⟨more, is_⟩ := far_ _ (seen _ (.head _))
      rw [is_, digit_high, digit_beyond (by decide)]
    · rw [here_ _ (seen _ (.head _)), digit_at_place]; rfl

end Sources

end Run

end Ink.Ledger
