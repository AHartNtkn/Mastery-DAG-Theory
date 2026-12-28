import Machine

/-! Small cases, worked out from the definitions. Marks are numbers here. -/

set_option autoImplicit false

namespace Ink.EffortExamples

abbrev Steps := List (Step Nat)

def write (sees : List (Site × Nat)) (place : Site) (mark : Nat) (stuck := false) : Step Nat :=
  { sees := sees.map fun look => (look.1, some (.mark look.2)), stuck, makes := .write place (.mark mark) }

/-- What the work comes to within this many steps. All the work below is over by then. -/
def doing (steps : Steps) (page : Page Nat) (mind : List Nat := []) : Rat := average steps 14 ⟨page, mind⟩

/-- All the work that can come about within this many steps. -/
def works (steps : Steps) : Nat → Work Nat → List (Work Nat)
  | 0, work => [work]
  | count + 1, work => work :: ((options steps work).flatMap fun act => works steps count (work.after act))

/-- The effort of learning all the steps, when these are all the problems. -/
def learning (steps : Steps) (pages : List (Page Nat)) (mind : List Nat := []) (count := 6) : Nat :=
  let all := pages.flatMap fun page => works steps count ⟨page, mind⟩
  (steps.map fun step => all.foldr (fun work most => ((options steps work).filter (· ∈ step.ways work)).foldr
    (fun act most => max most (step.cue + 1 + step.idle work + ruledOut steps work act)) most) (step.cue + 1)).sum

/-! Ten digits after a name: ten steps of effort 2, however they are divided into skills. -/

def phone : Steps := (List.range 10).map fun (place : Nat) => write [((0, 0), 100)] ((place : Int) + 1, 0) place

#guard (phone.map (·.cue + 1)) = List.replicate 10 2

/-! Five phone numbers that start with the same three digits: each learned by itself, or through one mark that stands
for the shared start. -/

def fiveNames : List (Page Nat) := (List.range 5).map fun name => [((0, 0), 100 + name)]
def separately : Steps := (List.range 5).flatMap fun name => (List.range 3).map fun (place : Nat) =>
  write [((0, 0), 100 + name)] ((place : Int) + 1, 0) place
def shared : Steps := ((List.range 5).map fun name => write [((0, 0), 100 + name)] (0, 1) 90) ++
  (List.range 3).map fun (place : Nat) => write [((0, 0), 90)] ((place : Int) + 1, -1) place
#guard learning separately fiveNames = 30 ∧ doing separately [((0, 0), 102)] = 3
#guard learning shared fiveNames = 16 ∧ doing shared [((0, 0), 102)] = 4

/-! Choosing one of eight marks without a cue, at once or by three either-or choices. -/

def eight : Steps := (List.range 8).map fun mark => write [((0, 0), 100)] (1, 0) mark
def halves : Steps :=
  [0, 1].map (fun mark => write [((0, 0), 100)] (1, 0) (10 + mark)) ++
  ([0, 1].flatMap fun first => [0, 1].map fun mark => write [((0, 0), 10 + first)] (1, 0) (20 + 2 * first + mark)) ++
  ([0, 1, 2, 3].flatMap fun first => [0, 1].map fun mark => write [((0, 0), 20 + first)] (1, 0) (30 + 2 * first + mark))
def start : Page Nat := [((0, 0), 100)]

#guard doing eight start = 8 ∧ learning eight [start] = 72
#guard doing halves start = 6 ∧ learning halves [start] = 42

/-- One of the eight, or a cue on the page for each. -/
def cued : Steps := (List.range 8).map fun mark => write [((0, 0), 200 + mark)] (1, 0) mark
#guard doing cued [((0, 0), 203)] = 1 ∧ learning cued ((List.range 8).map fun mark => [((0, 0), 200 + mark)]) = 16

/-! Two methods of three steps, where the second gets nowhere. Neither rules the other out. -/

def method (row : Int) (name : Nat) : Steps :=
  [write [((0, 0), 100)] (1, row) name, write [((0, 0), name)] (1, 0) (name + 1), write [((0, 0), name + 1)] (1, 0) (name + 2)]
#guard doing (method 0 10) start = 3
#guard doing (method 0 10 ++ method 1 20) start = 6

/-! Two ways of filling in a row of boxes. The page shows one of eight shapes, and for each method the boxes that it
has to tick: two if the method suits the shape, and eight if not. -/

def boxes (row : Int) (count : Nat) : Page Nat := (List.range count).map fun (place : Nat) => (((place : Int) + 1, row), 50)
def shape (number : Nat) : Page Nat :=
  ((0, 0), 100) :: ((0, -1), 200 + number) ::
    boxes 3 (if number < 4 then 2 else 8) ++ boxes 6 (if number < 4 then 8 else 2)

/-- Once method 1 or 2 is chosen, by writing it down, tick its boxes one after another. -/
def ticks (which : Nat) : Steps :=
  let row : Int := if which = 1 then 2 else 5
  [write [((0, 0), which), ((1, row), 50)] (1, row + 1) (10 + which),
    write [((0, 1), 10 + which), ((1, 0), 50)] (1, 1) (10 + which)]
def always (which : Nat) : Step Nat := write [((0, 0), 100)] (0, 1) which
def otherwise (which : Nat) : Step Nat := write [((0, 0), 100)] (0, 1) which true
def forShape (which number : Nat) : Step Nat := write [((0, 0), 200 + number)] (0, 2) which

/-- Effort of learning, and of doing each of the eight shapes. -/
def result (steps : Steps) : Nat × List Rat :=
  (learning steps ((List.range 8).map shape) [] 10, (List.range 8).map fun number => doing steps (shape number))

#guard result (ticks 1 ++ [always 1]) = (8, [3, 3, 3, 3, 9, 9, 9, 9])
#guard result (ticks 1 ++ ticks 2 ++ [always 1, always 2]) = (18, [7, 7, 7, 7, 7, 7, 7, 7])
#guard result (ticks 1 ++ ticks 2 ++ [otherwise 1, forShape 2 4, forShape 2 5]) = (19, [3, 3, 3, 3, 3, 3, 9, 9])
#guard result (ticks 1 ++ ticks 2 ++ [otherwise 1, forShape 2 4, forShape 2 5, forShape 2 6, forShape 2 7]) =
  (23, [3, 3, 3, 3, 3, 3, 3, 3])

/-! Ticking ten boxes, with nothing in mind and with three marks to remember. -/

/-- The boxes one after another, so that there is only one way to go. -/
def inTurn : Steps := [write [((0, 0), 100), ((1, 0), 50)] (1, 1) 60, write [((0, 1), 60), ((1, 0), 50)] (1, 1) 60]
def tenInRow : Page Nat := ((0, 0), 100) :: boxes 0 10
#guard doing inTurn tenInRow = 10 ∧ doing inTurn tenInRow [1, 2, 3] = 40

end Ink.EffortExamples
