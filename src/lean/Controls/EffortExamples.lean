import Machine

/-! Small cases, worked out from the definitions. Marks and skills are numbers here, and skill 0 is the one that solves the
problems. -/

set_option autoImplicit false

namespace Ink.EffortExamples

abbrev Steps := List (Step Nat Nat)

/-- The parts of skills 0, 1 and so on. -/
def library (skills : List Steps) : Library Nat Nat := fun name => skills.getD name []

def all (skills : List Steps) : List (Route Nat Nat) := routes (library skills) skills.length 0

def write (sees : List (Site × Nat)) (place : Site) (mark : Nat) : Step Nat Nat :=
  { sees := sees.map fun look => (look.1, some (.mark look.2)), does := .write place (.mark mark) }

/-- Another skill applies where these marks are. -/
def use (name : Nat) (sees : List (Site × Nat) := []) (shows : List Nat := []) (stuck := false) : Step Nat Nat :=
  { sees := sees.map fun look => (look.1, some (.mark look.2)), shows, stuck, does := .use name }

/-- The effort of doing a problem with these skills mastered, when the work is over within this many steps. -/
def doing (skills : List Steps) (page : Page Nat) (mind : List Nat := []) (mastered : Nat → Bool := fun _ => true)
    (count := 24) : Rat := average (all skills) mastered count ⟨page, mind⟩

def over (skills : List Steps) (page : Page Nat) (count := 24) : Bool := OverWithin (all skills) count ⟨page, []⟩

/-- All the work that can come about within this many steps. -/
def works (all : List (Route Nat Nat)) : Nat → Work Nat → List (Work Nat)
  | 0, work => [work]
  | count + 1, work => work :: ((options all work).flatMap fun act => works all count (work.after act))

/-- All the work that can be left when nothing fits any more. -/
def ends (skills : List Steps) (page : Page Nat) (count := 24) : List (Work Nat) :=
  ((works (all skills) count ⟨page, []⟩).filter fun work => options (all skills) work = []).eraseDups

/-- The skills that have to be learned along with this one. -/
def needed (skills : List Steps) (mastered : List Nat) : Nat → Nat → List Nat
  | 0, name => [name]
  | count + 1, name => (name :: (library skills name).flatMap fun step => match step.does with
      | .use other => if other ∈ mastered then [] else needed skills mastered count other
      | _ => []).eraseDups

/-- The effort of learning a skill when these others are mastered and these are all the problems. -/
def learning (skills : List Steps) (pages : List (Page Nat)) (mastered : List Nat) (name : Nat) (count := 10) : Nat :=
  let through := (all skills).filter (·.any (·.1 = name))
  let practice := (pages.flatMap fun page => works (all skills) count ⟨page, []⟩).eraseDups.flatMap (works through count)
  ((needed skills mastered 5 name).flatMap fun owner => (library skills owner).map fun step =>
    practice.foldr (fun work most => ((options through work).filter fun act =>
      through.any fun route => (owner, step) ∈ route ∧ act ∈ route.acts work).foldr
        (fun act most => max most (load through work act + step.cue)) most) step.size).sum

def boxes (row : Int) (count : Nat) : Page Nat := (List.range count).map fun (place : Nat) => (((place : Int) + 1, row), 50)

/-! Ticking ten boxes one after another, with nothing in mind and with three marks to remember. It makes no difference
whether the step mentions the marks. -/

def ticking : Steps := [write [((0, 0), 100), ((1, 0), 50)] (1, 1) 60, write [((0, 1), 60), ((1, 0), 50)] (1, 1) 60]
def tenBoxes : Page Nat := ((0, 0), 100) :: boxes 0 10
#guard doing [ticking] tenBoxes = 10 ∧ doing [ticking] tenBoxes [1, 2, 3] = 40
#guard doing [ticking.map fun step => { step with uses := [(.mark 1, true), (.mark 2, true), (.mark 3, true)] }]
  tenBoxes [1, 2, 3] = 40

/-! Choosing one of eight marks without a cue, at once or by three either-or choices, and with a cue for each. -/

def eight : Steps := (List.range 8).map fun mark => write [((0, 0), 100)] (1, 0) mark
def halves : Steps :=
  [0, 1].map (fun mark => write [((0, 0), 100)] (1, 0) (10 + mark)) ++
  ([0, 1].flatMap fun first => [0, 1].map fun mark => write [((0, 0), 10 + first)] (1, 0) (20 + 2 * first + mark)) ++
  ([0, 1, 2, 3].flatMap fun first => [0, 1].map fun mark => write [((0, 0), 20 + first)] (1, 0) (30 + 2 * first + mark))
def cued : Steps := (List.range 8).map fun mark => write [((0, 0), 200 + mark)] (1, 0) mark
def blank : Page Nat := [((0, 0), 100)]
def shown : List (Page Nat) := (List.range 8).map fun mark => [((0, 0), 200 + mark)]
#guard doing [eight] blank = 8 ∧ learning [eight] [blank] [] 0 = 72
#guard doing [halves] blank = 6 ∧ learning [halves] [blank] [] 0 = 42
#guard doing [cued] [((0, 0), 203)] = 1 ∧ learning [cued] shown [] 0 = 16
/-! Learning to use the choice of eight, once it is mastered, still means weighing the eight against each other. -/
#guard learning [[use 1], eight] [blank] [1] 0 = 8

/-! The eight cued steps as a chain of eight skills with one step each. Each skill also uses the next. -/

def chain : List Steps := (List.range 8).map fun mark =>
  write [((0, 0), 200 + mark)] (1, 0) mark :: if mark < 7 then [use (mark + 1)] else []
#guard ((List.range 8).map fun name => learning chain shown ((List.range 8).filter (· > name)) name) = [3, 3, 3, 3, 3, 3, 3, 2]
#guard doing chain [((0, 0), 203)] = 1

/-! Five phone numbers that start with the same three digits: the start learned for each name, or as a skill of its own.
The name is written above a mark for the number. -/

def names : List (Page Nat) := (List.range 5).map fun name => [((0, 0), 100), ((0, -1), 200 + name)]
def digits (seen : Nat) (row : Int) : Steps := (List.range 3).map fun (place : Nat) => write [((0, 0), seen)] ((place : Int) + 1, row) place
def separately : Steps := (List.range 5).flatMap fun name => digits (200 + name) 1
def through : Steps := (List.range 5).map fun name => use 1 [((0, -1), 200 + name)]
def five : Page Nat := [((0, 0), 100), ((0, -1), 202)]
#guard learning [separately] names [] 0 = 30 ∧ doing [separately] five = 3
#guard learning [through, digits 100 0] names [] 1 = 6 ∧ learning [through, digits 100 0] names [1] 0 = 10 ∧
  doing [through, digits 100 0] five = 3
/-! The same, before one of the skills is mastered. -/
#guard doing [through, digits 100 0] five [] (· = 1) = 6 ∧ doing [through, digits 100 0] five [] (· = 0) = 6

/-! A calculation that alternates + and ×, from left to right. The signs 300 and 301 are in row 0, the numbers in row 1 and
the results in row 2. Everything is worked out modulo 3 to keep the tables small. In one skill for both tables, every step
has to look at the sign. -/

def table (sign : List (Site × Nat)) (result : Nat → Nat → Nat) (count := 3) : Steps :=
  (List.range count).flatMap fun first => (List.range count).map fun second =>
    write (sign ++ [((0, 2), first), ((0, 1), second)]) (1, 2) (result first second % count)
def plus := table [] (· + ·)
def times := table [] (· * ·)
def alternate : Steps := [use 1 [((0, 0), 300)], use 2 [((0, 0), 301)]]
def oneSkill : Steps := table [((0, 0), 300)] (· + ·) ++ table [((0, 0), 301)] (· * ·)
def calculation : Page Nat := ((0, 2), 1) :: (List.range 8).flatMap fun (place : Nat) =>
  [(((place : Int), 0), 300 + place % 2), (((place : Int), 1), place % 3)]
#guard doing [alternate, plus, times] calculation = 8 ∧ doing [oneSkill] calculation = 8
#guard doing [alternate, plus, times ++ [use 1 [((0, 0), 300)]]] calculation = 8
#guard learning [alternate, plus, times] [calculation] [1, 2] 0 = 4 ∧ learning [alternate, plus, times] [calculation] [] 1 = 27 ∧
  learning [oneSkill] [calculation] [] 0 = 72

/-- With full tables, the sizes add up to 4 + 300 + 300 for the first plan, and 800 for one skill. -/
def sizes (steps : Steps) : Nat := (steps.map (·.size)).sum
#guard sizes alternate + sizes (table [] (· + ·) 10) + sizes (table [] (· * ·) 10) = 604 ∧
  sizes (table [((0, 0), 300)] (· + ·) 10 ++ table [((0, 0), 301)] (· * ·) 10) = 800

/-! 2 + 2 and 2 × 2 on one page. Each table applies only next to its own sign. -/

def crowded : Page Nat := [((0, 0), 300), ((0, 1), 2), ((0, 2), 2), ((5, 0), 301), ((5, 1), 2), ((5, 2), 2)]
#guard doing [alternate, plus, times] crowded = 2
#guard (ends [alternate, plus, times] crowded).all fun work => work.page.at (1, 2) = some 1 ∧ work.page.at (6, 2) = some 1

/-! Two methods that each tick a row of boxes. The page shows one of eight shapes, and for each method two boxes if it
suits the shape, and eight if not. -/

def shape (number : Nat) : Page Nat :=
  ((0, 0), 100) :: ((0, -1), 200 + number) :: boxes 3 (if number < 4 then 2 else 8) ++ boxes 6 (if number < 4 then 8 else 2)
def first : Steps := [write [((0, 0), 100), ((1, 3), 50)] (1, 4) 61, write [((0, 1), 61), ((1, 0), 50)] (1, 1) 61]
def second : Steps := [write [((0, 0), 100), ((1, 6), 50)] (1, 7) 62, write [((0, 1), 62), ((1, 0), 50)] (1, 1) 62]

/-- The effort of learning when to use the methods, once they are mastered, and of doing each of the eight shapes. -/
def result (choice : Steps) : Nat × List Rat :=
  (learning [choice, first, second] ((List.range 8).map shape) [1, 2] 0,
    (List.range 8).map fun number => doing [choice, first, second] (shape number))

/-- Write down which method to use, where only one of the marks fits, and use the one that is written down. -/
def pick : Steps := [write [((0, 0), 100)] (0, 1) 401, write [((0, 0), 100)] (0, 1) 402, use 1 [] [401], use 2 [] [402]]
def byShape (seconds : List Nat) : Steps :=
  (List.range 8).map fun number => use (if number ∈ seconds then 2 else 1) [] [200 + number]
#guard result [use 1] = (1, [2, 2, 2, 2, 8, 8, 8, 8])
#guard result pick = (10, [7, 7, 7, 7, 7, 7, 7, 7])
#guard result (byShape [4, 5, 6, 7]) = (16, [2, 2, 2, 2, 2, 2, 2, 2])
#guard learning [pick, first, second] ((List.range 8).map shape) [] 1 = 6 ∧ learning [pick, first, second] ((List.range 8).map shape) [] 2 = 6

/-- Whichever method the learner picks, no step of the other one is taken. -/
def onlyOne (page : Page Nat) : Bool := (page.any (·.2 = 61)) != (page.any (·.2 = 62))
#guard (ends [pick, first, second] (shape 0)).length = 2 ∧ (ends [pick, first, second] (shape 0)).all fun work => onlyOne work.page

/-! A method that only works where there is a hint, 80, and another to fall back on. When the learner is stuck and the
answer, 70, is missing, that is written down as 402, and then the second method applies. -/

def hint : Steps := [write [((0, 0), 100), ((0, -1), 80)] (1, 0) 70]
def longWay : Steps := [write [((0, 0), 100)] (0, 1) 1, write [((0, 1), 1)] (0, 2) 2, write [((0, 2), 2)] (1, 0) 70]
def fallBack : Steps := [use 1, { sees := [((0, 0), some (.mark 100)), ((1, 0), none)], stuck := true, does := .write (0, 3) (.mark 402) },
  use 2 [] [402]]
#guard over [fallBack, hint, longWay] blank ∧ over [fallBack, hint, longWay] (((0, -1), 80) :: blank)
#guard doing [fallBack, hint, longWay] blank = 4 ∧ doing [fallBack, hint, longWay] (((0, -1), 80) :: blank) = 1

/-! How many sevens are in 52. Counting in sevens would go on to 70, and it was learned with ordinary steps. Comparing
writes 500 under a number up to 52, and 501 under a larger one. Counting applies only above a 500, so it stops at 56. Marks
0 to 99 are numbers, 107 is an answer, and 152 is the question. -/

def sevens : Steps := (List.range 10).map fun count => write [((0, 0), 7 * count)] (1, 0) (7 * count + 7)
def compare : Steps := (List.range 71).map fun number =>
  { write [((0, 0), number)] (0, 1) (if number ≤ 52 then 500 else 501) with shows := [152] }
def intoSevens : Steps := [use 1 [((0, 1), 500)], use 2, write [((0, 0), 56), ((0, 1), 501)] (0, 2) 107]
def fiftyTwo : Page Nat := [((0, 0), 0), ((0, -1), 152)]
#guard doing [intoSevens, sevens, compare] fiftyTwo = 18
#guard (ends [intoSevens, sevens, compare] fiftyTwo).all fun work => work.page.at (8, 0) = some 56 ∧
  work.page.at (9, 0) = none ∧ work.page.at (8, 2) = some 107

/-! Halving 6 by trying 1, 2 and so on. A wrong guess stays on the page, crossed out by the mark 99 under it, and the
answer is the number with the mark 98 under it. The page shows the question as 206. -/

def trying : Steps :=
  write [((0, 0), 206)] (1, 0) 1 ::
  ((List.range 5).map fun guess => { write [((0, 0), guess + 1)] (0, 1) (if 2 * (guess + 1) = 6 then 98 else 99) with shows := [206] }) ++
  (List.range 4).map fun guess => write [((0, 0), guess + 1), ((0, 1), 99)] (1, 0) (guess + 2)
def half : Page Nat := [((0, 0), 206)]
def answer (page : Page Nat) : Option Nat := (page.find? fun mark => page.at (mark.1.1, mark.1.2 + 1) = some 98).map (·.2)
#guard over [trying] half ∧ doing [trying] half = 6 ∧ (ends [trying] half).all fun work =>
  work.page.at (1, 0) = some 1 ∧ work.page.at (1, 1) = some 99 ∧ answer work.page = some 3

end Ink.EffortExamples
