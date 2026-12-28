import Machine

/-! Small cases, worked out from the definitions. Marks and skills are numbers here, and skill 0 is the one that the
learner works on the problems with. -/

set_option autoImplicit false

namespace Ink.EffortExamples

abbrev Steps := List (Step Nat Nat)

/-- The steps of skills 0, 1 and so on. -/
def library (skills : List Steps) : Library Nat Nat := fun name => skills.getD name []

def looking (sees : List (Site × Nat)) (does : Doing Nat Nat) (stuck := false) : Step Nat Nat :=
  { sees := sees.map fun look => (look.1, some (.mark look.2)), stuck, does }

def write (sees : List (Site × Nat)) (place : Site) (mark : Nat) (stuck := false) : Step Nat Nat :=
  looking sees (.write place (.mark mark)) stuck

def start (page : Page Nat) (mind : List Nat := []) : Work Nat Nat := ⟨page, mind, [0]⟩

/-- The effort of doing a problem with these skills mastered, when the work is over within this many steps. -/
def doing (skills : List Steps) (page : Page Nat) (mind : List Nat := []) (mastered : Nat → Bool := fun _ => true)
    (count := 16) : Rat := average (library skills) mastered count (start page mind)

def over (skills : List Steps) (page : Page Nat) (count := 16) : Bool := OverWithin (library skills) count (start page)

/-- All the work that can come about within this many steps. -/
def works (skills : List Steps) : Nat → Work Nat Nat → List (Work Nat Nat)
  | 0, work => [work]
  | count + 1, work => work :: ((options (library skills) work).flatMap fun act => works skills count (work.after act))

/-- Where the learner starts using a skill: on the problems, for skill 0, and otherwise wherever the work takes it up. -/
def starts (skills : List Steps) (pages : List (Page Nat)) (count name : Nat) : List (Work Nat Nat) :=
  if name = 0 then pages.map start else
    ((pages.flatMap fun page => works skills count (start page)).flatMap fun work =>
      ((options (library skills) work).filter (·.done = .started name)).map fun act =>
        { work.after act with inUse := [name] }).eraseDups

/-- The skills that have to be learned along with this one. -/
def needed (skills : List Steps) (mastered : List Nat) : Nat → Nat → List Nat
  | 0, name => [name]
  | count + 1, name => (name :: (library skills name).flatMap fun step => match step.does with
      | .use other => if other ∈ mastered then [] else needed skills mastered count other
      | _ => []).eraseDups

/-- The effort of learning a skill when these others are mastered and these are all the problems. -/
def learning (skills : List Steps) (pages : List (Page Nat)) (mastered : List Nat) (name : Nat) (count := 10) : Nat :=
  let lib := library skills
  let known := fun name => decide (name ∈ mastered)
  let all := (starts skills pages count name).flatMap (works skills count)
  ((needed skills mastered 5 name).flatMap fun owner => (lib owner).map fun step =>
    all.foldr (fun work most => work.inUse.zipIdx.foldr (fun skill most => if skill.1 = owner then
      ((options lib work).filter (· ∈ step.ways work skill.2)).foldr
        (fun act most => max most (load lib known work act + step.cue)) most else most) most) step.size).sum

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
#guard doing [eight] blank = 8 ∧ learning [eight] [blank] [] 0 = 72
#guard doing [halves] blank = 6 ∧ learning [halves] [blank] [] 0 = 42
#guard doing [cued] [((0, 0), 203)] = 1 ∧ learning [cued] ((List.range 8).map fun mark => [((0, 0), 200 + mark)]) [] 0 = 16

/-! Five phone numbers that start with the same three digits: the start learned for each name, or as a skill of its own.
The name is written above a mark for the number. -/

def names : List (Page Nat) := (List.range 5).map fun name => [((0, 0), 100), ((0, -1), 200 + name)]
def digits (seen : Nat) (row : Int) : Steps := (List.range 3).map fun (place : Nat) => write [((0, 0), seen)] ((place : Int) + 1, row) place
def separately : Steps := (List.range 5).flatMap fun name => digits (200 + name) 1
def through : Steps := (List.range 5).map fun name => looking [((0, 0), 200 + name)] (.use 1)
def five : Page Nat := [((0, 0), 100), ((0, -1), 202)]
#guard learning [separately] names [] 0 = 30 ∧ doing [separately] five = 3
#guard learning [through, digits 100 0] names [] 1 = 6 ∧ learning [through, digits 100 0] names [1] 0 = 10 ∧
  doing [through, digits 100 0] five = 4

/-! Two methods that each tick a row of boxes. The page shows one of eight shapes, and for each method two boxes if it
suits the shape, and eight if not. Skill 0 chooses a method, and the learner finishes with only that one. -/

def shape (number : Nat) : Page Nat :=
  ((0, 0), 100) :: ((0, -1), 200 + number) :: boxes 3 (if number < 4 then 2 else 8) ++ boxes 6 (if number < 4 then 8 else 2)
def first : Steps := [write [((0, 0), 100), ((1, 3), 50)] (1, 4) 61, write [((0, 1), 61), ((1, 0), 50)] (1, 1) 61]
def second : Steps := [write [((0, 0), 100), ((1, 6), 50)] (1, 7) 62, write [((0, 1), 62), ((1, 0), 50)] (1, 1) 62]
def always (which : Nat) : Step Nat Nat := looking [] (.use which)
def otherwise (which : Nat) : Step Nat Nat := looking [] (.use which) true
def forShape (which number : Nat) : Step Nat Nat := looking [((0, 0), 200 + number)] (.use which)

/-- The effort of learning the choice, once the methods are mastered, and of doing each of the eight shapes. -/
def result (choice : Steps) : Nat × List Rat :=
  (learning [choice, first, second] ((List.range 8).map shape) [1, 2] 0,
    (List.range 8).map fun number => doing [choice, first, second] (shape number))

#guard (learning [[always 1], first, second] ((List.range 8).map shape) [] 1, learning [[always 2], first, second] ((List.range 8).map shape) [] 2) = (6, 6)
#guard result [always 1] = (1, [3, 3, 3, 3, 9, 9, 9, 9])
#guard result [always 1, always 2] = (4, [7, 7, 7, 7, 7, 7, 7, 7])
#guard result [otherwise 1, forShape 2 4, forShape 2 5] = (6, [3, 3, 3, 3, 3, 3, 9, 9])
#guard result [otherwise 1, forShape 2 4, forShape 2 5, forShape 2 6, forShape 2 7] = (10, [3, 3, 3, 3, 3, 3, 3, 3])

/-! How many sevens are in 52: use counting in sevens, and stop it at 56. Counting was learned with ordinary steps and
would go on to 70. Marks 0 to 99 are numbers, and 107 is an answer. -/

def sevens : Steps := (List.range 10).map fun count => write [((0, 0), 7 * count)] (1, 0) (7 * count + 7)
def fiftyTwo : Steps :=
  [looking [((0, 0), 100)] (.hold (.mark 52)),
    { sees := [((0, 0), some (.mark 0)), ((1, 0), none)], uses := [(.mark 52, true)], does := .use 1 },
    { sees := [((0, 0), some (.mark 56))], uses := [(.mark 52, true)], does := .write (0, 1) (.mark 107) },
    looking [((0, 0), 107)] .stop]
/-- The mark 100 stands for the question. -/
def intoSevens : Page Nat := [((0, 0), 0), ((0, -1), 100)]
#guard doing [fiftyTwo, sevens] intoSevens = 23 ∧ over [fiftyTwo, sevens] intoSevens
#guard (works [fiftyTwo, sevens] 16 (start intoSevens)).all fun work =>
  work.page.at (9, 0) = none ∧ (options (library [fiftyTwo, sevens]) work = [] → work.page.at (8, 1) = some 107)

/-! Halving 6 by trying 1, 2 and so on. A wrong guess stays on the page, crossed out by the mark 99 under it, and the
answer is the number with the mark 98 under it. The page shows the question as 206. -/

def trying : Steps :=
  [write [((0, 0), 206)] (1, 0) 1, looking [((0, 0), 206)] (.hold (.mark 6))] ++
  ((List.range 5).map fun guess => { write [((0, 0), guess + 1)] (0, 1) (if 2 * (guess + 1) = 6 then 98 else 99) with uses := [(.mark 6, true)] }) ++
  (List.range 4).map fun guess => write [((0, 0), guess + 1), ((0, 1), 99)] (1, 0) (guess + 2)
def half : Page Nat := [((0, 0), 206)]
def answer (page : Page Nat) : Option Nat := (page.find? fun mark => page.at (mark.1.1, mark.1.2 + 1) = some 98).map (·.2)
#guard over [trying] half ∧ (works [trying] 16 (start half)).all fun work =>
  options (library [trying]) work = [] → work.page.at (1, 0) = some 1 ∧ work.page.at (1, 1) = some 99 ∧ answer work.page = some 3
#guard doing [trying] half = 25 / 2

/-! Doing a problem before some of the skills are mastered. -/

#guard doing [through, digits 100 0] five [] (· = 1) = 5 ∧ doing [through, digits 100 0] five [] (· = 0) = 10

/-! The eight cued steps as a chain of eight skills with one step each. Each skill also takes up the next. -/

def chain : List Steps := (List.range 8).map fun mark =>
  write [((0, 0), 200 + mark)] (1, 0) mark :: if mark < 7 then [looking [] (.use (mark + 1))] else []
def shown : List (Page Nat) := (List.range 8).map fun mark => [((0, 0), 200 + mark)]
#guard ((List.range 8).map fun name => learning chain shown ((List.range 8).filter (· > name)) name) = [3, 3, 3, 3, 3, 3, 3, 2]
#guard doing chain [((0, 0), 203)] = 8 ∧ doing [cued] [((0, 0), 203)] = 1

end Ink.EffortExamples
