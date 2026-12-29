import Effort
import TaskContract

/-! How a mastery DAG asks its tasks on a page.

The tasks list the values that a question gives and the values that an answer gives. They say nothing about how these are written. A DAG has
a notation for each kind of value, and a sheet for each task. The sheet says what is asked, and where each value goes.

Each value is drawn on its own. Where it goes doesn't depend on any value, and nothing is printed that depends on two of them. Somebody
who fills in the sheet only has to copy. So whatever takes two values together, such as adding them, is left to the learner. Any other
help goes by a single value, and then it is part of how that value is written. -/

set_option autoImplicit false

namespace Ink

open Contracts

/-- A way of writing the values of one kind. The room is how many places there are to write in: in three places, 47 can be written as 047.
All the values of a kind on a page get the same room. Each value needs some least room. With more room it may be written in the same way or
in another. No writing stands for two values. -/
structure Notation (Mark Value : Type) where
  writes : Nat → Value → List Mark
  least : Value → Nat
  readable : ∀ {room more value other}, least value ≤ room → least other ≤ more → writes room value = writes more other → value = other

/-- Evenly spaced squares, one for each mark of a value. -/
structure Track where
  first : Site
  step : Site

def Track.site (track : Track) (place : Nat) : Site := (track.first.1 + place * track.step.1, track.first.2 + place * track.step.2)

/-- What is printed for every question, a track for each value that the question gives, and a track for each value of the answer. Beside
every mark of a value there can be more marks, always the same ones, such as a line under each digit. -/
structure Sheet (Mark : Type) where
  sign : Page Mark
  value : Nat → Track
  beside : Nat → List (Site × Mark) := fun _ => []
  answer : Nat → Track

variable {Mark : Type}

/-- One value, drawn on its own. -/
def Sheet.draw (sheet : Sheet Mark) (index : Nat) (word : List Mark) : Page Mark := word.zipIdx.flatMap fun (mark, place) =>
  let site := (sheet.value index).site place
  (site, mark) :: (sheet.beside index).map fun (far, other) => (shift site far, other)

def Sheet.page (sheet : Sheet Mark) (words : List (List Mark)) : Page Mark := sheet.sign ++ words.zipIdx.flatMap fun (word, index) => sheet.draw index word

/-- The marks along the track, up to the first blank. -/
def Track.Reads [DecidableEq Mark] (track : Track) (page : Page Mark) (word : List Mark) : Prop := ∀ place ≤ word.length, page.at (track.site place) = word[place]?

/-- The values that questions and answers are about. They come with the tasks. If a task lists the numbers and signs of 7 + 8 × 2 one by one, no
notation can show which operation comes first. If it gives the whole expression as one value, a notation can, and it can write the
result beside it. Then doing that isn't part of the task. -/
structure Content {Tag : Type} (Input Output : Tag → Type) where
  Kind : Type
  Value : Kind → Type
  question : ∀ tag, Input tag → List (Sigma Value)
  answer : ∀ tag, Output tag → List (Sigma Value)

section Written

variable {Kind : Type} {Value : Kind → Type} (style : ∀ kind, Notation Mark (Value kind))

/-- There is enough room for all of these values. -/
def Fits (room : Kind → Nat) (values : List (Sigma Value)) : Prop := ∀ value ∈ values, (style value.1).least value.2 ≤ room value.1

def write (room : Kind → Nat) (values : List (Sigma Value)) : List (List Mark) := values.map fun value => (style value.1).writes (room value.1) value.2

/-- Each value can be read along its track, written in any room that is enough. After the last one there is nothing. -/
def Sheet.Shows [DecidableEq Mark] (sheet : Sheet Mark) (page : Page Mark) (values : List (Sigma Value)) : Prop :=
  (∀ index value, values[index]? = some value → ∃ room, (style value.1).least value.2 ≤ room ∧ (sheet.answer index).Reads page ((style value.1).writes room value.2)) ∧
    page.at (sheet.answer values.length).first = none

end Written

/-- How a DAG asks its tasks: a notation for each kind of value, and a sheet for each task, which can depend on the room but not on the
values. The questions of the tasks are among the questions of the DAG's subject. They look the way the sheet says, and what counts as a
right answer there shows an accepted answer. The DAG has to cope with any room that is enough. Its work is measured in the least room. -/
structure Asks {Tag Question : Type} {Input Output : Tag → Type} [DecidableEq Mark] (tasks : ∀ tag, Task (Input tag) (Output tag))
    (content : Content Input Output) (subject : Subject Mark Question) (asked : Tag → Question → Prop) where
  style : ∀ kind, Notation Mark (content.Value kind)
  sheet : Tag → (content.Kind → Nat) → Sheet Mark
  ask : ∀ tag input room, Fits style room (content.question tag input) → Question
  every : ∀ tag question, asked tag question ↔ ∃ input room fits, question = ask tag input room fits
  drawn : ∀ tag input room fits site,
    (subject.page (ask tag input room fits)).at site = ((sheet tag room).page (write style room (content.question tag input))).at site
  right : ∀ tag input room fits page, subject.right (ask tag input room fits) page = true →
    ∃ output, (tasks tag).accepts input output ∧ (sheet tag room).Shows style page (content.answer tag output)
  usual : ∀ tag, Input tag → content.Kind → Nat
  fits : ∀ tag input, Fits style (usual tag input) (content.question tag input)
  tight : ∀ tag input room, Fits style room (content.question tag input) → ∀ kind, usual tag input kind ≤ room kind

/-- The question for this input, in the least room. -/
def Asks.usually {Tag Question : Type} {Input Output : Tag → Type} [DecidableEq Mark] {tasks : ∀ tag, Task (Input tag) (Output tag)}
    {content : Content Input Output} {subject : Subject Mark Question} {asked : Tag → Question → Prop} (asks : Asks tasks content subject asked)
    (tag : Tag) (input : Input tag) : Question := asks.ask tag input _ (asks.fits tag input)

/-- A notation that writes each value in one way, whatever the room. -/
def Notation.plain {Value : Type} (word : Value → List Mark) (apart : ∀ value other, word value = word other → value = other) : Notation Mark Value :=
  ⟨fun _ => word, fun _ => 0, fun _ _ same => apart _ _ same⟩

theorem Page.at_append (one other : Page Mark) (site : Site) : Page.at (one ++ other) site = (one.at site).or (other.at site) := by
  simp only [Page.at, List.find?_append]; cases one.find? (·.1 = site) <;> rfl

/-- What is where when a value is written in a row, from right to left. -/
theorem Sheet.at_draw {sheet : Sheet Mark} {index : Nat} {right row : Int} (track : sheet.value index = ⟨(right, row), (-1, 0)⟩) (plain : sheet.beside index = [])
    (word : List Mark) (x y : Int) : (sheet.draw index word).at (x, y) = if y = row ∧ x ≤ right then word[(right - x).toNat]? else none := by
  have all : ∀ start : Nat, Page.at ((word.zipIdx start).flatMap fun (mark, place) => [(((right - place, row) : Site), mark)]) (x, y) =
      if y = row ∧ x ≤ right - start then word[(right - start - x).toNat]? else none := by
    induction word with
    | nil => intro start; simp [Page.at]
    | cons first rest ih =>
      intro start
      rw [List.zipIdx_cons, List.flatMap_cons, Page.at_append, ih]
      by_cases here : x = right - start ∧ y = row
      · obtain ⟨rfl, rfl⟩ := here; simp [Page.at]
      · have miss : Page.at [(((right - start, row) : Site), first)] (x, y) = none := by simp [Page.at]; omega
        rw [miss, Option.none_or]
        by_cases inside : y = row ∧ x ≤ right - start
        · rw [ite_eq_left inside, ite_eq_left (by omega), show (right - start - x).toNat = (right - ((start + 1 : Nat) : Int) - x).toNat + 1 by omega, List.getElem?_cons_succ]
        · rw [ite_eq_right inside, ite_eq_right (by omega)]
  have := all 0
  simp only [Sheet.draw, track, plain, Track.site, List.map_nil]
  simpa [Int.sub_eq_add_neg] using this

/-- The same with a mark at this distance above or below every mark. -/
theorem Sheet.at_underlined {sheet : Sheet Mark} {index : Nat} {right row down : Int} {line : Mark} (track : sheet.value index = ⟨(right, row), (-1, 0)⟩)
    (under : sheet.beside index = [((0, down), line)]) (word : List Mark) (x y : Int) : (sheet.draw index word).at (x, y) =
      if x ≤ right then if y = row then word[(right - x).toNat]? else if y = row + down then word[(right - x).toNat]?.map fun _ => line else none else none := by
  have all : ∀ start : Nat, Page.at ((word.zipIdx start).flatMap fun (mark, place) => [(((right - place, row) : Site), mark), ((right - place, row + down), line)]) (x, y) =
      if x ≤ right - start then if y = row then word[(right - start - x).toNat]? else if y = row + down then word[(right - start - x).toNat]?.map fun _ => line else none else none := by
    induction word with
    | nil => intro start; simp [Page.at]
    | cons first rest ih =>
      intro start
      rw [List.zipIdx_cons, List.flatMap_cons, Page.at_append, ih]
      by_cases here : x = right - start
      · subst here
        by_cases top : y = row
        · subst top; simp [Page.at]
        · by_cases low : y = row + down
          · subst low; simp [Page.at, List.find?, top, Ne.symm top]
          · simp [Page.at, top, low, Ne.symm top, Ne.symm low]
      · have miss : Page.at [(((right - start, row) : Site), first), ((right - start, row + down), line)] (x, y) = none := by simp [Page.at]; omega
        rw [miss, Option.none_or]
        by_cases inside : x ≤ right - start
        · rw [ite_eq_left inside, ite_eq_left (by omega), show (right - start - x).toNat = (right - ((start + 1 : Nat) : Int) - x).toNat + 1 by omega, List.getElem?_cons_succ]
        · rw [ite_eq_right inside, ite_eq_right (by omega)]
  have := all 0
  simp only [Sheet.draw, track, under, Track.site, List.map_cons, List.map_nil, shift]
  simpa [Int.sub_eq_add_neg] using this

/-- With such notations, a DAG has one question for each problem. -/
def Asks.plain {Tag Question : Type} {Input Output : Tag → Type} [DecidableEq Mark] {tasks : ∀ tag, Task (Input tag) (Output tag)}
    {content : Content Input Output} {subject : Subject Mark Question} {asked : Tag → Question → Prop} (word : ∀ kind, content.Value kind → List Mark)
    (apart : ∀ kind value other, word kind value = word kind other → value = other) (sheet : Tag → Sheet Mark) (ask : ∀ tag, Input tag → Question)
    (every : ∀ tag question, asked tag question ↔ ∃ input, question = ask tag input)
    (drawn : ∀ tag input site, (subject.page (ask tag input)).at site = ((sheet tag).page ((content.question tag input).map fun value => word value.1 value.2)).at site)
    (right : ∀ tag input page, subject.right (ask tag input) page = true → ∃ output, (tasks tag).accepts input output ∧
      (∀ index value, (content.answer tag output)[index]? = some value → ((sheet tag).answer index).Reads page (word value.1 value.2)) ∧
        page.at ((sheet tag).answer (content.answer tag output).length).first = none) : Asks tasks content subject asked where
  style kind := .plain (word kind) (apart kind)
  sheet tag _ := sheet tag
  ask tag input _ _ := ask tag input
  every tag question := (every tag question).trans ⟨fun ⟨input, same⟩ => ⟨input, fun _ => 0, fun _ _ => Nat.le_refl 0, same⟩, fun ⟨input, _, _, same⟩ => ⟨input, same⟩⟩
  drawn tag input _ _ := drawn tag input
  right tag input _ _ page fine := by
    obtain ⟨output, accepted, reads, after⟩ := right tag input page fine
    exact ⟨output, accepted, fun index value here => ⟨0, Nat.le_refl 0, reads index value here⟩, after⟩
  usual _ _ _ := 0
  fits _ _ _ _ := Nat.le_refl 0
  tight _ _ _ _ _ := Nat.zero_le _

/-! No sheet does an addition. -/

section Adding

variable [DecidableEq Mark]

omit [DecidableEq Mark] in
theorem alike {sign zero one : Option Mark} {none_ single double here there : Option Mark} (a : sign.or (zero.or single) = here)
    (b : sign.or (one.or none_) = here) (c : sign.or (zero.or double) = there) (d : sign.or (one.or single) = there) : here = there := by
  subst a c; cases sign <;> cases zero <;> cases one <;> simp_all

/-- Suppose that a notation writes each number in one way, whatever the room. Then no sheet shows the sum of two numbers before the learner has
done anything. For some two numbers, there is something left to do. Tallies are such a notation, and so are ordinary digits and prime factors. -/
theorem no_sheet_adds (style : Notation Mark Nat) (once : ∀ room value, style.writes room value = style.writes 0 value) (sheet : Sheet Mark) :
    ¬ ∀ one other : Nat, sheet.Shows (Kind := Unit) (fun _ => style) (sheet.page [style.writes 0 one, style.writes 0 other]) [⟨(), one + other⟩] := by
  intro shows
  have reads : ∀ one other place, place ≤ (style.writes 0 (one + other)).length → ((Page.at sheet.sign ((sheet.answer 0).site place)).or
      ((Page.at (sheet.draw 0 (style.writes 0 one)) ((sheet.answer 0).site place)).or (Page.at (sheet.draw 1 (style.writes 0 other)) ((sheet.answer 0).site place)))) =
        (style.writes 0 (one + other))[place]? := by
    intro one other place inside
    obtain ⟨room, _, reads⟩ := (shows one other).1 0 ⟨(), one + other⟩ rfl
    change ((sheet.answer 0).Reads _ (style.writes room (one + other))) at reads
    rw [once room] at reads
    have reads := reads place inside
    exact Eq.trans (by simp [Sheet.page, Page.at_append]) reads
  have same : ∀ place : Nat, (style.writes 0 1)[place]? = (style.writes 0 2)[place]? := by
    intro place
    induction place using Nat.strongRecOn with
    | ind place before =>
      by_cases one : (style.writes 0 1).length < place
      · have := before _ one
        rw [List.getElem?_eq_none (Nat.le_refl _), eq_comm, List.getElem?_eq_none_iff] at this
        rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
      by_cases two : (style.writes 0 2).length < place
      · have := before _ two
        rw [List.getElem?_eq_none (Nat.le_refl (style.writes 0 2).length), List.getElem?_eq_none_iff] at this
        rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
      have a := reads 0 1 place (by simpa using one)
      have b := reads 1 0 place (by simpa using one)
      have c := reads 0 2 place (by simpa using two)
      have d := reads 1 1 place (by simpa using two)
      simp only [Nat.zero_add, Nat.add_zero, Nat.reduceAdd] at a b c d
      exact alike a b c d
  have := style.readable (room := max (style.least 1) (style.least 2)) (more := max (style.least 1) (style.least 2)) (value := 1) (other := 2)
    (Nat.le_max_left _ _) (Nat.le_max_right _ _) (by rw [once, once _ 2]; exact List.ext_getElem? same)
  omega

end Adding

end Ink
