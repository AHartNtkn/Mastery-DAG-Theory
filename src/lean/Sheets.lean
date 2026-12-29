import Effort
import TaskContract

/-! How a mastery DAG asks its tasks on a page.

The tasks list the values that a question gives and the values that an answer gives. They say nothing about how these are written. A DAG has
a notation for each kind of value, and a sheet for each task. The sheet shows the given values, each in its place, and one mark that says what is asked.

Nobody who fills in a sheet has to work anything out. Each value is drawn on its own, and where it goes doesn't depend on any value. So whatever takes
two values together, such as adding them, is left to the learner. The squares for the answer start blank, so every mark of an answer is the learner's. Any help goes by a single value, and then it is part of how that value is written.
There is also no space for help that doesn't depend on the values, such as a times table in the corner. A learner who needs one has to write it. -/

set_option autoImplicit false

namespace Ink

open Contracts

/-- A word, with this mark after it until the room is full, if there is such a mark. -/
def fill {Mark : Type} (pad : Option Mark) (room : Nat) (word : List Mark) : List Mark := word ++ (pad.map (List.replicate (room - word.length))).getD []

/-- A way of writing the values of one kind. Each value has one word. The room is how many places there are to write in. A notation can have a mark
that fills them up. So 47 is written as 47 in any room, or as 047 in three places if 0 is that mark. No writing stands for two values. -/
structure Notation (Mark Value : Type) where
  word : Value → List Mark
  pad : Option Mark := none
  readable : ∀ {room more value other}, fill pad room (word value) = fill pad more (word other) → value = other

def Notation.writes {Mark Value : Type} (style : Notation Mark Value) (room : Nat) (value : Value) : List Mark := fill style.pad room (style.word value)

/-- A value needs a place for each mark of its word. -/
def Notation.least {Mark Value : Type} (style : Notation Mark Value) (value : Value) : Nat := (style.word value).length

/-- A square that is always the same, or that moves on by the same distance for each place of room. So something can stand in front of a number that fills
its room. -/
structure Place where
  first : Site
  grow : Site := (0, 0)

def Place.site (place : Place) (room : Nat) : Site := (place.first.1 + room * place.grow.1, place.first.2 + room * place.grow.2)

/-- Evenly spaced squares, one for each mark of a value. -/
structure Track extends Place where
  step : Site

def Track.at (track : Track) (room place : Nat) : Site := ((track.site room).1 + place * track.step.1, (track.site room).2 + place * track.step.2)

/-- A mark that says what is asked, a track for each value that the question gives, and a track for each value of the answer. Beside every mark of
a value there can be another mark, always the same one, such as a line under each digit. -/
structure Sheet (Mark : Type) where
  sign : Option (Place × Mark) := none
  value : Nat → Track
  beside : Nat → Option (Site × Mark) := fun _ => none
  answer : Nat → Track

variable {Mark : Type}

/-- What is printed on every question sheet. -/
def Sheet.printed (sheet : Sheet Mark) (room : Nat) : Page Mark := (sheet.sign.map fun (place, mark) => (place.site room, mark)).toList

/-- One value, drawn on its own. -/
def Sheet.draw (sheet : Sheet Mark) (room index : Nat) (word : List Mark) : Page Mark := word.zipIdx.flatMap fun (mark, place) =>
  let site := (sheet.value index).at room place
  (site, mark) :: ((sheet.beside index).map fun (far, other) => (shift site far, other)).toList

def Sheet.page (sheet : Sheet Mark) (room : Nat) (words : List (List Mark)) : Page Mark :=
  sheet.printed room ++ words.zipIdx.flatMap fun (word, index) => sheet.draw room index word

/-- No square belongs to two values. Otherwise the sheet could show something about both. With strokes drawn on top of other strokes, it would show the
larger of two numbers. -/
def Sheet.Apart [DecidableEq Mark] (sheet : Sheet Mark) (room : Nat) (words : List (List Mark)) : Prop := ∀ (one other : Nat) (first second : List Mark) (site : Site),
  words[one]? = some first → words[other]? = some second → one < other → (sheet.draw room one first).at site = none ∨ (sheet.draw room other second).at site = none

/-- Nothing is given or printed where the answer goes. -/
def Sheet.Blank [DecidableEq Mark] (sheet : Sheet Mark) (room : Nat) (words : List (List Mark)) : Prop :=
  ∀ index place : Nat, (sheet.page room words).at ((sheet.answer index).at room place) = none

/-- The marks along the track, up to the first blank. -/
def Track.Reads [DecidableEq Mark] (track : Track) (room : Nat) (page : Page Mark) (word : List Mark) : Prop := ∀ place ≤ word.length, page.at (track.at room place) = word[place]?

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
def Fits (room : Nat) (values : List (Sigma Value)) : Prop := ∀ value ∈ values, (style value.1).least value.2 ≤ room

def write (room : Nat) (values : List (Sigma Value)) : List (List Mark) := values.map fun value => (style value.1).writes room value.2

/-- Each value can be read along its track, written with as many places as it likes. After the last one there is nothing. A value whose word is empty can't be an
answer, because nobody could tell it from no answer. -/
def Sheet.Shows [DecidableEq Mark] (sheet : Sheet Mark) (room : Nat) (page : Page Mark) (values : List (Sigma Value)) : Prop :=
  (∀ index value, values[index]? = some value → ∃ places, 0 < (style value.1).least value.2 ∧ (style value.1).least value.2 ≤ places ∧ (sheet.answer index).Reads room page ((style value.1).writes places value.2)) ∧
    page.at ((sheet.answer values.length).at room 0) = none

end Written

/-- The least room that is enough for all of these values. -/
def roomFor {Kind : Type} {Value : Kind → Type} (style : ∀ kind, Notation Mark (Value kind)) (values : List (Sigma Value)) : Nat :=
  (values.map fun value => (style value.1).least value.2).foldr max 0

theorem roomFor_fits {Kind : Type} {Value : Kind → Type} (style : ∀ kind, Notation Mark (Value kind)) (values : List (Sigma Value)) : Fits style (roomFor style values) values := by
  intro value member
  induction values with
  | nil => cases member
  | cons first rest ih =>
    cases member with
    | head => exact Nat.le_max_left _ _
    | tail _ member => exact Nat.le_trans (ih member) (Nat.le_max_right _ _)

theorem roomFor_le {Kind : Type} {Value : Kind → Type} {style : ∀ kind, Notation Mark (Value kind)} {values : List (Sigma Value)} {room : Nat} (fits : Fits style room values) :
    roomFor style values ≤ room := by
  induction values with
  | nil => exact Nat.zero_le _
  | cons first rest ih => exact Nat.max_le.mpr ⟨fits _ (.head _), ih fun value member => fits value (.tail _ member)⟩

/-- How a DAG asks its tasks: a notation for each kind of value, and a sheet for each task. The questions of the tasks are among the questions of the DAG's subject. They look the way the sheet says, and what counts as a
right answer there shows an accepted answer. The squares for the answer start blank. The DAG has to cope with any room that is enough. -/
structure Asks {Tag Question : Type} {Input Output : Tag → Type} [DecidableEq Mark] (tasks : ∀ tag, Task (Input tag) (Output tag))
    (content : Content Input Output) (subject : Subject Mark Question) (asked : Tag → Question → Prop) where
  style : ∀ kind, Notation Mark (content.Value kind)
  sheet : Tag → Sheet Mark
  ask : ∀ tag input room, Fits style room (content.question tag input) → Question
  every : ∀ tag question, asked tag question ↔ ∃ input room fits, question = ask tag input room fits
  drawn : ∀ tag input room fits site,
    (subject.page (ask tag input room fits)).at site = ((sheet tag).page room (write style room (content.question tag input))).at site
  apart : ∀ tag input room, Fits style room (content.question tag input) → (sheet tag).Apart room (write style room (content.question tag input))
  blank : ∀ tag input room, Fits style room (content.question tag input) → (sheet tag).Blank room (write style room (content.question tag input))
  right : ∀ tag input room fits page, subject.right (ask tag input room fits) page = true →
    ∃ output, (tasks tag).accepts input output ∧ (sheet tag).Shows style room page (content.answer tag output)

section Asking

variable {Tag Question : Type} {Input Output : Tag → Type} [DecidableEq Mark] {tasks : ∀ tag, Task (Input tag) (Output tag)}
    {content : Content Input Output} {subject : Subject Mark Question} {asked : Tag → Question → Prop} (asks : Asks tasks content subject asked)

/-- The question for this input, in the least room. The work is measured there. -/
def Asks.usually (tag : Tag) (input : Input tag) : Question := asks.ask tag input _ (roomFor_fits asks.style _)

theorem Asks.usually_is {tag : Tag} {input : Input tag} {room : Nat} (fits : Fits asks.style room (content.question tag input))
    (least : ∀ other, Fits asks.style other (content.question tag input) → room ≤ other) : asks.usually tag input = asks.ask tag input room fits := by
  have same : room = roomFor asks.style (content.question tag input) := Nat.le_antisymm (least _ (roomFor_fits _ _)) (roomFor_le fits)
  subst same; rfl

/-- An untouched question isn't answered yet, unless a task accepts an answer that has no values at all. So a DAG has to teach something. -/
theorem Asks.untouched {tag : Tag} (says : ∀ output, content.answer tag output ≠ []) (input : Input tag) (room : Nat) (fits : Fits asks.style room (content.question tag input)) :
    subject.right (asks.ask tag input room fits) (subject.page (asks.ask tag input room fits)) = false := by
  refine Bool.eq_false_iff.mpr fun fine => ?_
  obtain ⟨output, _, shows, _⟩ := asks.right tag input room fits _ fine
  obtain ⟨value, rest, is⟩ := List.exists_cons_of_ne_nil (says output)
  obtain ⟨places, some_, _, reads⟩ := shows 0 value (by rw [is]; rfl)
  have := reads 0 (Nat.zero_le _)
  rw [asks.drawn, asks.blank tag input room fits 0 0] at this
  have empty := List.getElem?_eq_none_iff.mp this.symm
  simp only [Notation.writes, fill, List.length_append] at empty; simp only [Notation.least] at some_; omega

end Asking

/-- A notation that writes each value in one way, whatever the room. -/
def Notation.plain {Value : Type} (word : Value → List Mark) (apart : ∀ value other, word value = word other → value = other) : Notation Mark Value where
  word := word
  readable same := apart _ _ (by simpa [fill] using same)

theorem Notation.plain_writes {Value : Type} (word : Value → List Mark) (apart) (room : Nat) (value : Value) : (Notation.plain word apart).writes room value = word value := by
  simp [Notation.writes, Notation.plain, fill]

theorem Page.at_append (one other : Page Mark) (site : Site) : Page.at (one ++ other) site = (one.at site).or (other.at site) := by
  simp only [Page.at, List.find?_append]; cases one.find? (·.1 = site) <;> rfl

/-- What is where when a value is written in a row, from right to left. -/
theorem Sheet.at_draw {sheet : Sheet Mark} {room index : Nat} {right row : Int} (track : ∀ place : Nat, (sheet.value index).at room place = (right - place, row)) (plain : sheet.beside index = none)
    (word : List Mark) (x y : Int) : (sheet.draw room index word).at (x, y) = if y = row ∧ x ≤ right then word[(right - x).toNat]? else none := by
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
  simpa [Sheet.draw, track, plain] using this

/-- The same with a mark at this distance above or below every mark. -/
theorem Sheet.at_underlined {sheet : Sheet Mark} {room index : Nat} {right row down : Int} {line : Mark} (track : ∀ place : Nat, (sheet.value index).at room place = (right - place, row))
    (under : sheet.beside index = some ((0, down), line)) (word : List Mark) (x y : Int) : (sheet.draw room index word).at (x, y) =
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
  simpa [Sheet.draw, track, under, shift] using this

/-- Nothing on the sheet moves with the room. -/
def Sheet.Still (sheet : Sheet Mark) : Prop :=
  (∀ sign, sheet.sign = some sign → sign.1.grow = (0, 0)) ∧ ∀ index, (sheet.value index).grow = (0, 0) ∧ (sheet.answer index).grow = (0, 0)

theorem Track.at_still {track : Track} (still : track.grow = (0, 0)) (room place : Nat) : track.at room place = track.at 0 place := by simp [Track.at, Place.site, still]

theorem Sheet.page_still {sheet : Sheet Mark} (still : sheet.Still) (room : Nat) (words : List (List Mark)) : sheet.page room words = sheet.page 0 words := by
  have printed : sheet.printed room = sheet.printed 0 := by
    unfold Sheet.printed
    cases sign : sheet.sign with
    | none => rfl
    | some sign_ => simp [Place.site, still.1 _ sign]
  have draw : ∀ index word, sheet.draw room index word = sheet.draw 0 index word := fun index word => by
    simp only [Sheet.draw, Track.at_still (still.2 index).1 room]
  simp only [Sheet.page, printed, draw]

/-- One value is always apart. -/
theorem Sheet.apart_one [DecidableEq Mark] {sheet : Sheet Mark} {room : Nat} {word : List Mark} : sheet.Apart room [word] := by
  intro one other _ _ _ _ there less
  simp only [List.getElem?_singleton] at there; split at there
  · omega
  · cases there

theorem Sheet.apart_still [DecidableEq Mark] {sheet : Sheet Mark} (still : sheet.Still) (room : Nat) {words : List (List Mark)} (apart : sheet.Apart 0 words) : sheet.Apart room words := by
  have draw : ∀ index word, sheet.draw room index word = sheet.draw 0 index word := fun index word => by
    simp only [Sheet.draw, Track.at_still (still.2 index).1 room]
  intro one other first second site
  rw [draw, draw]; exact apart one other first second site

/-- Values of one mark each are apart if they go to different squares. -/
theorem Sheet.apart_marks [DecidableEq Mark] {sheet : Sheet Mark} {room : Nat} {marks : List Mark} (plain : ∀ index, sheet.beside index = none)
    (different : ∀ one other : Nat, one < other → other < marks.length → (sheet.value one).at room 0 ≠ (sheet.value other).at room 0) : sheet.Apart room (marks.map fun mark => [mark]) := by
  intro one other first second site here there less
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp (List.mem_of_getElem? here)
  obtain ⟨inside, _⟩ := List.getElem?_eq_some_iff.mp there
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp (List.mem_of_getElem? there)
  have := different one other less (by simpa using inside)
  simp only [Sheet.draw, plain, List.zipIdx_cons, List.zipIdx_nil, List.flatMap_cons, List.flatMap_nil, Option.map_none, Option.toList_none, List.append_nil, Page.at, List.find?]
  by_cases same : (sheet.value one).at room 0 = site
  · right; subst same; simp [Ne.symm this]
  · left; simp [same]

/-- With such notations and such sheets, a DAG has one question for each problem. -/
def Asks.plain {Tag Question : Type} {Input Output : Tag → Type} [DecidableEq Mark] {tasks : ∀ tag, Task (Input tag) (Output tag)}
    {content : Content Input Output} {subject : Subject Mark Question} {asked : Tag → Question → Prop} (word : ∀ kind, content.Value kind → List Mark)
    (apart : ∀ kind value other, word kind value = word kind other → value = other)
    (sheet : Tag → Sheet Mark) (still : ∀ tag, (sheet tag).Still)
    (ask : ∀ tag, Input tag → Question) (every : ∀ tag question, asked tag question ↔ ∃ input, question = ask tag input)
    (drawn : ∀ tag input site, (subject.page (ask tag input)).at site = ((sheet tag).page 0 ((content.question tag input).map fun value => word value.1 value.2)).at site)
    (alone : ∀ tag input, (sheet tag).Apart 0 ((content.question tag input).map fun value => word value.1 value.2))
    (blank : ∀ tag input, (sheet tag).Blank 0 ((content.question tag input).map fun value => word value.1 value.2))
    (right : ∀ tag input page, subject.right (ask tag input) page = true → ∃ output, (tasks tag).accepts input output ∧
      (∀ index value, (content.answer tag output)[index]? = some value → word value.1 value.2 ≠ [] ∧ ((sheet tag).answer index).Reads 0 page (word value.1 value.2)) ∧
        page.at (((sheet tag).answer (content.answer tag output).length).at 0 0) = none) : Asks tasks content subject asked :=
  have written : ∀ room (values : List (Sigma content.Value)), write (fun kind => .plain (word kind) (apart kind)) room values = values.map fun value => word value.1 value.2 :=
    fun room values => List.map_congr_left fun value _ => Notation.plain_writes _ _ room _
  { style := fun kind => .plain (word kind) (apart kind)
    sheet := sheet
    ask := fun tag input _ _ => ask tag input
    every := fun tag question => (every tag question).trans ⟨fun ⟨input, same⟩ => ⟨input, _, roomFor_fits _ _, same⟩, fun ⟨input, _, _, same⟩ => ⟨input, same⟩⟩
    drawn := fun tag input room _ site => by rw [written, Sheet.page_still (still tag)]; exact drawn tag input site
    apart := fun tag input room _ => by rw [written]; exact Sheet.apart_still (still tag) room (alone tag input)
    blank := fun tag input room _ index place => by
      rw [written, Sheet.page_still (still tag), Track.at_still ((still tag).2 index).2]; exact blank tag input index place
    right := fun tag input room _ page fine => by
      obtain ⟨output, accepted, reads, after⟩ := right tag input page fine
      refine ⟨output, accepted, fun index value here => ⟨_, List.length_pos_iff.mpr (reads index value here).1, Nat.le_refl _, ?_⟩, ?_⟩
      · rw [Notation.plain_writes]; intro place few
        rw [Track.at_still ((still tag).2 index).2]; exact (reads index value here).2 place few
      · rw [Track.at_still ((still tag).2 _).2]; exact after }

/-- What is on the page at a square where nothing is printed and no value but one is written. -/
theorem Sheet.at_page {sheet : Sheet Mark} {room : Nat} {words : List (List Mark)} {site : Site} {index : Nat} {word : List Mark} (here : words[index]? = some word)
    (blank : (sheet.printed room).at site = none) (alone : ∀ other word, words[other]? = some word → other ≠ index → (sheet.draw room other word).at site = none) :
    (sheet.page room words).at site = (sheet.draw room index word).at site := by
  have all : ∀ (words : List (List Mark)) (start : Nat), (∀ other word, words[other]? = some word → start + other ≠ index → (sheet.draw room (start + other) word).at site = none) →
      Page.at ((words.zipIdx start).flatMap fun (word, index) => sheet.draw room index word) site =
        if start ≤ index then (words[index - start]?).bind fun word => (sheet.draw room index word).at site else none := by
    intro words
    induction words with
    | nil => intro start _; simp [Page.at]
    | cons first rest ih =>
      intro start alone
      rw [List.zipIdx_cons, List.flatMap_cons, Page.at_append, ih (start + 1) fun other word there different => by
        have := alone (other + 1) word (by simpa using there) (by omega)
        rwa [show start + (other + 1) = start + 1 + other by omega] at this]
      by_cases same : start = index
      · subst same; simp [show ¬ start + 1 ≤ start by omega]
      · rw [show (sheet.draw room start first).at site = none from alone 0 first rfl same, Option.none_or]
        by_cases later : start ≤ index
        · rw [ite_eq_left (by omega), ite_eq_left later, show index - start = index - (start + 1) + 1 by omega, List.getElem?_cons_succ]
        · rw [ite_eq_right (by omega), ite_eq_right later]
  rw [Sheet.page, Page.at_append, blank, Option.none_or, all words 0 (by simpa using alone)]
  simp [here]

/-- Any notations will do for any tasks, and any sheets that keep the values apart and the squares for the answer blank. The question for a problem is what the sheet shows, and an answer is right if the sheet shows
an accepted one. This only says that the tasks can be asked in this way, not that a learner can do them. -/
noncomputable def Asks.any {Tag : Type} {Input Output : Tag → Type} [DecidableEq Mark] (tasks : ∀ tag, Task (Input tag) (Output tag))
    (content : Content Input Output) (style : ∀ kind, Notation Mark (content.Value kind)) (sheet : Tag → Sheet Mark)
    (apart : ∀ tag input room, Fits style room (content.question tag input) → (sheet tag).Apart room (write style room (content.question tag input)))
    (blank : ∀ tag input room, Fits style room (content.question tag input) → (sheet tag).Blank room (write style room (content.question tag input))) :
    Asks (Question := (tag : Tag) × (input : Input tag) × {room // Fits style room (content.question tag input)}) tasks content
      { page := fun question => (sheet question.1).page question.2.2.val (write style question.2.2.val (content.question question.1 question.2.1))
        right := fun question page => open Classical in decide (∃ output, (tasks question.1).accepts question.2.1 output ∧
          (sheet question.1).Shows style question.2.2.val page (content.answer question.1 output)) }
      fun tag question => question.1 = tag where
  style := style
  sheet := sheet
  ask tag input room fits := ⟨tag, input, room, fits⟩
  every tag question := ⟨fun same => by obtain ⟨_, input, room, fits⟩ := question; cases same; exact ⟨input, room, fits, rfl⟩, fun ⟨_, _, _, same⟩ => by rw [same]⟩
  drawn _ _ _ _ _ := rfl
  apart := apart
  blank := blank
  right _ _ _ _ _ fine := by simpa using fine

end Ink
