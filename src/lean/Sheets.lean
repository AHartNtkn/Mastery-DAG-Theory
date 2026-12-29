import Effort
import TaskContract

/-! How a mastery DAG asks its tasks on a page.

The tasks list the values that a question gives and the values that an answer gives. They say nothing about how these are written. A DAG has
a notation for each kind of value, and a sheet for each task. The sheet shows the given values, each in its place, and one mark that says what is asked.

Nobody who fills in a sheet has to work anything out. Each value is drawn on its own, and where it goes doesn't depend on any value. So whatever takes
two values together, such as adding them, is left to the learner. Any help goes by a single value, and then it is part of how that value is written.
There is also no space for help that doesn't depend on the values, such as a times table in the corner. A learner who needs one has to write it. -/

set_option autoImplicit false

namespace Ink

open Contracts

/-- A way of writing the values of one kind. The room is how many places there are to write in: in three places, 47 can be written as 047.
All the values on a page get the same room. Each value needs some least room. With more room it may be written in the same way or
in another. No writing stands for two values. -/
structure Notation (Mark Value : Type) where
  writes : Nat → Value → List Mark
  least : Value → Nat
  readable : ∀ {room more value other}, least value ≤ room → least other ≤ more → writes room value = writes more other → value = other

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

/-- Each value can be read along its track, written with as many places as it likes. After the last one there is nothing. -/
def Sheet.Shows [DecidableEq Mark] (sheet : Sheet Mark) (room : Nat) (page : Page Mark) (values : List (Sigma Value)) : Prop :=
  (∀ index value, values[index]? = some value → ∃ places, (style value.1).least value.2 ≤ places ∧ (sheet.answer index).Reads room page ((style value.1).writes places value.2)) ∧
    page.at ((sheet.answer values.length).at room 0) = none

end Written

/-- How a DAG asks its tasks: a notation for each kind of value, and a sheet for each task. The questions of the tasks are among the questions of the DAG's subject. They look the way the sheet says, and what counts as a
right answer there shows an accepted answer. The DAG has to cope with any room that is enough. Its work is measured in the least room. -/
structure Asks {Tag Question : Type} {Input Output : Tag → Type} [DecidableEq Mark] (tasks : ∀ tag, Task (Input tag) (Output tag))
    (content : Content Input Output) (subject : Subject Mark Question) (asked : Tag → Question → Prop) where
  style : ∀ kind, Notation Mark (content.Value kind)
  sheet : Tag → Sheet Mark
  ask : ∀ tag input room, Fits style room (content.question tag input) → Question
  every : ∀ tag question, asked tag question ↔ ∃ input room fits, question = ask tag input room fits
  drawn : ∀ tag input room fits site,
    (subject.page (ask tag input room fits)).at site = ((sheet tag).page room (write style room (content.question tag input))).at site
  apart : ∀ tag input room, Fits style room (content.question tag input) → (sheet tag).Apart room (write style room (content.question tag input))
  right : ∀ tag input room fits page, subject.right (ask tag input room fits) page = true →
    ∃ output, (tasks tag).accepts input output ∧ (sheet tag).Shows style room page (content.answer tag output)
  usual : ∀ tag, Input tag → Nat
  fits : ∀ tag input, Fits style (usual tag input) (content.question tag input)
  tight : ∀ tag input room, Fits style room (content.question tag input) → usual tag input ≤ room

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
    (apart : ∀ kind value other, word kind value = word kind other → value = other) (sheet : Tag → Sheet Mark) (still : ∀ tag, (sheet tag).Still)
    (ask : ∀ tag, Input tag → Question) (every : ∀ tag question, asked tag question ↔ ∃ input, question = ask tag input)
    (drawn : ∀ tag input site, (subject.page (ask tag input)).at site = ((sheet tag).page 0 ((content.question tag input).map fun value => word value.1 value.2)).at site)
    (alone : ∀ tag input, (sheet tag).Apart 0 ((content.question tag input).map fun value => word value.1 value.2))
    (right : ∀ tag input page, subject.right (ask tag input) page = true → ∃ output, (tasks tag).accepts input output ∧
      (∀ index value, (content.answer tag output)[index]? = some value → ((sheet tag).answer index).Reads 0 page (word value.1 value.2)) ∧
        page.at (((sheet tag).answer (content.answer tag output).length).at 0 0) = none) : Asks tasks content subject asked where
  style kind := .plain (word kind) (apart kind)
  sheet := sheet
  ask tag input _ _ := ask tag input
  every tag question := (every tag question).trans ⟨fun ⟨input, same⟩ => ⟨input, 0, fun _ _ => Nat.le_refl 0, same⟩, fun ⟨input, _, _, same⟩ => ⟨input, same⟩⟩
  drawn tag input room _ site := by rw [Sheet.page_still (still tag)]; exact drawn tag input site
  apart tag input room _ := Sheet.apart_still (still tag) room (alone tag input)
  right tag input room _ page fine := by
    obtain ⟨output, accepted, reads, after⟩ := right tag input page fine
    refine ⟨output, accepted, fun index value here => ⟨0, Nat.le_refl 0, fun place few => ?_⟩, ?_⟩
    · rw [Track.at_still ((still tag).2 index).2]; exact reads index value here place few
    · rw [Track.at_still ((still tag).2 _).2]; exact after
  usual _ _ := 0
  fits _ _ _ _ := Nat.le_refl 0
  tight _ _ _ _ := Nat.zero_le _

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

/-- Any notations will do for any tasks, and any sheets that keep the values apart. The question for a problem is what the sheet shows, and an answer is right if the sheet shows
an accepted one. This only says that the tasks can be asked in this way, not that a learner can do them. -/
noncomputable def Asks.any {Tag : Type} {Input Output : Tag → Type} [DecidableEq Mark] (tasks : ∀ tag, Task (Input tag) (Output tag))
    (content : Content Input Output) (style : ∀ kind, Notation Mark (content.Value kind)) (sheet : Tag → Sheet Mark)
    (apart : ∀ tag input room, Fits style room (content.question tag input) → (sheet tag).Apart room (write style room (content.question tag input))) :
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
  right _ _ _ _ _ fine := by simpa using fine
  usual tag input := ((content.question tag input).map fun value => (style value.1).least value.2).foldr max 0
  fits tag input value member := by
    have all : ∀ (list : List Nat), ∀ least ∈ list, least ≤ list.foldr max 0 := by
      intro list; induction list with
      | nil => simp
      | cons first rest ih => intro least member; cases member with
        | head => exact Nat.le_max_left _ _
        | tail _ member => exact Nat.le_trans (ih _ member) (Nat.le_max_right _ _)
    exact all _ _ (List.mem_map.mpr ⟨value, member, rfl⟩)
  tight tag input room fits := by
    have all : ∀ (list : List Nat) (most : Nat), (∀ least ∈ list, least ≤ most) → list.foldr max 0 ≤ most := by
      intro list most; induction list with
      | nil => simp
      | cons first rest ih => exact fun each => Nat.max_le.mpr ⟨each _ (.head _), ih fun least member => each _ (.tail _ member)⟩
    refine all _ _ fun least member => ?_
    obtain ⟨value, there, rfl⟩ := List.mem_map.mp member
    exact fits value there

/-! No sheet does an addition. -/

section Adding

variable [DecidableEq Mark]

omit [DecidableEq Mark] in
theorem alike {sign zero one : Option Mark} {none_ single double here there : Option Mark} (a : sign.or (zero.or single) = here)
    (b : sign.or (one.or none_) = here) (c : sign.or (zero.or double) = there) (d : sign.or (one.or single) = there) : here = there := by
  subst a c; cases sign <;> cases zero <;> cases one <;> simp_all

/-- Suppose that a notation writes each number in one way, whatever the room. Then no sheet shows the sum of two numbers before the learner has
done anything. For some two numbers in some room, there is something left to do. Tallies are such a notation, and so are ordinary digits and prime factors. -/
theorem no_sheet_adds (style : Notation Mark Nat) (once : ∀ room value, style.writes room value = style.writes 0 value) (sheet : Sheet Mark) :
    ¬ ∀ one other room : Nat, style.least one ≤ room → style.least other ≤ room →
      sheet.Shows (Kind := Unit) (fun _ => style) room (sheet.page room [style.writes room one, style.writes room other]) [⟨(), one + other⟩] := by
  intro all
  obtain ⟨room, enough⟩ : ∃ room, ∀ value < 3, style.least value ≤ room := ⟨style.least 0 + style.least 1 + style.least 2, fun value few => by
    match value with | 0 => omega | 1 => omega | 2 => omega⟩
  have shows : ∀ one other, one < 3 → other < 3 → sheet.Shows (Kind := Unit) (fun _ => style) room (sheet.page room [style.writes 0 one, style.writes 0 other]) [⟨(), one + other⟩] :=
    fun one other few few' => by have := all one other room (enough one few) (enough other few'); rwa [once room, once room] at this
  have reads : ∀ one other place, one < 3 → other < 3 → place ≤ (style.writes 0 (one + other)).length → ((Page.at (sheet.printed room) ((sheet.answer 0).at room place)).or
      ((Page.at (sheet.draw room 0 (style.writes 0 one)) ((sheet.answer 0).at room place)).or (Page.at (sheet.draw room 1 (style.writes 0 other)) ((sheet.answer 0).at room place)))) =
        (style.writes 0 (one + other))[place]? := by
    intro one other place few few' inside
    obtain ⟨places, _, reads⟩ := (shows one other few few').1 0 ⟨(), one + other⟩ rfl
    change ((sheet.answer 0).Reads room _ (style.writes places (one + other))) at reads
    rw [once places] at reads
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
      have a := reads 0 1 place (by decide) (by decide) (by simpa using one)
      have b := reads 1 0 place (by decide) (by decide) (by simpa using one)
      have c := reads 0 2 place (by decide) (by decide) (by simpa using two)
      have d := reads 1 1 place (by decide) (by decide) (by simpa using two)
      simp only [Nat.zero_add, Nat.add_zero, Nat.reduceAdd] at a b c d
      exact alike a b c d
  have := style.readable (room := max (style.least 1) (style.least 2)) (more := max (style.least 1) (style.least 2)) (value := 1) (other := 2)
    (Nat.le_max_left _ _) (Nat.le_max_right _ _) (by rw [once, once _ 2]; exact List.ext_getElem? same)
  omega

end Adding

end Ink
