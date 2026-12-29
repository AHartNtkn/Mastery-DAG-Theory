import Effort

/-! Draft: when practice is enough for the tasks.

A skill states whole rules, but a learner may be using shorter cues. As long as the practice comes out the same with them, nobody notices, the
learner included. Someone who has practised 7 + 8 alone may be answering 15 to every 7. A habit is a choice of looks that the learner leaves
out. It survives the practice if the practice goes as it should all the same. Practice is enough for some questions when every habit that
survives it is good enough for them. So telling a learner the whole rule doesn't count. What counts is that a shorter cue went wrong somewhere. -/

set_option autoImplicit false
namespace Ink
variable {Mark Question : Type} [DecidableEq Mark]

/-- One part of a cue. For a rule these are the marks and blanks that it looks at, and then the marks that it needs in mind. For a limit the
first is that the rule comes to mind at all, and then what else has to be seen. -/
abbrev Look (Mark : Type) := Entry Mark × Nat

def Entry.looks (entry : Entry Mark) : List (Look Mark) := (List.range entry.parts).map (entry, ·)

/-- What is left of a list without the places in it that are gone. -/
def remaining {Thing : Type} (gone : Nat → Bool) (things : List Thing) : List Thing :=
  (things.zipIdx.filter fun thing => !gone thing.2).map (·.1)

/-- What a learner has of a rule when some looks are missing. Without anything to go by there is no rule. -/
def Step.without (rule : Step Mark) (gone : Nat → Bool) : Option (Step Mark) :=
  let sees := remaining gone rule.sees
  let recalls := remaining (fun part => gone (rule.sees.length + part)) rule.recalls
  if sees.any (·.2.isSome) || (rule.sees.isEmpty && (!recalls.isEmpty || rule.recalls.isEmpty)) then some { rule with sees, recalls } else none

/-- What a learner has of a limit. If the rule doesn't come to mind as something to hold back, there is no limit. -/
def Limit.without (limit : Limit Mark) (gone : Nat → Bool) : Option (List (Site × Option (Sign Mark))) :=
  if gone 0 then none else some (remaining (fun part => gone (part + 1)) limit.sees)

/-- What a learner with some looks missing would do now, and by which of the rules. A limit holds back the rule that it is about, in whatever form the
learner has that rule. -/
def uses (all : List (Entry Mark)) (missing : List (Look Mark)) (work : Work Mark) : List (Step Mark × Act Mark) :=
  (rules all).flatMap fun rule => match rule.without fun part => (.step rule, part) ∈ missing with
    | none => []
    | some mine => ((moves [mine] work).filter fun move => !(limits all).any fun limit => limit.rule = rule &&
        match limit.without fun part => (.limit limit, part) ∈ missing with
          | none => false
          | some sees => (looks work.page move.place sees fun _ => none).isSome).map (rule, ·.act)

/-- Everything that such a learner may do from here, whatever they choose. -/
def everyUse (all : List (Entry Mark)) (missing : List (Look Mark)) : Nat → Work Mark → List (Step Mark × Done Mark)
  | 0, _ => []
  | count + 1, work => (uses all missing work).flatMap fun use => (use.1, use.2.done) :: everyUse all missing count (work.after use.2)

/-- What the limits hold back now, for such a learner. -/
def heldBack (all : List (Entry Mark)) (missing : List (Look Mark)) (work : Work Mark) : List (Limit Mark × Act Mark) :=
  ((limits all).filter fun limit => .step limit.rule ∈ all).flatMap fun limit => match limit.rule.without fun part => (.step limit.rule, part) ∈ missing, limit.without fun part => (.limit limit, part) ∈ missing with
    | some mine, some sees => ((moves [mine] work).filter fun move => (looks work.page move.place sees fun _ => none).isSome).map (limit, ·.act)
    | _, _ => []

/-- Everything that the limits may hold back from here. -/
def everyHeldBack (all : List (Entry Mark)) (missing : List (Look Mark)) : Nat → Work Mark → List (Limit Mark × Done Mark)
  | 0, work => (heldBack all missing work).map fun held => (held.1, held.2.done)
  | count + 1, work => (heldBack all missing work).map (fun held => (held.1, held.2.done)) ++
      (uses all missing work).flatMap fun use => everyHeldBack all missing count (work.after use.2)

/-- Whatever such a learner chooses, the work is over within this many moves and leaves a right answer. -/
def EndsWell (all : List (Entry Mark)) (missing : List (Look Mark)) (right : Page Mark → Bool) : Nat → Work Mark → Prop
  | 0, work => uses all missing work = [] ∧ right work.page
  | count + 1, work => (uses all missing work = [] → right work.page) ∧ ∀ use ∈ uses all missing work, EndsWell all missing right count (work.after use.2)

instance (all : List (Entry Mark)) (missing : List (Look Mark)) (right : Page Mark → Bool) : ∀ count work, Decidable (EndsWell all missing right count work)
  | 0, _ => inferInstanceAs (Decidable (_ ∧ _))
  | count + 1, work =>
    have := fun act => instDecidableEndsWell all missing right count (work.after act)
    inferInstanceAs (Decidable (_ ∧ ∀ use ∈ uses all missing work, EndsWell all missing right count (work.after use.2)))

/-- Questions, and all the rules and limits that the learner knows or is learning while practising them. -/
structure Practice (Mark Question : Type) where
  all : List (Entry Mark)
  questions : List Question

variable (subject : Subject Mark Question) (count : Nat)

/-- The practice goes as it should, although these looks are missing: every answer is right, everything stated still does its work, and nothing is done
that no stated rule would do there. So a wasted move shows that something is missing, and so does a rule or a limit that never does its work because
another one covers for it. -/
def Practice.GoesWell (this : Practice Mark Question) (missing : List (Look Mark)) : Prop := ∀ question ∈ this.questions,
  EndsWell this.all missing (subject.right question) count (subject.start question) ∧
    (∀ use ∈ everyUse this.all missing count (subject.start question), ∃ stated ∈ everyUse this.all [] count (subject.start question), stated.2 = use.2) ∧
    (∀ use ∈ everyUse this.all [] count (subject.start question), use ∈ everyUse this.all missing count (subject.start question)) ∧
    ∀ held ∈ everyHeldBack this.all [] count (subject.start question), held ∈ everyHeldBack this.all missing count (subject.start question)

instance (this : Practice Mark Question) (missing : List (Look Mark)) : Decidable (this.GoesWell subject count missing) :=
  inferInstanceAs (Decidable (∀ _ ∈ _, _))

/-- The entry comes up: the rule is used, or the limit stops something. -/
def Practice.Uses (this : Practice Mark Question) (entry : Entry Mark) : Prop :=
  ∃ question ∈ this.questions, waysWith subject this.all entry count question ≠ []

instance (this : Practice Mark Question) (entry : Entry Mark) : Decidable (this.Uses subject count entry) := inferInstanceAs (Decidable (∃ _ ∈ _, _))

/-- A learner has in mind what comes up in the practice, and the rules that a limit holds back there. During a page of nothing but 7 + 3, a habit of
answering 15 to every 7 stays out of the way, so the page is no practice of 7 + 8. -/
def Practice.inMind (this : Practice Mark Question) : Practice Mark Question :=
  { this with all := this.all.filter fun entry => this.Uses subject count entry ∨ ∃ limit ∈ limits this.all, entry = .step limit.rule ∧ this.Uses subject count (.limit limit) }

/-- A learner can have done all this practice and still be without these looks. -/
def Survives (practised : List (Practice Mark Question)) (missing : List (Look Mark)) : Prop :=
  ∀ this ∈ practised, (this.inMind subject count).GoesWell subject count missing

instance (practised : List (Practice Mark Question)) (missing : List (Look Mark)) : Decidable (Survives subject count practised missing) :=
  inferInstanceAs (Decidable (∀ _ ∈ _, _))

/-- This practice is enough for these questions. It can be done with the rules as stated, and whoever has done it does the questions as stated too,
with all these entries in mind. -/
def Ready (all : List (Entry Mark)) (practised : List (Practice Mark Question)) (questions : List Question) : Prop :=
  Survives subject count practised [] ∧ ∀ missing, Survives subject count practised missing → Practice.GoesWell subject count ⟨all, questions⟩ missing

/-! What follows for every subject. -/

section Facts
variable {subject} {count}
variable {practised more : List (Practice Mark Question)} {missing : List (Look Mark)} {entry : Entry Mark}

/-- More practice never lets more habits through. -/
theorem Survives.fewer (sub : practised ⊆ more) (all : Survives subject count more missing) : Survives subject count practised missing :=
  fun this member => all this (sub member)

/-- Practice makes a learner ready for its own questions, with what comes up in it in mind. -/
theorem ready_for_itself {this : Practice Mark Question} (possible : Survives subject count [this] []) :
    Ready subject count (this.inMind subject count).all [this] this.questions := ⟨possible, fun _ survives => survives this List.mem_cons_self⟩

/-- What is ready stays ready after more practice, as long as that can be done. -/
theorem Ready.after {all : List (Entry Mark)} {questions : List Question} (sub : practised ⊆ more) (possible : Survives subject count more [])
    (ready : Ready subject count all practised questions) : Ready subject count all more questions :=
  ⟨possible, fun _ survives => ready.2 _ (survives.fewer sub)⟩

/-- Being ready for some questions is being ready for any of them. -/
theorem Ready.only {all : List (Entry Mark)} {questions fewer : List Question} (sub : ∀ question ∈ fewer, question ∈ questions)
    (ready : Ready subject count all practised questions) : Ready subject count all practised fewer :=
  ⟨ready.1, fun _ survives question asked => ready.2 _ survives question (sub question asked)⟩

/-- Whoever is ready gets the answers right. -/
theorem Ready.right {all : List (Entry Mark)} {questions : List Question} (ready : Ready subject count all practised questions)
    (survives : Survives subject count practised missing) {question : Question} (asked : question ∈ questions) :
    EndsWell all missing (subject.right question) count (subject.start question) := (ready.2 _ survives question asked).1

/-! Only the looks of the entries in mind matter, so a finite check settles a question about every habit. -/

theorem remaining_congr {Thing : Type} {gone gone' : Nat → Bool} (things : List Thing) (same : ∀ place < things.length, gone place = gone' place) :
    remaining gone things = remaining gone' things := by
  unfold remaining
  congr 1
  refine List.filter_congr fun thing member => ?_
  rw [same thing.2 (by have := List.snd_lt_of_mem_zipIdx member; omega)]

omit [DecidableEq Mark] in
theorem Step.without_congr {gone gone' : Nat → Bool} (rule : Step Mark) (same : ∀ part < rule.sees.length + rule.recalls.length, gone part = gone' part) :
    rule.without gone = rule.without gone' := by
  unfold Step.without
  rw [remaining_congr rule.sees fun place less => same place (by omega),
    remaining_congr (gone := fun part => gone (rule.sees.length + part)) (gone' := fun part => gone' (rule.sees.length + part)) rule.recalls fun place less => same _ (by omega)]

omit [DecidableEq Mark] in
theorem Limit.without_congr {gone gone' : Nat → Bool} (limit : Limit Mark) (same : ∀ part < 1 + limit.sees.length, gone part = gone' part) :
    limit.without gone = limit.without gone' := by
  unfold Limit.without
  rw [same 0 (by omega), remaining_congr (gone := fun part => gone (part + 1)) (gone' := fun part => gone' (part + 1)) limit.sees fun place less => same _ (by omega)]

/-- The same looks of these entries are missing. -/
def Same (all : List (Entry Mark)) (missing missing' : List (Look Mark)) : Prop := ∀ entry ∈ all, ∀ look ∈ entry.looks, look ∈ missing ↔ look ∈ missing'

variable {all : List (Entry Mark)} {missing' : List (Look Mark)}

omit [DecidableEq Mark] in
theorem Same.part (same : Same all missing missing') (member : entry ∈ all) {part : Nat} (less : part < entry.parts) :
    (entry, part) ∈ missing ↔ (entry, part) ∈ missing' := same entry member _ (by simpa [Entry.looks] using less)

theorem flatMap_congr_mem {A B : Type} (things : List A) (f g : A → List B) (each : ∀ thing ∈ things, f thing = g thing) : things.flatMap f = things.flatMap g := by
  induction things with
  | nil => rfl
  | cons one rest ih => simp only [List.flatMap_cons]; rw [each one List.mem_cons_self, ih fun thing member => each thing (List.mem_cons_of_mem _ member)]

theorem uses_congr (same : Same all missing missing') : uses all missing = uses all missing' := by
  funext work
  unfold uses
  refine flatMap_congr_mem _ _ _ fun rule member => ?_
  have here : Entry.step rule ∈ all := by
    obtain ⟨entry, inside, found⟩ := List.mem_filterMap.mp member
    cases entry <;> simp at found; exact found ▸ inside
  rw [Step.without_congr (gone' := fun part => decide ((.step rule, part) ∈ missing')) rule fun part less => decide_eq_decide.mpr (same.part here less)]
  cases rule.without _ with
  | none => rfl
  | some mine =>
    simp only
    congr 1
    refine List.filter_congr fun move _ => ?_
    congr 1
    rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
    refine exists_congr fun limit => and_congr_right fun inside => ?_
    have there : Entry.limit limit ∈ all := by
      obtain ⟨entry, inside, found⟩ := List.mem_filterMap.mp inside
      cases entry <;> simp at found; exact found ▸ inside
    rw [Limit.without_congr (gone' := fun part => decide ((.limit limit, part) ∈ missing')) limit fun part less => decide_eq_decide.mpr (same.part there less)]

theorem heldBack_congr (same : Same all missing missing') : heldBack all missing = heldBack all missing' := by
  funext work
  unfold heldBack
  refine flatMap_congr_mem _ _ _ fun limit member => ?_
  obtain ⟨member, closed⟩ := List.mem_filter.mp member
  have there : Entry.limit limit ∈ all := by
    obtain ⟨entry, inside, found⟩ := List.mem_filterMap.mp member
    cases entry <;> simp at found; exact found ▸ inside
  rw [Limit.without_congr (gone' := fun part => decide ((.limit limit, part) ∈ missing')) limit fun part less => decide_eq_decide.mpr (same.part there less),
    Step.without_congr (gone' := fun part => decide ((.step limit.rule, part) ∈ missing')) limit.rule fun part less => decide_eq_decide.mpr (same.part (of_decide_eq_true closed) less)]

theorem endsWell_congr (same : Same all missing missing') (right : Page Mark → Bool) : ∀ count work,
    EndsWell all missing right count work ↔ EndsWell all missing' right count work
  | 0, _ => by simp only [EndsWell, uses_congr same]
  | count + 1, work => by simp only [EndsWell, uses_congr same, endsWell_congr same right count]

theorem everyUse_congr (same : Same all missing missing') : ∀ count work, everyUse all missing count work = everyUse all missing' count work
  | 0, _ => rfl
  | count + 1, work => by simp only [everyUse, uses_congr same, everyUse_congr same count]

theorem everyHeldBack_congr (same : Same all missing missing') : ∀ count work, everyHeldBack all missing count work = everyHeldBack all missing' count work
  | 0, work => by simp only [everyHeldBack, heldBack_congr same]
  | count + 1, work => by simp only [everyHeldBack, heldBack_congr same, uses_congr same, everyHeldBack_congr same count]

theorem goesWell_congr {this : Practice Mark Question} (same : Same this.all missing missing') :
    this.GoesWell subject count missing ↔ this.GoesWell subject count missing' := by
  simp only [Practice.GoesWell, endsWell_congr same, everyUse_congr same, everyHeldBack_congr same]

theorem survives_congr (inside : ∀ this ∈ practised, this.all ⊆ all) (same : Same all missing missing') :
    Survives subject count practised missing ↔ Survives subject count practised missing' := by
  refine forall_congr' fun this => forall_congr' fun member => ?_
  exact goesWell_congr fun entry here => same entry (inside this member (List.mem_filter.mp here).1)

/-- Every choice of things from a list. -/
def everyChoice {Thing : Type} : List Thing → List (List Thing)
  | [] => [[]]
  | one :: rest => everyChoice rest ++ (everyChoice rest).map (one :: ·)

theorem filter_mem_everyChoice {Thing : Type} (keep : Thing → Bool) : ∀ things : List Thing, things.filter keep ∈ everyChoice things
  | [] => by simp [everyChoice]
  | one :: rest => by
    have := filter_mem_everyChoice keep rest
    cases kept : keep one <;> simp [everyChoice, kept, this]

/-- A habit is a choice of looks to be without. -/
theorem same_choice (all : List (Entry Mark)) (missing : List (Look Mark)) : ∃ choice ∈ everyChoice (all.flatMap (·.looks)), Same all missing choice := by
  refine ⟨_, filter_mem_everyChoice (fun look => decide (look ∈ missing)) _, fun entry member look here => ?_⟩
  simp only [List.mem_filter, decide_eq_true_eq]
  exact ⟨fun gone => ⟨List.mem_flatMap.mpr ⟨entry, member, here⟩, gone⟩, And.right⟩

theorem ready_of_check {questions : List Question} (inside : ∀ this ∈ practised, this.all ⊆ all) (possible : Survives subject count practised [])
    (check : ∀ missing ∈ everyChoice (all.flatMap (·.looks)), Survives subject count practised missing → Practice.GoesWell subject count ⟨all, questions⟩ missing) :
    Ready subject count all practised questions := by
  refine ⟨possible, fun missing survives => ?_⟩
  obtain ⟨choice, member, same⟩ := same_choice all missing
  exact (goesWell_congr same).mpr (check choice member ((survives_congr inside same).mp survives))

end Facts
#print axioms ready_of_check
end Ink
