import Effort

/-! Draft: when practice is enough for the tasks.

A skill states whole rules, but a learner may be using shorter cues. As long as the practice comes out the same with them, nobody notices, the
learner included. Someone who has practised 7 + 8 alone may be answering 15 to every 7. A habit is a choice of looks that the learner leaves
out. It survives the practice if the practice can go as it should all the same. Practice is enough for some questions when every habit that
survives it is good enough for them. So telling a learner the whole rule doesn't count. What counts is that a shorter cue went wrong somewhere. -/

set_option autoImplicit false
namespace Ink
variable {Mark Question : Type} [DecidableEq Mark]

/-- One thing that a cue checks. For a rule these are the marks and blanks that it looks for, and then the marks that it needs in mind. For a limit the
first is that the rule comes to mind at all, and then what else has to be seen. Learning also costs the squares that the learner only goes through.
Nothing is checked there, so whoever skips them does the same, and there is no habit of leaving them out. -/
abbrev Look (Mark : Type) := Entry Mark × Nat

/-- How many things a cue checks. -/
def Entry.checks : Entry Mark → Nat
  | .step rule => rule.sees.length + rule.recalls.length
  | .limit this => 1 + this.sees.length

def Entry.looks (entry : Entry Mark) : List (Look Mark) := (List.range entry.checks).map (entry, ·)

/-- What is left of a list without the places in it that are gone. -/
def remaining {Thing : Type} (gone : Nat → Bool) (things : List Thing) : List Thing :=
  (things.zipIdx.filter fun thing => !gone thing.2).map (·.1)

/-- What a learner has of a rule when some looks are missing. Without anything to go by there is no rule. -/
def Step.without (rule : Step Mark) (gone : Nat → Bool) : Option (Step Mark) :=
  let sees := remaining gone rule.sees
  let recalls := remaining (fun part => gone (rule.sees.length + part)) rule.recalls
  if sees.any (·.2.isSome) || (rule.sees.isEmpty && (!recalls.isEmpty || rule.recalls.isEmpty)) then some { rule with sees, recalls } else none

/-- What a learner has of a limit. If the rule doesn't come to mind as something to hold back, there is no limit. -/
def Limit.without (limit : Limit Mark) (gone : Nat → Bool) : Option (List (Path × Option (Sign Mark))) :=
  if gone 0 then none else some (remaining (fun part => gone (part + 1)) limit.sees)

/-- What a learner with some looks missing would do now. A limit holds back the rule that it is about, in whatever form the learner has that rule. -/
def acts (all : List (Entry Mark)) (missing : List (Look Mark)) (work : Work Mark) : List (Act Mark) :=
  (rules all).flatMap fun rule => match rule.without fun part => (.step rule, part) ∈ missing with
    | none => []
    | some mine => ((moves [mine] work).filter fun move => !(limits all).any fun limit => limit.rule = rule &&
        match limit.without fun part => (.limit limit, part) ∈ missing with
          | none => false
          | some sees => (looks work.page move.place sees fun _ => none).isSome).map (·.act)

/-- Everything that such a learner may do from here within this many moves, whatever they choose. -/
def everyAct (all : List (Entry Mark)) (missing : List (Look Mark)) : Nat → Work Mark → List (Done Mark)
  | 0, _ => []
  | count + 1, work => (acts all missing work).flatMap fun act => act.done :: everyAct all missing count (work.after act)

/-- Whatever such a learner chooses, the work is over within this many moves and leaves a right answer. -/
def EndsWell (all : List (Entry Mark)) (missing : List (Look Mark)) (right : Page Mark → Bool) : Nat → Work Mark → Prop
  | 0, work => acts all missing work = [] ∧ right work.page
  | count + 1, work => (acts all missing work = [] → right work.page) ∧ ∀ act ∈ acts all missing work, EndsWell all missing right count (work.after act)

instance (all : List (Entry Mark)) (missing : List (Look Mark)) (right : Page Mark → Bool) : ∀ count work, Decidable (EndsWell all missing right count work)
  | 0, _ => inferInstanceAs (Decidable (_ ∧ _))
  | count + 1, work =>
    have := fun act => instDecidableEndsWell all missing right count (work.after act)
    inferInstanceAs (Decidable (_ ∧ ∀ act ∈ acts all missing work, EndsWell all missing right count (work.after act)))

/-- Questions, and all the rules and limits that the learner knows or is learning while practising them. -/
structure Practice (Mark Question : Type) where
  all : List (Entry Mark)
  questions : List Question

variable (subject : Subject Mark Question) (count : Nat)

/-- The practice goes as it should, although these looks are missing: every answer is right, and the learner does nothing that no rule as stated would do
on that question. So a wrong answer shows that something is missing, and so does a move that is out of place there. -/
def Practice.GoesWell (this : Practice Mark Question) (missing : List (Look Mark)) : Prop := ∀ question ∈ this.questions,
  EndsWell this.all missing (subject.right question) count (subject.start question) ∧
    ∀ act ∈ everyAct this.all missing count (subject.start question), act ∈ everyAct this.all [] count (subject.start question)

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

/-- Every choice of things from a list. -/
def everyChoice {Thing : Type} : List Thing → List (List Thing)
  | [] => [[]]
  | one :: rest => everyChoice rest ++ (everyChoice rest).map (one :: ·)

/-- This practice can go as it should for a learner without these looks. Something else can be missing at the time as well and hide it. If later practice
puts only that right, these looks are still missing. -/
def Practice.Passes (this : Practice Mark Question) (missing : List (Look Mark)) : Prop :=
  ∃ also_ ∈ everyChoice (this.all.flatMap (·.looks)), this.GoesWell subject count (missing ++ also_)

instance (this : Practice Mark Question) (missing : List (Look Mark)) : Decidable (this.Passes subject count missing) := inferInstanceAs (Decidable (∃ _ ∈ _, _))

/-- A learner can have done all this practice and still be without these looks. -/
def Survives (practised : List (Practice Mark Question)) (missing : List (Look Mark)) : Prop :=
  ∀ this ∈ practised, (this.inMind subject count).Passes subject count missing

instance (practised : List (Practice Mark Question)) (missing : List (Look Mark)) : Decidable (Survives subject count practised missing) :=
  inferInstanceAs (Decidable (∀ _ ∈ _, _))

/-- This practice is enough for these questions, as far as this many moves show. It can be done with the rules as stated, and whoever has done it gets the
questions right with all these entries in mind, and does nothing there that no rule as stated would do. -/
def Ready (all : List (Entry Mark)) (practised : List (Practice Mark Question)) (questions : List Question) : Prop :=
  (∀ this ∈ practised, (this.inMind subject count).GoesWell subject count []) ∧ ∀ missing, Survives subject count practised missing → Practice.GoesWell subject count ⟨all, questions⟩ missing

/-- This practice shows a learner that they have been using too little of the cue of this entry. There is a habit that survived all the practice before
and goes wrong here, and it wouldn't if the learner looked at any one of the same things again. So each of them is to blame. -/
def Corrects (before : List (Practice Mark Question)) (this : Practice Mark Question) (entry : Entry Mark) : Prop :=
  ∃ missing ∈ everyChoice (this.all.flatMap (·.looks)), (∃ look ∈ missing, look.1 = entry) ∧ Survives subject count before missing ∧
    ¬ (this.inMind subject count).GoesWell subject count missing ∧
    ∀ less ∈ everyChoice missing, less ≠ missing → (this.inMind subject count).GoesWell subject count less

instance (before : List (Practice Mark Question)) (this : Practice Mark Question) (entry : Entry Mark) : Decidable (Corrects subject count before this entry) :=
  inferInstanceAs (Decidable (∃ _ ∈ _, _))

/-! What follows for every subject. -/

section Facts
variable {subject} {count}
variable {practised more : List (Practice Mark Question)} {missing : List (Look Mark)} {entry : Entry Mark}

/-- More practice never lets more habits through. -/
theorem Survives.fewer (sub : practised ⊆ more) (all : Survives subject count more missing) : Survives subject count practised missing :=
  fun this member => all this (sub member)

/-- What is ready stays ready after more practice, as long as that can be done. -/
theorem Ready.after {all : List (Entry Mark)} {questions : List Question} (sub : practised ⊆ more) (possible : ∀ this ∈ more, (this.inMind subject count).GoesWell subject count [])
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
theorem Same.part (same : Same all missing missing') (member : entry ∈ all) {part : Nat} (less : part < entry.checks) :
    (entry, part) ∈ missing ↔ (entry, part) ∈ missing' := same entry member _ (by simpa [Entry.looks] using less)

theorem flatMap_congr_mem {A B : Type} (things : List A) (f g : A → List B) (each : ∀ thing ∈ things, f thing = g thing) : things.flatMap f = things.flatMap g := by
  induction things with
  | nil => rfl
  | cons one rest ih => simp only [List.flatMap_cons]; rw [each one List.mem_cons_self, ih fun thing member => each thing (List.mem_cons_of_mem _ member)]

theorem acts_congr (same : Same all missing missing') : acts all missing = acts all missing' := by
  funext work
  unfold acts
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

theorem endsWell_congr (same : Same all missing missing') (right : Page Mark → Bool) : ∀ count work,
    EndsWell all missing right count work ↔ EndsWell all missing' right count work
  | 0, _ => by simp only [EndsWell, acts_congr same]
  | count + 1, work => by simp only [EndsWell, acts_congr same, endsWell_congr same right count]

theorem everyAct_congr (same : Same all missing missing') : ∀ count work, everyAct all missing count work = everyAct all missing' count work
  | 0, _ => rfl
  | count + 1, work => by simp only [everyAct, acts_congr same, everyAct_congr same count]

theorem goesWell_congr {this : Practice Mark Question} (same : Same this.all missing missing') :
    this.GoesWell subject count missing ↔ this.GoesWell subject count missing' := by
  simp only [Practice.GoesWell, endsWell_congr same, everyAct_congr same]

omit [DecidableEq Mark] in
theorem Same.append {also_ : List (Look Mark)} (same : Same all missing missing') : Same all (missing ++ also_) (missing' ++ also_) := fun entry member look here => by
  simp only [List.mem_append, same entry member look here]

theorem survives_congr (inside : ∀ this ∈ practised, this.all ⊆ all) (same : Same all missing missing') :
    Survives subject count practised missing ↔ Survives subject count practised missing' := by
  refine forall_congr' fun this => forall_congr' fun member => exists_congr fun also_ => and_congr_right fun _ => ?_
  exact goesWell_congr (Same.append fun entry here => same entry (inside this member (List.mem_filter.mp here).1))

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

theorem ready_of_check {questions : List Question} (inside : ∀ this ∈ practised, this.all ⊆ all) (possible : ∀ this ∈ practised, (this.inMind subject count).GoesWell subject count [])
    (check : ∀ missing ∈ everyChoice (all.flatMap (·.looks)), Survives subject count practised missing → Practice.GoesWell subject count ⟨all, questions⟩ missing) :
    Ready subject count all practised questions := by
  refine ⟨possible, fun missing survives => ?_⟩
  obtain ⟨choice, member, same⟩ := same_choice all missing
  exact (goesWell_congr same).mpr (check choice member ((survives_congr inside same).mp survives))

/-- One piece of practice can be enough by itself, if every habit that goes well in it does the questions, and so does every part of that habit. -/
theorem ready_of_one {questions : List Question} (possible : ∀ this ∈ practised, (this.inMind subject count).GoesWell subject count [])
    {one : Practice Mark Question} (there : one ∈ practised) (covers : all ⊆ (one.inMind subject count).all)
    (check : ∀ missing ∈ everyChoice ((one.inMind subject count).all.flatMap (·.looks)), (one.inMind subject count).GoesWell subject count missing →
      ∀ less ∈ everyChoice missing, Practice.GoesWell subject count ⟨all, questions⟩ less) : Ready subject count all practised questions := by
  refine ⟨possible, fun missing survives => ?_⟩
  obtain ⟨also_, _, goes⟩ := survives one there
  obtain ⟨choice, member, same⟩ := same_choice (one.inMind subject count).all (missing ++ also_)
  refine (goesWell_congr fun entry inside look here => ?_).mpr
    (check choice member ((goesWell_congr same).mp goes) _ (filter_mem_everyChoice (fun look => decide (look ∈ missing)) choice))
  simp only [List.mem_filter, decide_eq_true_eq]
  exact ⟨fun gone => ⟨(same entry (covers inside) look here).mp (List.mem_append_left _ gone), gone⟩, And.right⟩

/-! With enough moves for every habit, the number of moves makes no difference. -/

/-- Whatever a learner without these looks chooses, there is nothing left to do after this many moves. -/
def Finished (all : List (Entry Mark)) (missing : List (Look Mark)) : Nat → Work Mark → Prop
  | 0, work => acts all missing work = []
  | count + 1, work => ∀ act ∈ acts all missing work, Finished all missing count (work.after act)

instance (all : List (Entry Mark)) (missing : List (Look Mark)) : ∀ count work, Decidable (Finished all missing count work)
  | 0, _ => inferInstanceAs (Decidable (_ = _))
  | count + 1, work =>
    have := fun act => instDecidableFinished all missing count (work.after act)
    inferInstanceAs (Decidable (∀ act ∈ acts all missing work, Finished all missing count (work.after act)))

theorem finished_congr (same : Same all missing missing') : ∀ count work, Finished all missing count work ↔ Finished all missing' count work
  | 0, _ => by simp only [Finished, acts_congr same]
  | count + 1, work => by simp only [Finished, acts_congr same, finished_congr same count]

theorem Finished.endsWell {right : Page Mark → Bool} (more : Nat) : ∀ {count : Nat} {work : Work Mark}, Finished all missing count work →
    (EndsWell all missing right (count + more) work ↔ EndsWell all missing right count work)
  | 0, work, over => by
    have over : acts all missing work = [] := over
    cases more <;> simp [EndsWell, over]
  | count + 1, work, over => by
    rw [Nat.add_right_comm]
    simp only [EndsWell]
    exact and_congr_right fun _ => forall_congr' fun act => forall_congr' fun member => (over act member).endsWell more

theorem Finished.everyAct (more : Nat) : ∀ {count : Nat} {work : Work Mark}, Finished all missing count work →
    Ink.everyAct all missing (count + more) work = Ink.everyAct all missing count work
  | 0, work, over => by
    have over : acts all missing work = [] := over
    cases more <;> simp [Ink.everyAct, over]
  | count + 1, work, over => by
    rw [Nat.add_right_comm]
    simp only [Ink.everyAct]
    exact flatMap_congr_mem _ _ _ fun act member => by rw [(over act member).everyAct more]

theorem goesWell_more {this : Practice Mark Question} (more : Nat) (over : ∀ question ∈ this.questions, Finished this.all missing count (subject.start question))
    (stated : ∀ question ∈ this.questions, Finished this.all [] count (subject.start question)) :
    this.GoesWell subject (count + more) missing ↔ this.GoesWell subject count missing :=
  forall_congr' fun question => forall_congr' fun member => by
    rw [(over question member).endsWell more, (over question member).everyAct more, (stated question member).everyAct more]

theorem inMind_more {this : Practice Mark Question} (more : Nat) (ends : ∀ question ∈ this.questions, EndsRight this.all (subject.right question) count (subject.start question)) :
    this.inMind subject (count + more) = this.inMind subject count := by
  have same : ∀ entry, this.Uses subject (count + more) entry ↔ this.Uses subject count entry := fun entry =>
    exists_congr fun question => and_congr_right fun member => by unfold waysWith; rw [ways_more more (ends question member)]
  simp only [Practice.inMind, same]

/-- Being ready can be settled for every large number of moves at once, if this many are enough for every habit. -/
theorem Ready.always {questions : List Question} (inside : ∀ this ∈ practised, this.all ⊆ all) (ready : Ready subject count all practised questions)
    (ends : ∀ this ∈ practised, ∀ question ∈ this.questions, EndsRight this.all (subject.right question) count (subject.start question))
    (over : ∀ missing ∈ everyChoice (all.flatMap (·.looks)), (∀ this ∈ practised, ∀ question ∈ this.questions, Finished (this.inMind subject count).all missing count (subject.start question)) ∧
      ∀ question ∈ questions, Finished all missing count (subject.start question)) (more : Nat) : Ready subject (count + more) all practised questions := by
  have every : ∀ missing, (∀ this ∈ practised, ∀ question ∈ this.questions, Finished (this.inMind subject count).all missing count (subject.start question)) ∧
      ∀ question ∈ questions, Finished all missing count (subject.start question) := fun missing => by
    obtain ⟨choice, member, same⟩ := same_choice all missing
    refine ⟨fun this here question asked => ?_, fun question asked => (finished_congr same _ _).mpr ((over choice member).2 question asked)⟩
    exact (finished_congr (fun entry inside' => same entry (inside this here (List.mem_filter.mp inside').1)) _ _).mpr ((over choice member).1 this here question asked)
  have survives : ∀ missing, Survives subject (count + more) practised missing ↔ Survives subject count practised missing := fun missing =>
    forall_congr' fun this => forall_congr' fun here => by
      rw [inMind_more more (ends this here)]
      exact exists_congr fun also_ => and_congr_right fun _ => goesWell_more more ((every (missing ++ also_)).1 this here) ((every []).1 this here)
  exact ⟨fun this here => by rw [inMind_more more (ends this here)]; exact (goesWell_more more ((every []).1 this here) ((every []).1 this here)).mpr (ready.1 this here), fun missing here => (goesWell_more more (every missing).2 (every []).2).mpr (ready.2 missing ((survives missing).mp here))⟩

/-- The same for being corrected. -/
theorem corrects_always {before : List (Practice Mark Question)} {this : Practice Mark Question} (inside : ∀ one ∈ this :: before, one.all ⊆ this.all)
    (ends : ∀ one ∈ this :: before, ∀ question ∈ one.questions, EndsRight one.all (subject.right question) count (subject.start question))
    (over : ∀ missing ∈ everyChoice (this.all.flatMap (·.looks)), ∀ one ∈ this :: before, ∀ question ∈ one.questions,
      Finished (one.inMind subject count).all missing count (subject.start question)) (more : Nat) :
    Corrects subject (count + more) before this entry ↔ Corrects subject count before this entry := by
  have goes : ∀ missing, ∀ one ∈ this :: before,
      ((one.inMind subject (count + more)).GoesWell subject (count + more) missing ↔ (one.inMind subject count).GoesWell subject count missing) := fun missing one here => by
    have every : ∀ missing, ∀ question ∈ one.questions, Finished (one.inMind subject count).all missing count (subject.start question) := fun missing question asked => by
      obtain ⟨choice, member, same⟩ := same_choice this.all missing
      exact (finished_congr (fun entry there => same entry (inside one here (List.mem_filter.mp there).1)) _ _).mpr (over choice member one here question asked)
    rw [inMind_more more (ends one here)]
    exact goesWell_more more (every missing) (every [])
  have survives : ∀ missing, (Survives subject (count + more) before missing ↔ Survives subject count before missing) := fun missing =>
    forall_congr' fun one => forall_congr' fun here => by
      have := fun also_ => goes (missing ++ also_) one (List.mem_cons_of_mem _ here)
      rw [inMind_more more (ends one (List.mem_cons_of_mem _ here))] at this ⊢
      exact exists_congr fun also_ => and_congr_right fun _ => this also_
  simp only [Corrects, survives, goes _ this List.mem_cons_self]

/-- Nothing is corrected by practice in which no habit goes wrong that survived what came before. -/
theorem not_corrects {before : List (Practice Mark Question)} {this : Practice Mark Question}
    (well : ∀ missing, Survives subject count before missing → (this.inMind subject count).GoesWell subject count missing) : ¬ Corrects subject count before this entry :=
  fun ⟨missing, _, _, survives, wrong, _⟩ => wrong (well missing survives)

end Facts
#print axioms Ready.always
end Ink
