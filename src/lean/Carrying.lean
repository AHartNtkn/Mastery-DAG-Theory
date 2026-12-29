import FillingEffort

/-! When an edge that was judged in a small DAG still helps in a larger one.

In the larger DAG the learner knows more before the later skill, and what they know could take the place of the earlier skill. That can't
happen when each of the extra rules looks for a mark that never comes up in the later skill's questions. Then the edge helps in the larger
DAG exactly when it helps in the small one (`helps_carries`). The extra rules may come from any number of skills, and are listed
after the ones known before. Extra limits are not covered. This is about `Helps` alone: that no skill comes between the two, which `EdgeHelps`
also asks for, has to be checked again in the larger DAG. -/

set_option autoImplicit false

namespace Ink

variable {Mark : Type} [DecidableEq Mark] {Question : Type}

/-! Two learners who always have the same moves do the same. -/

/-- What only concerns limits is the same for the same limits. -/
theorem entries_limits : ∀ {one other : List (Entry Mark)}, limits one = limits other → ∀ keep : Entry Mark → Bool, (∀ rule, keep (.step rule) = false) →
    one.filter keep = other.filter keep := by
  have only : ∀ (keep : Entry Mark → Bool), (∀ rule, keep (.step rule) = false) → ∀ all : List (Entry Mark), all.filter keep = ((limits all).map Entry.limit).filter keep := by
    intro keep none_ all
    induction all with
    | nil => rfl
    | cons entry rest ih =>
      cases entry with
      | step rule => rw [List.filter_cons, none_, ih]; rfl
      | limit this => rw [show limits (.limit this :: rest) = this :: limits rest from rfl, List.map_cons, List.filter_cons, List.filter_cons, ih]
  intro one other alike keep none_
  rw [only keep none_ one, only keep none_ other, alike]

section Same

variable {one other : List (Entry Mark)} {fine : Work Mark → Prop} (limits_ : limits one = limits other)
  (same : ∀ work, fine work → moves (rules one) work = moves (rules other) work)
  (stays : ∀ work, fine work → ∀ move ∈ choices one work, fine (work.after move.act))

section
include same

theorem stops_alike {work : Work Mark} (here : fine work) (entry : Entry Mark) : entry.stopsSome one work = entry.stopsSome other work := by
  cases entry with
  | step => rfl
  | limit => simp only [Entry.stopsSome, same work here]

include limits_ in
theorem choices_alike {work : Work Mark} (here : fine work) : choices one work = choices other work := by
  unfold choices; rw [same work here, limits_]
end

include limits_ same stays

theorem ends_alike (right : Page Mark → Bool) : ∀ (count : Nat) {work : Work Mark}, fine work → (EndsRight one right count work ↔ EndsRight other right count work)
  | 0, work, here => by rw [EndsRight, EndsRight, choices_alike limits_ same here]
  | count + 1, work, here => by
    unfold EndsRight
    rw [← choices_alike limits_ same here]
    exact and_congr_right fun _ => forall_congr' fun move => imp_congr_right fun can => ends_alike right count (stays _ here _ can)

theorem ways_alike : ∀ (count : Nat) {work : Work Mark}, fine work → ways one count work = ways other count work
  | 0, _, _ => rfl
  | count + 1, work, here => by
    unfold ways
    rw [← choices_alike limits_ same here]
    split
    · rfl
    · exact congrArg List.flatten (List.map_congr_left fun move can => by rw [ways_alike count (stays _ here _ can)])

omit limits_ in
theorem comes_alike (entry : Entry Mark) : ∀ {way : List (Move Mark)} {work : Work Mark}, fine work → Way one work way → comes one entry work way = comes other entry work way
  | [], _, here, _ => by unfold comes; exact stops_alike same here entry
  | move :: later, _, here, can => by
    unfold comes; rw [stops_alike same here, comes_alike entry (stays _ here _ can.1) can.2]

theorem timeline_alike : ∀ {way : List (Move Mark)} {seen : List (Entry Mark)} {work : Work Mark}, fine work → Way one work way →
    timeline one seen work way = timeline other seen work way := by
  have noticed_ : ∀ {seen : List (Entry Mark)} {work : Work Mark}, fine work → noticed one seen work = noticed other seen work := by
    intro seen work here
    unfold noticed; simp only [stops_alike same here]
    exact entries_limits limits_ _ fun _ => rfl
  intro way
  induction way with
  | nil => intro seen work here _; rw [timeline, timeline, noticed_ here]
  | cons move later ih =>
    intro seen work here can
    have after_ := stays _ here _ can.1
    have busy_ : busy one work move = busy other work move := by
      unfold busy; rw [options_of_moves, options_of_moves, same _ here, choices_alike limits_ same after_, choices_alike limits_ same here]
    rw [timeline, timeline, busy_, noticed_ here, ih after_ can.2]

end Same

/-! Marks that never come up. -/

section Clean

variable (strange : Mark → Prop)

def CleanNames (names : Names Mark) : Prop := ∀ label mark, names label = some mark → ¬ strange mark

/-- None of these marks is on the page or in mind. -/
def Clean (work : Work Mark) : Prop := (∀ item ∈ work.page, ¬ strange item.2) ∧ ∀ mark ∈ work.mind, ¬ strange mark

/-- What the step writes or holds is not one of these marks, unless it copies one. -/
def Plain (step : Step Mark) : Prop := ∀ mark, (∃ place, step.does = .write place (.mark mark)) ∨ step.does = .hold (.mark mark) → ¬ strange mark

/-- The step looks for one of these marks on the page. -/
def Looks (step : Step Mark) : Prop := ∃ look ∈ step.sees, ∃ mark, look.2 = some (.mark mark) ∧ strange mark

variable {strange}

theorem read_clean {names after : Names Mark} {seen : Mark} (clean : CleanNames strange names) (fine : ¬ strange seen) {sign : Sign Mark}
    (reads : sign.read names seen = some after) : CleanNames strange after := by
  cases sign with
  | mark this => simp only [Sign.read] at reads; split at reads <;> simp_all
  | name label =>
    simp only [Sign.read] at reads
    split at reads
    · cases reads; intro other mark; dsimp only; split
      · intro same; cases same; exact fine
      · exact clean other mark
    · split at reads <;> simp_all

theorem looks_clean {page : Page Mark} (clean : ∀ item ∈ page, ¬ strange item.2) {place : Site} : ∀ {sees : List (Path × Option (Sign Mark))} {names after : Names Mark},
    CleanNames strange names → looks page place sees names = some after →
      CleanNames strange after ∧ ∀ look ∈ sees, ∀ mark, look.2 = some (.mark mark) → ¬ strange mark
  | [], _, _, fine, found => by cases found; exact ⟨fine, by simp⟩
  | (way, sign) :: rest, names, after, fine, found => by
    unfold looks at found
    split at found
    · cases found
    split at found
    · obtain ⟨one, two⟩ := looks_clean clean fine found
      exact ⟨one, by simpa using two⟩
    · rename_i sign seen here
      obtain ⟨names', reads, found⟩ := Option.bind_eq_some_iff.mp found
      have seen_ : ¬ strange seen := clean _ (Page.mem_of_at here)
      obtain ⟨one, two⟩ := looks_clean clean (read_clean fine seen_ reads) found
      refine ⟨one, List.forall_mem_cons.mpr ⟨fun mark same => ?_, two⟩⟩
      cases same
      simp only [Sign.read] at reads; split at reads
      · rename_i is_; exact is_ ▸ seen_
      · cases reads
    · cases found

theorem finds_clean : ∀ {recalls : List (Sign Mark × Bool)} {mind : List Mark} {names : Names Mark} {found : Names Mark × List Mark},
    (∀ mark ∈ mind, ¬ strange mark) → CleanNames strange names → found ∈ finds recalls mind names → CleanNames strange found.1
  | [], _, _, _, _, fine, member => by simp only [finds, List.mem_singleton] at member; subst member; exact fine
  | (sign, stays) :: rest, mind, names, found, clean, fine, member => by
    unfold finds at member
    obtain ⟨mark, there, member⟩ := List.mem_flatMap.mp member
    split at member
    · cases member
    · rename_i names' reads
      obtain ⟨more, there', rfl⟩ := List.mem_map.mp member
      show CleanNames strange more.1
      exact finds_clean (fun mark there => clean mark (List.mem_of_mem_erase there)) (read_clean fine (clean mark there) reads) there'

theorem fits_clean {step : Step Mark} {work : Work Mark} (clean : Clean strange work) {place : Site} {found : Names Mark × List Mark} (fits : found ∈ step.fits work place) :
    CleanNames strange found.1 ∧ ¬ Looks strange step := by
  unfold Step.fits at fits
  split at fits
  · cases fits
  · rename_i names seen
    obtain ⟨one, two⟩ := looks_clean clean.1 (by intro _ _ same; cases same) seen
    exact ⟨finds_clean clean.2 one fits, fun ⟨look, member, mark, same, is_⟩ => two look member mark same is_⟩

/-- A step that looks for a mark that isn't there does nothing. -/
theorem moves_silent {extra : List (Step Mark)} (silent : ∀ step ∈ extra, Looks strange step) {work : Work Mark} (clean : Clean strange work) : moves extra work = [] := by
  refine List.eq_nil_iff_forall_not_mem.mpr fun move can => ?_
  obtain ⟨there, can⟩ := mem_moves can
  obtain ⟨place, _, can⟩ := List.mem_flatMap.mp can
  obtain ⟨found, fits, _⟩ := List.mem_filterMap.mp can
  exact (fits_clean clean fits).2 (silent _ there)

theorem clean_after {all : List (Step Mark)} (plain : ∀ step ∈ all, Plain strange step) {work : Work Mark} (clean : Clean strange work) {move : Move Mark} (can : move ∈ moves all work) :
    Clean strange (work.after move.act) := by
  obtain ⟨there, can⟩ := mem_moves can
  obtain ⟨place, _, can⟩ := List.mem_flatMap.mp can
  obtain ⟨found, fits, can⟩ := List.mem_filterMap.mp can
  obtain ⟨done, does, made⟩ := Option.map_eq_some_iff.mp can
  have names := (fits_clean clean fits).1
  have plain := plain _ there
  have value : ∀ sign mark, (∃ place, move.step.does = .write place sign) ∨ move.step.does = .hold sign → sign.value found.1 = some mark → ¬ strange mark := by
    intro sign mark is_ same
    cases sign with
    | mark this => cases same; exact plain _ is_
    | name label => exact names label mark same
  rw [← made]
  cases act : move.step.does with
  | write far sign =>
    rw [act] at does
    obtain ⟨mark, same, does⟩ := Option.bind_eq_some_iff.mp does
    obtain ⟨site, _, does⟩ := Option.bind_eq_some_iff.mp does
    split at does
    · cases does
      exact ⟨List.forall_mem_cons.mpr ⟨value sign mark (.inl ⟨far, act⟩) same, clean.1⟩, fun mark there => clean.2 mark (List.mem_filter.mp there).1⟩
    · cases does
  | hold sign =>
    rw [act] at does
    obtain ⟨mark, same, does⟩ := Option.bind_eq_some_iff.mp does
    split at does
    · cases does
    · cases does
      refine ⟨clean.1, fun other there => ?_⟩
      rcases List.mem_append.mp there with there | there
      · exact clean.2 other (List.mem_filter.mp there).1
      · rw [List.mem_singleton.mp there]; exact value sign mark (.inr act) same

end Clean

/-! Knowing more. -/

section More

variable (subject : Subject Mark Question) {strange : Mark → Prop} {extra : List (Step Mark)} {before between after : List (Entry Mark)} {weights : Weights Question}
  (silent : ∀ step ∈ extra, Looks strange step) (plain : ∀ step, .step step ∈ before ++ between ++ after → Plain strange step)
  (clean : ∀ pair ∈ weights, ∀ item ∈ subject.page pair.1, ¬ strange item.2)
include silent plain clean

theorem more_alike : (limits (before ++ steps extra ++ between ++ after) = limits (before ++ between ++ after)) ∧
    (∀ work, Clean strange work → moves (rules (before ++ steps extra ++ between ++ after)) work = moves (rules (before ++ between ++ after)) work) ∧
    (∀ work, Clean strange work → ∀ move ∈ choices (before ++ steps extra ++ between ++ after) work, Clean strange (work.after move.act)) ∧
    ∀ pair ∈ weights, Clean strange (subject.start pair.1) := by
  have same : ∀ work, Clean strange work → moves (rules (before ++ steps extra ++ between ++ after)) work = moves (rules (before ++ between ++ after)) work := fun work here => by
    have gone := moves_silent silent here
    simp only [rules, List.filterMap_append] at *
    have : List.filterMap _ (steps extra) = extra := rules_steps
    simp only [moves, List.flatMap_append] at gone ⊢
    rw [this, gone, List.append_nil]
  refine ⟨?_, same, fun work here move can => ?_, fun pair member => ⟨clean pair member, by simp [Subject.start]⟩⟩
  · have : limits (steps extra) = [] := limits_steps
    simp only [limits, List.filterMap_append] at this ⊢; rw [this, List.append_nil]
  · have can := choices_sub can
    rw [same work here] at can
    exact clean_after (fun step member => plain step (mem_rules.mp member)) here can

theorem answers_more (count : Nat) : Answers subject (before ++ steps extra ++ between ++ after) count weights ↔ Answers subject (before ++ between ++ after) count weights := by
  obtain ⟨limits_, same, stays, start⟩ := more_alike subject silent plain clean
  exact forall_congr' fun pair => imp_congr_right fun member => ends_alike limits_ same stays _ count (start pair member)

theorem waysWith_more (entry : Entry Mark) (count : Nat) {pair : Question × Rat} (member : pair ∈ weights) :
    waysWith subject (before ++ steps extra ++ between ++ after) entry count pair.1 = waysWith subject (before ++ between ++ after) entry count pair.1 := by
  obtain ⟨limits_, same, stays, start⟩ := more_alike subject silent plain clean
  unfold waysWith
  rw [← ways_alike limits_ same stays count (start pair member)]
  exact List.filter_congr fun way there => comes_alike same stays entry (start pair member) (mem_ways there).1

theorem masters_more (count : Nat) : Masters subject (before ++ steps extra ++ between) after count weights ↔ Masters subject (before ++ between) after count weights := by
  have used : (∀ entry ∈ after, ∃ pair ∈ weights, waysWith subject (before ++ steps extra ++ between ++ after) entry count pair.1 ≠ []) ↔
      ∀ entry ∈ after, ∃ pair ∈ weights, waysWith subject (before ++ between ++ after) entry count pair.1 ≠ [] :=
    forall_congr' fun entry => imp_congr_right fun _ => exists_congr fun pair => and_congr_right fun member => by
      rw [waysWith_more subject silent plain clean entry count member]
  exact ⟨fun ⟨fair, ends, uses⟩ => ⟨fair, (answers_more subject silent plain clean count).mp ends, used.mp uses⟩,
    fun ⟨fair, ends, uses⟩ => ⟨fair, (answers_more subject silent plain clean count).mpr ends, used.mpr uses⟩⟩

theorem use_more (count : Nat) : use subject (before ++ steps extra ++ between) after count weights = use subject (before ++ between) after count weights := by
  obtain ⟨limits_, same, stays, start⟩ := more_alike subject silent plain clean
  unfold use
  refine weighted_congr fun pair member => ?_
  rw [← ways_alike limits_ same stays count (start pair member)]
  exact weighted_congr fun way there => by rw [timeline_alike limits_ same stays (start pair member) (mem_ways there).1]

omit silent plain clean in
theorem fresh_more (apart : ∀ step ∈ extra, .step step ∉ after) : fresh (before ++ steps extra ++ between) after = fresh (before ++ between) after := by
  unfold fresh
  refine congrArg List.eraseDups (List.filter_congr fun entry member => ?_)
  have : entry ∉ steps extra := fun there => by obtain ⟨step, known, rfl⟩ := List.mem_map.mp there; exact apart step known member
  simp [this]

theorem learning_more (apart : ∀ step ∈ extra, .step step ∉ after) (count : Nat) :
    learning subject (before ++ steps extra ++ between) after count weights = learning subject (before ++ between) after count weights := by
  obtain ⟨limits_, same, stays, start⟩ := more_alike subject silent plain clean
  unfold learning
  rw [fresh_more apart]
  refine congrArg List.sum (List.map_congr_left fun entry _ => ?_)
  unfold entryCost
  rw [List.filter_congr fun pair member => by rw [waysWith_more subject silent plain clean entry count member]]
  refine weighted_congr fun pair there => ?_
  have member := (List.mem_filter.mp there).1
  rw [← waysWith_more subject silent plain clean entry count member]
  exact weighted_congr fun way here => by rw [timeline_alike limits_ same stays (start pair member) (mem_ways (List.mem_filter.mp here).1).1]

end More

/-- A learner who can't do without a skill in a small DAG can't do without it in a larger one either, when each rule that they know in addition
looks for a mark that is neither in the questions nor written by any of the other rules. -/
theorem needs_carries (subject : Subject Mark Question) {strange : Mark → Prop} {extra : List (Step Mark)} {known first second : List (Entry Mark)} {weights : Weights Question}
    (silent : ∀ step ∈ extra, Looks strange step) (plain : ∀ step, .step step ∈ known ++ first ++ second → Plain strange step)
    (clean : ∀ pair ∈ weights, ∀ item ∈ subject.page pair.1, ¬ strange item.2) :
    Needs subject (known ++ steps extra) first second weights ↔ Needs subject known first second weights := by
  have answers := answers_more subject (before := known) (between := []) (after := second) silent (fun step member => plain step (by
    simp only [List.append_nil, List.mem_append] at member ⊢; rcases member with member | member <;> simp [member])) clean
  simp only [List.append_nil] at answers
  exact and_congr (exists_congr fun count => masters_more subject silent plain clean count) (forall_congr' fun count => not_congr (answers count))

/-- An edge judged in a small DAG helps in a larger one just as well, when each rule that the learner knows in addition looks for a mark that is
neither in the questions nor written by any of the other rules. None of the extra rules may be taught again by the later skill (`apart`). -/
theorem helps_carries (subject : Subject Mark Question) {strange : Mark → Prop} {extra : List (Step Mark)} {known first second : List (Entry Mark)} {weights : Weights Question}
    (silent : ∀ step ∈ extra, Looks strange step) (plain : ∀ step, .step step ∈ known ++ first ++ second → Plain strange step)
    (clean : ∀ pair ∈ weights, ∀ item ∈ subject.page pair.1, ¬ strange item.2) (apart : ∀ step ∈ extra, .step step ∉ second) :
    Helps subject (known ++ steps extra) first second weights ↔ Helps subject known first second weights := by
  have plain_ : ∀ step, .step step ∈ known ++ [] ++ second → Plain strange step := fun step member => plain step (by
    simp only [List.append_nil, List.mem_append] at member ⊢; rcases member with member | member <;> simp [member])
  have answers := answers_more subject (between := []) silent plain_ clean
  have masters := masters_more subject (between := []) silent plain_ clean
  have uses := use_more subject (between := []) silent plain_ clean
  have costs := learning_more subject (between := []) silent plain_ clean apart
  have new := fresh_more (before := known) (between := []) apart
  have comes_ := fun entry count {pair} member => waysWith_more subject (between := []) silent plain_ clean entry count (pair := pair) member
  simp only [List.append_nil] at answers masters uses costs new comes_
  unfold Helps Cheaper Quicker
  refine or_congr ?_ (or_congr ?_ ?_)
  · exact needs_carries subject silent plain clean
  · refine exists_congr fun count => ?_
    rw [masters_more subject silent plain clean count, masters count, learning_more subject silent plain clean apart count, costs count, new, fresh_more apart]
    refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => and_congr_left fun _ => ?_
    exact forall_congr' fun entry => imp_congr_right fun _ => forall_congr' fun pair => imp_congr_right fun member => by
      rw [waysWith_more subject silent plain clean entry count member, comes_ entry count member]
  · refine exists_congr fun count => ?_
    rw [masters_more subject silent plain clean count, answers count, use_more subject silent plain clean count, uses count]

/-- A skill doesn't help if each of its rules looks for a mark that never comes up in the questions, because the learner never gets to use it. -/
theorem no_help (subject : Subject Mark Question) {strange : Mark → Prop} {extra first : List (Step Mark)} {known second : List (Entry Mark)} {weights : Weights Question}
    (silent : ∀ step ∈ extra ++ first, Looks strange step) (plain : ∀ step, .step step ∈ known ++ second → Plain strange step)
    (clean : ∀ pair ∈ weights, ∀ item ∈ subject.page pair.1, ¬ strange item.2) (apart : ∀ step ∈ extra ++ first, .step step ∉ second) :
    ¬ Helps subject (known ++ steps extra) (steps first) second weights := by
  have plain_ : ∀ step, .step step ∈ known ++ [] ++ second → Plain strange step := by simpa using plain
  have one : ∀ step ∈ extra, Looks strange step := fun step member => silent step (List.mem_append_left _ member)
  have near : ∀ step ∈ extra, .step step ∉ second := fun step member => apart step (List.mem_append_left _ member)
  have answers := fun count => (answers_more subject (between := []) silent plain_ clean count).trans (answers_more subject (between := []) one plain_ clean count).symm
  have uses := fun count => (use_more subject (between := []) silent plain_ clean count).trans (use_more subject (between := []) one plain_ clean count).symm
  have costs := fun count => (learning_more subject (between := []) silent plain_ clean apart count).trans (learning_more subject (between := []) one plain_ clean near count).symm
  simp only [List.append_nil, steps_append, ← List.append_assoc] at answers uses costs
  rintro (⟨⟨count, masters⟩, never⟩ | ⟨count, _, _, _, _, less⟩ | ⟨count, _, _, less⟩)
  · exact never count ((answers count).mp masters.ends)
  · rw [costs count] at less; exact Rat.lt_irrefl less
  · rw [uses count] at less; exact Rat.lt_irrefl less

/-- It doesn't matter if the subject has other questions as well. -/
theorem needs_among {Other : Type} (subject : Subject Mark Question) (larger : Subject Mark Other) (as : Question → Other) (page : ∀ question, larger.page (as question) = subject.page question)
    (right : ∀ question, larger.right (as question) = subject.right question) {known first second : List (Entry Mark)} {weights : Weights Question} :
    Needs larger known first second (weights.map fun pair => (as pair.1, pair.2)) ↔ Needs subject known first second weights := by
  have start : ∀ question, larger.start (as question) = subject.start question := fun question => by unfold Subject.start; rw [page]
  have answers : ∀ all count, Answers larger all count (weights.map fun pair => (as pair.1, pair.2)) ↔ Answers subject all count weights := by
    intro all count; unfold Answers; simp only [List.forall_mem_map, start, right]
  refine and_congr (exists_congr fun count => ⟨fun masters => ⟨?_, (answers _ _).mp masters.ends, ?_⟩, fun masters => ⟨?_, (answers _ _).mpr masters.ends, ?_⟩⟩)
    (forall_congr' fun count => not_congr (answers _ _))
  · exact fun pair member => masters.fair _ (List.mem_map_of_mem member)
  · intro entry member
    obtain ⟨_, there, comes⟩ := masters.used entry member
    obtain ⟨pair, inside, rfl⟩ := List.mem_map.mp there
    exact ⟨pair, inside, by simpa only [waysWith, start] using comes⟩
  · exact List.forall_mem_map.mpr masters.fair
  · intro entry member
    obtain ⟨pair, there, comes⟩ := masters.used entry member
    exact ⟨_, List.mem_map_of_mem there, by simpa only [waysWith, start] using comes⟩

#print axioms helps_carries
#print axioms no_help
#print axioms needs_among

end Ink
