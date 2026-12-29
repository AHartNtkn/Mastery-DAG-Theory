import Effort

/-! Draft: telling rules apart.

A cue has to tell a rule from the other rules that the learner knows. “7 and 8 make 15” does that. “See 8, write 15 in the seventh place of
a list” doesn't, when the other sums with 8 go into other places of the list. All of them come to mind with the 8, and only the place tells
them apart. The place is then one more thing to know. For each of the other sums with 8, it costs as much as one more part of the cue would.

This is read off the rules, and it needs no questions. It forbids no layout: a place costs something only where nothing else tells two rules
apart. -/

set_option autoImplicit false

namespace Ink

variable {Mark : Type} [DecidableEq Mark]

/-- The particular marks of a cue, on the page and in mind. Blanks and names, which stand for any mark, are left out, because they don't
tell a rule from others. -/
def Step.shows (step : Step Mark) : List (Mark × Bool) :=
  step.sees.filterMap (fun | (_, some (.mark mark)) => some (mark, false) | _ => none) ++
    step.recalls.filterMap fun | (.mark mark, _) => some (mark, true) | _ => none

/-- The cues show the same marks, each equally often. -/
def Step.alike (one other : Step Mark) : Bool := one.shows.isPerm other.shows

/-- The other cue shows all the marks of this one, and more. -/
def Step.partOf (one other : Step Mark) : Bool :=
  one.shows.length < other.shows.length && one.shows.all fun mark => one.shows.count mark ≤ other.shows.count mark

/-- They write the same mark, in the same place as seen from all the places of their cues, or they put the same mark in mind. So 7 + 8 and
8 + 7 do the same. From which place an author counts the others makes no difference. What
is seen at each place isn't compared. -/
def Step.agree (one other : Step Mark) : Bool := match one.does, other.does with
  | .hold sign, .hold sign' => sign = sign'
  | .write far sign, .write far' sign' =>
    let from_ (step : Step Mark) (far : Site) := step.sees.map fun look => (look.1.1 - far.1, look.1.2 - far.2)
    sign = sign' && (from_ one far).all (· ∈ from_ other far') && (from_ other far').all (· ∈ from_ one far)
  | _, _ => false

/-- What has to be told apart when these rules are known together. Limits are left out, so a rule that was replaced still counts. A rule is told from each other rule that does something else and whose
cue shows the same marks. A rule whose cue shows only some of the marks of others is told from all of those at once (`none`). -/
def clashes (all : List (Step Mark)) : List (Step Mark × Option (Step Mark)) :=
  let all := all.eraseDups
  all.flatMap fun rule => ((all.filter fun other => rule.alike other && !rule.agree other).map fun other => (rule, some other)) ++
    if all.any rule.partOf then [(rule, none)] else []

/-- What each clash costs: as much more as one more part in the cue would. A rule with nine rivals pays it nine times. If it paid only once,
putting a part of the cue into places would pay off when several rules share the cue already. -/
def clashCost (clash : Step Mark × Option (Step Mark)) : Nat := clash.1.sees.length + clash.1.recalls.length + 2

/-- One more part in the cue costs that much, when nothing else is on the learner's mind. -/
theorem clashCost_is (parts : Nat) : (parts + 1) + (parts + 1) * (parts + 2) / 2 = (parts + parts * (parts + 1) / 2) + (parts + 2) := by
  have : (parts + 1) * (parts + 2) = parts * (parts + 1) + (parts + 1) * 2 := by
    simp only [Nat.add_mul, Nat.mul_add]; omega
  rw [this, Nat.add_mul_div_right _ _ (by decide)]; omega

theorem mem_eraseDups {Item : Type} [DecidableEq Item] {item : Item} {items : List Item} : item ∈ items.eraseDups ↔ item ∈ items := by simp

theorem mem_clashes {all : List (Step Mark)} {rule : Step Mark} {rival : Option (Step Mark)} : (rule, rival) ∈ clashes all ↔ rule ∈ all ∧
    match rival with
    | some other => other ∈ all ∧ rule.alike other = true ∧ rule.agree other = false
    | none => ∃ other ∈ all, rule.partOf other = true := by
  simp only [clashes, List.mem_flatMap, List.mem_append, List.mem_map, List.mem_filter, mem_eraseDups, Bool.and_eq_true, Bool.not_eq_true']
  constructor
  · rintro ⟨rule', there, ⟨other, ⟨member, alike, differ⟩, same⟩ | member⟩
    · cases same; exact ⟨there, member, alike, differ⟩
    · split at member
      · next some_ =>
        simp only [List.mem_singleton] at member; cases member
        obtain ⟨other, here, part⟩ := List.any_eq_true.mp some_
        exact ⟨there, other, mem_eraseDups.mp here, part⟩
      · simp at member
  · rintro ⟨there, more⟩
    refine ⟨rule, there, ?_⟩
    cases rival with
    | some other => exact .inl ⟨other, more, rfl⟩
    | none =>
      obtain ⟨other, here, part⟩ := more
      right; rw [ite_eq_left (List.any_eq_true.mpr ⟨other, mem_eraseDups.mpr here, part⟩)]; exact List.mem_singleton.mpr rfl

/-- Whoever knows more rules has at least as much to tell apart. -/
theorem clashes_mono {some_ all : List (Step Mark)} (more : ∀ rule ∈ some_, rule ∈ all) {clash : Step Mark × Option (Step Mark)}
    (member : clash ∈ clashes some_) : clash ∈ clashes all := by
  obtain ⟨rule, rival⟩ := clash
  rw [mem_clashes] at member ⊢
  refine ⟨more _ member.1, ?_⟩
  cases rival with
  | some other => exact ⟨more _ member.2.1, member.2.2⟩
  | none => obtain ⟨other, here, part⟩ := member.2; exact ⟨other, more _ here, part⟩

theorem clashes_nodup (all : List (Step Mark)) : (clashes all).Nodup := by
  have distinct := nodup_eraseDups all
  unfold clashes
  generalize all.eraseDups = all at distinct
  suffices ∀ rules : List (Step Mark), rules.Nodup → (rules.flatMap fun rule =>
      ((all.filter fun other => rule.alike other && !rule.agree other).map fun other => (rule, some other)) ++
        if all.any rule.partOf then [(rule, none)] else []).Nodup from this all distinct
  intro rules
  induction rules with
  | nil => simp
  | cons rule rules ih =>
    intro nodup
    rw [List.nodup_cons] at nodup
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨?_, ih nodup.2, ?_⟩
    · rw [List.nodup_append]
      refine ⟨List.Pairwise.map _ (fun one other different same => different (by simpa using same)) (distinct.filter _), by split <;> simp, ?_⟩
      intro one first other second
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp first
      split at second <;> simp at second
      subst second; simp
    · intro one first other second same
      have own : one.1 = rule := by
        rcases List.mem_append.mp first with first | first
        · obtain ⟨_, _, rfl⟩ := List.mem_map.mp first; rfl
        · split at first <;> simp at first; rw [first]
      obtain ⟨rule', there, second⟩ := List.mem_flatMap.mp second
      have own' : other.1 = rule' := by
        rcases List.mem_append.mp second with second | second
        · obtain ⟨_, _, rfl⟩ := List.mem_map.mp second; rfl
        · split at second <;> simp at second; rw [second]
      exact nodup.1 (by rw [← own, same, own']; exact there)

/-- What it costs to tell all these apart. -/
def apartCost (all : List (Step Mark × Option (Step Mark))) : Nat := (all.map clashCost).sum

/-- A list without repeats costs no more than one that has everything in it. -/
theorem apartCost_le : ∀ {one other : List (Step Mark × Option (Step Mark))}, one.Nodup → (∀ clash ∈ one, clash ∈ other) → apartCost one ≤ apartCost other
  | [], _, _, _ => Nat.zero_le _
  | clash :: one, other, nodup, all => by
    rw [List.nodup_cons] at nodup
    have there := all clash List.mem_cons_self
    have rest := apartCost_le (one := one) (other := other.erase clash) nodup.2 fun item member =>
      (List.mem_erase_of_ne (by rintro rfl; exact nodup.1 member)).mpr (all item (List.mem_cons_of_mem _ member))
    have whole : apartCost other = clashCost clash + apartCost (other.erase clash) := by
      have := ((List.perm_cons_erase there).map clashCost).sum_nat; simpa [apartCost] using this
    rw [whole]; simp only [apartCost, List.map_cons, List.sum_cons] at rest ⊢; omega

#print axioms apartCost_le
#print axioms clashes_nodup
end Ink
