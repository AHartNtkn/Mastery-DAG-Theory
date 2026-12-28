import InkExecution

/-! The effort of a skill has two parts. Learning it takes each new step once, and using a
mastered skill is one new step. Carrying it out takes every step of the work on the problem,
mastered or not. -/

set_option autoImplicit false

namespace Ink.Control.Study

open SkillModel Contracts

variable {limits : Limits}

/-- One thing to recall: on these glyphs at these sites, write this glyph there. -/
abbrev Pairing (limits : Limits) := Offset limits × List (Offset limits) × Item limits

/-- The things recalled at one place, as separate steps. -/
def pairings (recollection : Recollection limits) : List (Pairing limits) :=
  recollection.items.map fun item => (recollection.target, recollection.inputs, item)

/-- The sets of things that a procedure recalls, one for each place where it recalls something. -/
def recollections (term : Term limits) : List (Recollection limits) :=
  (instructions term).filterMap fun
    | .inferAt recollection _ => some recollection
    | _ => none

/-- One thing to learn: in this situation, do this. -/
inductive NewStep (limits : Limits) where
  /-- Having got this far, with this much of the procedure left, do what comes next. -/
  | next (rest : Term limits)
  /-- At this branch, having seen this, go on in the way written for it. -/
  | case (branch : Term limits) (seen : Observation limits)
  /-- On these glyphs at these sites, write this glyph there. -/
  | recall (pairing : Pairing limits)
  /-- Where these things are called for, use a mastered skill that recalls them all. -/
  | use (recollection : Recollection limits)

/-- The `new` steps are enough to learn the procedure when the `known` procedures are mastered.

Being told what comes next is a step, and so is each case of a branch and each thing recalled that no
mastered procedure supplies. Using a mastered procedure is one step: for all that it recalls at some
place, for calling it, or for running it here and carrying on from its successful end.

A mastered procedure helps by being used. Steps inside it that the new one happens to share, such as
a common ending, are new again unless that part is a mastered skill of its own. This is intended,
because it rewards factoring out the subskills that skills share. Within one procedure a
repeated ending is learned once, because the same things are left to do, and a repeated beginning is not.

A `recall` instruction responds with any mastered procedure and names none, so nothing has to be
mastered to learn it. No prerequisite of a skill that consists of it can be shown to help. -/
inductive Learns (known : List (Term limits)) (new : List (NewStep limits)) : Term limits → Prop where
  | stop : Learns known new .stop
  | decline (told : .next .decline ∈ new) : Learns known new .decline
  | move {step rest} (told : .next (.move step rest) ∈ new) (tail : Learns known new rest) :
      Learns known new (.move step rest)
  | recollect {recollection rest} (told : .next (.inferAt recollection rest) ∈ new)
      (sources : List (Recollection limits))
      (mastered : ∀ source ∈ sources, .use source ∈ new ∧ ∃ term ∈ known, source ∈ recollections term)
      (part : ∀ source ∈ sources, pairings source ⊆ pairings recollection)
      (covered : ∀ pairing ∈ pairings recollection,
        .recall pairing ∈ new ∨ ∃ source ∈ sources, pairing ∈ pairings source)
      (tail : Learns known new rest) :
      Learns known new (.inferAt recollection rest)
  | occupied {offset rest} (told : .next (.occupied offset rest) ∈ new) (tail : Learns known new rest) :
      Learns known new (.occupied offset rest)
  | branch {field : Field limits} {cases : Cases field}
      {arms : {observed // observed ∈ cases.samples} → Term limits}
      (allowed : BranchAllowed field cases arms)
      (told : cases.samples = [] → .next (.branch field cases arms) ∈ new)
      (cased : ∀ entry ∈ cases.samples, .case (.branch field cases arms) entry.facts ∈ new)
      (each : ∀ entry, Learns known new (arms entry)) :
      Learns known new (.branch field cases arms)
  | sweep {sensor body rest} (told : .next (.sweep sensor body rest) ∈ new)
      (child : Learns known new body) (tail : Learns known new rest) :
      Learns known new (.sweep sensor body rest)
  | recall {field} (told : .next (.recall field) ∈ new) (allowed : field.sites.length ≤ limits.arity) :
      Learns known new (.recall field)
  | call {target onSuccess onDecline} (told : .next (.call target onSuccess onDecline) ∈ new)
      (mastered : target ∈ known) (success : Learns known new onSuccess) (decline : Learns known new onDecline) :
      Learns known new (.call target onSuccess onDecline)
  | reuse {source : Code limits} {rest} (told : .next (Term.splice source rest) ∈ new)
      (mastered : Term.ofCode source ∈ known) (tail : Learns known new rest) :
      Learns known new (Term.splice source rest)

/-- The effort of learning one skill when the `known` skills are mastered: the number of new steps.
Each counts once, however often the skill comes back to the same situation. A learner may leave a
mastered skill unused, so a skill can be learned at several efforts. -/
def LearnsAt (known : List (Term limits)) (term : Term limits) (effort : Nat) : Prop :=
  ∃ new, Learns known new term ∧ effort = new.length

/-- More mastery and more new steps leave every way of learning open. -/
theorem Learns.mono {known more : List (Term limits)} {new larger : List (NewStep limits)}
    {term : Term limits} (learns : Learns known new term)
    (included : known ⊆ more) (retained : new ⊆ larger) : Learns more larger term := by
  induction learns with
  | stop => exact .stop
  | decline told => exact .decline (retained told)
  | move told _ tail => exact .move (retained told) tail
  | recollect told sources mastered part covered _ tail =>
    exact .recollect (retained told) sources
      (fun source member => ⟨retained (mastered source member).1,
        (mastered source member).2.imp fun _ held => ⟨included held.1, held.2⟩⟩) part
      (fun pairing member => (covered pairing member).imp_left fun held => retained held) tail
  | occupied told _ tail => exact .occupied (retained told) tail
  | branch allowed told cased _ arms =>
    exact .branch allowed (fun none => retained (told none)) (fun entry member => retained (cased entry member)) arms
  | sweep told _ _ child tail => exact .sweep (retained told) child tail
  | «recall» told allowed => exact .recall (retained told) allowed
  | call told mastered _ _ success decline => exact .call (retained told) (included mastered) success decline
  | reuse told mastered _ tail => exact .reuse (retained told) (included mastered) tail

/-- More mastery never forces more effort on a learner, who may leave it unused. -/
theorem LearnsAt.mono {fewer more : List (Term limits)} {term : Term limits} {effort : Nat}
    (learns : LearnsAt fewer term effort) (included : fewer ⊆ more) : LearnsAt more term effort := by
  obtain ⟨new, learns, total⟩ := learns
  exact ⟨new, learns.mono included (List.Subset.refl _), total⟩

/-- Only the set of mastered procedures matters to the effort of learning. -/
theorem LearnsAt.of_same_members {first second : List (Term limits)} {term : Term limits} {effort : Nat}
    (learns : LearnsAt first term effort) (same : ∀ prior, prior ∈ first ↔ prior ∈ second) :
    LearnsAt second term effort :=
  learns.mono fun prior => (same prior).mp

/-- The steps of carrying out a run. Every step counts, whatever has been mastered. -/
def carryingOut (trace : Trace) : Nat := (trace.map Interval.ticks).sum

section Family

variable {Tag : Type} {Input Output : Tag → Type}
  {tasks : ∀ tag, Task (Input tag) (Output tag)}
  (representations : ∀ tag, Representation (tasks tag) (Board limits) (Board limits))

/-- A settled memory serves the whole family from its standing entry. -/
def Solves (prices : Weights) (law : Overlap.Law) (memory : Memory limits) : Prop :=
  ∀ tag (display : (representations tag).ValidDisplay),
    Guarantees prices law memory display.val fun output _ =>
      (representations tag).concreteTask.accepts display
        ((representations tag).abstractOutput output)

end Family

end Ink.Control.Study
