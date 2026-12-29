import TaskContract

/-! Tasks: write a French verb in the present tense, given the infinitive and the subject.

Nothing here says how the tasks are shown on a page or done. The subject is given as a word of its own, so “je” is not shortened
to “j’”. -/

set_option autoImplicit false

namespace French

/-- Subjects. “Elle” and “on” take the same forms as “il”, and “elles” the same as “ils”. -/
inductive Person where
  | je | tu | il | nous | vous | ils
deriving DecidableEq

abbrev Word := List Char

def persons : List Person := [.je, .tu, .il, .nous, .vous, .ils]

/-- What a regular verb in -er ends in. -/
def ending : Person → Word
  | .je => "e".toList
  | .tu => "es".toList
  | .il => "e".toList
  | .nous => "ons".toList
  | .vous => "ez".toList
  | .ils => "ent".toList

def etreForm : Person → Word
  | .je => "suis".toList
  | .tu => "es".toList
  | .il => "est".toList
  | .nous => "sommes".toList
  | .vous => "êtes".toList
  | .ils => "sont".toList

def allerForm : Person → Word
  | .je => "vais".toList
  | .tu => "vas".toList
  | .il => "va".toList
  | .nous => "allons".toList
  | .vous => "allez".toList
  | .ils => "vont".toList

def alphabet : Word := "abcdefghijklmnopqrstuvwxyzàâçéèêëîïôû".toList

def vowels : Word := "aeiouyàâéèêëîïôû".toList

/-- Stems of verbs that keep their stem unchanged in every form. This leaves out verbs whose spelling changes: those with a stem in g,
c or y, such as “manger”, and those whose last vowel is e or é, such as “acheter” and “préférer”. Some regular verbs, such as
“chercher”, are left out with them. Every other string of letters with a vowel is let in, since new verbs in -er keep being made. -/
def Plain (stem : Word) : Prop :=
  (∀ letter ∈ stem, letter ∈ alphabet) ∧ stem ≠ "all".toList ∧
    (∃ last ∈ stem.getLast?, last ∉ "gcy".toList) ∧ ∃ vowel ∈ (stem.filter (· ∈ vowels)).getLast?, vowel ∉ "eé".toList

instance (stem : Word) : Decidable (Plain stem) := inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

inductive Verb where
  | regular (stem : {stem : Word // Plain stem})
  | etre
  | aller

def Verb.infinitive : Verb → Word
  | .regular stem => stem.val ++ "er".toList
  | .etre => "être".toList
  | .aller => "aller".toList

def Verb.form (person : Person) : Verb → Word
  | .regular stem => stem.val ++ ending person
  | .etre => etreForm person
  | .aller => allerForm person

/-- “tuer” is about the shortest verb there is, so it makes the shortest exercises. -/
def tuer : Verb := .regular ⟨"tu".toList, by decide +kernel⟩

open Contracts

/-- The kinds of question. -/
inductive Kind where
  | regular | etre | aller

def Asked : Kind → Type
  | .regular => Person × {stem : Word // Plain stem}
  | _ => Person

def verbOf : ∀ kind, Asked kind → Person × Verb
  | .regular, (person, stem) => (person, .regular stem)
  | .etre, person => (person, .etre)
  | .aller, person => (person, .aller)

def tasks (kind : Kind) : Task (Asked kind) Word where
  inhabited := match kind with
    | .regular => ⟨(.je, ⟨"tu".toList, by decide +kernel⟩)⟩
    | .etre => ⟨Person.je⟩
    | .aller => ⟨Person.je⟩
  accepts asked answer := answer = (verbOf kind asked).2.form (verbOf kind asked).1
  total _ := ⟨_, rfl⟩

end French
