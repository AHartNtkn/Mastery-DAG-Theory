import Std

/-! Paper on an integer grid. -/

set_option autoImplicit false

namespace Ink

/-- A site on the oriented integer grid. -/
abbrev Site := Int × Int

/-- The number of different glyphs. -/
structure Limits where
  glyphs : Nat

/-- A glyph within the fixed alphabet. -/
abbrev Glyph (limits : Limits) := Fin limits.glyphs

/-- The visible ink and the current cursor position. -/
structure Board (limits : Limits) where
  ink : Site → Option (Glyph limits)
  pos : Site

end Ink
