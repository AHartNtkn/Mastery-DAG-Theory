/-! Data refinement for concrete carriers with a representation invariant. -/

namespace Contracts

/-- Concrete data with an invariant and a surjective abstraction map. -/
structure DataRepresentation (Abstract Concrete : Type) where
  valid : Concrete → Prop
  abstractInput : {concrete // valid concrete} → Abstract
  covers : ∀ input, ∃ concrete, abstractInput concrete = input

/-- An injective encoding presents each value by exactly one valid concrete state. -/
noncomputable def DataRepresentation.ofEncoding {Abstract Concrete : Type}
    (encode : Abstract → Concrete)
    (injective : ∀ {first second}, encode first = encode second → first = second) :
    DataRepresentation Abstract Concrete where
  valid concrete := ∃ value, encode value = concrete
  abstractInput concrete := concrete.property.choose
  covers value := by
    let represented : ∃ original, encode original = encode value := ⟨value, rfl⟩
    exact ⟨⟨encode value, represented⟩, injective represented.choose_spec⟩

end Contracts
