import GapFunctionFieldRestrictions.Article

namespace GapFunctionFieldRestrictions.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨X, U, ⟨hi⟩, ⟨hu⟩⟩
  exact X.germToFunctionField_injective U⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨X⟩
  rfl⟩

end GapFunctionFieldRestrictions.Proofs
