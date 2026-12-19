import GapFlatClosureComparison.Article

namespace GapFlatClosureComparison.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R, S, B, a, b, ⟨h⟩⟩
  exact TensorProduct.toIntegralClosure_injective_of_flat⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R, P, S, a, b, f, g, ⟨h⟩, ⟨k⟩, x⟩
  rfl⟩

end GapFlatClosureComparison.Proofs
