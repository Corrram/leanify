import GapTensorAlgebraRefinements.Article

namespace GapTensorAlgebraRefinements.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R, A, B, C, a, b, c, f, ⟨h⟩, ⟨u⟩, x⟩
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R, A, B, C, a, b, c, f, ⟨h⟩, ⟨u⟩, x⟩
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R, A, B, C, a, b, c, D, d, f, ⟨h⟩, ⟨u⟩, x⟩
  rfl⟩

end GapTensorAlgebraRefinements.Proofs
