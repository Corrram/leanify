import GapDisjointProducts.Article

namespace GapDisjointProducts.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R, S, a, A, B, ⟨h⟩, x, y⟩
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R, S, a, A, B, ⟨h⟩, ⟨g⟩, x, y⟩
  rfl⟩

end GapDisjointProducts.Proofs
