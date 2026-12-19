import GapTensorEndomorphisms.Article

namespace GapTensorEndomorphisms.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R, M, N, f, x, y⟩
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R, M, N, f, x, y⟩
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R, M, N, f, g, x, y⟩
  rfl⟩

end GapTensorEndomorphisms.Proofs
