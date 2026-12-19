import GapIndexedEmbeddings.Article

namespace GapIndexedEmbeddings.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨A, B, X, Y, e, g, ⟨a, y⟩⟩
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨A, X, a, b, ⟨i, y⟩⟩
  rfl⟩

end GapIndexedEmbeddings.Proofs
