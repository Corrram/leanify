import GapIndexedPiecesData.Article

namespace GapIndexedPiecesData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro C x rfl
  exact congrArg (Sigma.mk C.1) (C.1.partition.proj_out C.2)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro e f rfl
  rfl⟩

end GapIndexedPiecesData.Proofs
