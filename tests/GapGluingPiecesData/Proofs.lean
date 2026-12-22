import GapGluingPiecesData.Article

namespace GapGluingPiecesData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro i
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro i
  rfl⟩

end GapGluingPiecesData.Proofs
