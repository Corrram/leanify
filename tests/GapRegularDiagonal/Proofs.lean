import GapRegularDiagonal.Article

namespace GapRegularDiagonal.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro G _ R _ x
  exact (Representation.diagonalOneEquivLeftRegular R G).apply_symm_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro G _ R _ x
  exact (Representation.diagonalOneEquivLeftRegular R G).symm_apply_apply x⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro G _ R _ x g h
  exact (congrArg (Representation.diagonal R G x.1 g) h).trans (map_zero _)⟩

end GapRegularDiagonal.Proofs
