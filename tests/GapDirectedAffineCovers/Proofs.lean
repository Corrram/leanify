import GapDirectedAffineCovers.Article

namespace GapDirectedAffineCovers.Proofs
open Leanify.Types CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨X,i,j,h⟩
  exact X.directedAffineCover.trans_map h⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨X,i,j,h⟩
  exact X.directedAffineCover.coconeOfLocallyDirected.w h⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨X,i,j,x⟩
  exact (X.directedAffineCover.intersectionOfLocallyDirected i j).exists_eq x⟩

end GapDirectedAffineCovers.Proofs
