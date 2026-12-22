import GapRelativeAffineDiagrams.Article

namespace GapRelativeAffineDiagrams.Proofs
open Leanify.Types CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro X
  exact X.directedAffineCover.isColimitCoconeOfLocallyDirected.desc_self⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨S,X,Y,f,h,k⟩
  rfl⟩

end GapRelativeAffineDiagrams.Proofs
