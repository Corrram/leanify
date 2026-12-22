import GapSchemeChartRotations.Article

namespace GapSchemeChartRotations.Proofs
open Leanify.Types CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨X,U,i,j,k⟩
  exact U.glued_cover_cocycle i j k⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨X,h,x⟩
  have := h.down
  exact X.openCoverBasicOpenTop.covers x⟩

end GapSchemeChartRotations.Proofs
