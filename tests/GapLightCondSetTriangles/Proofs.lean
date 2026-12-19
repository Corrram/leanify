import GapLightCondSetTriangles.Article

namespace GapLightCondSetTriangles.Proofs
open Leanify.Types CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro S
  exact LightCondSet.topCatAdjunction.left_triangle_components S⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro S
  exact LightCondSet.topCatAdjunctionCounit_bijective S⟩

end GapLightCondSetTriangles.Proofs
