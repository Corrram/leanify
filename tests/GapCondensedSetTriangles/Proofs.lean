import GapCondensedSetTriangles.Article

namespace GapCondensedSetTriangles.Proofs
open Leanify.Types CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro S
  exact CondensedSet.topCatAdjunction.left_triangle_components S⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro S
  exact CondensedSet.topCatAdjunctionCounit_bijective S⟩

end GapCondensedSetTriangles.Proofs
