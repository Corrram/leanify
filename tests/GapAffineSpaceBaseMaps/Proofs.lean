import GapAffineSpaceBaseMaps.Article

namespace GapAffineSpaceBaseMaps.Proofs
open Leanify.Types CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨I,S,T,f⟩
  exact AffineSpace.map_toSpecMvPoly (n := I) f⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨I,S,T,f⟩
  exact AffineSpace.isPullback_map (n := I) f⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨I,S,X,v⟩
  exact (AffineSpace.homOverEquiv (n := I) (S := S) (X := X.left)).apply_symm_apply v⟩

end GapAffineSpaceBaseMaps.Proofs
