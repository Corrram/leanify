import GapOpenStalkComparisons.Article

namespace GapOpenStalkComparisons.Proofs
open Leanify.Types CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨X,U,f⟩
  exact IsAffineOpen.basicOpenSectionsToAffine_isIso U.property f⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨X,U,V⟩
  exact (affineOpensRestrict U).symm_apply_apply V⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨X,Y,f,U,V,h,x⟩
  exact Iso.hom_inv_id _⟩

end GapOpenStalkComparisons.Proofs
