import GapOpenSubschemeFamilies.Article

namespace GapOpenSubschemeFamilies.Proofs
open Leanify.Types CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨X,U,V,h⟩
  exact Iso.hom_inv_id _⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨X,U,V⟩
  exact (opensRestrict U).symm_apply_apply V⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨X,I,U,x⟩
  exact (Scheme.Opens.iSupOpenCover U).covers x⟩

end GapOpenSubschemeFamilies.Proofs
