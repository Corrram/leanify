import GapUnderlyingSchemeHomeomorphisms.Article

namespace GapUnderlyingSchemeHomeomorphisms.Proofs
open Leanify.Types CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨X,Y,e,x⟩
  exact (Scheme.homeoOfIso e).symm_apply_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨X,Y,e,x⟩
  exact (Scheme.homeoOfIso e).symm_apply_apply x⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨X,Y,f,x,y,h⟩
  exact Iso.hom_inv_id _⟩

end GapUnderlyingSchemeHomeomorphisms.Proofs
