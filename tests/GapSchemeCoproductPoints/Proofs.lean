import GapSchemeCoproductPoints.Article

namespace GapSchemeCoproductPoints.Proofs
open Leanify.Types CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨X,Y,x⟩
  exact (coprodMk X Y).symm_apply_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨I,X,i,x⟩
  exact sigmaMk_mk X i x⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨X,Y⟩
  exact Iso.hom_inv_id _⟩

end GapSchemeCoproductPoints.Proofs
