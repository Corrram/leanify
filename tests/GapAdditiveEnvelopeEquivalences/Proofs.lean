import GapAdditiveEnvelopeEquivalences.Article

namespace GapAdditiveEnvelopeEquivalences.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,a⟩
  exact (Mat_.ext (Mat_.equivalenceSelfOfHasFiniteBiproductsAux (C := Mat_ C))).hom_inv_id⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,a,X⟩
  exact ((Mat_.equivalenceSelfOfHasFiniteBiproducts (Mat_ C)).counitIso.app ((Mat_.embedding C).obj X)).hom_inv_id⟩

end GapAdditiveEnvelopeEquivalences.Proofs
