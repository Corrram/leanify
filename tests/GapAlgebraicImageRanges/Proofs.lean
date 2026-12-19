import GapAlgebraicImageRanges.Article

namespace GapAlgebraicImageRanges.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro R _ x
  let _ := x.2.1
  exact congrArg (fun z => (⟨x.1,x.2.1,x.2.2.1,z⟩ : FieldImagePoint R)) ((RingHom.rangeRestrictFieldEquiv x.2.2.1).apply_symm_apply x.2.2.2)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro R _ x
  let _ := x.2.1
  exact congrArg (fun z => (⟨x.1,x.2.1,x.2.2.1,x.2.2.2.1,z⟩ : RingImagePoint R)) ((RingEquiv.ofLeftInverseS x.2.2.2.1.property).apply_symm_apply x.2.2.2.2)⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro R _ x h
  exact (Polynomial.lifts_iff_coeff_lifts x.2.2).mpr h⟩

end GapAlgebraicImageRanges.Proofs
