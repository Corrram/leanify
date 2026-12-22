import GapCoefficientContainment.Article

namespace GapCoefficientContainment.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro R _ A _ _ x
  constructor
  intro r hr
  exact ⟨⟨r,x.2.2.coeffs_subset_core hr⟩,rfl⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro R _ A _ _ P x _ h
  let _ := x.1.2.1.property
  let _ : x.1.2.2.HasCoeffs x.2 := h
  change x.1.2.2.toPresentation.HasCoeffs x.2
  infer_instance⟩

end GapCoefficientContainment.Proofs
