import GapGroupSchemeAffineCharts.Article

namespace GapGroupSchemeAffineCharts.Proofs
open Leanify.Types CategoryTheory CategoryTheory.Limits AlgebraicGeometry CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory CategoryTheory.MonObj

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,S,T,h,k,f⟩
  let := h
  let := k
  exact (Spec.mapMulEquiv (R := R) (S := S) (T := T)).symm_apply_apply f⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,S,T,h,k⟩
  exact Iso.hom_inv_id _⟩

end GapGroupSchemeAffineCharts.Proofs
