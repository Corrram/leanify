import GapLocalCurveFactors.Article

namespace GapLocalCurveFactors.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨p, ⟨h⟩, W⟩
  exact PowerSeries.constantCoeff_invOfUnit (R := ℤ) (W.localPolynomial (PadicInt p)) 1⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨p, ⟨h⟩, W⟩
  change (W.localPolynomial (PadicInt p)).coeff 0 = 1
  rw [← Polynomial.constantCoeff_apply]
  unfold WeierstrassCurve.localPolynomial
  have hx : Polynomial.constantCoeff (Polynomial.X : Polynomial ℤ) = 0 := by simp
  split_ifs <;> simp [hx, -Polynomial.constantCoeff_apply]⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro W
  exact (CurveLocalFactor W).map_zero⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro W
  exact (CurveFormalLFunction W).map_zero⟩

end GapLocalCurveFactors.Proofs
