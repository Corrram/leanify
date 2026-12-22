import GapTensorCoefficients.Article

namespace GapTensorCoefficients.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R, A, h, X, a, p, d⟩
  exact MvPolynomial.coeff_rTensorAlgEquiv_tmul (R := R) a p d⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R, A, h, X, p⟩
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R, A, h, a, c, b⟩
  exact Algebra.TensorProduct.cancelBaseChange_tmul R A A A A a c b⟩

end GapTensorCoefficients.Proofs
