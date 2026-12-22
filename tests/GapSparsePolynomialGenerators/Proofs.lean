import GapSparsePolynomialGenerators.Article

namespace GapSparsePolynomialGenerators.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R, J, c, i⟩
  exact MvPolynomial.coeff_sumSMulX c i⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R, J, c, ⟨d⟩, ⟨h⟩, ⟨u⟩⟩
  exact MvPolynomial.irreducible_sumSMulXSMulY c h u⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R, J, K, m, c⟩
  classical
  exact (FirstOrder.Ring.mvPolynomialSupportLEEquiv (R := ↥R) m).apply_symm_apply c⟩

end GapSparsePolynomialGenerators.Proofs
