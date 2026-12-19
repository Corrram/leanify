import GapSymmetricExpressions.Article

namespace GapSymmetricExpressions.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R, n, t, a⟩
  apply MvPolynomial.isSymmetric_esymmAlgHomMonomial⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R, n, p⟩
  exact (MvPolynomial.esymmAlgEquiv (Fin n) R (n := n) (Fintype.card_fin n)).symm_apply_apply p⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R, m, p⟩
  apply MvPolynomial.symmetricSubalgebra.aevalMultiset_sumPolynomial; simp⟩

end GapSymmetricExpressions.Proofs
