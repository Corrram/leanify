import GapPolynomialDerivations.Article

namespace GapPolynomialDerivations.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro R _ d
  exact (Polynomial.mkDerivationEquiv R).apply_symm_apply d⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro R _ X d
  exact (MvPolynomial.mkDerivationEquiv (σ := X) (A := MvPolynomial X R) R).apply_symm_apply d⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro R _ X d h
  exact (congrArg (MvPolynomial.mkDerivationEquiv (σ := X) (A := MvPolynomial X R) R).symm h).trans (map_zero _)⟩

end GapPolynomialDerivations.Proofs
