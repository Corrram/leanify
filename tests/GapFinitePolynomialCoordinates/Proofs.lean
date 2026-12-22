import GapFinitePolynomialCoordinates.Article

namespace GapFinitePolynomialCoordinates.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro R _ p
  exact Polynomial.toTupleMvPolynomial_zero_eq p⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro R _ p
  exact ⟨_,Polynomial.isHomogeneous_toTupleMvPolynomial p 1⟩⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro R _ x
  let _ := Classical.decEq R
  exact congrArg (Sigma.mk x.1) (Polynomial.toFn_comp_ofFn_eq_id x.1 x.2)⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro R _ x
  exact ⟨x.1,Polynomial.isHomogeneous_homogenize x.2.val⟩⟩

end GapFinitePolynomialCoordinates.Proofs
