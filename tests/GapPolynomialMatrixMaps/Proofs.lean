import GapPolynomialMatrixMaps.Article

namespace GapPolynomialMatrixMaps.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro R _ f
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro R _ a
  exact Matrix.toMvPolynomial_isHomogeneous a.2.2⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro R _ x
  simp only [MvPolynomial.comap_apply, MvPolynomial.aeval_X]⟩

end GapPolynomialMatrixMaps.Proofs
