import GapWeightedMonomials.Article

namespace GapWeightedMonomials.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R, X, f, w, d⟩
  exact MvPolynomial.le_weightedTotalDegree w d.property⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R, X, c, i⟩
  exact MvPolynomial.coeff_sumSMulX c i⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R, X, c, ⟨hr⟩, ⟨hs⟩, ⟨hc⟩⟩
  exact MvPolynomial.irreducible_sumSMulXSMulY c hs hc⟩

end GapWeightedMonomials.Proofs
