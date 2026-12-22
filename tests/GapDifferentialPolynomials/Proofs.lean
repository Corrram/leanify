import GapDifferentialPolynomials.Article

namespace GapDifferentialPolynomials.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨A, d, p, n⟩
  exact Differential.coeff_mapCoeffs p n⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨A, d, v⟩
  exact Differential.implicitDeriv_X v⟩

end GapDifferentialPolynomials.Proofs
