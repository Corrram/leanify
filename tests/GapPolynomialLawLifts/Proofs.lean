import GapPolynomialLawLifts.Article

namespace GapPolynomialLawLifts.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,M,m,a,N,n,b,S,s,c,f⟩
  exact PolynomialLaw.factorsThrough_toFunLifted_π (S := S) f⟩

end GapPolynomialLawLifts.Proofs
