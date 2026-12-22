import GapPolynomialLawEvaluation.Article

namespace GapPolynomialLawEvaluation.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,M,m,a,N,n,b,f,x⟩
  exact congrFun (f.toFun'_eq_toFun R).symm x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,M,m,a,N,n,b,f,g,x⟩
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R,r,M,m,a,N,n,b,x,y⟩
  exact map_add ((PolynomialLaw.lground : (PolynomialLaw R M N) →ₗ[R] (M → N))) x y⟩

end GapPolynomialLawEvaluation.Proofs
