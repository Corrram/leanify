import GapPolynomialLawArithmetic.Article

namespace GapPolynomialLawArithmetic.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,M,m,a,N,n,b,f,g,x⟩
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,M,m,a,N,n,b,f,x⟩
  change (-1 : R) • f.toFun' R x = _
  exact neg_one_smul R (f.toFun' R x)⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R,r,M,m,a,N,n,b,f,c,x⟩
  rfl⟩

end GapPolynomialLawArithmetic.Proofs
