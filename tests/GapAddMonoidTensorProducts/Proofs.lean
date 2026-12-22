import GapAddMonoidTensorProducts.Article

namespace GapAddMonoidTensorProducts.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,M,m,N,n,x⟩
  exact (AddMonoidAlgebra.tensorEquiv R (M := M) (N := N)).apply_symm_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,S,s,a,T,t,b,M,m,x,y⟩
  exact map_add (AddMonoidAlgebra.rTensorEquivAlgEquiv.invFun (R := R) (S := R) (A := S) (B := T) (M := M)) x y⟩

end GapAddMonoidTensorProducts.Proofs
