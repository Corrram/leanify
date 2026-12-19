import GapMonoidCoefficientExtensions.Article

namespace GapMonoidCoefficientExtensions.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,S,s,a,T,t,b,M,m,x⟩
  exact (MonoidAlgebra.lTensorAlgEquiv R S T (M := M)).apply_symm_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,S,s,a,T,t,b,M,m,x⟩
  exact (MonoidAlgebra.rTensorEquivAlgEquiv R R S T (M := M)).apply_symm_apply x⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R,r,S,s,a,M,m,x⟩
  exact (MonoidAlgebra.scalarTensorEquiv R S (M := M)).apply_symm_apply x⟩

end GapMonoidCoefficientExtensions.Proofs
