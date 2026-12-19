import GapIndexedAlgebraTensors.Article

namespace GapIndexedAlgebraTensors.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,S,s,a,I,x,y⟩
  exact PiTensorProduct.mul_tprod_tprod x y⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,S,s,a,I,x,y⟩
  exact map_mul (PiTensorProduct.tprodMonoidHom (R := R) (A := fun _ : I => S)) x y⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R,r,S,s,a,I,i,x,y⟩
  classical
  exact map_add (PiTensorProduct.singleAlgHom (R := R) (A := fun _ : I => S) i) x y⟩

end GapIndexedAlgebraTensors.Proofs
