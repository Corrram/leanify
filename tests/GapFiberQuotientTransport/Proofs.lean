import GapFiberQuotientTransport.Article

namespace GapFiberQuotientTransport.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,S,s,a,P,x⟩
  let _ : Algebra S (P.asIdeal.Fiber S) := Algebra.TensorProduct.rightAlgebra
  exact (Ideal.Fiber.algEquivQuotient (S := S) P.asIdeal).symm_apply_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,S,s,a,P,x⟩
  let _ : Algebra S (P.asIdeal.Fiber S) := Algebra.TensorProduct.rightAlgebra
  exact (Ideal.Fiber.algEquivAux₁ (S := S) P.asIdeal).symm_apply_apply x⟩

set_option maxRecDepth 4096 in
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R,r,S,s,a,P,Q,x⟩
  let _ : Algebra S (P.asIdeal.Fiber S) := Algebra.TensorProduct.rightAlgebra
  exact (Ideal.Fiber.algEquivAux₂ P.asIdeal Q.asIdeal).symm_apply_apply x⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro ⟨R,r,S,s,a,P,f,h,x⟩
  exact (Polynomial.fiberEquivQuotient f h.down P.asIdeal).symm_apply_apply x⟩

end GapFiberQuotientTransport.Proofs
