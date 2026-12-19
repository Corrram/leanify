import GapIdealFunctorLaws.Article

namespace GapIdealFunctorLaws.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,I,J⟩
  exact Ideal.radical_inf I J⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,I,x⟩
  exact (Ideal.Quotient.ringCon I).refl x⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R,r,S,s,f,⟨h⟩,I⟩
  exact (Ideal.giMapComap f h).l_u_eq I⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro ⟨R,r,I,f,⟨h⟩,x⟩
  exact Ideal.Cotangent.lift_toCotangent f h x⟩

end GapIdealFunctorLaws.Proofs
