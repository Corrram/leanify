import GapIntegralClosurePresentations.Article

namespace GapIntegralClosurePresentations.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,⟨a⟩,x⟩
  exact ((NumberField.RingOfIntegers.basis R).repr).symm_apply_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,⟨a⟩,A,m,u,⟨h⟩,x⟩
  exact (NumberField.RingOfIntegers.equiv (K := R) A).symm_apply_apply x⟩

end GapIntegralClosurePresentations.Proofs
