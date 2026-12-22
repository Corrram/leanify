import GapPrimePowerCyclotomicIntegers.Article

namespace GapPrimePowerCyclotomicIntegers.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,⟨a⟩,p,⟨h⟩,k,z,⟨c⟩,⟨u⟩,x⟩
  exact (u.adjoinEquivRingOfIntegersOfPrimePow).apply_symm_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,⟨a⟩,p,⟨h⟩,k,z,⟨c⟩,⟨u⟩⟩
  exact congrArg Subtype.val u.integralPowerBasisOfPrimePow_gen⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R,r,⟨a⟩,p,⟨h⟩,k,z,⟨c⟩,⟨u⟩⟩
  exact congrArg Subtype.val u.subOneIntegralPowerBasisOfPrimePow_gen⟩

end GapPrimePowerCyclotomicIntegers.Proofs
