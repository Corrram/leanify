import GapCyclotomicIntegers.Article

namespace GapCyclotomicIntegers.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,⟨a⟩,m,⟨b⟩,z,⟨c⟩,⟨u⟩,x⟩
  exact (u.adjoinEquivRingOfIntegers).apply_symm_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,⟨a⟩,m,⟨b⟩,z,⟨c⟩,⟨u⟩⟩
  exact congrArg Subtype.val u.integralPowerBasis_gen⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R,r,⟨a⟩,m,⟨b⟩,z,⟨c⟩,⟨u⟩⟩
  exact congrArg Subtype.val u.subOneIntegralPowerBasis_gen⟩

end GapCyclotomicIntegers.Proofs
