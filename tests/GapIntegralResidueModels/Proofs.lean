import GapIntegralResidueModels.Article

namespace GapIntegralResidueModels.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,⟨a⟩,p,⟨h⟩,z,⟨hp⟩,x⟩
  exact (RingOfIntegers.ZModXQuotSpanEquivQuotSpan hp).apply_symm_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,⟨a⟩,p,⟨h⟩,z,⟨hp⟩,x⟩
  exact (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod hp).apply_symm_apply x⟩

end GapIntegralResidueModels.Proofs
