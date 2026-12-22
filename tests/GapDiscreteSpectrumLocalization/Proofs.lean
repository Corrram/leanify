import GapDiscreteSpectrumLocalization.Article

namespace GapDiscreteSpectrumLocalization.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,⟨d⟩,x⟩
  exact (PrimeSpectrum.toPiLocalizationEquiv R).symm_apply_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,⟨d⟩,x⟩
  exact (MaximalSpectrum.toPiLocalizationEquiv R).symm_apply_apply x⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R,r,h,x⟩
  exact (PrimeSpectrum.piLocalizationToMaximalEquiv h.down).symm_apply_apply x⟩

end GapDiscreteSpectrumLocalization.Proofs
