import GapInternalGradedSums.Article

namespace GapInternalGradedSums.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R, A, a, M, ⟨g⟩, ⟨h⟩, x⟩
  exact (DirectSum.IsInternal.coeAlgEquiv h).apply_symm_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R, S, p⟩
  exact (PrimeSpectrum.primeSpectrumProd R S).symm_apply_apply p⟩

end GapInternalGradedSums.Proofs
