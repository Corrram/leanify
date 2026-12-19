import GapSpectrumZeroLocusComparisons.Article

namespace GapSpectrumZeroLocusComparisons.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,I,p⟩
  exact (Ideal.primeSpectrumQuotientOrderIsoZeroLocus I).symm_apply_apply p⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,S,s,f,h,p⟩
  exact (Ideal.primeSpectrumOrderIsoZeroLocusOfSurj f h.down rfl).symm_apply_apply p⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R,r,U⟩
  exact PrimeSpectrum.mulZeroAddOneEquivClopens.apply_symm_apply U⟩

end GapSpectrumZeroLocusComparisons.Proofs
