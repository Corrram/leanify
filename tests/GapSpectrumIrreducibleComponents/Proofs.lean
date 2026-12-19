import GapSpectrumIrreducibleComponents.Article

namespace GapSpectrumIrreducibleComponents.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,p⟩
  exact (minimalPrimes.equivIrreducibleComponents R).symm_apply_apply p⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,I,p⟩
  exact (Ideal.minimalPrimes.equivIrreducibleComponents I).symm_apply_apply p⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R,r,p⟩
  exact (PrimeSpectrum.pointsEquivIrreducibleCloseds R).symm_apply_apply p⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro ⟨R,r,I,p⟩
  exact (PrimeSpectrum.zeroLocusEquivIrreducibleCloseds I).symm_apply_apply p⟩

end GapSpectrumIrreducibleComponents.Proofs
