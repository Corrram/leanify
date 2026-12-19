import GapIntegralPrimeCorrespondence.Article

namespace GapIntegralPrimeCorrespondence.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro v
  exact Rat.HeightOneSpectrum.prime_natGenerator v⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro x
  exact (Rat.HeightOneSpectrum.primesEquiv (R := ℤ)).symm_apply_apply x⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨v,x⟩
  exact (Rat.HeightOneSpectrum.withValEquiv v).symm_apply_apply x⟩

end GapIntegralPrimeCorrespondence.Proofs
