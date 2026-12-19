import GapArtinianSpectrumPoints.Article

namespace GapArtinianSpectrumPoints.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,⟨h⟩,x⟩
  exact (IsArtinianRing.primeSpectrumEquivMaximalSpectrum (R := R)).symm_apply_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,x⟩
  rfl⟩

end GapArtinianSpectrumPoints.Proofs
