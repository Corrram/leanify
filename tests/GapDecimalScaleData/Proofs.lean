import GapDecimalScaleData.Article

namespace GapDecimalScaleData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro a
  exact NNRat.cast_ofScientific (K := ℝ) a.1 a.2.1 a.2.2⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro a
  change ((a : ℚ) : ℝ) = (a : ℝ)
  norm_cast⟩

end GapDecimalScaleData.Proofs
