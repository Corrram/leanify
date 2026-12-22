import GapHeightOneCompletionMaps.Article

namespace GapHeightOneCompletionMaps.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨v,x⟩
  exact (Rat.HeightOneSpectrum.adicCompletion.padicEquiv v).symm_apply_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨v,x⟩
  let localAlg : Algebra ℤ (v.adicCompletionIntegers ℚ) := Ring.toIntAlgebra _
  exact (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v).symm_apply_apply x⟩

end GapHeightOneCompletionMaps.Proofs
