import GapImagesOfPrimeSpectrumConversion.Article

namespace GapImagesOfPrimeSpectrumConversion.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let _ := D.r
  exact D.h.isPrime.mem_or_mem⟩

end GapImagesOfPrimeSpectrumConversion.Proofs
