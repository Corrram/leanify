import GapImagesOfBasicConstructibleAssembly.Article

namespace GapImagesOfBasicConstructibleAssembly.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let _ := D.r
  simp [PrimeSpectrum.BasicConstructibleSetData.toSet, PrimeSpectrum.mem_zeroLocus, Set.range_subset_iff]⟩

end GapImagesOfBasicConstructibleAssembly.Proofs
