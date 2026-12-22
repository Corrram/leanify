import GapHomotopyResolutionProperties.Article

namespace GapHomotopyResolutionProperties.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨V, v, a, X, Y, e⟩
  exact CochainComplex.isKInjective_iff_of_iso e⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨V, v, a, X, Y, e⟩
  exact CochainComplex.isKProjective_iff_of_iso e⟩

end GapHomotopyResolutionProperties.Proofs
