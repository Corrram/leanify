import GapImagesOfIdealFilteredAssembly.Article

namespace GapImagesOfIdealFilteredAssembly.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  exact D.h D.n⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro D
  exact D.q D.n⟩

end GapImagesOfIdealFilteredAssembly.Proofs
