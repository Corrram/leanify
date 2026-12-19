import GapImagesOfSpectralObjectMapAssembly.Article

namespace GapImagesOfSpectralObjectMapAssembly.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  exact D.h D.n (D.n+1) rfl D.f D.g⟩

end GapImagesOfSpectralObjectMapAssembly.Proofs
