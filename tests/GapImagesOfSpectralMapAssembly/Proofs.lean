import GapImagesOfSpectralMapAssembly.Article

namespace GapImagesOfSpectralMapAssembly.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  exact D.k D.r (D.r+1) D.i rfl D.h⟩

end GapImagesOfSpectralMapAssembly.Proofs
