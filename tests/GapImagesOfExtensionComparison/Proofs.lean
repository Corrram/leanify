import GapImagesOfExtensionComparison.Article

namespace GapImagesOfExtensionComparison.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  exact D.k D.y⟩

end GapImagesOfExtensionComparison.Proofs
