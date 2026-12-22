import GapImagesOfTopOrderedGroupAssembly.Article

namespace GapImagesOfTopOrderedGroupAssembly.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  exact D.g D.r⟩

end GapImagesOfTopOrderedGroupAssembly.Proofs
