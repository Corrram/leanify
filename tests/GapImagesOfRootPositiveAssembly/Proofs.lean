import GapImagesOfRootPositiveAssembly.Article

namespace GapImagesOfRootPositiveAssembly.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  exact D.t D.i⟩

end GapImagesOfRootPositiveAssembly.Proofs
