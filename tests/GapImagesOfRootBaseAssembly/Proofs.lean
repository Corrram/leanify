import GapImagesOfRootBaseAssembly.Article

namespace GapImagesOfRootBaseAssembly.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  exact D.h D.i⟩

end GapImagesOfRootBaseAssembly.Proofs
