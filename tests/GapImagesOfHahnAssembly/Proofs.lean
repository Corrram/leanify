import GapImagesOfHahnAssembly.Article

namespace GapImagesOfHahnAssembly.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  exact D.q D.t⟩

end GapImagesOfHahnAssembly.Proofs
