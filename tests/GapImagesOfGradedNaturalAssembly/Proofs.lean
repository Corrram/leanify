import GapImagesOfGradedNaturalAssembly.Article

namespace GapImagesOfGradedNaturalAssembly.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  exact D.u D.n⟩

end GapImagesOfGradedNaturalAssembly.Proofs
