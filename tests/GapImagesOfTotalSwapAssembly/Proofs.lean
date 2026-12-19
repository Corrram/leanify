import GapImagesOfTotalSwapAssembly.Article

namespace GapImagesOfTotalSwapAssembly.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  exact D.u D.t D.j⟩

end GapImagesOfTotalSwapAssembly.Proofs
