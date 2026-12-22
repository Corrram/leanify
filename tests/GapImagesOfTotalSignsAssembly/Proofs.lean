import GapImagesOfTotalSignsAssembly.Article

namespace GapImagesOfTotalSignsAssembly.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  exact D.z D.u D.v⟩

end GapImagesOfTotalSignsAssembly.Proofs
