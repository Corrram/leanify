import GapImagesOfCliffordEvenAssembly.Article

namespace GapImagesOfCliffordEvenAssembly.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  exact D.q D.u D.v D.w⟩

end GapImagesOfCliffordEvenAssembly.Proofs
