import GapImagesOfChainSignsAssembly.Article

namespace GapImagesOfChainSignsAssembly.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  change D.f D.k = _
  rw [D.h D.u, D.h D.t, neg_neg]⟩

end GapImagesOfChainSignsAssembly.Proofs
