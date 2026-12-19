import GapImagesOfCochainLinkAssembly.Article

namespace GapImagesOfCochainLinkAssembly.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  exact ⟨D.h,D.k⟩⟩

end GapImagesOfCochainLinkAssembly.Proofs
