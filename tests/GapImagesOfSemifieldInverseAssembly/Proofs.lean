import GapImagesOfSemifieldInverseAssembly.Article

namespace GapImagesOfSemifieldInverseAssembly.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  exact (D.b D.a D.y).symm⟩

end GapImagesOfSemifieldInverseAssembly.Proofs
