import GapImagesOfCentroidAssembly.Article

namespace GapImagesOfCentroidAssembly.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  exact (D.k D.y D.z).symm.trans (D.h D.y D.z)⟩

end GapImagesOfCentroidAssembly.Proofs
