import GapImagesOfFormalGroupAssembly.Article

namespace GapImagesOfFormalGroupAssembly.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  exact ⟨D.k,D.t⟩⟩

end GapImagesOfFormalGroupAssembly.Proofs
