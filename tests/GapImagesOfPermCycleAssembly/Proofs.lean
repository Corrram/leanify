import GapImagesOfPermCycleAssembly.Article

namespace GapImagesOfPermCycleAssembly.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  exact D.h D.t⟩

end GapImagesOfPermCycleAssembly.Proofs
