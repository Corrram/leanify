import GapImagesOfPivotAssembly.Article

namespace GapImagesOfPivotAssembly.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  exact D.b D.j⟩

end GapImagesOfPivotAssembly.Proofs
