import GapImagesOfSheafMapAssembly.Article

namespace GapImagesOfSheafMapAssembly.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  exact D.h D.f⟩

end GapImagesOfSheafMapAssembly.Proofs
