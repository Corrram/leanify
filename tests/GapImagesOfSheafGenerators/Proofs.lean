import GapImagesOfSheafGenerators.Article

namespace GapImagesOfSheafGenerators.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro X _ D
  rfl⟩

end GapImagesOfSheafGenerators.Proofs
