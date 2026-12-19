import GapImagesOfDividedPowerMorphism.Article

namespace GapImagesOfDividedPowerMorphism.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  exact (D.k D.y.val D.y.property).symm⟩

end GapImagesOfDividedPowerMorphism.Proofs
