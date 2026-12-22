import GapImagesOfLieRinehartMorphism.Article

namespace GapImagesOfLieRinehartMorphism.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  exact (D.k D.c D.y).symm⟩

end GapImagesOfLieRinehartMorphism.Proofs
