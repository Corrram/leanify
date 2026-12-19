import GapImagesOfIteratedActionConstruction.Article

namespace GapImagesOfIteratedActionConstruction.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro D
  exact Function.iterate_add_apply _ _ _ _⟩

end GapImagesOfIteratedActionConstruction.Proofs
