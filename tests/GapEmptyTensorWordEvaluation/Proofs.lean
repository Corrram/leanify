import GapEmptyTensorWordEvaluation.Article

namespace GapEmptyTensorWordEvaluation.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits CategoryTheory.FreeMonoidalCategory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,m,I,g⟩
  exact ((project g).mapIso ((fullNormalizeIso I).app (let w := instInhabitedFreeMonoidalCategory.default (C := I); have : w = FreeMonoidalCategory.unit := rfl; w))).hom_inv_id⟩

end GapEmptyTensorWordEvaluation.Proofs
