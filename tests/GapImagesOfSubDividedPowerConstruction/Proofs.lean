import GapImagesOfSubDividedPowerConstruction.Article

namespace GapImagesOfSubDividedPowerConstruction.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  exact D.k _ (Nat.succ_ne_zero _) _ D.y.property⟩

end GapImagesOfSubDividedPowerConstruction.Proofs
