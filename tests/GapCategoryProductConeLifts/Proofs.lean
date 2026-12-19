import GapCategoryProductConeLifts.Article

namespace GapCategoryProductConeLifts.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨X,Y⟩
  exact (Cat.isLimitProdCone X Y).lift_self⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨X,h⟩
  exact (IsTerminal.uniqueUpToIso h Cat.chosenTerminalIsTerminal).hom_inv_id⟩

end GapCategoryProductConeLifts.Proofs
