import GapCurriedMonoidalActionComparisons.Article

namespace GapCurriedMonoidalActionComparisons.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory CategoryTheory.MonoidalOpposite
attribute [local instance] CategoryTheory.endofunctorMonoidalCategory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,m,F,h⟩
  exact (MonoidalLeftAction.curriedActionActionOfMonoidalFunctorToEndofunctorMopIso F).hom_inv_id⟩

end GapCurriedMonoidalActionComparisons.Proofs
