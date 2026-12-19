import GapIsotypicSelections.Article

namespace GapIsotypicSelections.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,M,m,a,⟨h⟩,x⟩
  exact ((GaloisCoinsertion.setIsotypicComponents R M).choice_eq _ _).trans ((OrderIso.setIsotypicComponents (R := R) (M := M)).symm_apply_apply x)⟩

end GapIsotypicSelections.Proofs
