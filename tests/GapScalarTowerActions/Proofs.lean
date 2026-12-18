import GapScalarTowerActions.Article

namespace GapScalarTowerActions.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro R _ f
  exact (ringHomEquivModuleIsScalarTower (R := R) (S := R)).symm_apply_apply f⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro R _ a
  exact (ringHomEquivModuleIsScalarTower (R := R) (S := R)).apply_symm_apply a⟩

end GapScalarTowerActions.Proofs
