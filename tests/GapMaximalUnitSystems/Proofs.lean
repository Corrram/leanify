import GapMaximalUnitSystems.Article

namespace GapMaximalUnitSystems.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,⟨a⟩,f,⟨h⟩,x⟩
  exact ((NumberField.Units.basisOfIsMaxRank h).repr).symm_apply_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,⟨a⟩,x⟩
  exact (NumberField.Units.equivFinRank R).symm_apply_apply x⟩

end GapMaximalUnitSystems.Proofs
