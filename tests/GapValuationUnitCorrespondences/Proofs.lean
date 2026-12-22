import GapValuationUnitCorrespondences.Article

namespace GapValuationUnitCorrespondences.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨K,k,R,x⟩
  let := k
  exact R.unitGroupMulEquiv.symm_apply_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨K,k,R,x⟩
  let := k
  exact R.principalUnitGroupEquiv.symm_apply_apply x⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨K,k,R,x⟩
  let := k
  exact R.unitsModPrincipalUnitsEquivResidueFieldUnits.apply_symm_apply x⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro ⟨K,k,R,x,y⟩
  let := k
  exact map_mul R.unitGroupToResidueFieldUnits x y⟩

end GapValuationUnitCorrespondences.Proofs
