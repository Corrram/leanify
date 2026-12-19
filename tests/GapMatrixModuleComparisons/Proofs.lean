import GapMatrixModuleComparisons.Article

namespace GapMatrixModuleComparisons.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,M,m,a,n,i,x⟩
  exact open Matrix.Module in (fromModuleCatToModuleCatLinearEquivtoModuleCatObj R M i).apply_symm_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,M,m,a,n,i,x⟩
  exact CategoryTheory.Iso.hom_inv_id_apply ((moritaEquivalenceMatrix R R i).eqv.unitIso.app (ModuleCat.of R M)) x⟩

end GapMatrixModuleComparisons.Proofs
