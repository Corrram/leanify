import GapCocycleShiftCoordinates.Article

namespace GapCocycleShiftCoordinates.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits CochainComplex.HomComplex

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,a,K,L,n,x⟩
  exact (Cocycle.equivHomShift' (K := K) (L := L) n (-n) (neg_add_cancel n)).symm_apply_apply x⟩

end GapCocycleShiftCoordinates.Proofs
