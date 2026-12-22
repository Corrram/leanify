import GapRightSingleGradedComparisons.Article

namespace GapRightSingleGradedComparisons.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits CategoryTheory.GradedObject

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,⟨h⟩,F,X,Y,e,j⟩
  exact (mapBifunctorObjObjSingle₀Iso F X e Y (j, (0 : ℕ)) rfl).hom_inv_id⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,⟨h⟩,F,X,Y,⟨w⟩,i,j⟩
  exact (IsInitial.uniqueUpToIso (mapBifunctorObjObjSingle₀IsInitial F X Y (j,i+1) (Nat.succ_ne_zero i)) initialIsInitial).hom_inv_id⟩

end GapRightSingleGradedComparisons.Proofs
