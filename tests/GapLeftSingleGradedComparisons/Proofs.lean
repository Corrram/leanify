import GapLeftSingleGradedComparisons.Article

namespace GapLeftSingleGradedComparisons.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits CategoryTheory.GradedObject

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,⟨h⟩,F,X,Y,e,j⟩
  exact (mapBifunctorObjSingle₀ObjIso F X e Y ((0 : ℕ), j) rfl).hom_inv_id⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,⟨h⟩,F,X,Y,⟨w⟩,i,j⟩
  exact (IsInitial.uniqueUpToIso (mapBifunctorObjSingle₀ObjIsInitial F X Y (i+1,j) (Nat.succ_ne_zero i)) initialIsInitial).hom_inv_id⟩

end GapLeftSingleGradedComparisons.Proofs
