import GapGradedTensorUnitComponents.Article

namespace GapGradedTensorUnitComponents.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits CategoryTheory.GradedObject CategoryTheory.GradedObject.Monoidal CategoryTheory.MonoidalCategory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,m,⟨h⟩⟩
  exact (GradedObject.Monoidal.tensorUnit₀ (I := ℕ) (C := C)).hom_inv_id⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,m,⟨h⟩,i⟩
  exact (IsInitial.uniqueUpToIso (isInitialTensorUnitApply (C := C) (i+1) (Nat.succ_ne_zero i)) initialIsInitial).hom_inv_id⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨C,c,X,i,j,⟨h⟩,⟨w⟩⟩
  exact (IsInitial.uniqueUpToIso (isInitialSingleObjApply j X i w) initialIsInitial).hom_inv_id⟩

end GapGradedTensorUnitComponents.Proofs
