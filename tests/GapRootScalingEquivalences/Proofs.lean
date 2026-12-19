import GapRootScalingEquivalences.Article

namespace GapRootScalingEquivalences.Proofs
open Leanify.Types
open Polynomial

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨K,k,n,a,⟨v⟩,⟨h⟩,⟨w⟩,x⟩
  exact (autAdjoinRootXPowSubCEquiv h w).symm_apply_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨K,k,L,l,b,n,a,y,⟨s⟩,⟨h⟩,⟨w⟩,⟨q⟩,x⟩
  exact (adjoinRootXPowSubCEquiv h w q).apply_symm_apply x⟩

end GapRootScalingEquivalences.Proofs
