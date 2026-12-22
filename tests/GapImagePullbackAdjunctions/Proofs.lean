import GapImagePullbackAdjunctions.Article

namespace GapImagePullbackAdjunctions.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,X,Y,f,⟨h⟩,A,B,⟨k⟩,x⟩
  exact ((Subobject.mapPullbackAdj f).homEquiv A B).symm_apply_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,X,Y,f,⟨h⟩,A,B,⟨k⟩,x⟩
  exact ((Subobject.existsPullbackAdj f).homEquiv A B).symm_apply_apply x⟩

end GapImagePullbackAdjunctions.Proofs
