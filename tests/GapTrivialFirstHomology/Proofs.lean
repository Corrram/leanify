import GapTrivialFirstHomology.Article

namespace GapTrivialFirstHomology.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,G,g,A,⟨h⟩,x⟩
  exact (groupHomology.H1AddEquivOfIsTrivial A).symm_apply_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,G,g,A,⟨h⟩,x,y⟩
  exact map_add (groupHomology.H1ToTensorOfIsTrivial A) x y⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R,r,G,g,A,⟨h⟩,z,x,y⟩
  exact map_add (groupHomology.mkH1OfIsTrivial A z) x y⟩

end GapTrivialFirstHomology.Proofs
