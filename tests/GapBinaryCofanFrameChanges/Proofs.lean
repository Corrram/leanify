import GapBinaryCofanFrameChanges.Article

namespace GapBinaryCofanFrameChanges.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,X,Y,x⟩
  exact (isoBinaryCofanMk x).hom_inv_id⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,X,Y,x⟩
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨C,c,X,Y,t,h,s,e⟩
  exact (BinaryCofan.isColimitCompLeftIso t e.hom h).fac s ⟨WalkingPair.right⟩⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro ⟨C,c,X,Y,t,h,s,e⟩
  exact (BinaryCofan.isColimitCompRightIso t e.hom h).fac s ⟨WalkingPair.left⟩⟩

end GapBinaryCofanFrameChanges.Proofs
