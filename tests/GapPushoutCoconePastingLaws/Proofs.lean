import GapPushoutCoconePastingLaws.Article

namespace GapPushoutCoconePastingLaws.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,X,Y,Z,f,g,t,W,u,s,h,x⟩
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,X,Y,Z,f,g,t,W,u,s,h,x⟩
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨C,c,X,Y,Z,f,g,t,W,u,s⟩
  exact (t.pasteVertFlip s rfl).hom_inv_id⟩

end GapPushoutCoconePastingLaws.Proofs
