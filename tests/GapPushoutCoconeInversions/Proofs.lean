import GapPushoutCoconeInversions.Article

namespace GapPushoutCoconeInversions.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,X,Y,Z,f,g,x⟩
  exact (PushoutCocone.flipFlipIso x).hom_inv_id⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,X,Y,Z,f,g,s,t,e,⟨h⟩⟩
  exact (PushoutCocone.ext (s := s) (t := t) e h.1 h.2).hom_inv_id⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨C,c,F,x⟩
  rfl⟩

end GapPushoutCoconeInversions.Proofs
