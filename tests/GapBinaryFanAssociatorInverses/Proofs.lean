import GapBinaryFanAssociatorInverses.Article

namespace GapBinaryFanAssociatorInverses.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,X,Y,Z,a,b,s,t,p,q,r,u⟩
  exact (BinaryFan.associator p q r u).hom_inv_id⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,X,Y,s,t,e,⟨h⟩⟩
  exact (BinaryFan.ext (c := s) (c' := t) e h.1 h.2).hom_inv_id⟩

end GapBinaryFanAssociatorInverses.Proofs
