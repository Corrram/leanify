import GapOppositeAdditiveMaps.Article

namespace GapOppositeAdditiveMaps.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,a,X,Y,x,y⟩
  exact map_add (opHom X Y) x y⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,a,X,Y,x,y⟩
  exact map_add (unopHom (Opposite.op X) (Opposite.op Y)) x y⟩

end GapOppositeAdditiveMaps.Proofs
