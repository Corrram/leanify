import GapPreadditiveCompositionMaps.Article

namespace GapPreadditiveCompositionMaps.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,a,X,Y,Z,u,x,y⟩
  exact map_add (Preadditive.leftComp Z u) x y⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,a,X,Y,Z,u,x,y⟩
  exact map_add (Preadditive.rightComp X u) x y⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨C,c,a,X,Y,Z,x,y⟩
  exact map_add (Preadditive.compHom (P := X) (Q := Y) (R := Z)) x y⟩

end GapPreadditiveCompositionMaps.Proofs
