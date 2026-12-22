import GapDisjointCoproductSquares.Article

namespace GapDisjointCoproductSquares.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,I,F,⟨d⟩,i,j,⟨a⟩,t,s,h,k⟩
  exact (IsInitial.ofCoproductDisjointOfIsColimitOfIsLimit a h k).hom_ext _ _⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,I,F,⟨d⟩,i,j,⟨a⟩,t,Z,x,y,⟨l⟩,⟨r⟩,h,⟨k⟩⟩
  exact (IsInitial.ofCoproductDisjointOfCommSq a h x y k).hom_ext _ _⟩

end GapDisjointCoproductSquares.Proofs
