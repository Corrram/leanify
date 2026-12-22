import GapDisjointIndexedSummands.Article

namespace GapDisjointIndexedSummands.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,I,F,⟨d⟩,i,j,⟨a⟩,⟨k⟩,⟨l⟩⟩
  exact (IsInitial.ofCoproductDisjoint (X := F) a).hom_ext _ _⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,I,F,⟨d⟩,i,j,⟨a⟩,⟨k⟩,s,h⟩
  exact (IsInitial.ofCoproductDisjointOfIsLimit (X := F) a h).hom_ext _ _⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨C,c,I,F,⟨d⟩,i,j,⟨a⟩,Z,q,⟨l⟩,h⟩
  exact (IsInitial.ofCoproductDisjointOfIsColimit a h).hom_ext _ _⟩

end GapDisjointIndexedSummands.Proofs
