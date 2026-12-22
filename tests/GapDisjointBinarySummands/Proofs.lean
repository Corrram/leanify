import GapDisjointBinarySummands.Article

namespace GapDisjointBinarySummands.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,X,Y,⟨d⟩,⟨k⟩,⟨l⟩⟩
  exact (IsInitial.ofBinaryCoproductDisjoint (X := X) (Y := Y)).hom_ext _ _⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,X,Y,⟨d⟩,Z,f,g,⟨l⟩,h⟩
  exact (IsInitial.ofBinaryCoproductDisjointOfIsColimit h).hom_ext _ _⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨C,c,X,Y,⟨d⟩,⟨k⟩,s,h⟩
  exact (IsInitial.ofBinaryCoproductDisjointOfIsLimit s h).hom_ext _ _⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro ⟨C,c,X,Y,⟨d⟩,t,s,h,k⟩
  exact (IsInitial.ofBinaryCoproductDisjointOfIsColimitOfIsLimit h k).hom_ext _ _⟩

end GapDisjointBinarySummands.Proofs
