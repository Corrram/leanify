import GapStrictExtremalArrows.Article

namespace GapStrictExtremalArrows.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,X,Y,⟨h⟩,f,k⟩
  exact (IsInitial.ofStrict f k).hom_ext _ _⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,X,Y,⟨h⟩,f,k⟩
  exact (IsTerminal.ofStrict f k).hom_ext _ _⟩

end GapStrictExtremalArrows.Proofs
