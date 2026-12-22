import GapProjectiveExtClassComparisons.Article

namespace GapProjectiveExtClassComparisons.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,a,⟨h⟩,X,Y,n,P,u,v⟩
  exact map_add _ _ _⟩

end GapProjectiveExtClassComparisons.Proofs
