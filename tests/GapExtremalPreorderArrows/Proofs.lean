import GapExtremalPreorderArrows.Article

namespace GapExtremalPreorderArrows.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨X,p,o,Y,x⟩
  exact Subsingleton.elim _ _⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨X,p,o,Y,x⟩
  exact Subsingleton.elim _ _⟩

end GapExtremalPreorderArrows.Proofs
