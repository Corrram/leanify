import GapLocalizedSectionUniqueness.Article

namespace GapLocalizedSectionUniqueness.Proofs
open Leanify.Types
open Function

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨M,m,S,x,y⟩ P i f u
  exact Subsingleton.elim _ _⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨M,m,S,x,y⟩ P i f u
  exact Subsingleton.elim _ _⟩

end GapLocalizedSectionUniqueness.Proofs
