import GapShortHomologySequenceSegments.Article

namespace GapShortHomologySequenceSegments.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits HomologicalComplex.HomologySequence

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,a,S,⟨h⟩,i⟩
  exact composableArrows₂_exact h i⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,a,S,⟨h⟩,i⟩
  exact composableArrows₅_exact h i (i+1) rfl⟩

end GapShortHomologySequenceSegments.Proofs
