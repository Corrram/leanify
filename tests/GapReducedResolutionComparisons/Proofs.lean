import GapReducedResolutionComparisons.Article

namespace GapReducedResolutionComparisons.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,a,F,⟨u⟩,L,X⟩
  exact (Abelian.LeftResolution.karoubi.retractArrow L X).retract⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,a,F,⟨u⟩,L,⟨v⟩,X,Y⟩
  exact L.reduced.F.map_zero _ _⟩

end GapReducedResolutionComparisons.Proofs
