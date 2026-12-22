import GapTransfinitePresentations.Article

namespace GapTransfinitePresentations.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,X,Y,f,J,o,b,s,⟨w⟩,d,e⟩
  exact (d.ofOrderIso e).fac⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,n,g⟩
  exact (TransfiniteCompositionOfShape.ofComposableArrows g).fac⟩

end GapTransfinitePresentations.Proofs
