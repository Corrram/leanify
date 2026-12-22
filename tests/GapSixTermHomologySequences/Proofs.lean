import GapSixTermHomologySequences.Article

namespace GapSixTermHomologySequences.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated CategoryTheory.Triangulated

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,a,u,⟨d⟩,⟨z⟩,p,A,v,e,F,T,⟨r⟩,s,⟨h⟩,n⟩
  exact F.homologySequenceComposableArrows₅_exact T h n (n+1) rfl⟩

end GapSixTermHomologySequences.Proofs
