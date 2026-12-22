import GapRegularMonoSquares.Article

namespace GapRegularMonoSquares.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,X,Y,f,g,s,h⟩
  exact (CategoryTheory.Fork.IsLimit.regularMono h).w⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,P,Q,R,S,f,g,h,k,⟨e⟩,r,s⟩
  exact (regularOfIsPullbackFstOfRegular r e s).w⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨C,c,P,Q,R,S,f,g,h,k,⟨e⟩,r,s⟩
  exact (regularOfIsPullbackSndOfRegular r e s).w⟩

end GapRegularMonoSquares.Proofs
