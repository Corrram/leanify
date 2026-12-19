import GapRegularEpiSquares.Article

namespace GapRegularEpiSquares.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,X,Y,f,g,s,h⟩
  exact (CategoryTheory.Cofork.IsColimit.regularEpi h).w⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,P,Q,R,S,f,g,h,k,⟨e⟩,r,s⟩
  exact (regularOfIsPushoutFstOfRegular r e s).w⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨C,c,P,Q,R,S,f,g,h,k,⟨e⟩,r,s⟩
  exact (regularOfIsPushoutSndOfRegular r e s).w⟩

end GapRegularEpiSquares.Proofs
