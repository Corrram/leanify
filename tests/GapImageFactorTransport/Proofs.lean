import GapImageFactorTransport.Article

namespace GapImageFactorTransport.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,f,g,F,e⟩
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,X,Y,f,F,T,e⟩
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨C,c,X,Y,f,F,m,e,⟨h⟩⟩
  rfl⟩

end GapImageFactorTransport.Proofs
