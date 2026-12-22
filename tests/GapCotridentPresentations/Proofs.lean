import GapCotridentPresentations.Article

namespace GapCotridentPresentations.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,J,F,x⟩
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,X,Y,J,⟨n⟩,f,t⟩
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨C,c,X,Y,J,⟨n⟩,f,⟨h⟩⟩
  rfl⟩

end GapCotridentPresentations.Proofs
