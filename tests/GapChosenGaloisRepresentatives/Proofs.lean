import GapChosenGaloisRepresentatives.Article

namespace GapChosenGaloisRepresentatives.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨A,h,B,i,l,u,⟨g⟩⟩
  intro p x q
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨A,h,B,i,l,u,⟨g⟩⟩
  intro p x q
  rfl⟩

end GapChosenGaloisRepresentatives.Proofs
