import GapRepresentativeComputations.Article

namespace GapRepresentativeComputations.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨a,b⟩
  exact ⟨rfl,rfl⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨r,⟨f,h⟩,a⟩
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨l,s,f⟩
  exact Quotient.listChoice_mk (S := s) f⟩

end GapRepresentativeComputations.Proofs
