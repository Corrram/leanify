import GapParityAndSignCoding.Article

namespace GapParityAndSignCoding.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro x
  exact ⟨rfl,rfl⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro x
  exact ⟨rfl,rfl⟩⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨A,B,h,i⟩
  intro a b
  exact ⟨rfl,rfl⟩⟩

end GapParityAndSignCoding.Proofs
