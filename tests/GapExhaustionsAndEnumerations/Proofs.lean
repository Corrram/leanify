import GapExhaustionsAndEnumerations.Article

namespace GapExhaustionsAndEnumerations.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨A,f,h,i⟩
  intro n
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨A,n,e,h⟩
  intro x
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨A,r,h⟩
  rfl⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro ⟨A,f⟩
  intro i
  rfl⟩

end GapExhaustionsAndEnumerations.Proofs
