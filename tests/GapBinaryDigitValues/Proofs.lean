import GapBinaryDigitValues.Article

namespace GapBinaryDigitValues.Proofs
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
  rintro ⟨a,b⟩
  exact ⟨rfl,rfl⟩⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro x
  cases x with
  | zero => exact Or.inl ⟨rfl,rfl,rfl⟩
  | pos p => exact Or.inr ⟨p,rfl,rfl⟩⟩

end GapBinaryDigitValues.Proofs
