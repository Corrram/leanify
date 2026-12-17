import GapListControlData.Article

namespace GapListControlData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro c d rfl
  cases c <;> rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro c h
  cases c with
  | halt v => rfl
  | ret k v => cases h⟩

end GapListControlData.Proofs
