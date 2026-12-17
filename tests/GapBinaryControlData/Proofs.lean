import GapBinaryControlData.Article

namespace GapBinaryControlData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro x y rfl
  cases x <;> rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro x y rfl
  rfl⟩

end GapBinaryControlData.Proofs
