import GapRationalCompletionData.Article

namespace GapRationalCompletionData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro a
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro x
  rfl⟩

end GapRationalCompletionData.Proofs
