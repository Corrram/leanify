import GapInputAlphabetData.Article

namespace GapInputAlphabetData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro M
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro M
  exact Nat.cast_nonneg _⟩

end GapInputAlphabetData.Proofs
