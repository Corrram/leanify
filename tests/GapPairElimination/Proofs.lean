import GapPairElimination.Article

namespace GapPairElimination.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨A, B, C, f, a, b⟩
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨A, B, C, f, a, b⟩
  rfl⟩

end GapPairElimination.Proofs
