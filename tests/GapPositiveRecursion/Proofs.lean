import GapPositiveRecursion.Article

namespace GapPositiveRecursion.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro a
  dsimp only [PNat.caseStrongInductionOn]
  rw [PNat.strongInductionOn]
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨n,a⟩
  dsimp only [Nat.decreasingInduction']
  simp⟩

end GapPositiveRecursion.Proofs
