import GapIntervalRecursion.Article

namespace GapIntervalRecursion.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨n,a⟩
  exact Nat.leRec_self (motive := fun _ _ => ℕ) a _⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨n,a⟩
  exact Nat.decreasingInduction_self (motive := fun _ _ => ℕ) _ a⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨a,b⟩
  dsimp only
  simp⟩

end GapIntervalRecursion.Proofs
