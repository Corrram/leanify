import GapIntegerRecursionBases.Article

namespace GapIntegerRecursionBases.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨b,a⟩
  exact ⟨Int.leInduction_base (motive := fun _ _ => ℤ) a _, Int.leInductionDown_base (motive := fun _ _ => ℤ) a _⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨b,a⟩
  exact Int.inductionOn'_self (motive := fun _ => ℤ)⟩

end GapIntegerRecursionBases.Proofs
