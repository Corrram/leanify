import GapStrongRecursionEquations.Article

namespace GapStrongRecursionEquations.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨m,n,f⟩
  dsimp only
  rw [Nat.strongSubRecursion]⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨n,f⟩
  dsimp only
  rw [PNat.strongInductionOn]⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨k,i,h⟩
  dsimp only
  rw [Nat.stepInduction]
  simp [h]⟩

end GapStrongRecursionEquations.Proofs
