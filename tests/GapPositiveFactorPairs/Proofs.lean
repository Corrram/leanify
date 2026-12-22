import GapPositiveFactorPairs.Article

namespace GapPositiveFactorPairs.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro x
  exact sigmaAntidiagonalEquivProd.apply_symm_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro x
  exact Nat.toFinset_divisorsAntidiagonalList⟩

end GapPositiveFactorPairs.Proofs
