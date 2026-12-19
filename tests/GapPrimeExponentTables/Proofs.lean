import GapPrimeExponentTables.Article

namespace GapPrimeExponentTables.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro x
  exact Nat.factorizationEquiv.symm_apply_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro x
  exact Nat.factorizationEquiv.apply_symm_apply x⟩

end GapPrimeExponentTables.Proofs
