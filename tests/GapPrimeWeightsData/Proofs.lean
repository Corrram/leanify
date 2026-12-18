import GapPrimeWeightsData.Article

namespace GapPrimeWeightsData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro f w rfl
  simp [Nat.recOnMul, Nat.recOnPrimeCoprime, Nat.recOnPosPrimePosCoprime, Nat.recOnPrimePow, Nat.strongRec_eq]⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro f w rfl
  simp [Nat.recOnPrimeCoprime, Nat.recOnPosPrimePosCoprime, Nat.recOnPrimePow, Nat.strongRec_eq]⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro f w rfl
  simp [Nat.recOnPosPrimePosCoprime, Nat.recOnPrimePow, Nat.strongRec_eq]⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro f w rfl
  simp [Nat.recOnPrimePow, Nat.strongRec_eq]⟩

end GapPrimeWeightsData.Proofs
