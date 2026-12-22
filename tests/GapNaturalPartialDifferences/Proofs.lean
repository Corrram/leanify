import GapNaturalPartialDifferences.Article

namespace GapNaturalPartialDifferences.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨m,n⟩
  exact ⟨Nat.psub_eq_none, Nat.ppred_eq_none⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro n
  exact WType.rightInverse_nat n⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨p,n⟩
  exact ⟨Nat.Primes.prodNatEquiv.symm_apply_apply _, rfl⟩⟩

end GapNaturalPartialDifferences.Proofs
