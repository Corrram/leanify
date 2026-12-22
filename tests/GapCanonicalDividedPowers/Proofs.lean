import GapCanonicalDividedPowers.Article

namespace GapCanonicalDividedPowers.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,a,I,n,x⟩
  classical
  exact DividedPowers.RatAlgebra.dpow_eq_inv_fact_smul I _ x.property⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,I,n,h,b,m,x⟩
  classical
  exact DividedPowers.factorial_mul_dpow_eq_pow _ x.property⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨n,x⟩
  exact DividedPowers.factorial_mul_dpow_eq_pow _ x.property⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro n
  exact DividedPowers.dpow_eval_zero _ (Nat.succ_ne_zero n)⟩

end GapCanonicalDividedPowers.Proofs
