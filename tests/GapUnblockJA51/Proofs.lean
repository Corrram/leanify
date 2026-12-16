import GapUnblockJA51.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJA51.Proofs
open GapUnblockJA51 Leanify.Types

theorem proof0 : obligation0 := ⟨by
  unfold meaningful0; intros; exact ⟨2, by norm_num⟩, by
  unfold claim0; rintro R _ _ y rfl
  have e : (DualNumber.eps : DualNumber R) ^ 2 = 0 := by rw [pow_two]; exact DualNumber.eps_mul_eps
  rw [Nat.floor_ofNat]; change DualNumber.eps ^ 2 * y + _ = _; rw [e, zero_mul, zero_add]⟩
theorem proof1 : obligation1 := ⟨by
  unfold meaningful1; intro R _ A _ _ _ _ _ _ _ h; rw [pow_two] at h; exact ⟨⟨h, fun _ => h⟩, fun _ => h⟩, by
  unfold claim1; rintro R _ x y A _ _ _ _ e he ⟨rfl, rfl⟩
  have c : ∀ r : R, e * algebraMap R A r = algebraMap R A r * e := fun r => (Algebra.commutes r e).symm
  rw [TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_mul, map_mul, map_add]
  simp only [smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, map_mul, add_mul, mul_add]
  have h1 : algebraMap R A x.snd * e * algebraMap R A y.fst = algebraMap R A x.snd * algebraMap R A y.fst * e := by rw [mul_assoc, c, mul_assoc]
  have h2 : algebraMap R A x.snd * e * (algebraMap R A y.snd * e) = 0 := by
    rw [mul_assoc, ← mul_assoc e, c, mul_assoc _ e e, ← pow_two, he, mul_zero, mul_zero]
  rw [h1, h2]; noncomm_ring⟩

end GapUnblockJA51.Proofs
