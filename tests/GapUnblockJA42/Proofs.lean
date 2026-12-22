import GapUnblockJA42.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJA42.Proofs
open GapUnblockJA42 Leanify.Types

theorem proof0 : obligation0 := ⟨by
  unfold meaningful0; intros; exact ⟨⟨⟨1, by norm_num⟩, fun _ => ⟨2, by norm_num⟩⟩, fun _ => ⟨2, by norm_num⟩⟩, by
  unfold claim0; rintro R _ M _ _ _ _ m ⟨rfl, rfl⟩
  rw [Nat.floor_one, Nat.floor_ofNat, pow_two, DividedPowerAlgebra.dp_mul]
  change Nat.choose 2 1 • DividedPowerAlgebra.dp R 2 m = _; rw [Nat.choose_one_right, two_nsmul]⟩
theorem proof1 : obligation1 := ⟨by
  unfold meaningful1; intro R _ M _ _ z s t a b hb p hp _ _; exact ⟨hp, fun _ => hp⟩, by
  unfold claim1; rintro R _ M _ _ _ _ m _ _ ⟨k, rfl⟩ _ ⟨n, rfl⟩ hn rfl ⟨rfl, rfl⟩
  obtain rfl : n = 2 * k := by exact_mod_cast hn
  rw [Nat.floor_natCast, ← neg_one_smul R m, DividedPowerAlgebra.dp_smul, pow_mul]; simp⟩
theorem proof2 : obligation2 := ⟨by
  unfold meaningful2; intros; exact ⟨0, by norm_num⟩, by
  unfold claim2; rintro R _ M _ _ m _ y z rfl; rw [Nat.floor_zero, DividedPowerAlgebra.dp_zero, one_mul]⟩
theorem proof3 : obligation3 := ⟨by
  unfold meaningful3; intro R _ M _ _ N _ _ f hl t a ha b; exact ⟨ha, fun _ => ⟨⟨hl.mk' f, rfl⟩, ha⟩⟩, by
  unfold claim3; rintro R _ M _ _ N _ _ f hl m n - _ rfl
  have h : ∃ φ : M →ₗ[R] N, ⇑φ = f := ⟨hl.mk' f, rfl⟩
  rw [dite_eq_left h, DividedPowerAlgebra.map_apply_dp, congrFun h.choose_spec]⟩

end GapUnblockJA42.Proofs
