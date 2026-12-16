import GapUnblockJA47.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJA47.Proofs
open GapUnblockJA47 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; rintro K _ _ _ V _ _ _ _ v _ c hc rfl ⟨⟨h1, rfl⟩, h2, rfl⟩
  exact (ray_eq_iff h1 h2).2 (SameRay.sameRay_pos_smul_right v hc)⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; rintro K _ _ _ V _ _ _ _ v ⟨⟨h1, rfl⟩, h2, rfl⟩; exact (neg_rayOfNeZero K v h1).symm⟩
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro K _ _ _ V _ _ r h; exact Module.Ray.ne_neg_self r h.symm⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; rintro K _ _ _ V _ _ r _ rfl; exact ⟨r.someVector_ne_zero, r.someVector_ray.symm⟩⟩
theorem proof4 : obligation4 := ⟨by
  unfold meaningful4; intros; exact ⟨⟨2, by norm_num⟩, fun _ => ⟨1, by norm_num⟩⟩, by
  unfold claim4; rintro M _ _ _ m ⟨rfl, rfl⟩
  rw [DivisibleHull.mk_add_mk_left, Nat.floor_ofNat, Nat.floor_one]
  refine DivisibleHull.mk_eq_mk.2 ⟨1, ?_⟩
  change (1 : ℕ) • (1 : ℕ) • (m + m) = (1 : ℕ) • (2 : ℕ) • m; rw [one_smul, one_smul, one_smul, two_smul]⟩
theorem proof5 : obligation5 := ⟨by
  unfold meaningful5; rintro M _ _ _ _ _ ⟨k, rfl⟩ _ ⟨n, rfl⟩ _ hn
  exact ⟨⟨k, by norm_cast⟩, fun _ => ⟨n, by exact_mod_cast hn, rfl⟩⟩, by
  unfold claim5; rintro M _ _ y m _ ⟨k, rfl⟩ _ ⟨n, rfl⟩ hk hn h rfl
  have hk' : 0 < k := by exact_mod_cast hk
  rw [Int.floor_natCast, natCast_zsmul] at h
  have : DivisibleHull.mk m (Nat.toPNat' ⌊(n : ℝ)⌋₊) = 0 := by
    rw [← DivisibleHull.mk_zero 1]
    refine DivisibleHull.mk_eq_mk.2 ⟨⟨k, hk'⟩, ?_⟩
    change k • (1 : ℕ) • m = k • _ • (0 : M); rw [one_smul, h, smul_zero, smul_zero]
  rw [this, zero_add]⟩
theorem proof6 : obligation6 := ⟨by
  unfold meaningful6; rintro A _ _ _ _ _ _ ⟨n, rfl⟩ _ _ hn _; exact ⟨⟨n, by exact_mod_cast hn, rfl⟩, fun _ => ⟨n, by exact_mod_cast hn, rfl⟩⟩, by
  unfold claim6; rintro A _ _ _ a b _ ⟨n, rfl⟩ _ _ hn h ⟨rfl, rfl⟩
  exact DivisibleHull.mk_le_mk.2 (nsmul_le_nsmul_right h _)⟩

end GapUnblockJA47.Proofs
