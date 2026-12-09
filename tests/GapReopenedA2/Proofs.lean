import GapReopenedA2.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapReopenedA2.Proofs
open GapReopenedA2 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intros; rfl⟩
theorem proof1 : obligation1 := ⟨by unfold meaningful1; intro _ _ y hy _ _; obtain ⟨k, rfl⟩ := hy.1; have h0 : (0:ℤ) ≤ k := (by exact_mod_cast (show (0:ℝ) ≤ (k:ℝ) by linarith [hy.2])); exact ⟨⟨k.toNat, by rw [← Int.cast_natCast, Int.toNat_of_nonneg h0]⟩, ⟨k.toNat, by rw [← Int.cast_natCast, Int.toNat_of_nonneg h0]⟩⟩, by
  unfold claim1; intro _ _ n hn z h; exact ((mem_primitiveRoots (Nat.floor_pos.mpr hn.2)).mp h).pow_eq_one⟩

theorem proof2 : obligation2 := ⟨by unfold meaningful2; intro _ _ y hy _ _; obtain ⟨k, rfl⟩ := hy.1; have h0 : (0:ℤ) ≤ k := (by exact_mod_cast (show (0:ℝ) ≤ (k:ℝ) by linarith [hy.2])); exact ⟨⟨k.toNat, by rw [← Int.cast_natCast, Int.toNat_of_nonneg h0]⟩, ⟨k.toNat, by rw [← Int.cast_natCast, Int.toNat_of_nonneg h0]⟩⟩, by
  unfold claim2; intro _ _ n hn z h; exact h.2.pow_eq_one⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intros; exact dist_self _⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intros; assumption⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intros; rfl⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intros; rfl⟩
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intros; rename_i h; exact UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors (UniqueFactorizationMonoid.mem_primeFactors.mp h)⟩

theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; intros; exact IsKleinFour.mul_self _⟩
theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9; intros; exact add_zero _⟩

theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10; intros; subst_vars; exact Heyting.IsRegular.eq ‹_›⟩
theorem proof11 : obligation11 := ⟨True.intro, by
  unfold claim11; intros; exact lie_self _⟩

theorem proof12 : obligation12 := ⟨True.intro, by
  unfold claim12; intros; assumption⟩
theorem proof13 : obligation13 := ⟨True.intro, by
  unfold claim13; intros; exact add_zero _⟩

end GapReopenedA2.Proofs
