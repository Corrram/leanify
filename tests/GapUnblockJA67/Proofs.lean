import GapUnblockJA67.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJA67.Proofs
open GapUnblockJA67 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; rintro R _ I g ⟨J, D, hJ, hD⟩ x hx; have := hD 1 x hx; rw [Nat.cast_one] at this; rw [this]; exact D.dpow_one (by rw [← SetLike.mem_coe, hJ]; exact hx)⟩
theorem proof1 : obligation1 := ⟨by
  unfold meaningful1; intro R _ I g _ x _ a n hn; exact ⟨hn, hn⟩, by
  unfold claim1; rintro R _ I g ⟨J, D, hJ, hD⟩ x hx a _ ⟨n, rfl⟩
  have hx' : x ∈ J := by rw [← SetLike.mem_coe, hJ]; exact hx
  rw [hD n _ (I.mul_mem_left a hx), hD n x hx, Nat.floor_natCast]; exact D.dpow_mul hx'⟩
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; rintro R _ I g ⟨J, D, hJ, hD⟩ x hx _ ⟨⟨z, rfl⟩, h1⟩
  have hz : 1 ≤ z := by exact_mod_cast h1
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ z)
  have hx' : x ∈ J := by rw [← SetLike.mem_coe, hJ]; exact hx
  have := D.dpow_mem (n := n) (by omega) hx'; rw [← SetLike.mem_coe, hJ] at this
  rw [show (((n : ℤ) : ℝ)) = (n : ℝ) by simp, hD n x hx]; exact this⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; rintro R _ I g - _ ⟨J, D, L, ⟨hJ, hD⟩, rfl, hL⟩ x hx
  have := hL.dpow_mem 2 two_ne_zero hx; have e := hD 2 x (by rw [← hJ]; exact hL.isSubideal hx)
  rw [show ((2 : ℕ) : ℝ) = 2 by norm_num] at e; rw [e]; exact this⟩
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; rintro R _ S _ I K g - d - f x hx _ ⟨n, rfl⟩ ⟨J, D, L, E, φ, ⟨hJ, hD⟩, ⟨hL, hE⟩, rfl, h⟩
  have hx' : x ∈ J := by rw [← SetLike.mem_coe, hJ]; exact hx
  have hf : φ x ∈ (K : Set S) := by rw [← hL]; exact h.ideal_comp (Ideal.mem_map_of_mem φ hx')
  rw [hD n x hx, hE n _ hf]; exact h.dpow_comp x hx'⟩

end GapUnblockJA67.Proofs
