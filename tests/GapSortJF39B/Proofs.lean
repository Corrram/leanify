import GapSortJF39B.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSortJF39B.Proofs
open GapSortJF39B Leanify.Types CategoryTheory

/- tatepositive -/
theorem proof0 : obligation0 := ⟨by unfold meaningful0; intro n hn; intros; rename_i h; obtain ⟨k, hk⟩ := hn.1; exact ⟨⟨⟨k, hk⟩, h⟩, fun _ => ⟨⟨k.toNat, by
                     have h0 : (0 : ℤ) ≤ k := by exact_mod_cast hn.2.le.trans_eq hk.symm
                     rw [← hk]; exact_mod_cast Int.toNat_of_nonneg h0⟩, h⟩⟩, by
  unfold claim0; intro n hn G _ _ R _ M _ _ r X Y hr h; obtain ⟨rfl, rfl⟩ := h; obtain ⟨⟨k, rfl⟩, hk⟩ := hn; obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le (by exact_mod_cast hk.le : (0 : ℤ) ≤ k); have hm : m ≠ 0 := by rintro rfl; simp at hk
  have : NeZero m := ⟨hm⟩; let _ := Fintype.ofFinite G; have e1 : ⌊(((m : ℤ)) : ℝ)⌋ = m := Int.floor_intCast _; have e2 : ⌊(((m : ℤ)) : ℝ)⌋₊ = m := by simp
  rw [e1, e2]; exact ⟨(TateCohomology.isoGroupCohomology m).app _⟩⟩
/- tatenegative -/
theorem proof1 : obligation1 := ⟨by unfold meaningful1; intro n hn; intros; rename_i h; obtain ⟨k, hk⟩ := hn.1; exact ⟨⟨⟨-k - 1, by push_cast; rw [hk]⟩, h⟩, fun _ => ⟨⟨k.toNat, by
                     have h0 : (0 : ℤ) ≤ k := by exact_mod_cast hn.2.le.trans_eq hk.symm
                     rw [← hk]; exact_mod_cast Int.toNat_of_nonneg h0⟩, h⟩⟩, by
  unfold claim1; intro n hn G _ _ R _ M _ _ r X Y hr h; obtain ⟨rfl, rfl⟩ := h; obtain ⟨⟨k, rfl⟩, hk⟩ := hn; obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le (by exact_mod_cast hk.le : (0 : ℤ) ≤ k); have hm : m ≠ 0 := by rintro rfl; simp at hk
  have : NeZero m := ⟨hm⟩; let _ := Fintype.ofFinite G; have e1 : ⌊-(((m : ℤ)) : ℝ) - 1⌋ = -(m + 1 : ℤ) := by rw [show -(((m : ℤ)) : ℝ) - 1 = ((-(m + 1 : ℤ) : ℤ) : ℝ) by push_cast; ring]; exact Int.floor_intCast _
  have e2 : ⌊(((m : ℤ)) : ℝ)⌋₊ = m := by simp
  rw [e1, e2]; exact ⟨(TateCohomology.isoGroupHomology _ m rfl).app _⟩⟩

end GapSortJF39B.Proofs
