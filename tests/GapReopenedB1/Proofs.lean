import GapReopenedB1.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapReopenedB1.Proofs
open GapReopenedB1 Leanify.Types

theorem defined0 : wellDefined0 := trivial

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intros; rename_i h; exact h.isLindelof⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intros; rename_i h; exact h.isSigmaCompact⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intros; rename_i h; exact IsSimplyConnected.isPathConnected h⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intros; rename_i h; exact IsTotallySeparated.isTotallyDisconnected h⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intros; rename_i h; exact Topology.IsUpperSet.isOpen_iff_isUpperSet.mpr h⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intros; rename_i h; exact Topology.IsLowerSet.isOpen_iff_isLowerSet.mpr h⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intros; rename_i h b; rw [h]; rfl⟩
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intros; rename_i h; rw [h]; rfl⟩

theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; intros; rename_i h a ha; exact (h _ _).mpr (Set.mem_graphOn.mpr ⟨ha, rfl⟩)⟩
theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9; intros; rename_i h hb; exact ((h _).mp hb).1⟩

theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10; intros; rename_i x hx; obtain ⟨k, rfl⟩ := hx; unfold n0; simp only [WIntFibOf]; rw [show ((k : ℝ) + 2) = ((k + 2 : ℤ) : ℝ) by push_cast; ring, show ((k : ℝ) + 1) = ((k + 1 : ℤ) : ℝ) by push_cast; ring]; simp only [Int.floor_intCast]; rw [Int.fib_add_two]; push_cast; ring⟩
theorem proof11 : obligation11 := ⟨True.intro, by
  unfold claim11; intros; rename_i a ha b hb x hx y hy; obtain ⟨m, rfl⟩ := ha; obtain ⟨n, rfl⟩ := hb; subst hx hy; simp only [Int.floor_intCast]; have key : (m : ℝ) * (Int.gcdA m n : ℝ) + (n : ℝ) * (Int.gcdB m n : ℝ) = (((m.gcd n : ℕ) : ℤ) : ℝ) := (by rw [Int.gcd_eq_gcd_ab]; push_cast; ring); obtain ⟨k, hk⟩ : ((m.gcd n : ℕ) : ℤ) ∣ m := Int.gcd_dvd_left ..; refine ⟨⟨_, key.symm⟩, ⟨m, rfl⟩, k, ⟨k, rfl⟩, ?_⟩; rw [key]; exact_mod_cast hk⟩

theorem proof12 : obligation12 := ⟨True.intro, by
  unfold claim12; intros; subst_vars; exact Height.one_le_mulHeight₁ _⟩
theorem proof13 : obligation13 := ⟨True.intro, by
  unfold claim13; intros; subst_vars; exact Height.zero_le_logHeight₁ _⟩

end GapReopenedB1.Proofs
