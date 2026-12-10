import GapSortKS3.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSortKS3.Proofs
open GapSortKS3 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X A n h; obtain ⟨hA, e⟩ := h; rw [e]; exact hA.encard_lt_top.ne⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro X A B h; exact Set.encard_le_encard h⟩

theorem proof2 : obligation2 := ⟨by unfold meaningful2; intros; exact ⟨1, by norm_num⟩, by
  unfold claim2; intro X x; show ({x} : Set X).encard = _; simp⟩
theorem proof3 : obligation3 := ⟨by unfold meaningful3; intro n; exact ⟨⟨3, by norm_num⟩, fun h => by rw [h]; exact ENat.natCast_ne_top _⟩, by
  unfold claim3; intro n h; subst h; simp⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro m n h; rw [h]; exact le_top⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intro M _ a; simp⟩

theorem proof6 : obligation6 := ⟨by unfold meaningful6; intros; exact ⟨0, by norm_num⟩, by
  unfold claim6; intro R _ f h; have e : f.order = 0 := (by by_contra h2; exact h (PowerSeries.order_ne_zero_iff_constCoeff_eq_zero.mp h2)); simpa [KSENatOfRealOf] using e⟩
theorem proof7 : obligation7 := ⟨by unfold meaningful7; intros; exact ⟨0, by norm_num⟩, by
  unfold claim7; intro X _ x h; simpa [KSENatOfRealOf] using Order.height_eq_zero.mpr (fun y _ => h y)⟩

theorem proof8 : obligation8 := ⟨by unfold meaningful8; intros; exact ⟨0, by norm_num⟩, by
  unfold claim8; intro X _ x h; simpa [KSENatOfRealOf] using Order.coheight_eq_zero.mpr (fun y _ => h y)⟩
theorem proof9 : obligation9 := ⟨by unfold meaningful9; intros; exact ⟨0, by norm_num⟩, by
  unfold claim9; intro V G v; simp⟩

theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10; intro V G v; exact SimpleGraph.radius_le_eccent⟩
theorem proof11 : obligation11 := ⟨by unfold meaningful11; intros; exact ⟨3, by norm_num⟩, by
  unfold claim11; intro V G; simpa [KSENatOfRealOf] using (SimpleGraph.three_le_egirth (G := G))⟩

theorem proof12 : obligation12 := ⟨True.intro, by
  unfold claim12; intros; exact le_trans le_self_add Polynomial.le_trailingDegree_mul⟩
end GapSortKS3.Proofs
