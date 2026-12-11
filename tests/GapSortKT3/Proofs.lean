import GapSortKT3.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSortKT3.Proofs
open GapSortKT3 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intros; rfl⟩
theorem proof1 : obligation1 := ⟨by unfold meaningful1; intro X _ μ A x; refine ⟨le_rfl, fun h1 h2 => ?_⟩; have a : μ A ≠ 0 := (by simp at h1; exact h1.ne'); have b : μ A ≠ ⊤ := h2.ne; exact ⟨⟨a, b⟩, a, b⟩, by
  unfold claim1; intros; exact le_rfl⟩
theorem proof2 : obligation2 := ⟨by unfold meaningful2; intro m g x h; exact ⟨h, h⟩, by
  unfold claim2; intros; exact le_rfl⟩
theorem proof3 : obligation3 := ⟨by unfold meaningful3; intro a r x h; exact ⟨⟨h.2, h.1⟩, h.2, h.1⟩, by
  unfold claim3; intros; exact le_rfl⟩
theorem proof4 : obligation4 := ⟨by unfold meaningful4; intro a c x h; exact ⟨⟨h.2, h.1⟩, h.2, h.1⟩, by
  unfold claim4; intros; exact le_rfl⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intros; exact le_rfl⟩
theorem proof6 : obligation6 := ⟨by unfold meaningful6; intros; norm_num, by
  unfold claim6; intro X _ A; exact Metric.externalCoveringNumber_le_coveringNumber _ A⟩
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intros; assumption⟩
theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; intros; rfl⟩
theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9; intros; exact le_rfl⟩
theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10; intros; exact le_rfl⟩
theorem proof11 : obligation11 := ⟨True.intro, by
  unfold claim11; intros; assumption⟩

end GapSortKT3.Proofs
