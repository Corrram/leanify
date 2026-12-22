import GapUnblockQA13.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockQA13.Proofs
open GapUnblockQA13 Leanify.Types

theorem proof0 : obligation0 := ⟨by
  unfold meaningful0; intros; rename_i h _ _ _; exact ⟨h, fun _ => ⟨rfl, h⟩⟩, by
  unfold claim0; intros; rename_i q hq x y _ hy; obtain ⟨Q, rfl⟩ := hq; rw [hy]; simp [QAqf_coe]⟩
theorem proof1 : obligation1 := ⟨by
  unfold meaningful1; intros; rename_i h _; exact ⟨h, h⟩, by
  unfold claim1; intros; simp⟩
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro _ _ _ _ _ _ _ x _; simp only [CliffordAlgebra.involute_involute]; rfl⟩
theorem proof3 : obligation3 := ⟨by
  unfold meaningful3; intros; rename_i h _ _; exact ⟨h, fun _ => h⟩, by
  unfold claim3; intros; rename_i h; obtain ⟨y, hy, rfl⟩ := h; exact ⟨y, hy.1, rfl⟩⟩
theorem proof4 : obligation4 := ⟨by
  unfold meaningful4; intros; rename_i h _ _; exact ⟨h, fun _ => h⟩, by
  unfold claim4; intros; rename_i h; obtain ⟨y, hy, rfl⟩ := h; rfl⟩
theorem proof5 : obligation5 := ⟨by
  unfold meaningful5; intros; rename_i h _ _; exact ⟨h, fun _ => h⟩, by
  unfold claim5; intros; rename_i h; obtain ⟨y, hy, rfl⟩ := h; rfl⟩
theorem proof6 : obligation6 := ⟨by
  unfold meaningful6; intros; rename_i h _ _; exact ⟨⟨⟨1, by norm_num⟩, h⟩, fun _ => h⟩, by
  unfold claim6; intros; rename_i h; obtain ⟨y, hy, rfl⟩ := h; rfl⟩
theorem proof7 : obligation7 := ⟨by
  unfold meaningful7; intros; rename_i h _ _; exact ⟨h, h⟩, by
  unfold claim7; intros; rfl⟩
theorem proof8 : obligation8 := ⟨by
  unfold meaningful8; intros; rename_i h _ _; exact ⟨h, h⟩, by
  unfold claim8; intros; rfl⟩

end GapUnblockQA13.Proofs
