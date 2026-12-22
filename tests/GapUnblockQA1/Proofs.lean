import GapUnblockQA1.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockQA1.Proofs
open GapUnblockQA1 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intros; rename_i h; exact subset_affineSpan _ _ h⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intros; rename_i h; exact subset_affineSpan _ _ h⟩
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intros; rename_i h t; obtain ⟨K, rfl⟩ := h; simp⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intros; exact Submodule.zero_mem _⟩
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intros; exact Submodule.zero_mem _⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intros; rename_i h; obtain ⟨K, rfl⟩ := h; exact ⟨K, K, rfl, rfl, AffineSubspace.Parallel.refl K⟩⟩
theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intros; rename_i h; obtain ⟨K, rfl⟩ := h; exact ⟨K, K, rfl, rfl, AffineSubspace.Parallel.refl K⟩⟩
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intros; exact AffineSubspace.self_mem_mk' _ _⟩
theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; intros; exact AffineSubspace.self_mem_mk' _ _⟩
theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9; intros; rename_i h; obtain ⟨g, rfl⟩ := h; exact g.toLinearEquiv.bijective⟩

end GapUnblockQA1.Proofs
