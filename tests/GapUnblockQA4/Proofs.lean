import GapUnblockQA4.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockQA4.Proofs
open GapUnblockQA4 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intros; rename_i h; obtain ⟨ρ, e⟩ := h; simp [← e]⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intros; rename_i h; obtain ⟨ρ, e, t⟩ := h; rw [← e]; exact Representation.isTrivial_apply ρ _ _⟩
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intros; rename_i h; exact ⟨Representation.trivial _ _ _, fun _ _ => by rw [h], inferInstance⟩⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro K _ V _ _ _ _ _ h; obtain ⟨_, ρ, _, t⟩ := h; by_contra hn; rw [not_nontrivial_iff_subsingleton] at hn; have : Subsingleton (Submodule K V) := (Submodule.subsingleton_iff K).2 hn
  exact (show False from by
    obtain ⟨a, b, hab⟩ := t.toNontrivial
    exact hab (Subrepresentation.toSubmodule_injective (Subsingleton.elim _ _)))⟩
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intros; rename_i h; obtain ⟨ρ, e, t⟩ := h.2; exact ⟨ρ, e, inferInstance⟩⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intros; rename_i g h k; have := k g; rwa [QArep_apply _ h] at this⟩
theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intros; exact Submodule.zero_mem _⟩
theorem proof7 : obligation7 := ⟨by
  unfold meaningful7; intros; rename_i h _; exact h, by
  unfold claim7; intros; rename_i h k; change QArep _ _ _ _ = _; rwa [QArep_apply _ h]⟩
theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; intros; rename_i h; obtain ⟨ρ, e⟩ := h; exact ⟨ρ, ⊤, e, rfl, by simp⟩⟩
theorem proof9 : obligation9 := ⟨by
  unfold meaningful9; intros; rename_i f _ h; exact ⟨⟨f, h⟩, f, h⟩, by
  unfold claim9; intros; rfl⟩

end GapUnblockQA4.Proofs
