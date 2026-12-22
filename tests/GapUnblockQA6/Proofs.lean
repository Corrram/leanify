import GapUnblockQA6.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockQA6.Proofs
open GapUnblockQA6 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intros; rename_i h; obtain ⟨ρ, σ, φ, e1, e2, rfl, i⟩ := h; rw [← e1, ← e2]; exact i.isIntertwining _ _⟩
theorem proof1 : obligation1 := ⟨by
  unfold meaningful1; intros; rename_i f _ r s; exact ⟨⟨⟨IsLinearMap.mk' _ f, rfl⟩, s, r⟩, ⟨IsLinearMap.mk' _ f, rfl⟩, s, r⟩, by
  unfold claim1; intros; rfl⟩

end GapUnblockQA6.Proofs
