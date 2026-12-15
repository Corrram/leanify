import GapUnblockQA7.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockQA7.Proofs
open GapUnblockQA7 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro _ _ y hy; exact ⟨⟨y, hy⟩, trivial, rfl⟩⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intros; rename_i h; obtain ⟨q, _, rfl⟩ := h; exact ⟨q, trivial, rfl⟩⟩
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intros; rename_i h; obtain ⟨q, hq, rfl⟩ := h; exact hq⟩
theorem proof3 : obligation3 := ⟨by
  unfold meaningful3; intros; rename_i h; obtain ⟨q, _, e⟩ := h; exact ⟨q, e⟩, by
  unfold claim3; intros; exact Ideal.zero_mem _⟩
theorem proof4 : obligation4 := ⟨by
  unfold meaningful4; intro _ _ _ _ z hz _ h; exact ⟨h, ⟨z, hz⟩, rfl⟩, by
  unfold claim4; intro _ _ _ _ z hz _ h; obtain ⟨φ, e⟩ := h; exact ⟨φ, ⟨z, hz⟩, e, rfl, Ideal.zero_mem _⟩⟩

end GapUnblockQA7.Proofs
