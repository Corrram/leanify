import GapUnblockQA11.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockQA11.Proofs
open GapUnblockQA11 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intros; exact mul_inv_rev _ _⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intros; rename_i h; rw [h]; exact FreeGroup.lift_apply_of⟩
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intros; rename_i h; rw [h]; exact FreeGroup.map.of⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intros; simp⟩
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intros; rename_i h; rw [h]; exact FreeGroup.prod.of⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intros; rename_i h; refine congrArg (Sigma.mk _) ?_; have e : PresentedGroup.mk _ _ = 1 := (QuotientGroup.eq_one_iff _).2 (Subgroup.subset_normalClosure h)
  rw [map_mul, e, mul_one]⟩

end GapUnblockQA11.Proofs
