import GapUnblockQA14.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockQA14.Proofs
open GapUnblockQA14 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intros; assumption⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intros; exact FractionalIdeal.mem_spanSingleton_self _ _⟩
theorem proof2 : obligation2 := ⟨by
  unfold meaningful2; intros; rename_i h; exact h, by
  unfold claim2; intros; exact Ideal.zero_mem _⟩
theorem proof3 : obligation3 := ⟨by
  unfold meaningful3; intros; rename_i h; exact h, by
  unfold claim3; intros; exact nonZeroDivisors.coe_ne_zero _⟩
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intros; simp⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intros; assumption⟩
theorem proof6 : obligation6 := ⟨by
  unfold meaningful6; intros; rename_i h k; rw [h, k], by
  unfold claim6; intros; rename_i h k; rw [h, k, QAop_mk, map_add]⟩

end GapUnblockQA14.Proofs
