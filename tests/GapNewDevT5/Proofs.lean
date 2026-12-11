import GapNewDevT5.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapNewDevT5.Proofs
open GapNewDevT5 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intros; rename_i H S x y hy h; subst hy; split; exact Subtype.mem _; rename_i h2; exact (h2 ⟨H, rfl, h⟩).elim⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intros; rename_i I S x y hy h; subst hy; split; exact Subtype.mem _; rename_i h2; exact (h2 ⟨I.toAddSubgroup, rfl, h⟩).elim⟩

end GapNewDevT5.Proofs
