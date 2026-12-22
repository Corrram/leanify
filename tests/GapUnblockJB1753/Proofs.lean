import GapUnblockJB1753.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1753.Proofs
open GapUnblockJB1753 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  have h := (OrderedFinpartition.extendEquiv z.n).apply_symm_apply z.A
  have he : (OrderedFinpartition.extendEquiv z.n).symm z.A = ⟨z.A.eraseLeft z.hA, none⟩ := by
    dsimp only [OrderedFinpartition.extendEquiv, Equiv.coe_fn_symm_mk]
    erw [dite_eq_left z.hA]
  rw [he] at h
  exact h⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  have h := (OrderedFinpartition.extendEquiv z.n).apply_symm_apply z.B
  have he : (OrderedFinpartition.extendEquiv z.n).symm z.B = ⟨z.B.eraseMiddle z.hB, some (z.B.index 0)⟩ := by
    dsimp only [OrderedFinpartition.extendEquiv, Equiv.coe_fn_symm_mk]
    erw [dite_eq_right z.hB]
  rw [he] at h
  exact h⟩

end GapUnblockJB1753.Proofs
