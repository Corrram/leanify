import GapUnblockJB343.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB343.Proofs
open GapUnblockJB343 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro f
  ext x
  change f (- -x) = f x
  rw [neg_neg]⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro f
  ext x
  change f (x - -1 - 1) = f x
  rw [sub_neg_eq_add, add_sub_cancel_right]⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro f
  rfl⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro f
  rfl⟩

end GapUnblockJB343.Proofs
