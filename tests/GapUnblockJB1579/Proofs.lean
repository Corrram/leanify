import GapUnblockJB1579.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1579.Proofs
open GapUnblockJB1579 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  exact CompareReals.compareEquiv.apply_symm_apply _⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  exact CompareReals.compareEquiv.symm_apply_apply _⟩

end GapUnblockJB1579.Proofs
