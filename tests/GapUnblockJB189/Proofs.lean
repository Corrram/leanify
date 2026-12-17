import GapUnblockJB189.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB189.Proofs
open GapUnblockJB189 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro x
  exact CompareReals.compareEquiv.symm_apply_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro q
  exact add_neg_cancel q⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro X x
  exact isOpen_discrete _⟩

end GapUnblockJB189.Proofs
