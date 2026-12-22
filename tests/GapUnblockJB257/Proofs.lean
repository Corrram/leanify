import GapUnblockJB257.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB257.Proofs
open GapUnblockJB257 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; rintro ⟨A, f⟩
  exact congrArg (Sigma.mk A) ((Equiv.trueArrowEquiv A).symm_apply_apply f)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; rintro ⟨A, f⟩
  refine Sigma.ext rfl (heq_of_eq ?_)
  exact Subsingleton.elim _ _⟩

end GapUnblockJB257.Proofs
