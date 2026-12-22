import GapUnblockJB256.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB256.Proofs
open GapUnblockJB256 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro A
  exact Equiv.equivEmptyEquiv A.A (JBEmptyTargetOf A).2⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; rintro ⟨A, f⟩
  refine Sigma.ext rfl (heq_of_eq ?_)
  exact Subsingleton.elim _ _⟩

end GapUnblockJB256.Proofs
