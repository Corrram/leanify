import GapCoveredFunctionalequations1.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapCoveredFunctionalequations1.Proofs
open GapCoveredFunctionalequations1

theorem proof0 : obligation0 := ⟨by trivial, by
  unfold claim0; (intros; solve_by_elim)⟩

end GapCoveredFunctionalequations1.Proofs
