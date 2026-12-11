import GapCoveredLearning1.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapCoveredLearning1.Proofs
open GapCoveredLearning1

theorem proof0 : obligation0 := ⟨by unfold meaningful0; (intros; exact ne_of_gt (by positivity)), by
  unfold claim0; (intros; solve_by_elim)⟩

end GapCoveredLearning1.Proofs
