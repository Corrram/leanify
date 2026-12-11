import GapCoveredCounting1.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapCoveredCounting1.Proofs
open GapCoveredCounting1

theorem proof0 : obligation0 := ⟨by unfold meaningful0; (intros; simp_all), by
  unfold claim0; (intros; assumption)⟩

end GapCoveredCounting1.Proofs
