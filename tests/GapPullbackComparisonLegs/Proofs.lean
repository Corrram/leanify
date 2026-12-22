import GapPullbackComparisonLegs.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapPullbackComparisonLegs.Proofs
open GapPullbackComparisonLegs Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c S
  exact CategoryTheory.Limits.PullbackCone.IsLimit.lift_fst S.H S.a S.b S.w⟩

end GapPullbackComparisonLegs.Proofs
