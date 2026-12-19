import GapStandardComparisonTrichotomy.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapStandardComparisonTrichotomy.Proofs
open GapStandardComparisonTrichotomy Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C S
  let := LinearOrder.ofStd C S.t
  exact lt_trichotomy S.x S.y⟩

end GapStandardComparisonTrichotomy.Proofs
