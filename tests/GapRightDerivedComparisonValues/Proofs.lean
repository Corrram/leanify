import GapRightDerivedComparisonValues.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapRightDerivedComparisonValues.Proofs
open GapRightDerivedComparisonValues Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c S
  let := S.b
  let := S.d
  let := S.l
  let := S.r
  let := S.t
  exact Functor.rightDerivedNatTrans_app S.R S.T S.u S.v S.W S.i.hom S.X⟩

end GapRightDerivedComparisonValues.Proofs
