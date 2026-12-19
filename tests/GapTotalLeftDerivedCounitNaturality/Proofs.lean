import GapTotalLeftDerivedCounitNaturality.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapTotalLeftDerivedCounitNaturality.Proofs
open GapTotalLeftDerivedCounitNaturality Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC S
  let := S.b
  let := S.d
  let := S.l
  let := S.h
  exact (S.F.totalLeftDerivedCounit S.L S.W).naturality S.g⟩

end GapTotalLeftDerivedCounitNaturality.Proofs
