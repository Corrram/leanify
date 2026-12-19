import GapLocalizerDerivedComparisons.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapLocalizerDerivedComparisons.Proofs
open GapLocalizerDerivedComparisons Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c S
  let := S.l
  let := S.r
  let := S.der
  exact S.φ.leftDerivedFunctorComparison_fac_app S.L S.M S.F S.G S.α S.H S.β S.X⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C c S
  let := S.l
  let := S.r
  let := S.der
  exact S.φ.rightDerivedFunctorComparison_fac_app S.L S.M S.F S.G S.α S.H S.β S.X⟩

end GapLocalizerDerivedComparisons.Proofs
