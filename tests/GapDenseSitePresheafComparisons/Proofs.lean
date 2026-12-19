import GapDenseSitePresheafComparisons.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapDenseSitePresheafComparisons.Proofs
open GapDenseSitePresheafComparisons Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC S
  let := S.d
  let := S.c
  let := S.l
  let := S.b
  exact Functor.IsCoverDense.sheafHom_restrict_eq S.i.hom⟩

end GapDenseSitePresheafComparisons.Proofs
