import GapShiftedQuotientLiftComparisons.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapShiftedQuotientLiftComparisons.Proofs
open GapShiftedQuotientLiftComparisons Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC S
  let := S.d
  let := S.a
  let := S.b
  let := S.c
  let := S.i
  let := S.j
  exact CategoryTheory.Quotient.LiftCommShift.iso_hom_app S.F S.r S.h S.t S.X⟩

end GapShiftedQuotientLiftComparisons.Proofs
