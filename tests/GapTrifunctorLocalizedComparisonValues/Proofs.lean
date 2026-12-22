import GapTrifunctorLocalizedComparisonValues.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapTrifunctorLocalizedComparisonValues.Proofs
open GapTrifunctorLocalizedComparisonValues Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC S
  let := S.d
  let := S.e
  let := S.h
  let := S.i
  let := S.j
  let := S.k
  let := S.o
  let := S.p
  let := S.q
  let := S.a
  let := S.b
  let := S.r
  let := S.x
  let := S.y
  exact (Localization.lift₃NatIso S.L S.M S.N S.W S.V S.U S.F S.G S.A S.B S.α).hom_inv_id⟩

end GapTrifunctorLocalizedComparisonValues.Proofs
