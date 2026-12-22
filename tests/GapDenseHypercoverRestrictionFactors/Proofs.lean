import GapDenseHypercoverRestrictionFactors.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapDenseHypercoverRestrictionFactors.Proofs
open GapDenseHypercoverRestrictionFactors Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC S
  let := S.d
  let := S.e
  let := S.h
  let := S.l
  exact Functor.OneHypercoverDenseData.essSurj.restriction_map S.a S.G S.f S.g S.u.q S.u.fac⟩

end GapDenseHypercoverRestrictionFactors.Proofs
