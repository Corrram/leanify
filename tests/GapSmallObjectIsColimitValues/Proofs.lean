import GapSmallObjectIsColimitValues.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSmallObjectIsColimitValues.Proofs
open GapSmallObjectIsColimitValues Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC S
  let := S.l
  let := S.b
  let := S.s
  let := S.w
  let := S.h
  exact (SmallObject.SuccStruct.Iteration.isColimit S.T S.i S.hi S.hij).desc_self⟩

end GapSmallObjectIsColimitValues.Proofs
