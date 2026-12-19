import GapHypercoverMatchingLifts.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapHypercoverMatchingLifts.Proofs
open GapHypercoverMatchingLifts Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c S
  let := S.d
  exact GrothendieckTopology.OneHypercoverFamily.IsSheafIff.fac' S.h S.b S.l S.F S.i⟩

end GapHypercoverMatchingLifts.Proofs
