import GapQuotientMorphismDescent.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapQuotientMorphismDescent.Proofs
open GapQuotientMorphismDescent Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c S h
  let := S.pre
  let := S.post
  let _ : CategoryTheory.MorphismProperty.HasQuotient S.W S.R := h
  exact CategoryTheory.MorphismProperty.HasQuotient.iff S.W S.h⟩

end GapQuotientMorphismDescent.Proofs
