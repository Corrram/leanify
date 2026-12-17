import GapUnblockJB81.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB81.Proofs
open GapUnblockJB81 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X _ μ
  change JBConjugateMeasureOf (JBConjugateMeasureOf μ) = μ
  simp only [JBConjugateMeasureOf, MeasureTheory.SignedMeasure.re_toComplexMeasure, MeasureTheory.SignedMeasure.im_toComplexMeasure, neg_neg]
  rfl⟩

end GapUnblockJB81.Proofs
