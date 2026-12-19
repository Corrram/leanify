import GapSimplexUpperInterchangeRelation.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSimplexUpperInterchangeRelation.Proofs
open GapSimplexUpperInterchangeRelation Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC S
  exact congrArg S.F.map (CategoryTheory.Quotient.sound _ (@FreeSimplexQuiver.homRel.δ_comp_σ_of_gt S.n S.i S.j S.h))⟩

end GapSimplexUpperInterchangeRelation.Proofs
