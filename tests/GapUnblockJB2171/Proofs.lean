import GapUnblockJB2171.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB2171.Proofs
open GapUnblockJB2171 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ z
  exact map_mul (@Valued.v ℚ _ NNReal _ (@Valued.mk ℚ _ NNReal _ z.v.toUniformSpace z.v.toIsUniformAddGroup (@Valued.v ℚ _ NNReal _ z.v) (@Valued.is_topological_valuation ℚ _ NNReal _ z.v))) z.a z.b⟩

end GapUnblockJB2171.Proofs
