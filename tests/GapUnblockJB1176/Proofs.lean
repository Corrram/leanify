import GapUnblockJB1176.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1176.Proofs
open GapUnblockJB1176 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ _ z
  let _ := z.m
  let _ := z.op
  exact ProbabilityTheory.uncenteredCovarianceBilinDual_apply z.h z.f z.g⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ _ z
  let _ := z.m
  let _ := z.op
  exact ProbabilityTheory.norm_uncenteredCovarianceBilinDual_le z.f z.g⟩

end GapUnblockJB1176.Proofs
