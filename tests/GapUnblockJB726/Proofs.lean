import GapUnblockJB726.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB726.Proofs
open GapUnblockJB726 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X _ z
  let _ := z.prob
  let _ := z.markov
  exact z.h.ae_forall_integrable_exp_mul⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro X _ z
  exact ProbabilityTheory.mgf_zero'⟩

end GapUnblockJB726.Proofs
