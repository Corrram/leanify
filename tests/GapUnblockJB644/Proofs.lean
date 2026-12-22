import GapUnblockJB644.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB644.Proofs
open GapUnblockJB644 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  let _ := z.cg
  let _ := z.finite
  exact ProbabilityTheory.Kernel.setIntegral_density z.dom z.a z.hs z.ht⟩

end GapUnblockJB644.Proofs
