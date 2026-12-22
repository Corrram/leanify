import GapUnblockJB1822.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1822.Proofs
open GapUnblockJB1822 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  classical
  let _ := z.hμ
  let _ := z.hν
  change ProbabilityTheory.IsMarkovKernel (ProbabilityTheory.Kernel.piecewise z.hs (ProbabilityTheory.Kernel.const z.X z.μ) (ProbabilityTheory.Kernel.const z.X z.ν))
  infer_instance⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  classical
  simp only [ProbabilityTheory.Kernel.piecewise_apply', z.hx, ↓reduceIte, ProbabilityTheory.Kernel.const_apply]⟩

end GapUnblockJB1822.Proofs
