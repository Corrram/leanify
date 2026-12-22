import GapUnblockJB380.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB380.Proofs
open GapUnblockJB380 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro p
  infer_instance⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro p
  infer_instance⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro p
  let := p.1.hj
  let := p.1.hm
  exact congrArg (fun (k : ProbabilityTheory.Kernel p.1.A (p.1.B × ℝ)) => (⟨p.1.A,MeasCat.of (p.1.B × ℝ),k⟩ : JBKernelArrowOf)) (ProbabilityTheory.compProd_toKernel p.2.2)⟩

end GapUnblockJB380.Proofs
