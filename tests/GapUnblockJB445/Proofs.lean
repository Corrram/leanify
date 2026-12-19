import GapUnblockJB445.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB445.Proofs
open GapUnblockJB445 Leanify.Types

attribute [local instance] JBRealCodedKernelOf.std JBRealCodedKernelOf.ne
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro p
  let := p.gen
  let := p.std
  let := p.ne
  let := p.fin
  exact inferInstanceAs (ProbabilityTheory.IsMarkovKernel p.κ.condKernel)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro p
  let := p.gen
  let := p.std
  let := p.ne
  let := p.fin
  exact ProbabilityTheory.Kernel.disintegrate p.κ p.κ.condKernel⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro p
  let := p.property
  let := p.val.std
  let := p.val.ne
  let := p.val.fin
  exact ProbabilityTheory.Kernel.disintegrate p.val.κ p.val.κ.condKernelBorel⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro p
  let := p.gen
  let := p.fin
  exact ProbabilityTheory.Kernel.compProd_fst_condKernelReal p.κ⟩

end GapUnblockJB445.Proofs
