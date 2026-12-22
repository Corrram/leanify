import GapUnblockJB459.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB459.Proofs
open GapUnblockJB459 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro p
  let _ := p.ck
  let _ := p.fk
  let _ := p.fe
  exact congrArg (fun k : ProbabilityTheory.Kernel p.A p.X => JBKernelBundleOf.mk p.A p.X k) (ProbabilityTheory.Kernel.rnDeriv_add_singularPart p.k p.η)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro p
  let _ := p.ck
  let _ := p.fk
  let _ := p.fe
  exact congrArg (fun k : ProbabilityTheory.Kernel p.A p.X => JBKernelBundleOf.mk p.A p.X k) (ProbabilityTheory.Kernel.withDensity_rnDerivAux p.k p.η)⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro p
  let _ := p.ck
  exact ProbabilityTheory.Kernel.measurable_rnDeriv p.k p.η⟩

end GapUnblockJB459.Proofs
