import GapUnblockJB360.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB360.Proofs
open GapUnblockJB360 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro K _ p
  exact (JBTensorProductDualIsoOf p).2.2.bijective⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro K _ p
  let := p.2.1
  let := p.2.2
  change Function.Bijective (TensorProduct.dualDistrib K p.1.1 p.1.2)
  rw [← TensorProduct.toLinearMap_dualDistribEquiv]
  exact (TensorProduct.dualDistribEquiv K p.1.1 p.1.2).bijective⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro K _ p
  let := p.2.1
  let := p.2.2
  exact congrArg (fun f => JBPackageLinear f) (TensorProduct.toLinearMap_dualDistribEquiv (R := K) (M := p.1.1) (N := p.1.2))⟩

end GapUnblockJB360.Proofs
