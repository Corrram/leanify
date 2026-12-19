import GapUnblockJB366.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB366.Proofs
open GapUnblockJB366 Leanify.Types

attribute [local instance] JBInnerFactorOf.normed JBInnerFactorOf.inner

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro p
  exact congrArg (fun f => JBWrapInnerOperator f) (ContinuousLinearMap.lTensor_eq_mapL p.2.E p.1.2.2)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro p
  exact congrArg (fun f => JBWrapInnerOperator f) (ContinuousLinearMap.rTensor_eq_mapL p.2.E p.1.2.2)⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro p
  exact (TensorProduct.congrL p.1.2.2 p.2.2.2).bijective⟩

end GapUnblockJB366.Proofs
