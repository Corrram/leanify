import GapUnblockJB385.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB385.Proofs
open GapUnblockJB385 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro K _ p
  classical
  exact congrArg (Sigma.mk p.V) (TensorProduct.finsuppScalarLeft_apply_tmul_apply p.a (p.v p.j) p.i)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro K _ p
  classical
  exact congrArg (Sigma.mk p.V) (TensorProduct.finsuppScalarRight_apply_tmul_apply (S := K) (p.v p.j) p.a p.i)⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro K _ p
  classical
  exact congrArg (Sigma.mk p.V) (finsuppTensorFinsuppLid_apply_apply K p.V p.I p.J p.a p.v p.i p.j)⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro K _ p
  classical
  exact congrArg (Sigma.mk p.V) (finsuppTensorFinsuppRid_apply_apply K p.V p.J p.I p.v p.a p.j p.i)⟩

end GapUnblockJB385.Proofs
