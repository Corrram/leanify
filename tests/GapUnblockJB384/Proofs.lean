import GapUnblockJB384.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB384.Proofs
open GapUnblockJB384 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro K _ p
  classical
  exact congrArg (Sigma.mk (ModuleCat.of K (TensorProduct K p.X p.Y))) (TensorProduct.finsuppLeft_apply_tmul_apply (R := K) (S := K) p.f (p.g p.j) p.i)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro K _ p
  classical
  exact congrArg (Sigma.mk (ModuleCat.of K (TensorProduct K p.X p.Y))) (TensorProduct.finsuppRight_apply_tmul_apply (R := K) (S := K) (p.f p.i) p.g p.j)⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro K _ p
  classical
  exact congrArg (Sigma.mk (ModuleCat.of K (TensorProduct K p.X p.Y))) (finsuppTensorFinsupp_apply K K p.X p.Y p.I p.J p.f p.g p.i p.j)⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro K _ p
  exact finsuppTensorFinsupp'_apply_apply K p.I p.J p.a p.b p.i p.j⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro K _ p
  rw [JBFsProductEntryOf, finsuppTensorFinsupp'_apply_apply, mul_eq_zero]⟩

end GapUnblockJB384.Proofs
