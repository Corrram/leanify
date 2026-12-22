import GapUnblockJB393.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB393.Proofs
open GapUnblockJB393 Leanify.Types

open scoped Pointwise
attribute [local instance] JBQExtensionOf.ring JBQExtensionOf.alg

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro R _ p
  exact (JBQScalarLeftOf p).2.2.bijective⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro R _ p
  exact (JBQScalarRightOf p).2.2.bijective⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro R _ p
  exact (TensorProduct.tensorQuotMapSMulEquivTensorQuot p.M p.S p.I).bijective⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro R _ p
  exact (TensorProduct.AlgebraTensorModule.tensorQuotientEquiv (R := R) p.S R p.S (p.I • (⊤ : Submodule R p.M))).bijective⟩

end GapUnblockJB393.Proofs
