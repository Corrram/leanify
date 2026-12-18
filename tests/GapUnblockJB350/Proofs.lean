import GapUnblockJB350.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB350.Proofs
open GapUnblockJB350 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro K _ p
  exact (JBProductBasisOf p).2.2.injective⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro K _ p
  exact (JBTensorBasisOf p).2.2.linearIndependent⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro K _ p
  exact (JBSymmetricBasisOf p).2.2.span_eq⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro K _ p
  exact (JBTensorAlgebraBasisOf p).2.2.injective⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro K _ p
  exact (JBFreeWordsBasisOf p).2.2.linearIndependent⟩

end GapUnblockJB350.Proofs
