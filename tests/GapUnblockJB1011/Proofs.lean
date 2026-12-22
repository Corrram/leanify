import GapUnblockJB1011.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1011.Proofs
open GapUnblockJB1011 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  let _ := z.hU
  let _ := z.hV
  exact GradedTensorProduct.tmul_one_mul_one_tmul z.U z.V _ _⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro z
  let _ := z.hU
  let _ := z.hV
  exact (GradedTensorProduct.liftEquiv (C := z.C) z.U z.V).symm_apply_apply _⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro z
  let _ := z.hU
  let _ := z.hV
  exact (GradedTensorProduct.comm z.U z.V).symm_apply_apply _⟩

end GapUnblockJB1011.Proofs
