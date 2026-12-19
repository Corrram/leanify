import GapUnblockJB1006.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1006.Proofs
open GapUnblockJB1006 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  exact congrArg z.w (TensorAlgebra.ι_leftInverse _)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  exact TensorAlgebra.Rel.add⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro z
  exact TensorAlgebra.Rel.smul⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro z
  exact FreeAlgebra.toTensor_ι _⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro z
  exact TensorAlgebra.equivFreeAlgebra_ι_apply _ _⟩

end GapUnblockJB1006.Proofs
