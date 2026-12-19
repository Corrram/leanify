import GapUnblockJB1016.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1016.Proofs
open GapUnblockJB1016 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  exact congrArg z.w (ExteriorAlgebra.prodEquivTensor_symm_tmul _ _ _ _ _)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  exact ExteriorAlgebra.prodEquivTensorForward_ι_apply _ _ _ _⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro z
  exact ExteriorAlgebra.prodEquivTensorInverse_ι_tmul_one _ _ _ _⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro z
  exact ExteriorAlgebra.prodEquivTensorInverse_one_tmul_ι _ _ _ _⟩

end GapUnblockJB1016.Proofs
