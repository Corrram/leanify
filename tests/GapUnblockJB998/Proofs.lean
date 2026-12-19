import GapUnblockJB998.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB998.Proofs
open GapUnblockJB998 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  exact congrArg z.w ((CliffordAlgebra.prodEquiv z.Q z.P).symm_apply_apply _)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  exact CliffordAlgebra.ofProd_ι_mk _ _ _ _⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro z
  exact CliffordAlgebra.toProd_ι_tmul_one _ _ _⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro z
  exact CliffordAlgebra.toProd_one_tmul_ι _ _ _⟩

end GapUnblockJB998.Proofs
