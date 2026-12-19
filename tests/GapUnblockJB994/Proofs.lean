import GapUnblockJB994.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB994.Proofs
open GapUnblockJB994 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  exact congrArg z.w (CliffordAlgebra.changeForm_ι z.h z.x)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  exact CliffordAlgebra.changeForm_ι_mul_ι z.h _ _⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro z
  exact (CliffordAlgebra.changeFormEquiv z.h).symm_apply_apply _⟩

end GapUnblockJB994.Proofs
