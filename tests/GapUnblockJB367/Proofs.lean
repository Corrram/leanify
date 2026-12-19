import GapUnblockJB367.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB367.Proofs
open GapUnblockJB367 Leanify.Types

attribute [local instance] JBInnerFactorOf.normed JBInnerFactorOf.inner

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro p
  exact TensorProduct.norm_tmul (𝕜 := ℝ) p.2.1 p.2.2⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro p
  exact TensorProduct.norm_mapL_le p.1.2.2 p.2.2.2⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro p
  exact (p.2.2.2.1.tensorProduct p.2.2.2.2).orthonormal.linearIndependent⟩

end GapUnblockJB367.Proofs
