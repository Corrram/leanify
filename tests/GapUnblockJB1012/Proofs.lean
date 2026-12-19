import GapUnblockJB1012.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1012.Proofs
open GapUnblockJB1012 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  exact congrArg z.w (PiTensorProduct.subsingletonEquiv_apply_tprod () (fun _ : Unit => z.x))⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  exact PiTensorProduct.isEmptyEquiv_apply_tprod _ _⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro z
  exact PiTensorProduct.subsingletonEquiv_symm_apply' _ _⟩

end GapUnblockJB1012.Proofs
