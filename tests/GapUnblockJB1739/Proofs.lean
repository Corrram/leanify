import GapUnblockJB1739.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1739.Proofs
open GapUnblockJB1739 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ _ z
  exact PiTensorProduct.Eqv.of_add_scalar _ _ _⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ _ z
  exact PiTensorProduct.piTensorHomMapFun₂_smul _ _⟩

end GapUnblockJB1739.Proofs
