import GapUnblockJB551.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB551.Proofs
open GapUnblockJB551 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ _ p
  classical
  exact TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply p.B p.x p.y p.i⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ _ p
  classical
  exact TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply p.B p.x p.y p.i⟩

end GapUnblockJB551.Proofs
