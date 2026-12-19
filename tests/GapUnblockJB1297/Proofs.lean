import GapUnblockJB1297.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1297.Proofs
open GapUnblockJB1297 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ _ z
  let _ := z.ag
  let _ := z.mo
  exact TensorProduct.directLimitRight_tmul_of z.f E z.y z.x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ _ z
  let _ := z.ag
  let _ := z.mo
  exact (TensorProduct.directLimitRight z.f E).symm_apply_apply _⟩

end GapUnblockJB1297.Proofs
