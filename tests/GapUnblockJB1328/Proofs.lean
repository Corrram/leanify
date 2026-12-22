import GapUnblockJB1328.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1328.Proofs
open GapUnblockJB1328 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ _ z
  exact SymmetricAlgebra.lift_ι_apply z.f z.x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ _ z
  exact TensorAlgebra.SymRel.mul_comm z.x z.y⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro E _ _ z
  let _ := z.ac
  let _ := z.al
  exact SymmetricAlgebra.lift_ι_apply z.u z.x⟩

end GapUnblockJB1328.Proofs
