import GapUnblockJB1007.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1007.Proofs
open GapUnblockJB1007 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  exact TensorPower.toTensorAlgebra_tprod _⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  exact TensorAlgebra.equivDirectSum.symm_apply_apply _⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro z
  exact TensorAlgebra.algebraMap_leftInverse _ _⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro z
  exact TensorAlgebra.toExterior_ι _⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro z
  let _ : Module z.Rᵐᵒᵖ z.V := Module.compHom _ ((RingHom.id z.R).fromOpposite mul_comm)
  let _ : IsCentralScalar z.R z.V := ⟨fun _ _ => rfl⟩
  exact TensorAlgebra.toTrivSqZeroExt_ι _⟩

end GapUnblockJB1007.Proofs
