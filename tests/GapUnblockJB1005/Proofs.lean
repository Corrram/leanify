import GapUnblockJB1005.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1005.Proofs
open GapUnblockJB1005 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  exact (ExteriorAlgebra.algebraMapInv (M := z.V)).commutes z.r⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  exact (ExteriorAlgebra.invertibleAlgebraMapEquiv z.V z.r).apply_symm_apply _⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro z
  exact ExteriorAlgebra.ι_leftInverse _⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro z
  let _ : Module z.Rᵐᵒᵖ z.V := Module.compHom _ ((RingHom.id z.R).fromOpposite mul_comm)
  let _ : IsCentralScalar z.R z.V := ⟨fun _ _ => rfl⟩
  exact ExteriorAlgebra.toTrivSqZeroExt_ι _⟩

end GapUnblockJB1005.Proofs
