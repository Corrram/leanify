import GapUnblockJB1013.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1013.Proofs
open GapUnblockJB1013 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  exact PiTensorProduct.map_tprod (fun i => (z.U i).subtype) _⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  exact PiTensorProduct.tmulEquiv_apply z.R z.V _ _⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro z
  exact PiTensorProduct.tmulEquivDep_symm_apply z.R (fun k => z.W k) z.c⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro z
  exact (PiTensorProduct.tmulEquivDep z.R (fun k => z.W k)).apply_symm_apply _⟩

end GapUnblockJB1013.Proofs
