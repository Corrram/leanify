import GapUnblockJB1009.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1009.Proofs
open GapUnblockJB1009 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  exact z.e.toLinearEquiv.symm_apply_apply _⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  exact LinearMap.BilinForm.Isometry.id_comp _⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro z
  rfl⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro z
  exact z.e.toLinearEquiv.symm_apply_apply _⟩

end GapUnblockJB1009.Proofs
