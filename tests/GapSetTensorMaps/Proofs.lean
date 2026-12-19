import GapSetTensorMaps.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSetTensorMaps.Proofs
open GapSetTensorMaps Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro A
  exact ((CategoryTheory.Limits.Types.binaryProductIsoProd.app A.X)).hom_inv_id_app A.Y⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro A
  exact ((CategoryTheory.Types.tensorProductAdjunction A.X).homEquiv A.Y A.Z).symm_apply_apply A.f⟩

end GapSetTensorMaps.Proofs
