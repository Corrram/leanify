import GapUnblockJB797.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB797.Proofs
open GapUnblockJB797 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ _ z
  exact PiTensorProduct.map_tprod _ _⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ _ z
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro E _ _ z
  rfl⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro E _ _ z
  exact PiTensorProduct.piTensorHomMap_tprod_tprod _ _⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro E _ _ z
  exact PiTensorProduct.map₂_tprod_tprod _ _ _⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intro E _ _ z
  exact PiTensorProduct.piTensorHomMap₂_tprod_tprod_tprod _ _ _⟩

end GapUnblockJB797.Proofs
