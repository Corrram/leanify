import GapUnblockJB825.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB825.Proofs
open GapUnblockJB825 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  exact CategoryTheory.Iso.hom_inv_id _⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro z
  rfl⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro z
  exact CategoryTheory.Iso.hom_inv_id_app _ _⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro z
  exact CategoryTheory.Iso.hom_inv_id_app _ _⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intro z
  exact (TopCat.Presheaf.pullbackPushforwardAdjunction (Type 0) z.f).left_triangle_components _⟩

end GapUnblockJB825.Proofs
