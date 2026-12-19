import GapUnblockJB907.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB907.Proofs
open GapUnblockJB907 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro C _ z
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro C _ z
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro C _ z
  exact z.F.map_id _⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro C _ z
  exact Equiv.bijective _⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro C _ z
  exact Equiv.bijective _⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intro C _ z
  exact TopCat.Presheaf.isSheaf_iff_isSheafOpensLeCover z.F⟩

end GapUnblockJB907.Proofs
