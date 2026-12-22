import GapUnblockJB815.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB815.Proofs
open GapUnblockJB815 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  exact CategoryTheory.Iso.hom_inv_id _⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  exact CategoryTheory.Iso.hom_inv_id _⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro z
  exact CategoryTheory.Iso.hom_inv_id _⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro z
  exact CategoryTheory.Iso.hom_inv_id _⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro z
  rfl⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intro z
  rfl⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intro z
  rfl⟩

theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intro z
  rfl⟩

end GapUnblockJB815.Proofs
