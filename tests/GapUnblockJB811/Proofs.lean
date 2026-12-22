import GapUnblockJB811.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB811.Proofs
open GapUnblockJB811 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro Y _ z
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro Y _ z
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro Y _ z
  rfl⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro Y _ z
  rfl⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro Y _ z
  rfl⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intro Y _ z
  exact CategoryTheory.Iso.hom_inv_id_app _ _⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intro Y _ z
  rfl⟩

theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intro Y _ z
  rfl⟩

end GapUnblockJB811.Proofs
