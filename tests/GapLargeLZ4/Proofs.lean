import GapLargeLZ4.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapLargeLZ4.Proofs
open GapLargeLZ4 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intros; exact le_rfl⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro C _ J K L h; exact le_trans h.2 h.1⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro C _ J K h; exact le_antisymm h.2 h.1⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro C _ J K h; exact h⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro C _ J K h; exact @CategoryTheory.GrothendieckTopology.Subcanonical.of_le _ _ J K h.2 h.1⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intro C _ K hK J h; exact @CategoryTheory.GrothendieckTopology.Subcanonical.of_le _ _ J K h hK⟩

end GapLargeLZ4.Proofs
