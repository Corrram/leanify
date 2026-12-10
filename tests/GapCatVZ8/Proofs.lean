import GapCatVZ8.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapCatVZ8.Proofs
open GapCatVZ8 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intros; rename_i h; obtain ⟨h1, h2⟩ := h; infer_instance⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intros; rename_i h; obtain ⟨h1, h2⟩ := h; infer_instance⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intros; rename_i h; obtain ⟨h1, h2⟩ := h; infer_instance⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intros; rename_i h; exact h.1⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intros; show (CategoryTheory.MorphismProperty.injective _).IsMultiplicative; infer_instance⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intros; show (CategoryTheory.MorphismProperty.surjective _).IsMultiplicative; infer_instance⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intros; show (CategoryTheory.MorphismProperty.bijective _).IsMultiplicative; infer_instance⟩
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intros; rename_i h; exact CategoryTheory.ConcreteCategory.mono_of_injective _ h⟩

theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; intros; rename_i h; exact CategoryTheory.ConcreteCategory.epi_of_surjective _ h⟩
theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9; intros; assumption⟩

theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10; intros; show (CategoryTheory.MorphismProperty.isomorphisms _).IsStableUnderTransfiniteCompositionOfShape Nat; infer_instance⟩
end GapCatVZ8.Proofs
