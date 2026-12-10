import GapCatVZ7.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapCatVZ7.Proofs
open GapCatVZ7 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intros; rename_i h; obtain ⟨h1, h2, h3⟩ := h; exact ⟨CategoryTheory.Monad.monadicOfHasPreservesReflectsGSplitCoequalizers (CategoryTheory.Adjunction.ofIsRightAdjoint _)⟩⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intros; rename_i h; obtain ⟨h1, h2, h3⟩ := h; exact ⟨CategoryTheory.Comonad.comonadicOfHasPreservesReflectsFSplitEqualizers (CategoryTheory.Adjunction.ofIsLeftAdjoint _)⟩⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intros; exact ⟨fun _ _ => inferInstance⟩⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intros; exact ⟨fun _ _ => inferInstance⟩⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intros; constructor; intros; infer_instance⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intros; constructor; intros; infer_instance⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intros; constructor; intros; infer_instance⟩
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intros; constructor; intros; infer_instance⟩

theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; intros; constructor; intros; infer_instance⟩
theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9; intros; constructor; intros; infer_instance⟩

theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10; intros; exact CategoryTheory.solutionSetCondition_of_isRightAdjoint _⟩
theorem proof11 : obligation11 := ⟨True.intro, by
  unfold claim11; intros; rename_i h1 G h2; exact ⟨fun {X} _ => by have := h1.preserves (X := X); exact h2.preserves⟩⟩

theorem proof12 : obligation12 := ⟨True.intro, by
  unfold claim12; intros; open ZeroObject in exact ⟨⟨0, CategoryTheory.Limits.isZero_zero _, CategoryTheory.Functor.map_isZero _ (CategoryTheory.Limits.isZero_zero _)⟩⟩⟩
theorem proof13 : obligation13 := ⟨True.intro, by
  unfold claim13; intros; rename_i h; obtain ⟨h1, h2⟩ := h; infer_instance⟩

end GapCatVZ7.Proofs
