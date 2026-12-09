import GapCatOZ1.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapCatOZ1.Proofs
open GapCatOZ1 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intros; exact ⟨fun _ _ _ _ => ⟨fun _ _ => inferInstance⟩⟩⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intros; exact ⟨fun _ _ _ _ => ⟨fun _ _ => inferInstance⟩⟩⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intros; exact ⟨fun _ _ _ _ => inferInstance⟩⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intros; exact ⟨fun _ _ _ _ => inferInstance⟩⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intros; infer_instance⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intros; exact ⟨fun h hg => CategoryTheory.MorphismProperty.of_isPushout h hg⟩⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intros; exact ⟨fun _ _ => inferInstance⟩⟩
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intros; exact ⟨fun _ _ => inferInstance⟩⟩

theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; intros; exact ⟨fun _ _ => inferInstance⟩⟩
theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9; intros; exact ⟨fun _ _ => inferInstance⟩⟩

theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10; intros; exact CategoryTheory.MorphismProperty.IsStableUnderColimitsOfShape.isomorphisms _ _⟩
theorem proof11 : obligation11 := ⟨True.intro, by
  unfold claim11; intros; assumption⟩

theorem proof12 : obligation12 := ⟨True.intro, by
  unfold claim12; intros; rename_i h; exact ⟨fun J _ => h.isStableUnderCoproductsOfShape J⟩⟩
theorem proof13 : obligation13 := ⟨True.intro, by
  unfold claim13; intros; exact ⟨fun J => CategoryTheory.MorphismProperty.IsStableUnderColimitsOfShape.isomorphisms _ _⟩⟩

theorem proof14 : obligation14 := ⟨True.intro, by
  unfold claim14; intros; assumption⟩
theorem proof15 : obligation15 := ⟨True.intro, by
  unfold claim15; intros; exact ⟨fun J _ => CategoryTheory.MorphismProperty.IsStableUnderColimitsOfShape.isomorphisms _ _⟩⟩

theorem proof16 : obligation16 := ⟨True.intro, by
  unfold claim16; intros; infer_instance⟩
theorem proof17 : obligation17 := ⟨True.intro, by
  unfold claim17; intros; rename_i h; exact CategoryTheory.MorphismProperty.le_pushouts _ _ h⟩

end GapCatOZ1.Proofs
