import GapCatVZ3.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapCatVZ3.Proofs
open GapCatVZ3 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intros; infer_instance⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intros; assumption⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intros; assumption⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intros; rename_i h; obtain ⟨X, -, hX⟩ := h.exists_zero; exact ⟨X, hX⟩⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intros; infer_instance⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intros; infer_instance⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intros; assumption⟩
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intros; rename_i h; exact h.isSeparating⟩

theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; intros; rename_i h; exact h.isSeparating⟩
theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9; intros; rename_i h; exact h.isCoseparating⟩

theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10; intros; rename_i h; exact CategoryTheory.ObjectProperty.le_retractClosure _ _ h⟩
theorem proof11 : obligation11 := ⟨True.intro, by
  unfold claim11; intros; infer_instance⟩

theorem proof12 : obligation12 := ⟨True.intro, by
  unfold claim12; intros; rename_i h; exact ⟨inferInstance, CategoryTheory.ObjectProperty.isomorphisms_le_isoModSerre _ _ h⟩⟩
theorem proof13 : obligation13 := ⟨True.intro, by
  unfold claim13; intros; exact ⟨inferInstance, CategoryTheory.ObjectProperty.monoModSerre_of_mono _ _⟩⟩

theorem proof14 : obligation14 := ⟨True.intro, by
  unfold claim14; intros; exact ⟨inferInstance, CategoryTheory.ObjectProperty.epiModSerre_of_epi _ _⟩⟩
theorem proof15 : obligation15 := ⟨True.intro, by
  unfold claim15; intros; assumption⟩

theorem proof16 : obligation16 := ⟨True.intro, by
  unfold claim16; intros; rename_i h; exact CategoryTheory.ObjectProperty.isLocal_of_isIso _ _⟩
theorem proof17 : obligation17 := ⟨True.intro, by
  unfold claim17; intros; rename_i h; exact CategoryTheory.ObjectProperty.isColocal_of_isIso _ _⟩

end GapCatVZ3.Proofs
