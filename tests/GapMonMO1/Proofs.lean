import GapMonMO1.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapMonMO1.Proofs
open GapMonMO1 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intros; infer_instance⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intros; rename_i h; obtain ⟨h₁, h₂⟩ := h; infer_instance⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intros; infer_instance⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intros; infer_instance⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intros; exact CategoryTheory.MonoidalCategory.id_tensorHom _ _⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intros; exact CategoryTheory.MonoidalCategory.tensorHom_id _ _⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intros; exact CategoryTheory.MonoidalCategory.tensorHom_comp_tensorHom _ _ _ _ |>.symm⟩
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intros; subst_vars; infer_instance⟩

theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; intros; subst_vars; rfl⟩
theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9; intros; subst_vars; rfl⟩

theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10; intros; exact ⟨⟨_, CategoryTheory.MonoidalCategory.tensorμ_tensorδ _ _ _ _, CategoryTheory.MonoidalCategory.tensorδ_tensorμ _ _ _ _⟩⟩⟩
theorem proof11 : obligation11 := ⟨True.intro, by
  unfold claim11; intros; exact ⟨⟨_, CategoryTheory.MonoidalCategory.tensorδ_tensorμ _ _ _ _, CategoryTheory.MonoidalCategory.tensorμ_tensorδ _ _ _ _⟩⟩⟩

end GapMonMO1.Proofs
