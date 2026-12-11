import GapCatVY2.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapCatVY2.Proofs
open GapCatVY2 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intros; rename_i X μ; let _ := μ; exact ⟨⟨⟨CategoryTheory.CategoryStruct.comp (CategoryTheory.MonoidalCategory.leftUnitor X).inv (CategoryTheory.MonoidalCategory.whiskerRight CategoryTheory.MonObj.one X), by simp⟩⟩⟩⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intros; rename_i X μ; exact ⟨⟨⟨CategoryTheory.CartesianMonoidalCategory.toUnit X, by cat_disch⟩⟩⟩⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intros; rename_i X μ; let _ := μ; infer_instance⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intros; rename_i X Y Z μ ν ρ f g h; obtain ⟨h₁, h₂⟩ := h; let _ := μ; let _ := ν; let _ := ρ; have := h₁; have := h₂; infer_instance⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intros; rename_i X μ; let _ := μ; exact ⟨⟨⟨CategoryTheory.CategoryStruct.comp (CategoryTheory.MonoidalCategory.leftUnitor X).inv (CategoryTheory.MonoidalCategory.whiskerRight CategoryTheory.AddMonObj.zero X), by simp⟩⟩⟩⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intros; rename_i X μ; let _ := μ; infer_instance⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intros; rename_i X μ; exact ⟨⟨⟨CategoryTheory.CartesianMonoidalCategory.toUnit X, by cat_disch⟩⟩⟩⟩
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intros; rename_i X κ; let _ := κ; exact ⟨⟨⟨CategoryTheory.CategoryStruct.comp (CategoryTheory.MonoidalCategory.whiskerRight CategoryTheory.ComonObj.counit X) (CategoryTheory.MonoidalCategory.leftUnitor X).hom, by simp⟩⟩⟩⟩

theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; intros; rename_i X κ; let _ := κ; infer_instance⟩
theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9; intros; exact CategoryTheory.CartesianMonoidalCategory.toUnit_unique _ _⟩

theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10; intros; rename_i X W κ h; exact h.counit_mem⟩
theorem proof11 : obligation11 := ⟨True.intro, by
  unfold claim11; intros; rename_i X γ; let _ := γ; infer_instance⟩

theorem proof12 : obligation12 := ⟨True.intro, by
  unfold claim12; intros; rename_i X γ; let _ := γ; infer_instance⟩
theorem proof13 : obligation13 := ⟨True.intro, by
  unfold claim13; intros; rfl⟩

end GapCatVY2.Proofs
