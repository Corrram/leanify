import GapMonMO2.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapMonMO2.Proofs
open GapMonMO2 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intros; rename_i h; exact CategoryTheory.MonoidalClosed.curry_injective h⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intros; exact CategoryTheory.MonoidalClosed.uncurry_curry _⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intros; exact CategoryTheory.MonoidalClosed.uncurry'_curry' _⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intros; simp [CategoryTheory.MonoidalClosed.id, CategoryTheory.MonoidalClosed.curry']⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intros; rfl⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intros; infer_instance⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intros; subst_vars; rfl⟩
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intros; exact (CategoryTheory.MonoidalClosed.ihomCurryIso _ _ _).isIso_hom⟩

theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; intros; exact (CategoryTheory.MonoidalClosed.ihomCurryIso _ _ _).isIso_inv⟩
theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9; intros; subst_vars; show CategoryTheory.IsIso (CategoryTheory.CartesianMonoidalCategory.prodComparison (CategoryTheory.Functor.id _) _ _); rw [CategoryTheory.CartesianMonoidalCategory.prodComparison_id]; exact CategoryTheory.IsIso.id _⟩

theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10; intros; subst_vars; exact ⟨⟨CategoryTheory.CartesianMonoidalCategory.toUnit _, CategoryTheory.CartesianMonoidalCategory.toUnit_unique _ _, CategoryTheory.CartesianMonoidalCategory.toUnit_unique _ _⟩⟩⟩
end GapMonMO2.Proofs
