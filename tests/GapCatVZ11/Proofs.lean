import GapCatVZ11.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapCatVZ11.Proofs
open GapCatVZ11 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intros; infer_instance⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intros; rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intros; rfl⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intros; rename_i h hh; obtain ⟨h₁, h₂⟩ := hh; have : CategoryTheory.IsIso h.1 := h₁; have : CategoryTheory.IsIso h.2 := h₂; exact ⟨⟨(CategoryTheory.inv h.1, CategoryTheory.inv h.2), by ext <;> simp, by ext <;> simp⟩⟩⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intros; subst_vars; rfl⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intros; subst_vars; rfl⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intros; subst_vars; rfl⟩
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intros; subst_vars; rfl⟩

theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; intros; subst_vars; rfl⟩
theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9; intros; subst_vars; rfl⟩

theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10; intros; subst_vars; rfl⟩
theorem proof11 : obligation11 := ⟨True.intro, by
  unfold claim11; intros; subst_vars; rfl⟩

end GapCatVZ11.Proofs
