import GapCatVY3.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapCatVY3.Proofs
open GapCatVY3 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intros; rfl⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intros; rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intros; rfl⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intros; rename_i X Y γ δ f h; exact h.mono⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intros; rename_i X Y γ δ f h; exact h.mono⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intros; rename_i X β; let _ := β; exact ⟨⟩⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intros; rfl⟩
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intros; rfl⟩

theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; intros; rfl⟩
theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9; intros; rename_i X δ; let _ := δ; show CategoryTheory.IsIso (CategoryTheory.leftAdjointMate (CategoryTheory.CategoryStruct.id X)); rw [CategoryTheory.leftAdjointMate_id]; infer_instance⟩

theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10; intros; rename_i X δ; let _ := δ; show CategoryTheory.IsIso (CategoryTheory.rightAdjointMate (CategoryTheory.CategoryStruct.id X)); rw [CategoryTheory.rightAdjointMate_id]; infer_instance⟩
theorem proof11 : obligation11 := ⟨True.intro, by
  unfold claim11; intros; rename_i X S σ; let _ := σ; infer_instance⟩

theorem proof12 : obligation12 := ⟨True.intro, by
  unfold claim12; intros; rename_i X Y S σ τ f p q h₁ h₂ h₃; subst h₂ h₃; exact h₁.comp_over⟩
end GapCatVY3.Proofs
