import GapCatVY1.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapCatVY1.Proofs
open GapCatVY1 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intros; subst_vars; rfl⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intros; subst_vars; rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intros; subst_vars; rfl⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intros; subst_vars; rfl⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intros; subst_vars; rfl⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intros; rename_i α β _ _ h; obtain ⟨h₁, h₂⟩ := h; have e1 := (CategoryTheory.NatTrans.isIso_iff_isIso_app α).mp h₁; have e2 := (CategoryTheory.NatTrans.isIso_iff_isIso_app β).mp h₂; have e : ∀ Z, CategoryTheory.IsIso ((CategoryTheory.NatTrans.prod α β).app Z) := fun Z => (CategoryTheory.isIso_prod_iff _ _).mpr ⟨e1 _, e2 _⟩; rw [CategoryTheory.NatTrans.isIso_iff_isIso_app]; intro Y; dsimp; infer_instance⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intros; rename_i K X h; exact @CategoryTheory.Limits.PreservesLimitsOfShape.preservesLimit _ _ _ _ _ _ _ h K⟩
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intros; assumption⟩

end GapCatVY1.Proofs
