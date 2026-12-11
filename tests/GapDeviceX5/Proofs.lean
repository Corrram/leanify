import GapDeviceX5.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapDeviceX5.Proofs
open GapDeviceX5 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intros; rename_i f hf a ha; subst ha; exact OrderHom.map_lfp ⟨f, hf⟩⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intros; rename_i f hf a ha; subst ha; exact OrderHom.map_gfp ⟨f, hf⟩⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intros; rename_i h; obtain ⟨ψ, rfl, h⟩ := h; exact ⟨ψ, rfl, RingHom.IsStandardSmoothOfRelativeDimension.isStandardSmooth _ ψ h⟩⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intros; rename_i h x; obtain ⟨ψ, rfl, h⟩ := h; exact h x⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intros; rename_i h; obtain ⟨ψ, φ, rfl, rfl, h⟩ := h; exact ⟨φ, ψ, rfl, rfl, h.symm⟩⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intros; rename_i h; obtain ⟨ψ, rfl, x, hx, h1⟩ := h; exact ⟨x, hx, h1⟩⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intros; assumption⟩
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intros; assumption⟩

theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; intros; rename_i T hT c v E hE hv; obtain ⟨ψ, rfl⟩ : ∃ ψ : Module.End _ _, ⇑ψ = T := ⟨IsLinearMap.mk' T hT, rfl⟩; rw [hE]; simp only [XAt_coe]; exact Module.End.eigenspace_le_maxGenEigenspace (Module.End.mem_eigenspace_iff.mpr hv)⟩
theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9; intros; subst_vars; simp only [quadraticChar_zero, Int.cast_zero]⟩

theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10; intros; rename_i h; obtain ⟨ψ, rfl, h⟩ := h; exact h.exists_val_nontrivial⟩
theorem proof11 : obligation11 := ⟨True.intro, by
  unfold claim11; intros; rename_i h; obtain ⟨ψ, φ, rfl, rfl, h⟩ := h; exact ⟨φ, ψ, rfl, rfl, fun r s => (h r s).symm⟩⟩

theorem proof12 : obligation12 := ⟨True.intro, by
  unfold claim12; intros; rename_i h; obtain ⟨ψ, rfl, ⟨h⟩⟩ := h; exact ⟨ψ, rfl, h.toIsNontrivial⟩⟩
theorem proof13 : obligation13 := ⟨True.intro, by
  unfold claim13; intros; assumption⟩

theorem proof14 : obligation14 := ⟨True.intro, by
  unfold claim14; intros; subst_vars; exact Valuation.map_zero _⟩
end GapDeviceX5.Proofs
