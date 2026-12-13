import GapDeviceX1.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapDeviceX1.Proofs
open GapDeviceX1 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intros; rename_i h; obtain ⟨ψ, rfl⟩ := h; exact map_zero ψ⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intros; rename_i h x; obtain ⟨ψ, rfl⟩ := h; exact map_neg ψ x⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intros; subst_vars; exact map_zero RCLike.re⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intros; subst_vars; exact map_zero RCLike.im⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intros; subst_vars; exact map_add (Polynomial.aeval _) _ _⟩
theorem proof5 : obligation5 := ⟨by
  unfold meaningful5; intros; rename_i T hT S hS
  exact ⟨⟨⟨(IsLinearMap.mk' S hS).comp (IsLinearMap.mk' T hT), rfl⟩, inferInstance, inferInstance⟩,
    ⟨⟨IsLinearMap.mk' S hS, rfl⟩, inferInstance, inferInstance⟩,
    ⟨IsLinearMap.mk' T hT, rfl⟩, inferInstance, inferInstance⟩, by
  unfold claim5; intros; rename_i T hT S hS; obtain ⟨φ, rfl⟩ : ∃ φ : _ →ₗ[_] _, ⇑φ = T := ⟨IsLinearMap.mk' T hT, rfl⟩; obtain ⟨ψ, rfl⟩ : ∃ ψ : _ →ₗ[_] _, ⇑ψ = S := ⟨IsLinearMap.mk' S hS, rfl⟩; show XLinearMapDetOf ⇑(ψ.comp φ) = _; simp only [XLinearMapDetOf, XAt_coe]; exact LinearMap.det_comp ψ φ⟩

theorem proof6 : obligation6 := ⟨by
  unfold meaningful6; intros; rename_i T hT _
  exact ⟨⟨IsLinearMap.mk' T hT, rfl⟩, inferInstance, inferInstance⟩, by
  unfold claim6; intros; rfl⟩
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intros; rename_i h; obtain ⟨ψ, rfl, h⟩ := h; exact ⟨ψ, rfl, h.finiteType⟩⟩

theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; intros; rename_i h; obtain ⟨ψ, rfl, h⟩ := h; exact ⟨ψ, rfl, RingHom.IsIntegral.of_finite h⟩⟩
theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9; intros; rename_i h; obtain ⟨ψ, rfl, h⟩ := h; exact ⟨ψ, rfl, RingHom.FiniteType.of_finitePresentation h⟩⟩

theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10; intros; rename_i h; obtain ⟨ψ, rfl, h⟩ := h; exact ⟨ψ, rfl, RingHom.FiniteType.essFiniteType h⟩⟩
theorem proof11 : obligation11 := ⟨True.intro, by
  unfold claim11; intros; rename_i h; obtain ⟨ψ, rfl, h⟩ := h; exact ⟨ψ, rfl, RingHom.Smooth.formallySmooth h⟩⟩

theorem proof12 : obligation12 := ⟨True.intro, by
  unfold claim12; intros; rename_i hf h; obtain ⟨ψ, rfl⟩ := hf; exact ⟨ψ, rfl, RingHom.surjectiveOnStalks_of_surjective h⟩⟩
theorem proof13 : obligation13 := ⟨True.intro, by
  unfold claim13; intros; assumption⟩

theorem proof14 : obligation14 := ⟨True.intro, by
  unfold claim14; intros; rename_i h; obtain ⟨ψ, rfl, h⟩ := h; exact h.differentiableAt⟩
theorem proof15 : obligation15 := ⟨True.intro, by
  unfold claim15; intros; rename_i h; obtain ⟨ψ, rfl, h⟩ := h; exact ⟨ψ, rfl, h.hasFDerivWithinAt⟩⟩

theorem proof16 : obligation16 := ⟨True.intro, by
  unfold claim16; intros; rename_i h; obtain ⟨ψ, rfl, h⟩ := h; exact ⟨ψ, rfl, h.hasFDerivAt⟩⟩
theorem proof17 : obligation17 := ⟨True.intro, by
  unfold claim17; intros; rename_i h; obtain rfl : _ = _ := funext h; exact ⟨(fderivWithin _ _ _ _).continuous, (fderivWithin _ _ _ _).toLinearMap.isLinear⟩⟩

end GapDeviceX1.Proofs
