import GapDeviceX4.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapDeviceX4.Proofs
open GapDeviceX4 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intros; rename_i h; obtain ⟨ψ, rfl, h⟩ := h; exact ⟨ψ, rfl, h.hasFiniteRange⟩⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intros; rename_i h; obtain ⟨ψ, φ, rfl, rfl, h⟩ := h; exact ⟨φ, ψ, rfl, rfl, h.symm⟩⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intros; rename_i h; obtain ⟨ψ, φ, rfl, rfl, h⟩ := h; exact ⟨φ, ψ, rfl, rfl, h⟩⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intros; rename_i h; obtain ⟨ψ, rfl, e, rfl⟩ := h; exact ⟨↑e, rfl, e.isFredholm⟩⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intros; rename_i h; obtain ⟨a, b, rfl, rfl, h⟩ := h; rw [XExists_coe a ContinuousMap.Nullhomotopic, XExists_coe b ContinuousMap.Nullhomotopic]; exact ⟨fun ⟨y, hy⟩ => ⟨y, h.symm.trans hy⟩, fun ⟨y, hy⟩ => ⟨y, h.trans hy⟩⟩⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intros; rename_i hf h; obtain ⟨ψ, rfl⟩ := hf; exact ⟨ψ, rfl, LieHom.isIdealMorphism_of_surjective ψ h⟩⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intros; subst_vars; exact Polynomial.coeff_zero_eq_eval_zero _⟩
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intros; rename_i h; obtain ⟨ψ, rfl, h⟩ := h; exact ⟨ψ, rfl, RingHom.Etale.formallyUnramified ψ h⟩⟩

theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; intros; assumption⟩
theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9; intros; assumption⟩

theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10; intros; rfl⟩
end GapDeviceX4.Proofs
