import GapDeviceWZ1.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapDeviceWZ1.Proofs
open GapDeviceWZ1 Leanify.Types

theorem proof0 : obligation0 := ⟨by unfold meaningful0; intros; assumption, by
  unfold claim0; intros; subst_vars; rename_i h _ _ _; obtain ⟨ψ, rfl⟩ := h; simp only [XAt_coe, PowerSeries.coeff_map]⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intros; rename_i h; obtain ⟨ψ, rfl, -⟩ := h; exact ⟨ψ, rfl⟩⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intros; rename_i h; obtain ⟨ψ, rfl, -⟩ := h; exact ⟨ψ, rfl⟩⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intros; rename_i h; obtain ⟨ψ, rfl, h⟩ := h; exact h.surjective⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro R _ M _ _ f c k _ m _ ⟨hle, ψ, hψ, h⟩; subst hψ; exact ⟨ψ, rfl, Module.End.hasGenEigenvalue_of_hasGenEigenvalue_of_le (Nat.floor_le_floor hle) h⟩⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intros; rename_i h; obtain ⟨ψ, rfl, h⟩ := h; exact ⟨ψ, rfl, 1, one_pos, fun x => by rw [h.norm_map, one_mul]⟩⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intro R _ S _ f _ Q _ ⟨ψ, hψ, h⟩; exact ⟨ψ, hψ, Q, inferInstance, rfl, by let := ψ.toAlgebra; have : Algebra.QuasiFinite R S := h; unfold RingHom.QuasiFiniteAt Algebra.QuasiFiniteAt; infer_instance⟩⟩
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intros; rename_i hz; exact hz.2⟩

end GapDeviceWZ1.Proofs
