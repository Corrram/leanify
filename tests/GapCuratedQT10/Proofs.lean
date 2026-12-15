import GapCuratedQT10.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapCuratedQT10.Proofs
open GapCuratedQT10 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intros; rename_i h; obtain ⟨_, ψ, rfl⟩ := h; exact ψ.continuous⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intros; rename_i h _ _ hg hf; obtain ⟨_, u, hu⟩ := h; obtain ⟨_, φ, rfl⟩ := hf; rw [show _ = ⇑(-φ) from funext hg, ← hu, ← hu, map_neg]⟩
theorem proof2 : obligation2 := ⟨by
  unfold meaningful2; intros; assumption, by
  unfold claim2; intros; rename_i h; unfold QTTestDerivAux; rw [dite_eq_left h]; exact ⟨h.1, _, rfl⟩⟩
theorem proof3 : obligation3 := ⟨by
  unfold meaningful3; intros; rename_i h _ _ hf _ _; refine ⟨h, ?_⟩; rw [show _ = fun _ => _ from funext hf]; exact MeasureTheory.locallyIntegrableOn_zero, by
  unfold claim3; intros; rename_i A hA μ f _ T hT; refine ⟨hA, Distribution.ofFun ⟨A, hA⟩ f μ ⊤, fun φ => ?_⟩; rw [hT]; have h : QTIsTestAux _ ⇑φ := ⟨hA, φ, rfl⟩; unfold QTDistOfFunAux; rw [dite_eq_left h]; exact congrArg _ (DFunLike.coe_injective (Classical.choose_spec h.2)).symm⟩
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intros; rename_i X _ C _ _; exact (QTCompletionOf.equiv (X := X) (C := C)).toHomeomorph.symm.t2Space⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intros; rename_i ha _ hb _ h; rw [ha, hb] at h; exact UniformSpace.Completion.coe_injective _ (QTCompletionOf.equiv.symm.injective h)⟩
theorem proof6 : obligation6 := ⟨by
  unfold meaningful6; intros; rename_i h _ _; rw [show _ = fun _ => _ from funext h]; exact uniformContinuous_const, by
  unfold claim6; intros; rename_i hf _ hg _ _ hy; rw [hg, hy, UniformEquiv.apply_symm_apply, UniformSpace.Completion.extension_coe (by rw [show _ = fun _ => _ from funext hf]; exact uniformContinuous_const), hf]⟩

end GapCuratedQT10.Proofs
