import GapHomHC2.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapHomHC2.Proofs
open GapHomHC2 Leanify.Types

theorem proof0 : obligation0 := ⟨by unfold meaningful0; intro C _ _ y z hz; exact ⟨hz, inferInstance⟩, by
  unfold claim0; intro C _ _ K n _; rw [dite_eq_left (show HCChainHasHomologyOf K n from inferInstance)]; infer_instance⟩
theorem proof1 : obligation1 := ⟨by unfold meaningful1; intro C _ _ y z hz; exact ⟨hz, inferInstance⟩, by
  unfold claim1; intro C _ _ K n _; rw [dite_eq_left (show HCChainHasHomologyOf K n from inferInstance)]; infer_instance⟩

theorem proof2 : obligation2 := ⟨by unfold meaningful2; intro C _ _ y z hz; exact ⟨⟨hz, inferInstance⟩, fun _ => ⟨hz, inferInstance⟩⟩, by
  unfold claim2; intro C _ _ K n _ h; infer_instance⟩
theorem proof3 : obligation3 := ⟨by unfold meaningful3; intro C _ _ y z hz; exact ⟨⟨hz, inferInstance⟩, fun _ => ⟨hz, inferInstance⟩⟩, by
  unfold claim3; intro C _ _ K n _ h; infer_instance⟩

theorem proof4 : obligation4 := ⟨by unfold meaningful4; intro C _ _ y z hz h; exact ⟨hz, h.1⟩, by
  unfold claim4; intro C _ _ K n _ h; have := h.1; rw [← HCChainHomologyObj_eq h.1]; exact (HomologicalComplex.exactAt_iff_isZero_homology K _).1 h.2⟩
theorem proof5 : obligation5 := ⟨by unfold meaningful5; intro x hx C _ _ z s t _; exact hx, by
  unfold claim5; intro n _ C _ _ K L f h; exact (inferInstance : CategoryTheory.IsIso ((HomologicalComplex.eval C _ _).map f))⟩

theorem proof6 : obligation6 := ⟨by unfold meaningful6; intro x hx C _ _ z s t _; exact ⟨hx, inferInstance, inferInstance⟩, by
  unfold claim6; intro n _ C _ _ K L f hf; rw [dite_eq_left (show HCChainBothHomologyOf f n from ⟨inferInstance, inferInstance⟩)]; infer_instance⟩
theorem proof7 : obligation7 := ⟨by unfold meaningful7; intro x hx C _ _ z s t _; exact ⟨hx, inferInstance, inferInstance⟩, by
  unfold claim7; intro n _ C _ _ K L f hf; rw [dite_eq_left (show HCChainBothHomologyOf f n from ⟨inferInstance, inferInstance⟩)]; infer_instance⟩

theorem proof8 : obligation8 := ⟨by unfold meaningful8; intro x hx C _ _ z s t _; exact ⟨hx, inferInstance, inferInstance⟩, by
  unfold claim8; intro n _ C _ _ K L f hf; rw [dite_eq_left (show HCChainBothHomologyOf f n from ⟨inferInstance, inferInstance⟩)]; infer_instance⟩
theorem proof9 : obligation9 := ⟨by unfold meaningful9; trivial, by
  unfold claim9; intro n _ C _ _ K L f hf; exact ⟨inferInstance, inferInstance, inferInstance⟩⟩

theorem proof10 : obligation10 := ⟨by unfold meaningful10; trivial, by
  unfold claim10; intro n _ C _ _ K L f hf; obtain ⟨h1, h2, h⟩ := hf; exact ⟨h1 _, h2 _, h.quasiIsoAt _⟩⟩
theorem proof11 : obligation11 := ⟨by unfold meaningful11; trivial, by
  unfold claim11; intro C _ _ K L f g ⟨h⟩; exact ⟨h.symm⟩⟩

theorem proof12 : obligation12 := ⟨by unfold meaningful12; trivial, by
  unfold claim12; intro C _ _ K L f; exact ⟨Homotopy.refl f⟩⟩
theorem proof13 : obligation13 := ⟨by unfold meaningful13; intro C _ _ _ y z hz _; exact hz, by
  unfold claim13; intro C _ _ _ A n _ h i; apply HomologicalComplex.ExactAt.of_isZero; by_cases hi : i = ⌊n⌋; (subst hi; exact h.of_iso (HomologicalComplex.singleObjXSelf _ _ _)); exact HomologicalComplex.isZero_single_obj_X _ _ _ _ hi⟩

theorem proof14 : obligation14 := ⟨by unfold meaningful14; trivial, by
  unfold claim14; intro C _ _ _ K L f; infer_instance⟩
theorem proof15 : obligation15 := ⟨by unfold meaningful15; intro C _ _ _ y z s; exact ⟨inferInstance, fun _ => inferInstance⟩, by
  unfold claim15; intro C _ _ _ K L f h; exact h⟩

theorem proof16 : obligation16 := ⟨by unfold meaningful16; intro C _ _ _ y z s; exact ⟨inferInstance, fun _ => inferInstance⟩, by
  unfold claim16; intro C _ _ _ K L f h; infer_instance⟩
theorem proof17 : obligation17 := ⟨by unfold meaningful17; intro C _ _ _ y z s; exact ⟨inferInstance, fun _ => inferInstance⟩, by
  unfold claim17; intro C _ _ _ K L f h; infer_instance⟩

end GapHomHC2.Proofs
