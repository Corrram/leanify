import GapHomHC1.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapHomHC1.Proofs
open GapHomHC1 Leanify.Types

theorem proof0 : obligation0 := ⟨by unfold meaningful0; trivial, by
  unfold claim0; intro C _ _ K n _ h; exact h ⌊n⌋₊⟩
theorem proof1 : obligation1 := ⟨by unfold meaningful1; trivial, by
  unfold claim1; intro C _ _ K n _ h; exact HomologicalComplex.ExactAt.of_isZero h⟩

theorem proof2 : obligation2 := ⟨by unfold meaningful2; intro C _ _ y z hz; exact ⟨fun _ => hz, fun h => ⟨hz, h.1⟩⟩, by
  unfold claim2; intro C _ _ K n _ h; exact h.2.mono _⟩
theorem proof3 : obligation3 := ⟨by unfold meaningful3; intro C _ _ y z hz; exact ⟨hz, inferInstance⟩, by
  unfold claim3; intro C _ _ K n _; rw [dite_eq_left (show HCCochainHasHomologyOf K n from inferInstance)]; infer_instance⟩

theorem proof4 : obligation4 := ⟨by unfold meaningful4; intro C _ _ y z hz; exact ⟨hz, inferInstance⟩, by
  unfold claim4; intro C _ _ K n _; rw [dite_eq_left (show HCCochainHasHomologyOf K n from inferInstance)]; infer_instance⟩
theorem proof5 : obligation5 := ⟨by unfold meaningful5; intro C _ _ y z hz; exact ⟨hz, inferInstance⟩, by
  unfold claim5; intro C _ _ K n _; rw [dite_eq_left (show HCCochainHasHomologyOf K n from inferInstance)]; infer_instance⟩

theorem proof6 : obligation6 := ⟨by unfold meaningful6; intro C _ _ y z hz; exact ⟨hz, inferInstance⟩, by
  unfold claim6; intro C _ _ K n _; rw [dite_eq_left (show HCCochainHasHomologyOf K n from inferInstance)]; infer_instance⟩
theorem proof7 : obligation7 := ⟨by unfold meaningful7; intro C _ _ y z hz; exact ⟨⟨hz, inferInstance⟩, fun _ => ⟨hz, inferInstance⟩⟩, by
  unfold claim7; intro C _ _ K n _ h; infer_instance⟩

theorem proof8 : obligation8 := ⟨by unfold meaningful8; intro C _ _ y z hz; exact ⟨⟨hz, inferInstance⟩, fun _ => ⟨hz, inferInstance⟩⟩, by
  unfold claim8; intro C _ _ K n _ h; infer_instance⟩
theorem proof9 : obligation9 := ⟨by unfold meaningful9; intro C _ _ y z hz h; exact ⟨hz, h.1⟩, by
  unfold claim9; intro C _ _ K n _ h; have := h.1; rw [← HCCochainHomologyObj_eq h.1]; exact (HomologicalComplex.exactAt_iff_isZero_homology K _).1 h.2⟩

theorem proof10 : obligation10 := ⟨by unfold meaningful10; intro x hx C _ _ z s t _; exact hx, by
  unfold claim10; intro n _ C _ _ K L f h; exact (inferInstance : CategoryTheory.IsIso ((HomologicalComplex.eval C _ _).map f))⟩
theorem proof11 : obligation11 := ⟨by unfold meaningful11; intro x hx C _ _ z s t _; exact ⟨hx, inferInstance, inferInstance⟩, by
  unfold claim11; intro n _ C _ _ K L f hf; rw [dite_eq_left (show HCCochainBothHomologyOf f n from ⟨inferInstance, inferInstance⟩)]; infer_instance⟩

theorem proof12 : obligation12 := ⟨by unfold meaningful12; intro x hx C _ _ z s t _; exact ⟨hx, inferInstance, inferInstance⟩, by
  unfold claim12; intro n _ C _ _ K L f hf; rw [dite_eq_left (show HCCochainBothHomologyOf f n from ⟨inferInstance, inferInstance⟩)]; infer_instance⟩
theorem proof13 : obligation13 := ⟨by unfold meaningful13; intro x hx C _ _ z s t _; exact ⟨hx, inferInstance, inferInstance⟩, by
  unfold claim13; intro n _ C _ _ K L f hf; rw [dite_eq_left (show HCCochainBothHomologyOf f n from ⟨inferInstance, inferInstance⟩)]; infer_instance⟩

theorem proof14 : obligation14 := ⟨by unfold meaningful14; trivial, by
  unfold claim14; intro n _ C _ _ K L f hf; exact ⟨inferInstance, inferInstance, inferInstance⟩⟩
theorem proof15 : obligation15 := ⟨by unfold meaningful15; trivial, by
  unfold claim15; intro n _ C _ _ K L f hf; obtain ⟨h1, h2, h⟩ := hf; exact ⟨h1 _, h2 _, h.quasiIsoAt _⟩⟩

theorem proof16 : obligation16 := ⟨by unfold meaningful16; intro C _ _ y z hz; exact ⟨hz, inferInstance⟩, by
  unfold claim16; intro C _ _ K n _; rw [dite_eq_left (show HCChainHasHomologyOf K n from inferInstance)]; infer_instance⟩
theorem proof17 : obligation17 := ⟨by unfold meaningful17; intro C _ _ y z hz; exact ⟨hz, inferInstance⟩, by
  unfold claim17; intro C _ _ K n _; rw [dite_eq_left (show HCChainHasHomologyOf K n from inferInstance)]; infer_instance⟩

end GapHomHC1.Proofs
