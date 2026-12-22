import Mathlib.RingTheory.RingHom.FaithfullyFlat
import GapUnblockJA33.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJA33.Proofs
open GapUnblockJA33 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; rintro P rfl; exact RingHom.Flat.isStableUnderBaseChange⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; rintro P rfl; exact RingHom.finite_ofLocalizationSpan⟩
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; rintro P Q rfl rfl
  refine RingHom.CodescendsAlong.mk _ RingHom.Flat.respectsIso fun R S T _ _ _ _ _ h h' ↦ ?_
  change (algebraMap R S).FaithfullyFlat at h; change (algebraMap S _).Flat at h'; change (algebraMap R T).Flat
  rw [RingHom.flat_algebraMap_iff] at h' ⊢
  rw [RingHom.faithfullyFlat_algebraMap_iff] at h
  exact Module.Flat.of_flat_tensorProduct R T S⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; rintro P rfl; exact RingHom.finite_localizationPreserves⟩
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; rintro P rfl
  intro R S _ _ _ M _
  exact RingHom.flat_algebraMap_iff.2 (IsLocalization.flat S M)⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intro P h; exact h.containsIdentities⟩
theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; rintro P rfl; exact RingHom.Etale.propertyIsLocal⟩
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intro P h h'; exact (h.stableUnderCompositionWithLocalizationAway h').right⟩
theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; intro P h h'; exact (h.stableUnderCompositionWithLocalizationAway h').left⟩
theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9; rintro P rfl R _ ι _ S _ _ h
  have : ∀ i, Module.Finite R (S i) := fun i => RingHom.finite_algebraMap.1 (h i)
  exact RingHom.finite_algebraMap.2 inferInstance⟩
theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10; rintro P rfl; exact RingHom.finite_localizationPreserves.away⟩
theorem proof11 : obligation11 := ⟨True.intro, by
  unfold claim11; rintro P rfl; exact RingHom.Etale.respectsIso⟩

end GapUnblockJA33.Proofs
