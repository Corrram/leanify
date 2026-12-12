import GapHomHD2.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapHomHD2.Proofs
open GapHomHD2 Leanify.Types

theorem proof0 : obligation0 := ⟨by unfold meaningful0; trivial, by
  unfold claim0; intros; exact ⟨inferInstance, inferInstance⟩⟩
theorem proof1 : obligation1 := ⟨by unfold meaningful1; trivial, by
  unfold claim1; intros; exact ⟨inferInstance, inferInstance⟩⟩

theorem proof2 : obligation2 := ⟨by unfold meaningful2; trivial, by
  unfold claim2; intros C _ _ _ K; exact CategoryTheory.mono_of_mono_fac (HomologicalComplex.cylinder.ι₀_π K)⟩
theorem proof3 : obligation3 := ⟨by unfold meaningful3; trivial, by
  unfold claim3; intros C _ _ _ K; exact CategoryTheory.epi_of_epi_fac (HomologicalComplex.cylinder.ι₀_π K)⟩

theorem proof4 : obligation4 := ⟨by unfold meaningful4; trivial, by
  unfold claim4; intros C _ _ _ K; exact CategoryTheory.mono_of_mono_fac (HomologicalComplex.cylinder.ι₁_π K)⟩
theorem proof5 : obligation5 := ⟨by unfold meaningful5; trivial, by
  unfold claim5; intros C _ _ _ K; exact CategoryTheory.mono_of_mono_fac (HomologicalComplex.pathObject.π₀_ι K)⟩

theorem proof6 : obligation6 := ⟨by unfold meaningful6; trivial, by
  unfold claim6; intros C _ _ _ K; exact CategoryTheory.epi_of_epi_fac (HomologicalComplex.pathObject.π₀_ι K)⟩
theorem proof7 : obligation7 := ⟨by unfold meaningful7; trivial, by
  unfold claim7; intros; infer_instance⟩

theorem proof8 : obligation8 := ⟨by unfold meaningful8; trivial, by
  unfold claim8; intros; exact ⟨inferInstance, inferInstance⟩⟩
theorem proof9 : obligation9 := ⟨by unfold meaningful9; trivial, by
  unfold claim9; intros; exact ⟨inferInstance, inferInstance⟩⟩

theorem proof10 : obligation10 := ⟨by unfold meaningful10; trivial, by
  unfold claim10; intros C _ _ _ K; exact CategoryTheory.mono_of_mono_fac (HomologicalComplex.cylinder.ι₀_π K)⟩
theorem proof11 : obligation11 := ⟨by unfold meaningful11; trivial, by
  unfold claim11; intros C _ _ _ K; exact CategoryTheory.epi_of_epi_fac (HomologicalComplex.cylinder.ι₀_π K)⟩

theorem proof12 : obligation12 := ⟨by unfold meaningful12; trivial, by
  unfold claim12; intros C _ _ _ K; exact CategoryTheory.mono_of_mono_fac (HomologicalComplex.cylinder.ι₁_π K)⟩
theorem proof13 : obligation13 := ⟨by unfold meaningful13; trivial, by
  unfold claim13; intros C _ _ _ K; exact CategoryTheory.mono_of_mono_fac (HomologicalComplex.pathObject.π₀_ι K)⟩

theorem proof14 : obligation14 := ⟨by unfold meaningful14; trivial, by
  unfold claim14; intros C _ _ _ K; exact CategoryTheory.epi_of_epi_fac (HomologicalComplex.pathObject.π₀_ι K)⟩
theorem proof15 : obligation15 := ⟨by unfold meaningful15; trivial, by
  unfold claim15; intros; infer_instance⟩

theorem proof16 : obligation16 := ⟨by unfold meaningful16; intros; assumption, by
  unfold claim16; intro C _ _ K n _ h; exact (inferInstance : CategoryTheory.IsIso (K.πTruncGE ⌊n⌋))⟩
theorem proof17 : obligation17 := ⟨by unfold meaningful17; intros; assumption, by
  unfold claim17; intro C _ _ K n _ h; exact (inferInstance : CategoryTheory.IsIso (K.ιTruncLE ⌊n⌋))⟩

end GapHomHD2.Proofs
