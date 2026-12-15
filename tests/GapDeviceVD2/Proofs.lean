import GapDeviceVD2.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapDeviceVD2.Proofs
open GapDeviceVD2 Leanify.Types CategoryTheory

/- leftdatamono -/
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intros; rename_i h; exact inferInstanceAs (CategoryTheory.Mono (VDLHD h).i)⟩
/- cyclescomparison -/
theorem proof1 : obligation1 := ⟨by unfold meaningful1; intros; assumption, by
  unfold claim1; intros; rename_i h; exact VDDite (fun u => IsIso u) h (IsIso.comp_isIso' inferInstance (Iso.isIso_hom _))⟩
/- leftcomparison -/
theorem proof2 : obligation2 := ⟨by unfold meaningful2; intros; assumption, by
  unfold claim2; intros; rename_i h; exact VDDite (fun u => IsIso u) h (IsIso.comp_isIso' inferInstance (Iso.isIso_hom _))⟩
/- cyclelift -/
theorem proof3 : obligation3 := ⟨by unfold meaningful3; intros; rename_i h; exact ⟨h.1, rfl, by simpa using h.1.1⟩, by
  unfold claim3; intros; rename_i h; obtain ⟨h, hf⟩ := h; have hz := And.intro h h.1; exact VDDite (fun u => Mono u) hz (mono_of_mono_fac ((VDLHD h).liftK_i _ h.1))⟩
/- lhmapid -/
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intros; rename_i h; exact ⟨_, _, _, _, _, _, _, _, h, h, 𝟙 _, rfl, (ShortComplex.leftHomologyMap'_id (VDLHD h)).symm⟩⟩
/- cyclesmapid -/
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intros; rename_i h; exact ⟨_, _, _, _, _, _, _, _, h, h, 𝟙 _, rfl, (ShortComplex.cyclesMap'_id (VDLHD h)).symm⟩⟩
/- rightdataepi -/
theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intros; rename_i h; exact inferInstanceAs (CategoryTheory.Epi (VDRHD h).p)⟩
/- opcyclescomparison -/
theorem proof7 : obligation7 := ⟨by unfold meaningful7; intros; assumption, by
  unfold claim7; intros; rename_i h; exact VDDite (fun u => IsIso u) h (IsIso.comp_isIso' inferInstance (Iso.isIso_hom _))⟩
/- rightcomparison -/
theorem proof8 : obligation8 := ⟨by unfold meaningful8; intros; assumption, by
  unfold claim8; intros; rename_i h; exact VDDite (fun u => IsIso u) h (IsIso.comp_isIso' inferInstance (Iso.isIso_hom _))⟩
/- opcycledescent -/
theorem proof9 : obligation9 := ⟨by unfold meaningful9; intros; rename_i h; exact ⟨h.1, rfl, by simpa using h.1.1⟩, by
  unfold claim9; intros; rename_i h; obtain ⟨h, hf⟩ := h; have hz := And.intro h h.1; exact VDDite (fun u => Epi u) hz (epi_of_epi_fac ((VDRHD h).p_descQ _ h.1))⟩
/- rhmapid -/
theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10; intros; rename_i h; exact ⟨_, _, _, _, _, _, _, _, h, h, 𝟙 _, rfl, (ShortComplex.rightHomologyMap'_id (VDRHD h)).symm⟩⟩
/- opcyclesmapid -/
theorem proof11 : obligation11 := ⟨True.intro, by
  unfold claim11; intros; rename_i h; exact ⟨_, _, _, _, _, _, _, _, h, h, 𝟙 _, rfl, (ShortComplex.opcyclesMap'_id (VDRHD h)).symm⟩⟩
/- homologydata -/
theorem proof12 : obligation12 := ⟨by unfold meaningful12; intros; rename_i h; exact ⟨h.1, h.2.1⟩, by
  unfold claim12; intros; rename_i h; have hz := And.intro h.1 h.2.1; refine VDDite (fun u => IsIso u) hz ?_; have e := ShortComplex.HomologyData.leftRightHomologyComparison'_eq ⟨VDLHD h.1, VDRHD h.2.1, Iso.refl _, by simpa [VDLHD, VDRHD] using h.2.2.symm⟩; exact e.symm ▸ (inferInstance : IsIso (Iso.refl _).hom)⟩
/- homologydataleft -/
theorem proof13 : obligation13 := ⟨True.intro, by
  unfold claim13; intros; rename_i h; exact h.1⟩
/- homologycomparison -/
theorem proof14 : obligation14 := ⟨by unfold meaningful14; intros; rename_i h₁ h₂; exact ⟨h₂, h₁⟩, by
  unfold claim14; intros; rename_i h₁ h₂; have := h₁.2; have hz := And.intro h₂ h₁; exact VDDite (fun u => IsIso u) hz (IsIso.comp_isIso' inferInstance (Iso.isIso_hom _))⟩
/- homologycomparisonright -/
theorem proof15 : obligation15 := ⟨by unfold meaningful15; intros; rename_i h₁ h₂; exact ⟨h₂, h₁⟩, by
  unfold claim15; intros; rename_i h₁ h₂; have := h₁.2; have hz := And.intro h₂ h₁; exact VDDite (fun u => IsIso u) hz (IsIso.comp_isIso' inferInstance (Iso.isIso_hom _))⟩
/- splittinglegs -/
theorem proof16 : obligation16 := ⟨True.intro, by
  unfold claim16; intros; rename_i h; obtain ⟨_, h, _, _⟩ := h; exact h.mono_f⟩
/- biproductlegs -/
theorem proof17 : obligation17 := ⟨True.intro, by
  unfold claim17; intros; rename_i h; obtain ⟨_, _, _, _, ⟨h⟩⟩ := h; exact ⟨h.isLimit.ofIsoLimit (CategoryTheory.Limits.BinaryFan.ext (CategoryTheory.Iso.refl _) (by simp [CategoryTheory.Limits.BinaryBicone.toCone]) (by simp [CategoryTheory.Limits.BinaryBicone.toCone]))⟩⟩

end GapDeviceVD2.Proofs
