import GapDeviceVD6.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapDeviceVD6.Proofs
open GapDeviceVD6 Leanify.Types CategoryTheory

/- universalsection -/
theorem proof0 : obligation0 := ⟨by unfold meaningful0; intros; rename_i h _; exact h.1, by
  unfold claim0; intros; rename_i x hx y h; obtain ⟨hX, hY⟩ := h; subst hX hY; obtain ⟨f, hf⟩ := (hx.map_bijective (Y := fibreIndexOf y)).2 (famEquivOf _ _ y).2; refine ⟨f, (dite_eq_left rfl).trans ?_⟩; exact (congrArg (VDIn _) hf).trans (VDIn_self y)⟩
/- rightexactright -/
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intros; rename_i h; obtain ⟨⟨_, hF⟩, h⟩ := h; exact ⟨h, _, inferInstance⟩⟩
/- extendhomology -/
theorem proof2 : obligation2 := ⟨by unfold meaningful2; intros; rename_i hn K _; obtain ⟨⟨a, rfl⟩, h⟩ := hn; lift a to ℕ using (by exact_mod_cast h); exact ⟨⟨⟨a, by simp⟩, inferInstance⟩, by assumption⟩, by
  unfold claim2; intros; rename_i p hp n hn K _; obtain ⟨⟨a, rfl⟩, hn⟩ := hn; obtain ⟨b, rfl⟩ := hp; lift a to ℕ using (by exact_mod_cast hn)
  have hz : HCChainHasHomologyOf K ((a : ℤ) : ℝ) ∧ HCCochainHasHomologyOf (VDExtendDownOf K (b : ℝ)) ((b : ℝ) - ((a : ℤ) : ℝ)) ∧ (ComplexShape.embeddingUpIntLE ⌊(b : ℝ)⌋).f ⌊((a : ℤ) : ℝ)⌋₊ = ⌊(b : ℝ) - ((a : ℤ) : ℝ)⌋ := ⟨inferInstance, inferInstance, by rw [← Int.cast_sub, Int.floor_intCast, Int.floor_intCast]; simp⟩
  exact VDDite (fun u => IsIso u) hz (IsIso.comp_isIso' inferInstance (IsIso.comp_isIso' (Iso.isIso_hom _) inferInstance))⟩
/- extendcycles -/
theorem proof3 : obligation3 := ⟨by unfold meaningful3; intros; rename_i hn K _; obtain ⟨⟨a, rfl⟩, h⟩ := hn; lift a to ℕ using (by exact_mod_cast h); exact ⟨⟨⟨a, by simp⟩, inferInstance⟩, by assumption⟩, by
  unfold claim3; intros; rename_i p hp n hn K _; obtain ⟨⟨a, rfl⟩, hn⟩ := hn; obtain ⟨b, rfl⟩ := hp; lift a to ℕ using (by exact_mod_cast hn)
  have hz : HCChainHasHomologyOf K ((a : ℤ) : ℝ) ∧ HCCochainHasHomologyOf (VDExtendDownOf K (b : ℝ)) ((b : ℝ) - ((a : ℤ) : ℝ)) ∧ (ComplexShape.embeddingUpIntLE ⌊(b : ℝ)⌋).f ⌊((a : ℤ) : ℝ)⌋₊ = ⌊(b : ℝ) - ((a : ℤ) : ℝ)⌋ := ⟨inferInstance, inferInstance, by rw [← Int.cast_sub, Int.floor_intCast, Int.floor_intCast]; simp⟩
  exact VDDite (fun u => IsIso u) hz (IsIso.comp_isIso' inferInstance (IsIso.comp_isIso' (Iso.isIso_hom _) inferInstance))⟩
/- extendzero -/
theorem proof4 : obligation4 := ⟨by unfold meaningful4; intros; assumption, by
  unfold claim4; intros; exact inferInstanceAs (HomologicalComplex.IsStrictlySupported (HomologicalComplex.extend _ _) _)⟩
/- stupidat -/
theorem proof5 : obligation5 := ⟨by unfold meaningful5; intros; assumption, by
  unfold claim5; intros; exact inferInstanceAs (HomologicalComplex.IsStrictlySupported (HomologicalComplex.stupidTrunc _ _) _)⟩
/- stupidge -/
theorem proof6 : obligation6 := ⟨by unfold meaningful6; intros; assumption, by
  unfold claim6; intros; exact inferInstanceAs (HomologicalComplex.IsStrictlySupported (HomologicalComplex.stupidTrunc _ _) _)⟩

end GapDeviceVD6.Proofs
