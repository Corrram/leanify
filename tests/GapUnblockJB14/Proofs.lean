import GapUnblockJB14.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB14.Proofs
open GapUnblockJB14 Leanify.Types

theorem leb {X : Type} [MeasurableSpace X] (v : MeasureTheory.SignedMeasure X) (μ : MeasureTheory.Measure X)
    [MeasureTheory.SigmaFinite μ] : MeasureTheory.SignedMeasure.HaveLebesgueDecomposition v μ := ⟨inferInstance, inferInstance⟩
theorem proof0 : obligation0 := ⟨by
  unfold meaningful0; exact fun X _ y hy z _ _ _ => ⟨hy, leb _ _⟩, by
  unfold claim0; intro X _ ν hν μ _ f hf h
  obtain rfl := funext hf
  refine ⟨MeasureTheory.SignedMeasure.integrable_rnDeriv _ _, hν, fun A hA => ?_⟩
  have e := (MeasureTheory.SignedMeasure.absolutelyContinuous_iff_withDensityᵥ_rnDeriv_eq (JBVM ν) μ).1 h.2
  exact (JBVM_apply hν hA).symm.trans (congrArg (fun m => m A) e.symm)⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; rintro E _ _ _ X _ μ f ν _ ⟨_, h, rfl⟩ s hs
  by_cases hm : MeasurableSet s
  · rw [MeasureTheory.Measure.toENNRealVectorMeasure_apply_measurable hm] at hs
    rw [MeasureTheory.withDensityᵥ_apply h hm, MeasureTheory.setIntegral_measure_zero _ hs]
  · exact MeasureTheory.VectorMeasure.not_measurable _ hm⟩
theorem hom_of {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F}
    (h : Continuous f ∧ IsLinearMap ℝ f) : ∃ g : E →+ F, ⇑g = f ∧ Continuous g :=
  ⟨(h.2.mk' f).toAddMonoidHom, rfl, h.1⟩
theorem proof2 : obligation2 := ⟨by
  unfold meaningful2; exact fun E _ _ F _ _ X _ s _ t ht a _ b hb => ⟨hom_of ht, fun _ => ⟨hb, hb⟩⟩, by
  unfold claim2; intro E _ _ F _ _ X _ ν _ f hf ρ _ A hA h
  rw [dite_eq_left (hom_of hf)] at h; subst h
  rw [MeasureTheory.VectorMeasure.mapRange_apply]; exact congrFun (Classical.choose_spec (hom_of hf)).1 _⟩
theorem proof3 : obligation3 := ⟨by
  unfold meaningful3; exact fun _ _ hy _ _ => hy, by
  unfold claim3; intro I B hB C hC s hs; rw [hC] at hs; rw [← JBBox_coe hB]; exact BoxIntegral.Box.Ioo_subset_coe _ hs⟩
theorem nat_of {n : ℝ} (h : Leanify.Prelude.isInt n ∧ 0 < n) : ∃ m : ℕ, m ≠ 0 ∧ (m : ℝ) = n := by
  obtain ⟨⟨z, rfl⟩, h⟩ := h
  have hz : 0 < z := by exact_mod_cast h
  lift z to ℕ using hz.le
  exact ⟨z, by rintro rfl; simp at hz, by simp⟩
theorem proof4 : obligation4 := ⟨by
  unfold meaningful4; exact fun x hx I _ _ z hz _ _ => ⟨hz, nat_of hx⟩, by
  unfold claim4; intro n hn I _ _ B hB p hv hp t
  rw [dite_eq_left (nat_of hn)] at hp; subst hp
  have : NeZero (nat_of hn).choose := ⟨(nat_of hn).choose_spec.1⟩
  have h := (BoxIntegral.unitPartition.prepartition_isPartition (nat_of hn).choose hv.2).iUnion_eq
  have h' := Set.ext_iff.1 h t; rw [JBBox_coe hB] at h'; exact h'⟩

end GapUnblockJB14.Proofs
