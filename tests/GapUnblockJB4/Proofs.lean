import GapUnblockJB4.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB4.Proofs
open GapUnblockJB4 Leanify.Types

theorem emp {X : Type} : (Set.ofPred fun _ : X => ¬True) = ∅ := Set.ext fun _ => ⟨fun h => h trivial, False.elim⟩
theorem dis {X : Type} {A B : Set X} (h : A ∩ B = Set.ofPred fun _ : X => ¬True) : Disjoint A B :=
  Set.disjoint_iff_inter_eq_empty.2 (h.trans emp)
theorem proof0 : obligation0 := ⟨by
  unfold meaningful0; exact fun E _ _ X _ z _ => (congrArg MeasurableSet emp).mpr MeasurableSet.empty, by
  unfold claim0; exact fun E _ _ X _ v h => (congrArg v emp).trans h⟩
theorem proof1 : obligation1 := ⟨by
  unfold meaningful1; exact fun E _ _ X _ z _ s hs t ht _ => ⟨hs.union ht, hs, ht⟩, by
  unfold claim1; exact fun E _ _ X _ v _ A hA B hB h => MeasureTheory.VectorMeasure.of_union (dis h) hA hB⟩
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; rintro X _ ν ⟨v, hv⟩ A hA B hB h
  rw [← hv _ (hA.union hB), ← hv _ hA, ← hv _ hB]; exact MeasureTheory.VectorMeasure.of_union (dis h) hA hB⟩
theorem proof3 : obligation3 := ⟨by
  unfold meaningful3; exact fun X _ y hy _ => hy, by
  unfold claim3; intro X _ ν _ μ h; subst h; infer_instance⟩
theorem proof4 : obligation4 := ⟨by
  unfold meaningful4; exact fun X _ y hy _ _ _ _ _ _ _ _ => ⟨hy, fun _ => hy⟩, by
  unfold claim4; intro X _ ν hν μ ρ A hA a ha b hb hμ hρ; subst ha hb hμ hρ
  rw [← JBVM_apply hν hA]
  conv_lhs => rw [← MeasureTheory.SignedMeasure.toSignedMeasure_toJordanDecomposition (JBVM ν)]
  exact MeasureTheory.Measure.toSignedMeasure_sub_apply hA⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intro E _ _ X _ v _ μ h; subst h; exact MeasureTheory.VectorMeasure.absolutelyContinuous v⟩
theorem proof6 : obligation6 := ⟨by
  unfold meaningful6; intro X _ y hy z; refine ⟨fun _ => hy, fun hz _ => ?_⟩
  rw [dite_eq_left hy] at hz; rw [funext hz]; exact JBOfVM_is _, by
  unfold claim6; intro X _ μ hμ ν hν ρ hρ; subst hρ
  rw [dite_eq_left hμ] at hν
  let j : MeasureTheory.JordanDecomposition X := { posPart := μ, negPart := 0, posPart_finite := hμ, negPart_finite := inferInstance, mutuallySingular := MeasureTheory.Measure.MutuallySingular.zero_right }
  have h : JBVM ν = j.toSignedMeasure := by
    rw [funext hν, JBVM_of]; simp [j, MeasureTheory.JordanDecomposition.toSignedMeasure]
  rw [MeasureTheory.SignedMeasure.totalVariation, MeasureTheory.SignedMeasure.toJordanDecomposition_eq h]; simp [j]⟩
theorem proof7 : obligation7 := ⟨by
  unfold meaningful7; exact fun E _ _ _ X _ z s t _ ⟨hf, h⟩ => ⟨(MeasureTheory.AEEqFun.integrable_mk hf).1 h, inferInstance⟩, by
  unfold claim7; rintro E _ _ _ X _ μ f v _ ⟨hf, h⟩ hv s hs; subst hv
  by_cases hm : MeasurableSet s
  · rw [MeasureTheory.Measure.toENNRealVectorMeasure_apply_measurable hm] at hs
    rw [MeasureTheory.withDensityᵥ_apply ((MeasureTheory.AEEqFun.integrable_mk hf).1 h) hm, MeasureTheory.setIntegral_measure_zero _ hs]
  · exact MeasureTheory.VectorMeasure.not_measurable _ hm⟩
theorem proof8 : obligation8 := ⟨by
  unfold meaningful8; exact fun X _ y z s _ h => h, by
  unfold claim8; intro X _ μ f ν hν hf h
  rw [h]; exact ⟨JBOfVM_is _, by rw [JBVM_of]; exact MeasureTheory.Measure.withDensityᵥ_absolutelyContinuous _ _⟩⟩
theorem proof9 : obligation9 := ⟨by
  unfold meaningful9; exact fun E _ _ X _ z s t _ a h _ => h.1, by
  unfold claim9; intro E _ _ X _ x y v _ A hA h; subst h; exact MeasureTheory.VectorMeasure.dirac_apply_of_mem hA.1 hA.2⟩
theorem proof10 : obligation10 := ⟨by
  unfold meaningful10; exact fun E _ _ Y _ X _ s _ t ht a _ b hb => ⟨ht, fun _ => ⟨hb, ht hb⟩⟩, by
  unfold claim10; intro E _ _ Y _ X _ v _ f hf ρ _ B hB h; subst h; exact MeasureTheory.VectorMeasure.map_apply _ hf hB⟩
theorem proof11 : obligation11 := ⟨True.intro, by
  unfold claim11; exact fun E _ _ X _ v _ ρ _ h => h.symm⟩
theorem proof12 : obligation12 := ⟨True.intro, by
  unfold claim12; exact fun X _ v _ ρ _ h => ⟨h.2.1, h.1, h.2.2.symm⟩⟩
theorem leb {X : Type} [MeasurableSpace X] (v : MeasureTheory.SignedMeasure X) (μ : MeasureTheory.Measure X)
    [MeasureTheory.SigmaFinite μ] : MeasureTheory.SignedMeasure.HaveLebesgueDecomposition v μ := ⟨inferInstance, inferInstance⟩
theorem proof13 : obligation13 := ⟨True.intro, by
  unfold claim13; exact fun X _ ν hν μ _ => ⟨hν, leb _ _⟩⟩
theorem proof14 : obligation14 := ⟨by
  unfold meaningful14; exact fun X _ y hy z _ _ _ => ⟨hy, leb _ _⟩, by
  unfold claim14; intro X _ ν _ μ _ f hf; rw [funext hf]; exact MeasureTheory.SignedMeasure.integrable_rnDeriv _ _⟩
theorem proof15 : obligation15 := ⟨by
  unfold meaningful15; intro X _ y hy z _ s; refine ⟨fun _ => ⟨hy, leb _ _⟩, fun hs t => ⟨fun _ => ⟨hy, leb _ _⟩, fun _ _ _ => ?_⟩⟩
  rw [funext hs]; exact MeasureTheory.SignedMeasure.integrable_rnDeriv _ _, by
  unfold claim15; intro X _ ν hν μ _ f hf σ hσ ρ hρ A hA
  have := leb (JBVM ν) μ
  rw [hσ, hρ, JBOfVM_apply _ hA, JBOfVM_apply _ hA, funext hf, ← JBVM_apply hν hA]
  conv_lhs => rw [← MeasureTheory.SignedMeasure.singularPart_add_withDensity_rnDeriv_eq (s := JBVM ν) (μ := μ)]
  rfl⟩
theorem proof16 : obligation16 := ⟨True.intro, by
  unfold claim16; exact fun E _ _ F _ _ X _ v _ f A hA h => ⟨hA, MeasureTheory.VectorMeasure.Integrable.restrict h⟩⟩
theorem proof17 : obligation17 := ⟨True.intro, by
  unfold claim17; rintro X μ ⟨m, rfl⟩ A B; exact MeasureTheory.measure_union_le A B⟩
theorem proof18 : obligation18 := ⟨by
  unfold meaningful18; exact fun X _ y hy _ _ => hy, by
  unfold claim18; intro X _ μ hμ ρ hρ A hA; rw [hρ, MeasureTheory.OuterMeasure.trim_eq _ hA, JBOuter_coe hμ]⟩
theorem proof19 : obligation19 := ⟨True.intro, by
  unfold claim19; exact fun X μ hμ A B hA hB => ⟨hμ, MeasureTheory.OuterMeasure.isCaratheodory_union _ hA.2 hB.2⟩⟩

end GapUnblockJB4.Proofs
