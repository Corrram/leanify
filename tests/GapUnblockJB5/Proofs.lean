import GapUnblockJB5.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB5.Proofs
open GapUnblockJB5 Leanify.Types

theorem proof0 : obligation0 := ⟨by
  unfold meaningful0; exact fun Y X z hz _ _ _ => hz, by
  unfold claim0; intro Y X μ hμ f ρ hρ B; rw [hρ, MeasureTheory.OuterMeasure.map_apply, JBOuter_coe hμ]⟩
theorem proof1 : obligation1 := ⟨by
  unfold meaningful1; exact fun X Y z hz _ _ _ => hz, by
  unfold claim1; intro X Y μ hμ f ρ hρ A; rw [hρ, MeasureTheory.OuterMeasure.comap_apply, JBOuter_coe hμ]⟩
theorem proof2 : obligation2 := ⟨by
  unfold meaningful2; exact fun X y hy _ _ _ _ => hy, by
  unfold claim2; intro X μ hμ A B ρ hρ; rw [hρ, MeasureTheory.OuterMeasure.restrict_apply, JBOuter_coe hμ]⟩
theorem proof3 : obligation3 := ⟨by
  unfold meaningful3; rintro X y ⟨m, rfl⟩ _ _; exact MeasureTheory.measure_empty, by
  unfold claim3; rintro X μ ⟨m, rfl⟩ ρ hρ; funext t
  rw [hρ, dite_eq_left MeasureTheory.measure_empty, ← MeasureTheory.OuterMeasure.boundedBy_eq_ofFunction, MeasureTheory.OuterMeasure.boundedBy_eq_self]⟩
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; rintro X μ ⟨m, rfl⟩ ρ hρ; funext t; rw [hρ, MeasureTheory.OuterMeasure.boundedBy_eq_self]⟩
theorem proof5 : obligation5 := ⟨by
  unfold meaningful5; exact fun X _ y hy _ _ _ h => ⟨hy, fun A hA => (h A hA).2⟩, by
  unfold claim5; intro X _ μ hμ ρ A hA h hρ; subst hρ
  rw [dite_eq_left (fun A hA => (h A hA).2)]
  exact (MeasureTheory.toMeasure_apply (JBOuter μ) (fun A hA => (h A hA).2) hA).trans (by rw [JBOuter_coe hμ])⟩
theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; exact fun m X _ μ h => ⟨_, (funext h).symm⟩⟩
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; rintro X p ⟨q, hq⟩ x; rw [← hq]
  exact ⟨ENNReal.toReal_nonneg, by simpa using ENNReal.toReal_mono ENNReal.one_ne_top (q.coe_le_one x)⟩⟩
theorem proof8 : obligation8 := ⟨by
  unfold meaningful8; exact fun X _ y hy => hy, by
  unfold claim8; intro X _ p h; rw [dite_eq_left h]; infer_instance⟩
theorem proof9 : obligation9 := ⟨by
  unfold meaningful9; exact fun Y X z hz _ => hz, by
  unfold claim9; intro Y X p h f; rw [dite_eq_left h]; exact ⟨_, fun _ => rfl⟩⟩
theorem proof10 : obligation10 := ⟨by
  unfold meaningful10; exact fun Y X z hz s hs => ⟨hz, hs⟩, by
  unfold claim10; intro Y X p h k hk; rw [dite_eq_left ⟨h, hk⟩]; exact ⟨_, fun _ => rfl⟩⟩
theorem proof11 : obligation11 := ⟨True.intro, by
  unfold claim11; rintro X _ Y _ f ⟨g, rfl⟩; exact g.measurable⟩
theorem proof12 : obligation12 := ⟨True.intro, by
  unfold claim12; rintro X _ f ⟨g, rfl⟩ h hh; exact ⟨g.map (fun x => x ^ 2), by ext x; simp [hh]⟩⟩
theorem proof13 : obligation13 := ⟨by
  unfold meaningful13; exact fun X _ y z hz => hz, by
  unfold claim13; rintro X _ μ f ⟨g, rfl⟩; rw [dite_eq_left ⟨g, rfl⟩, JBSimple_choose]; exact (g.lintegral_eq_lintegral μ).symm⟩
theorem proof14 : obligation14 := ⟨True.intro, by
  unfold claim14; rintro X _ μ f ⟨g, rfl⟩ h; exact ⟨g, rfl, MeasureTheory.SimpleFunc.integrable_iff_finMeasSupp.1 h⟩⟩
theorem proof15 : obligation15 := ⟨by
  unfold meaningful15; exact fun _ X _ y z hz h _ => ⟨hz, h⟩, by
  unfold claim15; rintro a X _ μ f ⟨g, rfl⟩ h h0 ha; subst ha
  rw [dite_eq_left ⟨g, rfl⟩, JBSimple_choose, g.integral_eq_integral h]; exact MeasureTheory.integral_nonneg h0⟩
theorem proof16 : obligation16 := ⟨by
  unfold meaningful16; exact fun E _ _ X _ z s hs ⟨hf, h⟩ _ => ⟨hs, (MeasureTheory.AEEqFun.integrable_mk hf).1 h⟩, by
  unfold claim16; rintro E _ _ X _ μ f ⟨g, rfl⟩ _ h
  obtain rfl : g = 0 := MeasureTheory.SimpleFunc.ext h
  rw [dite_eq_left ⟨0, rfl⟩, JBSimple_choose]; rw [MeasureTheory.SimpleFunc.integral_eq]
  refine Finset.sum_eq_zero fun x hx => ?_
  obtain ⟨y, rfl⟩ := MeasureTheory.SimpleFunc.mem_range.1 hx; simp⟩
theorem proof17 : obligation17 := ⟨by
  unfold meaningful17; exact fun X _ y _ => inferInstance, by
  unfold claim17; intro X _ μ _; rw [dite_eq_left (inferInstance : MeasureTheory.IsFiniteMeasure μ)]; simp [MeasureTheory.FiniteMeasure.mass]⟩
theorem proof18 : obligation18 := ⟨by
  unfold meaningful18; exact fun X _ y h => ⟨inferInstance, h.ne_zero⟩, by
  unfold claim18; intro X _ μ hμ
  have := MeasureTheory.nonempty_of_isProbabilityMeasure μ
  rw [dite_eq_left ⟨inferInstance, inferInstance⟩]
  let m : MeasureTheory.FiniteMeasure X := ⟨μ, inferInstance⟩
  have h : m ≠ 0 := fun h => hμ.ne_zero μ (congrArg Subtype.val h)
  refine (m.toMeasure_normalize_eq_of_nonzero h).trans ?_
  have h1 : m.mass = 1 := by ext; simp [m, MeasureTheory.FiniteMeasure.mass]
  rw [h1, inv_one, one_smul]; rfl⟩
theorem proof19 : obligation19 := ⟨True.intro, by
  unfold claim19; intro X _ x μ A hA h; subst h; simp [MeasureTheory.diracProba, MeasureTheory.measureReal_def, hA.1, hA.2]⟩

end GapUnblockJB5.Proofs
