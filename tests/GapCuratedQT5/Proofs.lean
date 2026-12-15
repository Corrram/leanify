import GapCuratedQT5.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapCuratedQT5.Proofs
open GapCuratedQT5 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intros; open scoped Bundle in exact Manifold.riemannianEDist_comm⟩
theorem proof1 : obligation1 := ⟨by
  unfold meaningful1; intros; rename_i h _; exact ⟨⟨by assumption, fun t _ => by rw [show _ = fun _ => _ from funext h]; exact contMDiffAt_const⟩, fun _ => le_rfl⟩, by
  unfold claim1; intros; rename_i h _ hs; rw [hs, show _ = fun _ => _ from funext h]; simp [Manifold.pathELength]; left; open scoped Bundle in exact enorm_zero⟩
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intros; rename_i h; obtain ⟨m, rfl⟩ := h; exact MeasurableSet.univ⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intros; rename_i h; obtain ⟨m, _, h⟩ := h; exact ⟨m, h⟩⟩
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intros; rename_i h _ _ hij _ hs; obtain ⟨G, h⟩ := h; rw [← h] at hs ⊢; exact G.mono hij _ hs⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intros; rename_i h _ _ _; obtain ⟨G, h⟩ := h; rw [← h]; exact MeasurableSet.univ⟩
theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intros; rename_i h; exact ⟨h.1, h.2.adapted⟩⟩
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intros; rename_i h; exact ⟨h.1, h.2.stronglyAdapted⟩⟩
theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; intros; rename_i h; exact ⟨h.1, h.2.2.1⟩⟩
theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9; intros; rename_i h; exact ⟨h.1, h.2.1, h.2.2.submartingale⟩⟩
theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10; intros; rename_i h; exact ⟨h.1, h.2.1, h.2.2.supermartingale⟩⟩
theorem proof11 : obligation11 := ⟨True.intro, by
  unfold claim11; intros; rename_i i h; obtain ⟨h, ht⟩ := h; rw [← QTFiltOf_spec h]; have h2 := ht i; simp only [WithTop.coe_le_coe] at h2; exact h2⟩
theorem proof12 : obligation12 := ⟨by
  unfold meaningful12; intros; assumption, by
  unfold claim12; intros; rename_i hq h _ _ hs; rw [hq] at hs; rw [← QTFiltOf_spec h.1]; have := h.2; exact MeasureTheory.Filtration.IsRightContinuous.measurableSet hs⟩
theorem proof13 : obligation13 := ⟨by
  unfold meaningful13; intros; rename_i h _ hμ _ hf; obtain ⟨m, hm, rfl⟩ := h; have e : QTSigOf {s | @MeasurableSet _ m s} = m := MeasurableSpace.generateFrom_measurableSet; have := hμ; exact ⟨⟨m, rfl⟩, ⟨e.le.trans hm, inferInstance⟩, hf⟩, by
  unfold claim13; intros; exact MeasureTheory.integrable_condExp⟩
theorem proof14 : obligation14 := ⟨by
  unfold meaningful14; intros; rename_i h _ hμ _ hf _ _; obtain ⟨m, hm, rfl⟩ := h; have e : QTSigOf {s | @MeasurableSet _ m s} = m := MeasurableSpace.generateFrom_measurableSet; have := hμ; obtain rfl := funext hf; exact ⟨⟨m, rfl⟩, ⟨e.le.trans hm, inferInstance⟩, MeasureTheory.integrable_zero _ _ _, by erw [MeasureTheory.condExp_zero]; simp only [sub_zero]; exact (MeasureTheory.integrable_zero _ ℝ _).congr (Filter.Eventually.of_forall fun _ => by simp)⟩, by
  unfold claim14; intros; rename_i hg; obtain rfl := funext hg; exact ProbabilityTheory.integrable_condVar⟩
theorem proof15 : obligation15 := ⟨True.intro, by
  unfold claim15; intros; rename_i hij h; exact h.indepSets hij⟩

end GapCuratedQT5.Proofs
