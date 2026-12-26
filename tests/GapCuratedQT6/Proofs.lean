import GapCuratedQT6.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapCuratedQT6.Proofs
open GapCuratedQT6 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intros; rename_i h; obtain ⟨h, hm, hf, hi⟩ := h; exact ⟨h, hm, hf, hi.symm⟩⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intros; rename_i h; obtain ⟨h, hm, hf, hi⟩ := h; exact ⟨h, hm, hf, hi.symm⟩⟩
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intros; rename_i h; obtain ⟨h, hm, hf, hi⟩ := h; exact ⟨h, hm, hf, ProbabilityTheory.Kernel.IndepSets.symm hi⟩⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intros; rename_i hij _ h; obtain ⟨h, hm, hf, hi⟩ := h; exact ⟨h, hm, hf, hi.condIndepFun hij⟩⟩
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intros; rename_i h; obtain ⟨h, hm, hf, hi⟩ := h; exact ⟨h, hm, hf, hi.condIndepSets (by assumption)⟩⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intros; rename_i hij _ h; obtain ⟨h, hm, hf, hi⟩ := h; exact ⟨h, hm, hf, ProbabilityTheory.Kernel.iIndep.indep hi hij⟩⟩
theorem proof6 : obligation6 := ⟨by
  unfold meaningful6; intros; rename_i hμ _ h _; have := hμ; exact ⟨h, inferInstance⟩, by
  unfold claim6; intros; rename_i hμ _ h _; have := hμ; unfold QTCondKernelAux; split <;> infer_instance⟩
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intros; rename_i h; exact h.2.1⟩
theorem proof8 : obligation8 := ⟨by
  unfold meaningful8; intros; rename_i h _ hμ _ hf; have := hμ; exact ⟨⟨1, by simp⟩, h, inferInstance, fun n => by rw [show _ = fun _ => (0 : ℝ) from funext (hf n ⟨⟨n, by simp⟩, Nat.cast_nonneg n⟩)]; exact MeasureTheory.integrable_zero _ _ _⟩, by
  unfold claim8; intros; unfold MeasureTheory.predictablePart; exact MeasureTheory.integrable_finsetSum' _ fun _ _ => MeasureTheory.integrable_condExp⟩
theorem proof9 : obligation9 := ⟨by
  unfold meaningful9; intros; rename_i h _ hμ _ hf; have := hμ; exact ⟨⟨1, by simp⟩, h, inferInstance, fun n => by rw [show _ = fun _ => (0 : ℝ) from funext (hf n ⟨⟨n, by simp⟩, Nat.cast_nonneg n⟩)]; exact MeasureTheory.integrable_zero _ _ _⟩, by
  unfold claim9; intros; rename_i hf; exact MeasureTheory.integrable_martingalePart (fun n => by rw [show _ = fun _ => (0 : ℝ) from funext (hf n ⟨⟨n, by simp⟩, Nat.cast_nonneg n⟩)]; exact MeasureTheory.integrable_zero _ _ _) _⟩
theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10; intros; rename_i h; exact h.1.unique h.2⟩
theorem proof11 : obligation11 := ⟨True.intro, by
  unfold claim11; intros; rename_i h; exact h.multipliable⟩
theorem proof12 : obligation12 := ⟨by
  unfold meaningful12; intros; rename_i h; exact ⟨inferInstance, h.multipliable⟩, by
  unfold claim12; intros; rename_i h; exact h.tprod_eq⟩
theorem proof13 : obligation13 := ⟨True.intro, by
  unfold claim13; intros; rename_i h; simp only [h]; exact hasSum_zero⟩
theorem proof14 : obligation14 := ⟨True.intro, by
  unfold claim14; intros; rename_i h; simp only [h]; exact hasSum_zero⟩
theorem proof15 : obligation15 := ⟨True.intro, by
  unfold claim15; intros; rename_i h; simp only [h]; exact hasSum_zero⟩
theorem proof16 : obligation16 := ⟨by
  unfold meaningful16; intros; rename_i h _ hf _ hg _; exact ⟨h.1, h.2, ⟨0, (funext hf).symm⟩, ⟨0, (funext hg).symm⟩⟩, by
  unfold claim16; intros; rename_i hf _ hg _ hs; have e := funext hf; subst e; rw [hs, show (fun _ => (0 : ℝ)) = ⇑(0 : StrongDual ℝ _) from rfl, QTFunctionalOf_coe]; simp⟩

end GapCuratedQT6.Proofs
