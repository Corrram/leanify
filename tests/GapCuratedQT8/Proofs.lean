import GapCuratedQT8.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapCuratedQT8.Proofs
open GapCuratedQT8 Leanify.Types

theorem proof0 : obligation0 := ⟨by
  unfold meaningful0; intros; rename_i hμ _ hf _; have := hμ; exact ⟨inferInstance, 0, (funext hf).symm⟩, by
  unfold claim0; intros; rename_i hμ _ hf _ hs; have := hμ; have e := funext hf; subst e; rw [hs, show (fun _ => (0 : ℝ)) = ⇑(0 : StrongDual ℝ _) from rfl, QTFunctionalOf_coe]; rcases hμ.measure_univ with h | h <;> simp [MeasureTheory.charFunDual, MeasureTheory.Measure.real, h]⟩
theorem proof1 : obligation1 := ⟨by
  unfold meaningful1; intros; rename_i h _; exact ⟨h.ne', 0, by simp⟩, by
  unfold claim1; intros; subst_vars; simp⟩
theorem proof2 : obligation2 := ⟨by
  unfold meaningful2; intros; rename_i h _; exact h.ne', by
  unfold claim2; intros; subst_vars; simp⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intros; rename_i h _ hf _ hg; obtain ⟨u, hu⟩ := h; obtain ⟨φ, rfl⟩ := hf; rw [show _ = ⇑(-φ) from funext hg, ← hu, ← hu, map_neg]⟩
theorem proof4 : obligation4 := ⟨by
  unfold meaningful4; intros; rename_i hT _ hg _ _; refine ⟨?_, hT⟩; rw [show _ = fun _ => _ from funext hg]; fun_prop, by
  unfold claim4; intros; rename_i h; exact ⟨_, fun φ => by rw [h, QTOfTempered_coe]⟩⟩
theorem proof5 : obligation5 := ⟨by
  unfold meaningful5; intros; rename_i hT _ hg _ _; refine ⟨?_, hT⟩; rw [show _ = fun _ => _ from funext hg]; fun_prop, by
  unfold claim5; intros; rename_i h; exact ⟨_, fun φ => by rw [h, QTOfTempered_coe]⟩⟩
theorem proof6 : obligation6 := ⟨by
  unfold meaningful6; intros; rename_i hg hμ; refine ⟨by assumption, hμ, ?_⟩; rw [show _ = fun _ => _ from funext hg]; simp, by
  unfold claim6; intros; rename_i p hp E _ _ _ _ _ μ g hg hμ; have h : MeasureTheory.MemLp g (ENNReal.ofReal p) μ := by rw [show g = fun _ => _ from funext hg]; simp
  unfold QTTemperedOfFunAux; rw [dite_eq_left ⟨hp, hμ, h⟩]; exact ⟨_, fun φ => by rw [QTOfTempered_coe]⟩⟩

end GapCuratedQT8.Proofs
