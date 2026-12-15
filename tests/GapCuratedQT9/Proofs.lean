import GapCuratedQT9.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapCuratedQT9.Proofs
open GapCuratedQT9 Leanify.Types

theorem defined0 : wellDefined0 := trivial

theorem proof0 : obligation0 := ⟨by
  unfold meaningful0; intros; rename_i hf _ _; exact ⟨0, (funext hf).symm⟩, by
  unfold claim0; intros; rename_i hg; obtain rfl := funext hg; unfold QTExtendAux; split; exacts [⟨_, rfl⟩, ⟨0, rfl⟩]⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intros; rename_i h _ _ hab; obtain ⟨F, rfl⟩ := h; exact F.mono hab⟩
theorem proof2 : obligation2 := ⟨by
  unfold meaningful2; intros; exact ⟨by assumption, fun _ => le_rfl⟩, by
  unfold claim2; intros; rename_i hs; rw [hs, show S _ = (∅ : Set ℝ) from Set.eq_empty_of_forall_notMem fun x h => absurd (h.1.trans_le h.2) (lt_irrefl _)]; simp⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intros; rename_i h _; obtain ⟨F, rfl⟩ := h; exact F.map_add_one _⟩
theorem proof4 : obligation4 := ⟨by
  unfold meaningful4; intros; rename_i h; exact ⟨1, (funext h).symm⟩, by
  unfold claim4; intros; rename_i h; have e := funext h; subst e; have h1 : ∃ F : CircleDeg1Lift, ⇑F = fun x => x := ⟨1, rfl⟩; unfold QTLiftAux; rw [dite_eq_left h1, show Classical.choose h1 = 1 from DFunLike.coe_injective (Classical.choose_spec h1)]; exact CircleDeg1Lift.translationNumber_one⟩
theorem proof5 : obligation5 := ⟨by
  unfold meaningful5; intros; assumption, by
  unfold claim5; intros; rename_i hT _ _ hm; have : Fact ((0 : ℝ) < _) := ⟨hT⟩; rw [hm, dite_eq_left hT]; exact MeasureTheory.measureReal_le_one⟩
theorem proof6 : obligation6 := ⟨by
  unfold meaningful6; intros; assumption, by
  unfold claim6; intros; rename_i hT _ _ h; have : Fact ((0 : ℝ) < _) := ⟨hT⟩; rw [h, dite_eq_left hT]; exact AddCircle.liftIoc_coe_apply ⟨by linarith, le_rfl⟩⟩
theorem proof7 : obligation7 := ⟨by
  unfold meaningful7; intros; assumption, by
  unfold claim7; intros; rename_i hT _ _ h; have : Fact ((0 : ℝ) < _) := ⟨hT⟩; rw [h, dite_eq_left hT]; exact AddCircle.liftIco_coe_apply ⟨le_rfl, by linarith⟩⟩
theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; intros; rename_i h; obtain ⟨B, rfl⟩ := h; exact B.orthonormal.linearIndependent.injective⟩
theorem proof9 : obligation9 := ⟨by
  unfold meaningful9; intros; assumption, by
  unfold claim9; intros; rename_i h; exact ⟨_, fun φ => by rw [h, QTOfTempered_coe]⟩⟩
theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10; intros; rename_i h; exact h.2.1⟩

end GapCuratedQT9.Proofs
