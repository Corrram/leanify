import GapMiscMP2.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapMiscMP2.Proofs
open GapMiscMP2 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro R _ X Y f i p h; subst h; simp⟩
theorem proof1 : obligation1 := ⟨by unfold meaningful1; intros; assumption, by
  unfold claim1; intro R _ X Y f hf p q h; subst h
  rw [dite_eq_left_of_eq_true (eq_true hf)]; exact MvPolynomial.killCompl_rename_app hf p⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro R _ S _ _ X x i p h; subst h; simp⟩
theorem proof3 : obligation3 := ⟨by unfold meaningful3; intros; assumption, by
  unfold claim3; intro R _ S _ f hf X a p h; subst h; obtain ⟨ψ, rfl⟩ := hf; rw [XAt_coe]; simp⟩

theorem proof4 : obligation4 := ⟨by unfold meaningful4; intros; assumption, by
  unfold claim4; intro R _ S _ f hf X x i p h; subst h; obtain ⟨ψ, rfl⟩ := hf; rw [XAt_coe]; simp⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intro R _ M _ X w m p; exact MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous m p⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intro R _ M _ X w m p h; rw [MvPolynomial.mem_weightedHomogeneousSubmodule]; exact h⟩
theorem proof7 : obligation7 := ⟨by unfold meaningful7; intro K _ E _ _ f z n hn h; obtain ⟨hm, k, rfl, hk⟩ := h; exact ⟨hm, by simp [hk]⟩, by
  unfold claim7; intro K _ E _ _ f z n hn h; obtain ⟨hm, k, rfl, hk⟩ := h; simp [hk]⟩

theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; intro K _ E _ _ f z h; exact h.1⟩
theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9; intro I _ X Y f τ x j h; simp [MeasureTheory.stoppedValue, h]⟩

theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10; intro I _ X Y f τ x j h; simp [MeasureTheory.stoppedProcess, min_eq_left (WithTop.coe_le_coe.mpr h)]⟩
theorem proof11 : obligation11 := ⟨True.intro, by
  unfold claim11; intro I _ X Y f B n x h; simp only [MeasureTheory.hittingAfter]
  rw [ite_eq_left_of_eq_true _ _ (eq_true (⟨n, le_rfl, h⟩ : ∃ j, n ≤ j ∧ f j x ∈ B))]
  exact congrArg _ (IsLeast.csInf_eq ⟨⟨le_rfl, h⟩, fun i hi => hi.1⟩)⟩

theorem proof12 : obligation12 := ⟨True.intro, by
  unfold claim12; intro I _ X Y _ f r j x h; simp only [MeasureTheory.leastGE, MeasureTheory.hittingAfter]
  rw [ite_eq_left_of_eq_true _ _ (eq_true (⟨j, bot_le, h⟩ : ∃ i, ⊥ ≤ i ∧ f i x ∈ Set.Ici r))]
  exact WithTop.coe_le_coe.mpr (csInf_le ⟨⊥, fun i _ => bot_le⟩ ⟨bot_le, h⟩)⟩
theorem proof13 : obligation13 := ⟨by unfold meaningful13; intro x y h; exact Or.inl h, by
  unfold claim13; intro x y h; simp only [polarCoord_apply]; exact Real.le_sqrt_of_sq_le (by nlinarith)⟩

theorem proof14 : obligation14 := ⟨True.intro, by
  unfold claim14; intro E _ _ x y h; subst h
  have := (OpenPartialHomeomorph.univUnitBall (E := E)).map_source (Set.mem_univ x)
  rw [OpenPartialHomeomorph.univUnitBall_target, mem_ball_zero_iff] at this; exact this⟩
theorem proof15 : obligation15 := ⟨by unfold meaningful15; intro R _ _ _ x hx; exact hx, by
  unfold claim15; intro R _ _ _ x hx; exact Nat.cast_nonneg _⟩

theorem proof16 : obligation16 := ⟨True.intro, by
  unfold claim16; intro V G e f h; obtain ⟨he, _, _⟩ := h; exact he⟩
end GapMiscMP2.Proofs
