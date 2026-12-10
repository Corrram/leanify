import GapSortKT1.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSortKT1.Proofs
open GapSortKT1 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X _ μ E _ _ p f h; have e : f = fun _ => 0 := funext h; subst e; refine ⟨MeasureTheory.aestronglyMeasurable_const, ?_⟩; rw [MeasureTheory.Lp.mem_Lp_iff_memLp]; exact (MeasureTheory.memLp_congr_ae (MeasureTheory.AEEqFun.coeFn_mk _ _)).2 MeasureTheory.MemLp.zero⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro X _ μ E _ _ p f ⟨h, hm, _⟩; exact ⟨h, hm⟩⟩
theorem proof2 : obligation2 := ⟨by unfold meaningful2; intro X _ μ E _ _ p f; exact ⟨le_rfl, fun hp hf => ⟨by simpa using hp, hf⟩⟩, by
  unfold claim2; intro X _ μ E _ _ p f hp hf; exact MeasureTheory.lpNorm_nonneg⟩
theorem proof3 : obligation3 := ⟨by unfold meaningful3; intro X _ μ E _ _ p f; exact ⟨le_rfl, fun hp => by simpa using hp⟩, by
  unfold claim3; intros; exact le_top⟩
theorem proof4 : obligation4 := ⟨by unfold meaningful4; intros; norm_num, by
  unfold claim4; intro X _ μ E _ _ f h; have e : f = fun _ => 0 := funext h; subst e; simp [MeasureTheory.eLpNorm']⟩
theorem proof5 : obligation5 := ⟨by unfold meaningful5; intros; norm_num, by
  unfold claim5; intro X _ μ E _ _ f h; have e : f = fun _ => 0 := funext h; subst e; simp; exact Filter.EventuallyEq.rfl⟩
theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intro X E _ _ p f h; have e : f = fun _ => 0 := funext h; subst e; exact zero_memℓp⟩
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intros; exact le_top⟩
theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; intros; exact le_top⟩
theorem proof9 : obligation9 := ⟨by unfold meaningful9; intro a h; exact h.ne, by
  unfold claim9; intro a h; exact NNReal.coe_nonneg _⟩
theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10; intro a; exact ENat.floor_le_ceil⟩
theorem proof11 : obligation11 := ⟨True.intro, by
  unfold claim11; intro X _ x e; exact Metric.IsSeparated.singleton⟩
theorem proof12 : obligation12 := ⟨by unfold meaningful12; intros; norm_num, by
  unfold claim12; intro X _ _ _ μ; simp [MeasureTheory.levyProkhorovEDist_self]⟩
theorem proof13 : obligation13 := ⟨by unfold meaningful13; intro m v x h; exact h, by
  unfold claim13; intro m v x h; exact ENNReal.ofReal_lt_top⟩
theorem proof14 : obligation14 := ⟨by unfold meaningful14; intro r x h; exact ⟨h.1, le_rfl⟩, by
  unfold claim14; intro r x ⟨h, hx⟩; simp [ProbabilityTheory.exponentialPDF, ProbabilityTheory.exponentialPDFReal, ProbabilityTheory.gammaPDFReal, hx.not_ge]⟩
theorem proof15 : obligation15 := ⟨by unfold meaningful15; intro t r x h; exact ⟨⟨h.1.2, h.1.1⟩, le_rfl⟩, by
  unfold claim15; intro t r x ⟨⟨h1, h2⟩, hx⟩; simp [ProbabilityTheory.paretoPDF, ProbabilityTheory.paretoPDFReal, hx.not_ge]⟩
theorem proof16 : obligation16 := ⟨by unfold meaningful16; intros; norm_num, by
  unfold claim16; intro X _ Y _ y f h; have e : f = fun _ => y := funext h; subst e; rw [ENNReal.ofReal_zero]; exact eHolderNorm_eq_zero.2 fun _ _ => rfl⟩
theorem proof17 : obligation17 := ⟨by unfold meaningful17; intros; norm_num, by
  unfold claim17; intro p h; subst h; simp [ENNReal.conjExponent]; rw [← one_add_one_eq_two, ENNReal.add_sub_cancel_right ENNReal.one_ne_top, inv_one]⟩
theorem proof18 : obligation18 := ⟨by unfold meaningful18; intros; norm_num, by
  unfold claim18; intro X _ Y _ y f h x; have e : f = fun _ => y := funext h; subst e; rw [ENNReal.ofReal_zero]; exact ContinuousAt.oscillation_eq_zero continuousAt_const⟩
theorem proof19 : obligation19 := ⟨by unfold meaningful19; intro t x h; exact h.ne, by
  unfold claim19; intro t x h; exact ENNReal.toReal_nonneg⟩

end GapSortKT1.Proofs
