import GapSortKS2.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSortKS2.Proofs
open GapSortKS2 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro a b h; exact ENNReal.add_lt_top.mpr h⟩
theorem proof1 : obligation1 := ⟨by unfold meaningful1; intro a; norm_num, by
  unfold claim1; intro a h; subst h; exact ENNReal.ofReal_lt_top⟩

theorem proof2 : obligation2 := ⟨by unfold meaningful2; intro a h; exact h.ne, by
  unfold claim2; intro a h; exact ENNReal.toReal_nonneg⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro a; exact le_top⟩

theorem proof4 : obligation4 := ⟨by unfold meaningful4; intro p; norm_num, by
  unfold claim4; intro p h; subst h; rw [ENNReal.ofReal_ofNat]; exact ENNReal.HolderConjugate.instTwoTwo⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intro X _ μ A B h; exact MeasureTheory.measure_mono h⟩

theorem proof6 : obligation6 := ⟨by unfold meaningful6; intros; norm_num, by
  unfold claim6; intro X _ μ ν f A hν h; subst hν; simp only [ENNReal.ofReal_zero] at h ⊢; exact MeasureTheory.withDensity_absolutelyContinuous μ f h⟩
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intro X _ μ f g h; exact MeasureTheory.lintegral_mono h⟩

theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; intros; exact enorm_lt_top⟩
theorem proof9 : obligation9 := ⟨by unfold meaningful9; intros; norm_num, by
  unfold claim9; intro X _ x; simp⟩

theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10; intro X _ A B h; exact Metric.ediam_mono h⟩
theorem proof11 : obligation11 := ⟨by unfold meaningful11; intros; norm_num, by
  unfold claim11; intro X _ x r h; simpa using h⟩

theorem proof12 : obligation12 := ⟨True.intro, by
  unfold claim12; intro X _ x r; simp [Metric.mem_closedEBall]⟩
theorem proof13 : obligation13 := ⟨by unfold meaningful13; intros; norm_num, by
  unfold claim13; intro X _ A x h; simpa using Metric.infEDist_zero_of_mem h⟩

theorem proof14 : obligation14 := ⟨by unfold meaningful14; intros; norm_num, by
  unfold claim14; intro X _ A; simp⟩
theorem proof15 : obligation15 := ⟨True.intro, by
  unfold claim15; intro X _ x; show Set.einfsep ({x} : Set X) = ⊤; exact Set.einfsep_singleton⟩

theorem proof16 : obligation16 := ⟨by unfold meaningful16; intro X _ μ ν g x h; exact h, by
  unfold claim16; intro X _ μ ν g x h hg; exact le_top⟩
theorem proof17 : obligation17 := ⟨by unfold meaningful17; intros; norm_num, by
  unfold claim17; intro X _ μ f h; have e : f = fun _ => 0 := (funext fun x => by simpa using h x); subst e; simp [MeasureTheory.laverage]⟩

theorem proof18 : obligation18 := ⟨by unfold meaningful18; intro X _ μ Y h; exact ⟨le_refl _, h⟩, by
  unfold claim18; intro X _ μ Y h; norm_num⟩
end GapSortKS2.Proofs
