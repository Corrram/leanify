import GapUnblockJB1.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1.Proofs
open GapUnblockJB1 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; exact fun f h => h.isBoundedAtImInfty⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro f c hc; subst hc; rw [Complex.ofReal_zero]; exact Iff.rfl⟩
theorem proof2 : obligation2 := ⟨by
  unfold meaningful2; exact fun _ _ h => ⟨_, h⟩, by
  unfold claim2; exact fun f c h => h.limUnder_eq⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; exact fun f c k _ h => ⟨h.1, fun g hg => (h.2 g hg).isBoundedAtImInfty⟩⟩
theorem const_ok (c : ℂ) : (0:ℝ) < 1 ∧ (∀ τ : ℂ, 0 < τ.im → (fun _ : ℂ => c) (τ + ((1:ℝ):ℂ)) = (fun _ : ℂ => c) τ) ∧
    DifferentiableOn ℂ (fun _ : ℂ => c) {τ : ℂ | 0 < τ.im} ∧ UpperHalfPlane.IsBoundedAtImInfty (JBOnUpper fun _ => c) :=
  ⟨one_pos, fun _ _ => rfl, differentiableOn_const _, Filter.const_boundedAtFilter _ _⟩
theorem cusp_one : UpperHalfPlane.cuspFunction 1 (1 : UpperHalfPlane → ℂ) = 1 := by
  ext q
  rcases eq_or_ne q 0 with rfl | hq
  · simpa [UpperHalfPlane.cuspFunction, Function.Periodic.cuspFunction] using! tendsto_const_nhds.limUnder_eq
  · simp [UpperHalfPlane.cuspFunction, Function.Periodic.cuspFunction_eq_of_nonzero _ _ hq]
theorem proof4 : obligation4 := ⟨by
  unfold meaningful4; intro c f hf; obtain rfl : f = fun _ => c := funext hf
  exact ⟨⟨0, by simp⟩, const_ok c⟩, by
  unfold claim4; intro c f hf; obtain rfl : f = fun _ => c := funext hf
  have h : JBOnUpper (fun _ => c) = c • (1 : UpperHalfPlane → ℂ) := by ext; simp [JBOnUpper]
  rw [h, UpperHalfPlane.qExpansion_smul (by rw [cusp_one]; exact analyticAt_const), UpperHalfPlane.qExpansion_one]
  simp⟩
theorem proof5 : obligation5 := ⟨by
  unfold meaningful5; intro q hq c f hf; obtain rfl : f = fun _ => c := funext hf
  exact ⟨const_ok c, hq.1⟩, by
  unfold claim5; intro q hq c f hf
  have h0 : q ≠ 0 := by simpa using hq.2
  rw [UpperHalfPlane.cuspFunction, Function.Periodic.cuspFunction_eq_of_nonzero _ _ h0]; simp [JBOnUpper, hf]⟩
theorem proof6 : obligation6 := ⟨by
  unfold meaningful6; exact fun _ hx _ hy _ _ _ => ⟨hx, hy⟩, by
  unfold claim6; intro k _ τ hτ f g hg
  rw [dite_eq_left hτ]; simp [UpperHalfPlane.petersson, JBOnUpper, hg]⟩
theorem proof7 : obligation7 := ⟨by
  unfold meaningful7; exact fun x y hy z hz => ⟨hy, by rw [funext hz]; exact differentiableAt_const _⟩, by
  unfold claim7; intro c τ hτ f hf; obtain rfl : f = fun _ => c := funext hf
  rw [dite_eq_left hτ, show JBOnUpper (fun _ => c) = fun _ => c from rfl, Derivative.normalizedDerivOfComplex_const]; simp⟩
theorem proof8 : obligation8 := ⟨by
  unfold meaningful8; exact fun x hx y hy z s => ⟨hy, fun _ => ⟨⟨hy, by rw [funext hx]; exact differentiableAt_const _⟩, by norm_num, by norm_num⟩⟩, by
  unfold claim8; intro f hf τ hτ k E hE; obtain rfl : f = fun _ => ((1:ℝ):ℂ) := funext hf
  rw [dite_eq_left hτ] at hE ⊢; subst hE
  rw [Derivative.serreDerivative_apply, show JBOnUpper (fun _ => ((1:ℝ):ℂ)) = fun _ => ((1:ℝ):ℂ) from rfl, Derivative.normalizedDerivOfComplex_const]
  push_cast; simp only [Pi.zero_apply]; ring⟩
theorem proof9 : obligation9 := ⟨by
  unfold meaningful9; exact fun x hx y => ⟨hx, fun _ z => ⟨hx, fun _ => by norm_num⟩⟩, by
  unfold claim9; intro τ hτ E hE G hG; rw [dite_eq_left hτ] at hE hG; subst hE hG
  rw [EisensteinSeries.E2, Pi.smul_apply, riemannZeta_two, smul_eq_mul]
  have h : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast; field_simp; try norm_num⟩
theorem proof10 : obligation10 := ⟨by
  unfold meaningful10; exact fun x hx _ => hx, by
  unfold claim10; intro τ hτ d hd; rw [dite_eq_left hτ] at hd; subst hd; simpa using ModularForm.discriminant_ne_zero _⟩
theorem proof11 : obligation11 := ⟨by
  unfold meaningful11; exact fun x hx _ _ => hx, by
  unfold claim11; intro τ hτ e he; subst he; rw [dite_eq_left hτ]; simp [ModularForm.discriminant, Leanify.Complex.powNat]⟩
theorem proof12 : obligation12 := ⟨by
  unfold meaningful12; exact fun x hx => ⟨hx, le_rfl⟩, by
  unfold claim12; intro τ hτ; rw [dite_eq_left hτ, UpperHalfPlane.center_zero]⟩
theorem proof13 : obligation13 := ⟨True.intro, by
  unfold claim13; exact fun τ h => ⟨h.1, ModularGroup.fdo_subset_fd h.2⟩⟩
theorem ind {τ : ℂ} (h : 0 < τ.im) : LinearIndependent ℝ ![τ, ((1:ℝ):ℂ)] := by
  rw [LinearIndependent.pair_iff]; intro s t hst
  have him := congrArg Complex.im hst; have hre := congrArg Complex.re hst
  simp at him hre
  have hs : s = 0 := him.resolve_right h.ne'
  subst hs; simpa using hre
theorem proof14 : obligation14 := ⟨by
  unfold meaningful14; exact fun x hx _ _ => ind hx, by
  unfold claim14; intro τ hτ L hL; rw [hL, dite_eq_left (ind hτ)]
  exact Submodule.add_mem _ (PeriodPair.ω₁_mem_lattice ⟨τ, ((1:ℝ):ℂ), ind hτ⟩) (PeriodPair.ω₂_mem_lattice ⟨τ, ((1:ℝ):ℂ), ind hτ⟩)⟩
theorem proof15 : obligation15 := ⟨by
  unfold meaningful15; intro x hx y; refine ⟨fun _ => ind hx, fun hy z hz => ?_⟩
  simp only [dite_eq_left (ind hx)] at hy
  exact ⟨⟨ind hx, fun h => hz.2 ((hy _).2 h)⟩, ⟨ind hx, fun h => hz.1 ((hy _).2 h)⟩⟩, by
  unfold claim15; intro τ hτ L _ z _; rw [dite_eq_left (ind hτ), dite_eq_left (ind hτ)]; exact PeriodPair.weierstrassP_neg _ _⟩
theorem proof16 : obligation16 := ⟨by
  unfold meaningful16; intro x hx y; refine ⟨fun _ => ind hx, fun hy z hz => ?_⟩
  simp only [dite_eq_left (ind hx)] at hy
  exact ⟨⟨ind hx, fun h => hz.2 ((hy _).2 h)⟩, ⟨ind hx, fun h => hz.1 ((hy _).2 h)⟩⟩, by
  unfold claim16; intro τ hτ L _ z _; rw [dite_eq_left (ind hτ), dite_eq_left (ind hτ)]
  exact PeriodPair.derivWeierstrassP_add_coe _ z ⟨_, PeriodPair.ω₂_mem_lattice ⟨τ, ((1:ℝ):ℂ), ind hτ⟩⟩⟩
theorem proof17 : obligation17 := ⟨by
  unfold meaningful17; intro x hx y; refine ⟨fun _ => ind hx, fun hy z hz => ?_⟩
  simp only [dite_eq_left (ind hx)] at hy
  have h : ∃ h : LinearIndependent ℝ ![x, ((1:ℝ):ℂ)], z ∉ (⟨x, ((1:ℝ):ℂ), h⟩ : PeriodPair).lattice := ⟨ind hx, fun h => hz ((hy _).2 h)⟩
  exact fun _ => ⟨h, fun _ _ => ⟨h, fun _ _ => ⟨ind hx, fun _ _ => ind hx⟩⟩⟩, by
  unfold claim17; intro τ hτ L hL z hz p hp d hd a ha b hb
  rw [dite_eq_left (ind hτ)] at hp hd ha hb
  have h := PeriodPair.derivWeierstrassP_sq ⟨τ, ((1:ℝ):ℂ), ind hτ⟩ z (fun h => hz ((hL z).2 (by rw [dite_eq_left (ind hτ)]; exact h)))
  subst hp hd ha hb; simpa [Leanify.Complex.powNat] using h⟩
theorem proof18 : obligation18 := ⟨by
  unfold meaningful18; exact fun x hx => ⟨ind hx, 3, le_rfl, by norm_num⟩, by
  unfold claim18; intro τ hτ; rw [dite_eq_left (ind hτ), show ⌊(3:ℝ)⌋₊ = 3 by norm_num, PeriodPair.G_eq_zero_of_odd _ 3 (by decide)]; simp⟩
theorem proof19 : obligation19 := ⟨by
  unfold meaningful19; exact fun x hx => ⟨by simpa using hx, by simpa using hx⟩, by
  unfold claim19; intro s _
  rw [show (((1:ℝ)) : UnitAddCircle) = ((0:ℝ) : UnitAddCircle) by simp]⟩

end GapUnblockJB1.Proofs
