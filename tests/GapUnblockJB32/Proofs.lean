import GapUnblockJB32.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB32.Proofs
open GapUnblockJB32 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; rintro X _ Y _ γ ⟨x, y, p, h⟩ f hf
  exact ⟨f x, f y, p.map hf, fun t => congrArg f (h t)⟩⟩
theorem jbends {X : Type} [TopologicalSpace X] {g : ℝ → X} {x y : X} (p : Path x y) (h : ∀ t : unitInterval, p t = g t) : g 0 = x ∧ g 1 = y :=
  ⟨by have := h 0; simpa using this.symm, by have := h 1; simpa using this.symm⟩
theorem jbtrans {X : Type} [TopologicalSpace X] {g h : ℝ → X} {x y z : X} (p : Path x y) (q : Path y z) (hp : ∀ t : unitInterval, p t = g t)
    (hq : ∀ t : unitInterval, q t = h t) (t : unitInterval) : p.trans q t = if (t : ℝ) ≤ 1 / 2 then g (2 * t) else h (2 * t - 1) := by
  rw [Path.trans_apply]
  split_ifs with c
  · exact hp _
  · exact hq _
theorem jbsymm {X : Type} [TopologicalSpace X] {g : ℝ → X} {x y : X} (p : Path x y) (hp : ∀ t : unitInterval, p t = g t) (t : unitInterval) : p.symm t = g (1 - t) := by
  rw [Path.symm_apply]; exact hp _
theorem proof1 : obligation1 := ⟨by
  unfold meaningful1; rintro X _ y h z ⟨h1, h2⟩; exact ⟨h, h1, h2⟩, by
  unfold claim1; rintro X _ γ ⟨x, y, p, hp⟩ δ ⟨⟨y', z, q, hq⟩, h⟩
  obtain rfl : y = y' := by rw [← (jbends p hp).2, h, (jbends q hq).1]
  exact ⟨x, z, p.trans q, jbtrans p q hp hq⟩⟩
theorem proof2 : obligation2 := ⟨by
  unfold meaningful2; intro X _ y h; exact h, by
  unfold claim2; rintro X _ γ ⟨x, y, p, hp⟩; exact ⟨y, x, p.symm, jbsymm p hp⟩⟩
theorem proof3 : obligation3 := ⟨by
  unfold meaningful3; rintro X _ y ⟨a, b, p, hp⟩ z _ s; exact ⟨fun _ => ⟨a, b, p, hp⟩, fun hs _ _ => ⟨⟨a, b, p, hp⟩, ⟨b, a, p.symm, fun t => (jbsymm p hp t).trans (hs _).symm⟩, by rw [hs]; norm_num⟩⟩, by
  unfold claim3; rintro X _ γ ⟨a, b, p, hp⟩ x rfl δ hδ η hη c hc
  refine ⟨a, a, p.trans p.symm, Path.refl a, fun t => ?_, fun t => ?_, ⟨(Path.Homotopy.reflTransSymm p).symm⟩⟩
  · rw [hη]; exact jbtrans p p.symm hp (fun t => (jbsymm p hp t).trans (hδ _).symm) t
  · rw [hc, (jbends p hp).1]; rfl⟩
theorem proof4 : obligation4 := ⟨by
  unfold meaningful4; rintro X _ y ⟨a, b, p, hp⟩ z hz s hs; exact ⟨⟨a, b, p, hp⟩, ⟨z, z, Path.refl z, fun t => (hs _).symm⟩, by rw [hs, hz]⟩, by
  unfold claim4; rintro X _ γ ⟨a, b, p, hp⟩ y rfl c hc
  refine ⟨a, b, p.trans (Path.refl b), p, jbtrans p _ hp (fun t => ?_), hp, ⟨Path.Homotopy.transRefl p⟩⟩
  rw [hc, (jbends p hp).2]; rfl⟩
theorem jbends2 {X : Type} [TopologicalSpace X] {g : ℝ → X} {x y : X} (p : Path x y) (h : ∀ t : unitInterval, p t = g t) : g 0 = x ∧ g 1 = y :=
  ⟨by have := h 0; simpa using this.symm, by have := h 1; simpa using this.symm⟩
theorem jbtrans2 {X : Type} [TopologicalSpace X] {g h : ℝ → X} {x y z : X} (p : Path x y) (q : Path y z) (hp : ∀ t : unitInterval, p t = g t)
    (hq : ∀ t : unitInterval, q t = h t) (t : unitInterval) : p.trans q t = if (t : ℝ) ≤ 1 / 2 then g (2 * t) else h (2 * t - 1) := by
  rw [Path.trans_apply]
  split_ifs with c
  · exact hp _
  · exact hq _
theorem jbsymm2 {X : Type} [TopologicalSpace X] {g : ℝ → X} {x y : X} (p : Path x y) (hp : ∀ t : unitInterval, p t = g t) (t : unitInterval) : p.symm t = g (1 - t) := by
  rw [Path.symm_apply]; exact hp _
theorem jbcurveuniq {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : ℝ → E} {w : E → E → ℝ} {x y x' y' : E} (p : Path x y) (p' : Path x' y') (η η' : E → E →L[ℝ] ℝ)
    (hp : ∀ t : unitInterval, p t = g t) (hp' : ∀ t : unitInterval, p' t = g t) (h : ∀ x v, η x v = w x v) (h' : ∀ x v, η' x v = w x v) :
    x = x' ∧ y = y' ∧ p ≍ p' ∧ η = η' := by
  obtain rfl : x = x' := by rw [← (jbends2 p hp).1, (jbends2 p' hp').1]
  obtain rfl : y = y' := by rw [← (jbends2 p hp).2, (jbends2 p' hp').2]
  refine ⟨rfl, rfl, heq_of_eq (Path.ext (funext fun t => (hp t).trans (hp' t).symm)), ?_⟩
  funext x; ext v; rw [h, h']
theorem jbcurveval {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : ℝ → E} {w : E → E → ℝ} {x y : E} (p : Path x y) (η : E → E →L[ℝ] ℝ)
    (hp : ∀ t : unitInterval, p t = g t) (h : ∀ x v, η x v = w x v) (hi : CurveIntegrable η p) : JBCurveIntegralOf w g = curveIntegral η p := by
  have H : ∃ (x y : E) (p : Path x y) (η : E → E →L[ℝ] ℝ), (∀ t : unitInterval, p t = g t) ∧ (∀ x v, η x v = w x v) ∧ CurveIntegrable η p := ⟨x, y, p, η, hp, h, hi⟩
  unfold JBCurveIntegralOf
  rw [dite_eq_left H]
  have s := H.choose_spec.choose_spec.choose_spec.choose_spec
  generalize H.choose_spec.choose_spec.choose_spec.choose = η' at s ⊢
  generalize H.choose_spec.choose_spec.choose = p' at s ⊢
  generalize H.choose_spec.choose = y' at p' s ⊢
  generalize H.choose = x' at p' s ⊢
  obtain ⟨rfl, rfl, e, rfl⟩ := jbcurveuniq p p' η η' hp s.1 h s.2.1
  rw [eq_of_heq e]
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; rintro X _ _ γ ⟨a, b, p, hp⟩ δ ⟨⟨⟨a', b', q, hq⟩, h0⟩, h1⟩
  obtain rfl : a = a' := by rw [← (jbends2 p hp).1, h0, (jbends2 q hq).1]
  obtain rfl : b = b' := by rw [← (jbends2 p hp).2, h1, (jbends2 q hq).2]
  exact ⟨a, b, p, q, hp, hq, SimplyConnectedSpace.paths_homotopic p q⟩⟩
theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; rintro X _ E _ p cov γ ⟨a, b, P, hP⟩ δ ⟨⟨a', b', Q, hQ⟩, h0⟩ ⟨x, y, R, S, hR, hS, hh⟩
  obtain rfl : a = a' := by rw [← (jbends2 P hP).1, h0, (jbends2 Q hQ).1]
  have k : (P.toContinuousMap).HomotopicRel (Q.toContinuousMap) {0, 1} := by
    refine (cov.homotopicRel_iff_comp (S := ({0, 1} : Set unitInterval)) ⟨(0 : unitInterval), Or.inl rfl, by simp⟩).2 ?_
    have e1 : ContinuousMap.comp ⟨p, cov.continuous⟩ P.toContinuousMap = R.toContinuousMap := by
      ext t; exact (congrArg p (hP t)).trans (hR t).symm
    have e2 : ContinuousMap.comp ⟨p, cov.continuous⟩ Q.toContinuousMap = S.toContinuousMap := by
      ext t; exact (congrArg p (hQ t)).trans (hS t).symm
    rw [e1, e2]; exact hh
  have := k.some
  have e := (this.eq_fst 0 (Or.inr rfl : (1 : unitInterval) ∈ ({0, 1} : Set unitInterval))).symm.trans (this.eq_snd 0 (Or.inr rfl))
  have hP1 := hP 1; have hQ1 := hQ 1
  simp only [Set.Icc.coe_one] at hP1 hQ1
  rw [← hP1, ← hQ1]
  exact e⟩
theorem proof7 : obligation7 := ⟨by
  unfold meaningful7; intro X _ E _ z hz s hs t ht _ _; exact ⟨hz, ht, hs⟩, by
  unfold claim7; rintro X _ E _ p cov γ ⟨x, y, P, hP⟩ a ha δ hδ
  have H : ∃ l : C(unitInterval, E), l 0 = a ∧ ∀ t : unitInterval, p (l t) = γ t := by
    obtain ⟨l, h1, h2⟩ := cov.exists_path_lifts P.toContinuousMap a (by rw [ha]; exact (hP 0).trans (by simp))
    exact ⟨l, h2, fun t => (congrFun h1 t).trans (hP t)⟩
  have s := (Classical.choose_spec H).2 1
  rw [hδ, dite_eq_left H, Set.IccExtend_of_right_le _ _ le_rfl]
  simpa using s⟩
theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; rintro E _ _ γ _ ω _ ψ _ χ _ h ⟨⟨x, y, p, η, hp, hη, hi⟩, x', y', p', η', hp', hη', hi'⟩
  obtain rfl : x = x' := by rw [← (jbends2 p hp).1, (jbends2 p' hp').1]
  obtain rfl : y = y' := by rw [← (jbends2 p hp).2, (jbends2 p' hp').2]
  obtain rfl : p = p' := Path.ext (funext fun t => (hp t).trans (hp' t).symm)
  exact ⟨x, y, p, η + η', hp, fun x v => by rw [h, ← hη, ← hη']; rfl, hi.add hi'⟩⟩
theorem proof9 : obligation9 := ⟨by
  unfold meaningful9; rintro _ E _ _ y _ z _ s; exact ⟨fun _ => ‹_›, fun hs h => ⟨h, fun _ => by
    obtain ⟨x, w, p, η, hp, hη, hi⟩ := h
    exact ⟨w, x, p.symm, η, fun u => (jbsymm2 p hp u).trans (hs _).symm, hη, hi.symm⟩⟩⟩, by
  unfold claim9; rintro c E _ _ γ _ ω _ δ hδ ⟨x, y, p, η, hp, hη, hi⟩ rfl
  have h1 := jbcurveval p η hp hη hi
  have h2 := jbcurveval (g := δ) p.symm η (fun u => (jbsymm2 p hp u).trans (hδ _).symm) hη hi.symm
  exact h2.trans ((curveIntegral_symm η p).trans (congrArg Neg.neg h1).symm)⟩
theorem proof10 : obligation10 := ⟨by
  unfold meaningful10; rintro E _ _ y h z _ s ⟨h1, h2⟩ _ _; exact ⟨h, h1, h2.symm⟩, by
  unfold claim10; rintro E _ _ γ _ ω _ δ ⟨_, h01⟩ ζ hζ ⟨x, y, p, η, hp, hη, hi⟩ ⟨y', z, q, η', hq, hη', hi'⟩
  obtain rfl : y = y' := by rw [← (jbends2 p hp).2, ← h01, (jbends2 q hq).1]
  obtain rfl : η = η' := by funext x; ext v; rw [hη, hη']
  exact ⟨x, z, p.trans q, η, fun t => (jbtrans2 p q hp hq t).trans (hζ _).symm, hη, hi.trans hi'⟩⟩
theorem proof11 : obligation11 := ⟨True.intro, by
  unfold claim11; rintro r _ E _ _ F _ _ f x p _ ⟨q, h, hb⟩; exact ⟨q, h, hb.hasFPowerSeriesAt⟩⟩
theorem proof12 : obligation12 := ⟨True.intro, by
  unfold claim12; rintro E _ _ F _ _ f x p _ y ⟨q, h, hb⟩
  have := h 0 y
  rw [Nat.cast_zero] at this
  rw [← this]; exact hb.coeff_zero _⟩
theorem proof13 : obligation13 := ⟨True.intro, by
  unfold claim13; rintro r _ s ⟨hs, hsr⟩ E _ _ F _ _ f x p _ ⟨q, h, hb⟩
  exact ⟨q, h, hb.mono (ENNReal.ofReal_pos.2 hs) (ENNReal.ofReal_le_ofReal hsr)⟩⟩
theorem proof14 : obligation14 := ⟨True.intro, by
  unfold claim14; rintro E _ _ F _ _ f x p _ q _ n ⟨k, rfl⟩ y ⟨P, hP, hfP⟩ ⟨Q, hQ, hfQ⟩
  have h := hfP.sub hfQ
  rw [sub_self] at h
  have := h.apply_eq_zero k y
  rw [← hP, ← hQ]
  exact sub_eq_zero.1 this⟩
theorem proof15 : obligation15 := ⟨True.intro, by
  unfold claim15; rintro r E _ _ F _ _ f x p _ A ⟨q, h, hb⟩; exact ⟨q, h, hb.hasFPowerSeriesWithinOnBall⟩⟩
theorem proof16 : obligation16 := ⟨True.intro, by
  unfold claim16; rintro E _ _ F _ _ f x p _ A ⟨⟨q, h, hb⟩, hA⟩
  obtain rfl : A = Set.univ := Set.eq_univ_of_forall fun v => (hA v).2 trivial
  exact ⟨q, h, hasFPowerSeriesWithinAt_univ.1 hb⟩⟩

end GapUnblockJB32.Proofs
