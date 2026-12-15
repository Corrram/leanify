import GapUnblockJB10.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB10.Proofs
open GapUnblockJB10 Leanify.Types

theorem proof0 : obligation0 := ⟨by
  unfold meaningful0; exact fun Z _ _ X _ Y _ i s hs _ _ _ _ _ x y h => (h.map hs).eq, by
  unfold claim0; intro Z _ _ X _ Y _ i f hf _ g x y hy hg; subst hy hg
  have h : ∀ x y : X, Inseparable x y → f x = f y := fun x y h => (h.map hf).eq
  beta_reduce
  rw [dite_eq_left h, Homeomorph.apply_symm_apply, SeparationQuotient.lift_mk]⟩
theorem proof1 : obligation1 := ⟨by
  unfold meaningful1; exact fun I y hy _ _ => hy, by
  unfold claim1; intro I B hB C hC b hb; rw [hC]; rw [← JBBox_coe hB] at hb; exact BoxIntegral.Box.coe_subset_Icc hb⟩
theorem proof2 : obligation2 := ⟨by
  unfold meaningful2; exact fun I _ _ _ z hz _ => hz, by
  unfold claim2; intro I _ _ i B hB d hd; subst hd
  have h1 := (JBBox B).nndist_le_distortion_mul i
  have h2 := nndist_le_pi_nndist (JBBox B).lower (JBBox B).upper i
  have h3 : 0 < nndist ((JBBox B).lower i) ((JBBox B).upper i) := by
    rw [pos_iff_ne_zero, ne_eq, nndist_eq_zero]; exact ((JBBox B).lower_lt_upper i).ne
  have h4 := h2.trans h1
  exact_mod_cast le_of_mul_le_mul_right (by simpa using h4) h3⟩
theorem proof3 : obligation3 := ⟨by
  unfold meaningful3; exact fun I y hy _ _ _ => hy, by
  unfold claim3; intro I B hB S D hD w hw
  rw [← JBBox_coe hB]; exact BoxIntegral.Box.splitCenterBox_le _ _ ((hD w).1 hw)⟩
theorem proof4 : obligation4 := ⟨by
  unfold meaningful4; exact fun I y hy _ _ => ⟨⟨1, one_ne_zero, by norm_num⟩, fun i => ⟨0, by simp [hy i]⟩⟩, by
  unfold claim4; intro I f hf B hB x hx i
  have h : ∃ (m : ℕ) (_ : NeZero m), (m : ℝ) = 1 := ⟨1, inferInstance, by norm_num⟩
  have := h.choose_spec.choose
  have hm : ((h.choose : ℕ) : ℝ) = 1 := h.choose_spec.choose_spec
  have h1 := (hB x).1 hx
  rw [dite_eq_left h] at h1
  have h2 : x i ≤ ((⌊f i⌋ : ℝ) + 1) / (h.choose : ℝ) := (h1 i).2
  rw [hm, hf i] at h2; simpa using h2⟩
theorem proof5 : obligation5 := ⟨by
  unfold meaningful5; intro I y hy z hz s hs t; refine ⟨fun _ => hy, fun ht _ hst => ⟨hy, hz.1, hz.2, (ht s).1 hst⟩⟩, by
  unfold claim5; intro I B hB D hD x hx C hC p hxC hp m; subst hp
  have h : JBBox D ≤ JBBox B ∧ x ∈ BoxIntegral.Box.Icc (JBBox B) :=
    ⟨BoxIntegral.Box.coe_subset_coe.1 (by rw [JBBox_coe hB, JBBox_coe hD.1]; exact hD.2), (hC x).1 hxC⟩
  rw [dite_eq_left h]; show m ∈ (BoxIntegral.TaggedPrepartition.single _ _ _ _ _).iUnion ↔ _
  rw [BoxIntegral.TaggedPrepartition.iUnion_single, JBBox_coe hD.1]⟩
theorem proof6 : obligation6 := ⟨by
  unfold meaningful6; exact fun I y hy _ _ _ => ⟨fun _ => hy, fun _ _ _ => hy⟩, by
  unfold claim6; intro I B hB i a C hC D hD m
  rw [hC, hD, BoxIntegral.Box.coe_splitLower, BoxIntegral.Box.coe_splitUpper, JBBox_coe hB]
  constructor
  · rintro (h | h) <;> exact h.1
  · intro h; rcases le_or_gt (m i) a with h1 | h1
    · exact Or.inl ⟨h, h1⟩
    · exact Or.inr ⟨h, h1⟩⟩

end GapUnblockJB10.Proofs
