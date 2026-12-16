import GapUnblockJA49.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJA49.Proofs
open GapUnblockJA49 Leanify.Types

theorem proof0 : obligation0 := ⟨by
  unfold meaningful0; intros; assumption, by
  unfold claim0; rintro K _ V _ _ I _ _ i ⟨B, rfl⟩
  have h : ∃ C : AffineBasis I K V, (C : I → V) = B := ⟨B, rfl⟩
  have e : h.choose = B := DFunLike.coe_injective h.choose_spec
  rw [dite_eq_left h, e]; exact B.coord_apply_eq i⟩
theorem proof1 : obligation1 := ⟨by
  unfold meaningful1; intros; assumption, by
  unfold claim1; rintro K _ V _ _ I _ _ i j ⟨B, rfl⟩ hij
  have h : ∃ C : AffineBasis I K V, (C : I → V) = B := ⟨B, rfl⟩
  have e : h.choose = B := DFunLike.coe_injective h.choose_spec
  rw [dite_eq_left h, e]; exact B.coord_apply_ne hij⟩
theorem proof2 : obligation2 := ⟨by
  unfold meaningful2; intro V _ _ a b c _ hl
  have hi : AffineIndependent ℝ ![a, b, c] := by
    rw [affineIndependent_iff_not_collinear_set, collinear_iff_of_mem (p₀ := a) (by simp)]
    rintro ⟨v, hv⟩
    obtain ⟨r, hr⟩ := hv b (by simp); obtain ⟨s, hs⟩ := hv c (by simp)
    rw [vadd_eq_add, ← sub_eq_iff_eq_add] at hr hs
    rw [hr, hs, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, norm_smul, norm_smul, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg ‖v‖), Real.norm_eq_abs, Real.norm_eq_abs] at hl
    nlinarith [hl]
  exact hi, by
  unfold claim2; rintro V _ _ a b c _ hl rfl
  have hi : AffineIndependent ℝ ![a, b, c] := by
    rw [affineIndependent_iff_not_collinear_set, collinear_iff_of_mem (p₀ := a) (by simp)]
    rintro ⟨v, hv⟩
    obtain ⟨r, hr⟩ := hv b (by simp); obtain ⟨s, hs⟩ := hv c (by simp)
    rw [vadd_eq_add, ← sub_eq_iff_eq_add] at hr hs
    rw [hr, hs, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, norm_smul, norm_smul, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg ‖v‖), Real.norm_eq_abs, Real.norm_eq_abs] at hl
    nlinarith [hl]
  have per : ∀ i j k : Fin 3, ({i, j}ᶜ : Finset (Fin 3)) = {k} → Inner.inner ℝ (Affine.Triangle.orthocenter (⟨![a, b, c], hi⟩ : Affine.Triangle ℝ V) - ![a, b, c] k) (![a, b, c] i - ![a, b, c] j) = 0 := by
    intro i j k hk
    have := Affine.Simplex.inner_mongePoint_vsub_face_centroid_vsub (⟨![a, b, c], hi⟩ : Affine.Simplex ℝ V (0 + 2)) (i₁ := i) (i₂ := j)
    rw [hk, Finset.centroid_singleton] at this; exact this
  rw [dite_eq_left hi]; exact per 1 2 0 (by decide)⟩
theorem proof3 : obligation3 := ⟨by
  unfold meaningful3; intro V _ _ a b c _ hb hc hl
  have hi : AffineIndependent ℝ ![a, b, c] := by
    rw [affineIndependent_iff_not_collinear_set, collinear_iff_of_mem (p₀ := a) (by simp)]
    rintro ⟨v, hv⟩
    obtain ⟨r, hr⟩ := hv b (by simp); obtain ⟨s, hs⟩ := hv c (by simp)
    rw [vadd_eq_add, ← sub_eq_iff_eq_add] at hr hs
    rw [hr, hs, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq] at hl
    have hb' : r ≠ 0 ∧ v ≠ 0 := by
      constructor <;> rintro rfl <;> exact hb (sub_eq_zero.1 (by simpa using hr))
    have hc' : s ≠ 0 := by rintro rfl; exact hc (sub_eq_zero.1 (by simpa using hs))
    exact absurd hl (by have := norm_ne_zero_iff.2 hb'.2; have := hb'.1; positivity)
  exact hi, by
  unfold claim3; rintro V _ _ a b c _ hb hc hl rfl
  have hi : AffineIndependent ℝ ![a, b, c] := by
    rw [affineIndependent_iff_not_collinear_set, collinear_iff_of_mem (p₀ := a) (by simp)]
    rintro ⟨v, hv⟩
    obtain ⟨r, hr⟩ := hv b (by simp); obtain ⟨s, hs⟩ := hv c (by simp)
    rw [vadd_eq_add, ← sub_eq_iff_eq_add] at hr hs
    rw [hr, hs, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq] at hl
    have hb' : r ≠ 0 ∧ v ≠ 0 := by
      constructor <;> rintro rfl <;> exact hb (sub_eq_zero.1 (by simpa using hr))
    have hc' : s ≠ 0 := by rintro rfl; exact hc (sub_eq_zero.1 (by simpa using hs))
    exact absurd hl (by have := norm_ne_zero_iff.2 hb'.2; have := hb'.1; positivity)
  have per : ∀ i j k : Fin 3, ({i, j}ᶜ : Finset (Fin 3)) = {k} → Inner.inner ℝ (Affine.Triangle.orthocenter (⟨![a, b, c], hi⟩ : Affine.Triangle ℝ V) - ![a, b, c] k) (![a, b, c] i - ![a, b, c] j) = 0 := by
    intro i j k hk
    have := Affine.Simplex.inner_mongePoint_vsub_face_centroid_vsub (⟨![a, b, c], hi⟩ : Affine.Simplex ℝ V (0 + 2)) (i₁ := i) (i₂ := j)
    rw [hk, Finset.centroid_singleton] at this; exact this
  rw [dite_eq_left hi]
  set o := Affine.Triangle.orthocenter (⟨![a, b, c], hi⟩ : Affine.Triangle ℝ V) with ho
  have h1 : Inner.inner ℝ (o - b) (a - c) = 0 := per 0 2 1 (by decide)
  have h2 : Inner.inner ℝ (o - c) (a - b) = 0 := per 0 1 2 (by decide)
  have k1 : Inner.inner ℝ (o - a) (c - a) = 0 := by
    have e : Inner.inner ℝ (o - a) (c - a) = Inner.inner ℝ (b - a) (c - a) - Inner.inner ℝ (o - b) (a - c) := by
      simp only [inner_sub_left, inner_sub_right]; ring
    rw [e, hl, h1, sub_zero]
  have k2 : Inner.inner ℝ (o - a) (b - a) = 0 := by
    have e : Inner.inner ℝ (o - a) (b - a) = Inner.inner ℝ (b - a) (c - a) - Inner.inner ℝ (o - c) (a - b) := by
      rw [real_inner_comm (c - a) (b - a)]; simp only [inner_sub_left, inner_sub_right]; ring
    rw [e, hl, h2, sub_zero]
  have hm : o - a ∈ vectorSpan ℝ (Set.range ![a, b, c]) := by
    rw [← direction_affineSpan]
    have ht : o ∈ affineSpan ℝ (Set.range ![a, b, c]) := Affine.Triangle.orthocenter_mem_affineSpan (⟨![a, b, c], hi⟩ : Affine.Triangle ℝ V)
    exact AffineSubspace.vsub_mem_direction ht (mem_affineSpan ℝ ⟨0, rfl⟩)
  rw [vectorSpan_range_eq_span_range_vsub_right ℝ _ (0 : Fin 3)] at hm
  have hz : ∀ v ∈ Submodule.span ℝ (Set.range fun i : Fin 3 => ![a, b, c] i -ᵥ ![a, b, c] 0), Inner.inner ℝ (o - a) v = 0 := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem v h => obtain ⟨i, rfl⟩ := h; fin_cases i; · simp
                 · exact k2
                 · exact k1
    | zero => exact inner_zero_right _
    | add u v _ _ h1 h2 => rw [inner_add_right, h1, h2, add_zero]
    | smul r v _ h => rw [real_inner_smul_right, h, mul_zero]
  exact sub_eq_zero.1 (inner_self_eq_zero.1 (hz _ hm))⟩

end GapUnblockJA49.Proofs
