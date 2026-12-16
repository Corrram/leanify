import GapUnblockJB17.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB17.Proofs
open GapUnblockJB17 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro a s; rw [Complex.ofReal_one]; exact HurwitzZeta.completedHurwitzZetaEven₀_one_sub _ _⟩
theorem pos_of {n : ℝ} (h : Leanify.Prelude.isInt n ∧ 0 < n) : ∃ m : ℕ, m ≠ 0 ∧ (m : ℝ) = n := by
  obtain ⟨⟨z, rfl⟩, h⟩ := h
  have hz : 0 < z := by exact_mod_cast h
  lift z to ℕ using hz.le
  exact ⟨z, by rintro rfl; simp at hz, by simp⟩
theorem eis_shift (N : ℕ) (a b : ZMod N) (k : ℤ) (τ : ℂ) (h : 0 < τ.im) (h' : 0 < (τ + 1).im) :
    eisensteinSeries ![a, b] k ⟨τ + 1, h'⟩ = eisensteinSeries ![a, a + b] k ⟨τ, h⟩ := by
  have e := congrFun (EisensteinSeries.eisensteinSeries_slash_apply (N := N) (a := ![a, b]) k ModularGroup.T) ⟨τ, h⟩
  have ht : ModularGroup.T • (⟨τ, h⟩ : UpperHalfPlane) = ⟨τ + 1, h'⟩ := by
    rw [UpperHalfPlane.modular_T_smul]; ext; simp [add_comm]
  rw [ModularForm.SL_slash_apply, ht] at e
  have hd : UpperHalfPlane.denom ModularGroup.T (⟨τ, h⟩ : UpperHalfPlane) = 1 := (ModularGroup.denom_apply ModularGroup.T ⟨τ, h⟩).trans (by simp [ModularGroup.T])
  rw [hd, one_zpow, mul_one] at e
  rw [e]; congr 1; ext i; fin_cases i <;> simp [ModularGroup.coe_T, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
theorem proof1 : obligation1 := ⟨by
  unfold meaningful1; intro x hx y hy z hz s hs t ht
  have hi : ∀ {r : ℝ}, Leanify.Prelude.isInt r → ∃ m : ℤ, (m : ℝ) = r := fun ⟨m, hm⟩ => ⟨m, hm⟩
  have h' : 0 < (t + ((1:ℝ):ℂ)).im := by simpa using ht
  obtain ⟨u, hu⟩ := hi hy; obtain ⟨v, hv⟩ := hi hz
  exact ⟨⟨hs.2, hi hs.1, pos_of hx, hi hy, hi hz, h'⟩, hs.2, hi hs.1, pos_of hx, hi hy, ⟨u + v, by push_cast; rw [hu, hv]⟩, ht⟩, by
  unfold claim1; intro N hN a ha b hb k hk τ hτ
  have h' : 0 < (τ + 1).im := by simpa using hτ
  rw [Complex.ofReal_one, dite_eq_left hτ, dite_eq_left h', eis_shift _ _ _ _ _ hτ h']
  obtain ⟨u, rfl⟩ := ha; obtain ⟨v, rfl⟩ := hb
  congr 2; simp [← Int.cast_add]⟩
theorem proof2 : obligation2 := ⟨by
  unfold meaningful2; exact fun A _ _ _ y z s h t => ⟨h, fun _ a => ⟨h, fun _ => h⟩⟩, by
  unfold claim2; intro A _ _ _ x y f h u hu v hv; subst hu hv
  rw [dite_eq_left h, dite_eq_left h, dite_eq_left h, map_mul]; rfl⟩
theorem proof3 : obligation3 := ⟨by
  unfold meaningful3; exact fun A _ _ _ y hy _ _ => ⟨inferInstance, y, rfl, hy⟩, by
  unfold claim3; intro A _ _ _ M hM f hf x hx
  have h : CompleteSpace A ∧ ∃ I : Ideal A, (I : Set A) = ↑M ∧ I.IsMaximal := ⟨inferInstance, M, rfl, hM⟩
  have := (Classical.choose_spec h.2).2
  have hx' : x ∈ (Classical.choose h.2) := by rw [← SetLike.mem_coe, (Classical.choose_spec h.2).1]; exact hx
  rw [funext hf, dite_eq_left h]
  exact Ideal.toCharacterSpace_apply_eq_zero_of_mem _ hx'⟩

end GapUnblockJB17.Proofs
