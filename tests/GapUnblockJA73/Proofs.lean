import GapUnblockJA73.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJA73.Proofs
open GapUnblockJA73 Leanify.Types

/-- A property of characters that one character with the values of `f` has holds for the character of the definitions. -/
theorem chosen {f : ℝ → ℂ} {N : ℝ} (h : JADirichletCharacterOf f N) {m : ℕ} [NeZero m] (ψ : DirichletCharacter ℂ m) (hm : (m : ℝ) = N)
    (hψ : ∀ n : ℤ, f n = ψ n) (P : ∀ k : ℕ, DirichletCharacter ℂ k → Prop) (hp : P m ψ) : P h.choose h.choose_spec.choose_spec.choose := by
  have key : ∀ (k : ℕ) (φ : DirichletCharacter ℂ k), (k : ℝ) = N → (∀ n : ℤ, f n = φ n) → P k φ := by
    intro k φ hk hφ
    obtain rfl : k = m := by exact_mod_cast hk.trans hm.symm
    have e : φ = ψ := MulChar.ext' fun a => by
      obtain ⟨z, rfl⟩ := ZMod.intCast_surjective a; rw [← hφ, ← hψ]
    rw [e]; exact hp
  exact key _ _ h.choose_spec.choose_spec.choose_spec.1 h.choose_spec.choose_spec.choose_spec.2
theorem conductor_eq {f : ℝ → ℂ} {N : ℝ} {m : ℕ} [i : NeZero m] (ψ : DirichletCharacter ℂ m) (hm : (m : ℝ) = N) (hψ : ∀ n : ℤ, f n = ψ n) :
    JADirichletConductorOf f N = ψ.conductor := by
  have h : JADirichletCharacterOf f N := ⟨m, i, ψ, hm, hψ⟩
  exact (dite_eq_left h).trans (chosen h ψ hm hψ (fun _ φ => (φ.conductor : ℝ) = ψ.conductor) rfl)
theorem nontrivial {f : ℝ → ℂ} {N : ℝ} (hN : 2 ≤ N) (h : ∃ h : JADirichletCharacterOf f N, h.choose_spec.choose_spec.choose.IsPrimitive) :
    ∃ h : JADirichletCharacterOf f N, h.choose_spec.choose_spec.choose ≠ 1 := by
  obtain ⟨h, hp⟩ := h
  refine ⟨h, fun e => ?_⟩
  have := h.choose_spec.choose; have hm := h.choose_spec.choose_spec.choose_spec.1
  rw [e, DirichletCharacter.isPrimitive_def, DirichletCharacter.conductor_one] at hp
  rw [← hm, ← hp] at hN; norm_num at hN

theorem proof0 : obligation0 := ⟨by
  unfold meaningful0; intro N hN χ h _ _; exact nontrivial hN.2 h, by
  unfold claim0; intro N hN χ hc Λ hΛ
  obtain ⟨h, hn⟩ := nontrivial hN.2 hc
  have := h.choose_spec.choose
  obtain rfl : Λ = DirichletCharacter.completedLFunction h.choose_spec.choose_spec.choose := funext fun t => (hΛ t).trans (congrFun (dite_eq_left h) t)
  exact DirichletCharacter.differentiable_completedLFunction hn⟩
theorem proof1 : obligation1 := ⟨by
  unfold meaningful1; intro N hN χ h ψ h' F
  exact ⟨fun _ => nontrivial hN.2 h, fun _ _ => ⟨fun _ => nontrivial hN.2 h', fun _ _ => ⟨h, fun _ _ _ => ⟨two_ne_zero, by linarith [hN.2]⟩⟩⟩⟩, by
  unfold claim1; rintro N hN χ ⟨h, hp⟩ ψ ⟨h', -⟩ F hF G hG w hw s hc
  have := h.choose_spec.choose; have hm := h.choose_spec.choose_spec.choose_spec.1; have hv := h.choose_spec.choose_spec.choose_spec.2
  have hi : ∀ n : ℤ, ψ n = h.choose_spec.choose_spec.choose⁻¹ n := fun n => by
    rw [hc n ⟨n, rfl⟩, hv, ← MulChar.star_eq_inv, MulChar.star_apply]; rfl
  have hG' : G s = DirichletCharacter.completedLFunction h.choose_spec.choose_spec.choose⁻¹ s := by
    refine (hG s).trans ((congrFun (dite_eq_left h') s).trans ?_)
    exact chosen h' _ hm hi (fun k φ => ∀ _ : NeZero k, φ.completedLFunction s = _) (fun _ => rfl) _
  have hN0 : (h.choose : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne _)
  rw [hF, congrFun (dite_eq_left h) _, hw.trans (dite_eq_left h), hG', Complex.ofReal_one]
  refine (hp.completedLFunction_one_sub s).trans ?_
  have e0 : ((Real.log N : ℝ) : ℂ) = Complex.log (h.choose : ℂ) := by
    rw [← Complex.natCast_log]; exact congrArg (fun x : ℝ => ((Real.log x : ℝ) : ℂ)) hm.symm
  rw [Complex.cpow_def_of_ne_zero hN0, e0, mul_comm (Complex.log _)]; norm_num⟩
theorem proof2 : obligation2 := ⟨by
  unfold meaningful2; intro N hN χ h Λ
  refine ⟨fun _ => nontrivial hN.2 h, fun _ L => ⟨fun _ => nontrivial hN.2 h, fun _ s hs _ => ?_⟩⟩
  obtain ⟨h, -⟩ := h
  have hg : DirichletCharacter.gammaFactor h.choose_spec.choose_spec.choose s ≠ 0 := by
    rw [DirichletCharacter.gammaFactor]; split_ifs
    · exact Complex.Gammaℝ_ne_zero_of_re_pos hs
    · exact Complex.Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
  exact ⟨h, hg⟩, by
  unfold claim2; rintro N hN χ ⟨h, -⟩ Λ hΛ L hL s hs g hg'
  have := h.choose_spec.choose;
  have hg : DirichletCharacter.gammaFactor h.choose_spec.choose_spec.choose s ≠ 0 := by
    rw [DirichletCharacter.gammaFactor]; split_ifs
    · exact Complex.Gammaℝ_ne_zero_of_re_pos hs
    · exact Complex.Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
  rw [hΛ, congrFun (dite_eq_left h) _, hL, congrFun (dite_eq_left h) _, hg'.trans (dite_eq_left h),
    DirichletCharacter.LFunction_eq_completed_div_gammaFactor _ _ (.inl (by rintro rfl; simp at hs)), div_mul_cancel₀ _ hg]⟩

end GapUnblockJA73.Proofs
