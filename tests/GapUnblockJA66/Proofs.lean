import GapUnblockJA66.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJA66.Proofs
open GapUnblockJA66 Leanify.Types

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
theorem level {f : ℝ → ℂ} {N M : ℝ} {m : ℕ} [NeZero m] (ψ : DirichletCharacter ℂ m) (hm : (m : ℝ) = N) (hψ : ∀ n : ℤ, f n = ψ n)
    (hM : Leanify.Prelude.isInt M ∧ 0 < M) (hd : ∃ t, Leanify.Prelude.isInt t ∧ M = N * t) : JADirichletLevelOf M f N := by
  obtain ⟨⟨z, rfl⟩, h0⟩ := hM; obtain ⟨_, ⟨t, rfl⟩, ht⟩ := hd
  have hz : 0 < z := by exact_mod_cast h0
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hz.le
  have hn : NeZero n := ⟨by rintro rfl; simp at hz⟩
  refine ⟨n, m, hn, ψ, ?_, by simp, hm, hψ⟩
  rw [← hm] at ht; exact Int.natCast_dvd_natCast.1 ⟨t, by exact_mod_cast ht⟩
/-- The induced character: a character of the larger modulus, and its values. -/
theorem induced {f g : ℝ → ℂ} {N M : ℝ} (h : JADirichletLevelOf M f N) (hg : ∀ t, g t = JADirichletInducedOf M f N t) :
    ∃ (m k : ℕ) (_ : NeZero m) (ψ : DirichletCharacter ℂ k) (hk : k ∣ m), (m : ℝ) = M ∧ (k : ℝ) = N ∧ (∀ n : ℤ, f n = ψ n) ∧
      ∀ n : ℤ, g n = DirichletCharacter.changeLevel hk ψ n := by
  obtain ⟨h1, h2, h3⟩ := h.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
  refine ⟨_, _, h.choose_spec.choose_spec.choose, _, h.choose_spec.choose_spec.choose_spec.choose_spec.choose, h1, h2, h3, fun n => (hg n).trans ((congrFun (dite_eq_left h) _).trans ?_)⟩
  simp only [Int.floor_intCast]

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; rintro N - f ⟨m, i, ψ, rfl, hψ⟩ _ ⟨a, rfl⟩ _ ⟨b, rfl⟩; rw [← Int.cast_mul, hψ, hψ, hψ, Int.cast_mul, map_mul]⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; rintro N - f ⟨m, i, ψ, rfl, hψ⟩ _ ⟨a, rfl⟩; rw [show ((a : ℝ) + (m : ℝ)) = ((a + m : ℤ) : ℝ) by push_cast; rfl, hψ, hψ]; simp⟩
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; rintro N - f ⟨m, i, ψ, rfl, hψ⟩ _ ⟨a, rfl⟩ h
  have h1 : ψ (-1) = 1 := by have := hψ (-1); push_cast at this h; rw [← this]; exact h
  rw [← Int.cast_neg, hψ, hψ, Int.cast_neg, ← neg_one_mul, map_mul, h1, one_mul]⟩
theorem proof3 : obligation3 := ⟨by
  unfold meaningful3; rintro N - f ⟨m, i, ψ, rfl, hψ⟩; exact ⟨⟨m, i, ψ, rfl, hψ⟩, fun _ _ _ _ => ⟨m, i, ψ, rfl, hψ⟩⟩, by
  unfold claim3; rintro N - f ⟨m, i, ψ, rfl, hψ⟩
  change Leanify.Prelude.isInt (JADirichletConductorOf f m) ∧ _ ∧ ∃ z, _ ∧ (m : ℝ) = JADirichletConductorOf f m * z
  rw [conductor_eq ψ rfl hψ]; obtain ⟨t, ht⟩ := ψ.conductor_dvd_level
  exact ⟨⟨ψ.conductor, by simp⟩, ⟨m, by simp⟩, t, ⟨t, by simp⟩, by exact_mod_cast ht⟩⟩
theorem proof4 : obligation4 := ⟨by
  unfold meaningful4; rintro _ - N - f ⟨m, i, ψ, hm, hψ⟩ M hM _ _; exact level ψ hm hψ hM.1 hM.2.2.2, by
  unfold claim4; rintro _ ⟨a, rfl⟩ N - f ⟨m, i, ψ, hm, hψ⟩ M hM g hg h
  obtain ⟨n, k, _, φ, hk, -, -, hf, hv⟩ := induced (level ψ hm hψ hM.1 hM.2.2.2) hg
  rw [hv] at h ⊢; rw [hf]
  have hu : IsUnit (a : ZMod n) := by by_contra hu; exact h (MulChar.map_nonunit _ hu)
  exact DirichletCharacter.changeLevel_eq_cast_of_dvd' φ hk ((ZMod.coe_int_isUnit_iff_isCoprime a n).1 hu).symm⟩
theorem proof5 : obligation5 := ⟨by
  unfold meaningful5; rintro N - f ⟨m, i, ψ, hm, hψ⟩ M hM g
  refine ⟨fun _ => level ψ hm hψ hM.1 hM.2.2.2, fun hg _ => ⟨⟨m, i, ψ, hm, hψ⟩, fun _ => ?_⟩⟩
  obtain ⟨n, k, hn, φ, hk, h1, -, -, hv⟩ := induced (level ψ hm hψ hM.1 hM.2.2.2) hg
  exact ⟨n, hn, _, h1, hv⟩, by
  unfold claim5; rintro N - f ⟨m, i, ψ, hm, hψ⟩ M hM g hg a ha
  obtain ⟨n, k, hn, φ, hk, h1, h2, hf, hv⟩ := induced (level ψ hm hψ hM.1 hM.2.2.2) hg
  have : NeZero k := ⟨by rintro rfl; exact hn.out (Nat.eq_zero_of_zero_dvd hk)⟩
  change JADirichletConductorOf g M = a
  rw [ha.trans (conductor_eq φ h2 hf), conductor_eq _ h1 hv, DirichletCharacter.conductor_changeLevel]⟩
theorem proof6 : obligation6 := ⟨by
  unfold meaningful6; rintro N - f h _ ⟨⟨⟨a, rfl⟩, h0⟩, h1⟩
  refine ⟨h, fun e => ?_⟩
  have hv := h.choose_spec.choose_spec.choose_spec.2 a; rw [e] at hv
  by_cases hu : IsUnit (a : ZMod h.choose)
  · exact h1 (by rw [hv, MulChar.one_apply hu]; simp)
  · exact h0 (by rw [hv, MulChar.map_nonunit _ hu]; simp), by
  unfold claim6; rintro N - f h _ ⟨⟨⟨a, rfl⟩, h0⟩, h1⟩
  have hn : h.choose_spec.choose_spec.choose ≠ 1 := fun e => by
    have hv := h.choose_spec.choose_spec.choose_spec.2 a; rw [e] at hv
    by_cases hu : IsUnit (a : ZMod h.choose)
    · exact h1 (by rw [hv, MulChar.one_apply hu]; simp)
    · exact h0 (by rw [hv, MulChar.map_nonunit _ hu]; simp)
  have := h.choose_spec.choose
  have e : JADirichletLOf f N = DirichletCharacter.LFunction h.choose_spec.choose_spec.choose := dite_eq_left h
  have hd := DirichletCharacter.differentiable_LFunction hn
  rw [← e] at hd; exact hd⟩

end GapUnblockJA66.Proofs
