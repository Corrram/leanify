import GapUnblockJA83.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJA83.Proofs
open GapUnblockJA83 Leanify.Types

theorem arith {K : Type} [Field K] (f : ℝ → K) {n : ℕ} (h : n ≠ 0) : JAArithmeticOf f n = f n := ite_eq_right h
theorem inverse {K : Type} [Field K] {f : ℝ → K} (h : f 1 ≠ 0) :
    ∃ G : ArithmeticFunction K, JAArithmeticOf f * G = 1 ∧ ∀ n : ℕ, JADirichletInverseOf f n = G n := by
  refine ⟨_, ArithmeticFunction.self_mul_dirichletInverse (JAArithmeticOf f) (invertibleOfNonzero (by simpa [JAArithmeticOf] using h)), fun n => ?_⟩
  refine (congrFun (dite_eq_left h) _).trans ?_; simp only [Nat.floor_natCast]; rfl
theorem one_mul_one {K : Type} [Field K] {f : ℝ → K} {G : ArithmeticFunction K} (h : JAArithmeticOf f * G = 1) : f 1 * G 1 = 1 := by
  have := congrArg (fun F : ArithmeticFunction K => F 1) h
  simpa [arith f one_ne_zero] using this
theorem prime_of {p : ℝ} (h : Leanify.Prelude.isInt p ∧ 2 ≤ p ∧ ∀ y z : ℝ, (Leanify.Prelude.isNat y ∧ Leanify.Prelude.isNat z) ∧ y * z = p → y = 1 ∨ z = 1) :
    ∃ q : ℕ, (q : ℝ) = p ∧ q.Prime := by
  obtain ⟨⟨z, rfl⟩, h2, h⟩ := h
  obtain ⟨q, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ z by exact_mod_cast le_trans zero_le_two h2)
  refine ⟨q, by simp, Nat.prime_def.2 ⟨by exact_mod_cast h2, ?_⟩⟩
  rintro m ⟨k, hk⟩
  rcases h m k ⟨⟨⟨m, rfl⟩, ⟨k, rfl⟩⟩, by rw [hk]; push_cast; rfl⟩ with e | e
  · exact .inl (by exact_mod_cast e)
  · have : k = 1 := by exact_mod_cast e
    exact .inr (by rw [hk, this, mul_one])

theorem proof0 : obligation0 := ⟨by
  unfold meaningful0; intro K _ f h _ _; exact h, by
  unfold claim0; intro K _ f hf g hg; obtain ⟨G, hG, hv⟩ := inverse hf
  have hv : ∀ n : ℕ, g n = G n := fun n => (hg n).trans (hv n)
  have h1 : g 1 = G 1 := by simpa using hv 1
  rw [h1]; exact one_mul_one hG⟩
theorem proof1 : obligation1 := ⟨by
  unfold meaningful1; intro _ _ K _ f h _ _; exact h, by
  unfold claim1; intro p hp K _ f hf g hg
  obtain ⟨q, rfl, hq⟩ := prime_of hp
  obtain ⟨G, hG, hv⟩ := inverse hf
  have hv : ∀ n : ℕ, g n = G n := fun n => (hg n).trans (hv n)
  have h1 : g 1 = G 1 := by simpa using hv 1
  have := congrArg (fun F : ArithmeticFunction K => F q) hG
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun a b => JAArithmeticOf f a * G b), hq.sum_divisors, ArithmeticFunction.one_apply_ne hq.ne_one,
    Nat.div_self hq.pos, Nat.div_one, arith f hq.ne_zero, arith f one_ne_zero, Nat.cast_one] at this
  rw [h1, hv q, add_comm]; exact this⟩
theorem proof2 : obligation2 := ⟨by
  unfold meaningful2; intro K _ f hf g; refine ⟨fun _ => hf, fun hg _ _ => ?_⟩
  obtain ⟨G, hG, hv⟩ := inverse hf
  have hv : ∀ n : ℕ, g n = G n := fun n => (hg n).trans (hv n)
  have h1 : g 1 = G 1 := by simpa using hv 1
  rw [h1]; exact right_ne_zero_of_mul_eq_one (one_mul_one hG), by
  unfold claim2; rintro K _ f hf g hg h hh _ ⟨⟨z, rfl⟩, hn⟩
  obtain ⟨G, hG, hv⟩ := inverse hf
  have hv : ∀ n : ℕ, g n = G n := fun n => (hg n).trans (hv n)
  have h1 : g 1 = G 1 := by simpa using hv 1
  obtain ⟨H, hH, hw⟩ := inverse (f := g) (by rw [h1]; exact right_ne_zero_of_mul_eq_one (one_mul_one hG))
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ z by exact_mod_cast le_trans zero_le_one hn)
  have hn : n ≠ 0 := by rintro rfl; norm_num at hn
  have e : JAArithmeticOf g = G := ArithmeticFunction.ext fun m => by
    rcases eq_or_ne m 0 with rfl | hm
    · simp
    · rw [arith g hm, hv]
  have e2 : H = JAArithmeticOf f := (left_inv_eq_right_inv hG (e ▸ hH)).symm
  simp only [Int.cast_natCast]
  rw [hh, ← arith f hn, ← e2]; exact hw n⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; rintro K _ A _ _ B _ _ D _ _ ⟨a, a1, a2, b, b1, b2, h⟩; exact ⟨b, b1, b2, a, a1, a2, h.symm⟩⟩
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; rintro K _ A _ _ B _ _ D _ _ ⟨a, a1, a2, b, b1, b2, h⟩ ⟨_, _, _, d, d1, d2, h'⟩; exact ⟨d, d1, d2, a, a1, a2, (h.trans h').symm⟩⟩

end GapUnblockJA83.Proofs
