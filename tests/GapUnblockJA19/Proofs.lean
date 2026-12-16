import GapUnblockJA19.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJA19.Proofs
open GapUnblockJA19 Leanify.Types

theorem proof0 : obligation0 := ⟨by
  unfold meaningful0; intro R _ _ _ I _ hI K _ _ _ _ _; exact ⟨⟨I, inferInstance, fun h0 => by obtain ⟨z, hz, hz0⟩ := hI; rw [h0] at hz; exact hz0 hz⟩, rfl⟩, by
  unfold claim0; intro R _ _ _ I _ hI K _ _ _ A hA
  have hv : ∃ v : IsDedekindDomain.HeightOneSpectrum R, (v.asIdeal : Set R) = I := ⟨⟨I, inferInstance, fun h0 => by obtain ⟨z, hz, hz0⟩ := hI; rw [h0] at hz; exact hz0 hz⟩, rfl⟩
  rw [dite_eq_left hv] at hA; exact ⟨_, (Set.ext hA).symm⟩⟩
theorem proof1 : obligation1 := ⟨by
  unfold meaningful1; intro R _ _ _ I _ hI K _ _ _ x y b s t hb
  have hv : ∃ v : IsDedekindDomain.HeightOneSpectrum R, (v.asIdeal : Set R) = I := ⟨⟨I, inferInstance, fun h0 => by obtain ⟨z, hz, hz0⟩ := hI; rw [h0] at hz; exact hz0 hz⟩, rfl⟩
  exact ⟨⟨⟨hb, hv⟩, fun _ => ⟨hb, hv⟩⟩, fun _ => ⟨hb, hv⟩⟩, by
  unfold claim1; intro R _ _ _ I _ hI K _ _ _ x y b s t hb
  have hv : (∃ v : IsDedekindDomain.HeightOneSpectrum R, (v.asIdeal : Set R) = I) ∧ 1 < b := ⟨⟨⟨I, inferInstance, fun h0 => by obtain ⟨z, hz, hz0⟩ := hI; rw [h0] at hz; exact hz0 hz⟩, rfl⟩, hb⟩
  rw [dite_eq_left hv, dite_eq_left hv, dite_eq_left hv]; rintro ⟨rfl, rfl⟩; exact map_mul _ _ _⟩
theorem proof2 : obligation2 := ⟨by
  unfold meaningful2; intro R _ _ _ I _ hI _ _ b hb; exact ⟨hb, ⟨⟨I, inferInstance, fun h0 => by obtain ⟨z, hz, hz0⟩ := hI; rw [h0] at hz; exact hz0 hz⟩, rfl⟩⟩, by
  unfold claim2; intro R _ _ _ I _ hI x hx b hb
  have hv : (∃ v : IsDedekindDomain.HeightOneSpectrum R, (v.asIdeal : Set R) = I) ∧ 1 < b := ⟨⟨⟨I, inferInstance, fun h0 => by obtain ⟨z, hz, hz0⟩ := hI; rw [h0] at hz; exact hz0 hz⟩, rfl⟩, hb⟩
  rw [dite_eq_left hv]; refine (IsDedekindDomain.HeightOneSpectrum.intAdicAbv_lt_one_iff _ _ _).2 ?_
  have := hv.1.choose_spec; rw [← SetLike.mem_coe, this]; exact hx⟩
theorem proof3 : obligation3 := ⟨by
  unfold meaningful3; intro R _ _ _ K _ _ _ S hS x
  have h : ∀ p ∈ S, ∃ v : IsDedekindDomain.HeightOneSpectrum R, (v.asIdeal : Set R) = p := by
    intro p hp; obtain ⟨⟨⟨⟨J, hJ⟩, -, hm⟩, hne, hpr⟩, z, hz, hz0⟩ := hS p hp
    subst hJ
    let I : Ideal R := { carrier := J, add_mem' := J.add_mem, zero_mem' := J.zero_mem, smul_mem' := fun s a ha => (hm s trivial a ha).1 }
    refine ⟨⟨I, ⟨fun h => hne (by have := congrArg (fun L : Ideal R => (L : Set R)) h; exact this), fun {a b} hab => hpr a trivial b trivial hab⟩, fun h0 => ?_⟩, rfl⟩
    have : z ∈ I := hz
    rw [h0] at this; exact hz0 this
  exact ⟨h, fun _ => h⟩, by
  unfold claim3; rintro R _ _ _ K _ _ _ S hS _ ⟨u, hu, rfl⟩ v hv
  have h := hu v hv
  rw [map_inv₀, h, inv_one]⟩
theorem proof4 : obligation4 := ⟨by
  unfold meaningful4; intros; assumption, by
  unfold claim4; intro K _ _ P hP x hx
  rw [dite_eq_left hP]; have h := hP.choose_spec; rw [← h] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  exact (IsDedekindDomain.HeightOneSpectrum.adicAbv_coe_lt_one_iff (K := K) _ _ _).2 hy⟩
theorem proof5 : obligation5 := ⟨by
  unfold meaningful5; intros; exact ⟨⟨by assumption, fun _ => by assumption⟩, fun _ => by assumption⟩, by
  unfold claim5; intro K _ _ P hP x y s t; rw [dite_eq_left hP, dite_eq_left hP, dite_eq_left hP]; rintro ⟨rfl, rfl⟩; exact map_mul _ _ _⟩
theorem proof6 : obligation6 := ⟨by
  unfold meaningful6; intro _ _ _ _ _ _ f g hf hg; exact ⟨⟨hf, fun _ => hg⟩, fun _ => mul_ne_zero hf hg⟩, by
  unfold claim6; rintro _ _ _ _ K _ f g hf hg ⟨rfl, rfl⟩
  rw [map_mul, WithZero.log_mul ((Valuation.ne_zero_iff _).2 hf) ((Valuation.ne_zero_iff _).2 hg)]; push_cast; ring⟩
theorem proof7 : obligation7 := ⟨by
  unfold meaningful7; rintro K _ _ rfl; exact RatFunc.X_ne_zero, by
  unfold claim7; rintro K _ _ rfl
  have h : RatFunc.polynomialValuationX K (RatFunc.X : RatFunc K) = WithZero.exp (-1 : ℤ) := Polynomial.valuation_X_eq_neg_one K
  show ((-(WithZero.log (RatFunc.polynomialValuationX K (RatFunc.X : RatFunc K))) : ℤ) : ℝ) = 1
  rw [h, WithZero.log_exp]; norm_num⟩
theorem proof8 : obligation8 := ⟨by
  unfold meaningful8; have nn : ∀ z : ℝ, Leanify.Prelude.isInt z ∧ 0 < z → ∃ k : ℕ, 0 < k ∧ (k : ℝ) = z := by
    rintro _ ⟨⟨k, rfl⟩, h⟩; have hk : 0 < k := by exact_mod_cast h
    exact ⟨k.toNat, by omega, by rw [← Int.cast_natCast, Int.toNat_of_nonneg hk.le]⟩
  intro _ _ z hz s hs; refine ⟨⟨nn z hz, fun _ => nn s hs⟩, fun _ => ?_⟩
  obtain ⟨k, hk, rfl⟩ := nn z hz; obtain ⟨l, hl, rfl⟩ := nn s hs; exact ⟨k * l, Nat.mul_pos hk hl, by push_cast; rfl⟩, by
  unfold claim8; have nn : ∀ z : ℝ, Leanify.Prelude.isInt z ∧ 0 < z → ∃ k : ℕ, 0 < k ∧ (k : ℝ) = z := by
    rintro _ ⟨⟨k, rfl⟩, h⟩; have hk : 0 < k := by exact_mod_cast h
    exact ⟨k.toNat, by omega, by rw [← Int.cast_natCast, Int.toNat_of_nonneg hk.le]⟩
  intro s t m hm n hn; obtain ⟨k, hk, rfl⟩ := nn m hm; obtain ⟨l, hl, rfl⟩ := nn n hn
  rintro ⟨rfl, rfl⟩; rw [← Nat.cast_mul, Nat.floor_natCast, Nat.floor_natCast, Nat.floor_natCast, ArithmeticFunction.liouville_apply_mul]; push_cast; rfl⟩
theorem proof9 : obligation9 := ⟨by
  unfold meaningful9; exact ⟨8, by norm_num, by norm_num⟩, by
  unfold claim9; have h : ⌊(8 : ℝ)⌋₊ = 2 ^ 3 := by norm_num
  rw [h, ArithmeticFunction.carmichael_two_pow_of_ne_two (by norm_num)]; norm_num⟩

end GapUnblockJA19.Proofs
