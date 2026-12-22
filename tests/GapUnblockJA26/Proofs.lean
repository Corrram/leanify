import GapUnblockJA26.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJA26.Proofs
open GapUnblockJA26 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; rintro K _ _ _ R _ f x rfl
  have := HahnSeries.ofPowerSeries_apply_coeff (Γ := K) f 0
  rw [Nat.cast_zero] at this; rw [this]; exact PowerSeries.coeff_zero_eq_constantCoeff_apply f⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; rintro K _ _ _ R _ f a x ⟨rfl, ha⟩
  rw [HahnSeries.ofPowerSeries_apply]; refine HahnSeries.embDomain_of_notMem_range ?_
  rintro ⟨n, rfl⟩; exact absurd ha (not_lt.2 (Nat.cast_nonneg n))⟩
theorem proof2 : obligation2 := ⟨by
  unfold meaningful2; intro R _ G _ _ _ f g x y z hc
  have hx : 0 < HahnSeries.orderTop x := by
    by_contra h; rw [not_lt] at h
    have h0 : x ≠ 0 := by rintro rfl; simp at h
    obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.1 (HahnSeries.orderTop_ne_top.2 h0)
    rw [← ha] at h; exact HahnSeries.coeff_orderTop_ne ha.symm (hc a (by exact_mod_cast h))
  exact ⟨⟨hx, fun _ => hx⟩, fun _ => hx⟩, by
  unfold claim2; rintro R _ G _ _ _ f g x y z hc ⟨rfl, rfl⟩; exact map_mul (PowerSeries.heval x) f g⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; rintro _ _ R _ G _ _ _ x y S T ⟨hS, hT, rfl, rfl⟩
  obtain rfl : S = HahnSeries.support x := Set.ext hS
  obtain rfl : T = HahnSeries.support y := Set.ext hT
  exact (Cardinal.mk_le_mk_of_subset (HahnSeries.support_add_subset _ _)).trans (Cardinal.mk_union_le _ _)⟩
theorem proof4 : obligation4 := ⟨by
  unfold meaningful4; rintro R _ S _ f hf p n ⟨k, rfl⟩ u hu
  exact ⟨⟨k, by norm_num⟩, fun _ => ⟨⟨hf, hu⟩, ⟨k, rfl⟩, ⟨k, rfl⟩⟩⟩, by
  unfold claim4; rintro R _ S _ f hf p _ ⟨k, rfl⟩ u hu rfl
  have h : IsUnit u ∧ ∃ φ : R →+* S, ⇑φ = f := ⟨hu, hf⟩
  rw [dite_eq_left h, Int.floor_natCast, Nat.floor_natCast, LaurentPolynomial.eval₂_T]; simp⟩
theorem proof5 : obligation5 := ⟨by
  unfold meaningful5; rintro _ ⟨k, rfl⟩ R _ _ _ _ _ p q _; exact ⟨⟨k, rfl⟩, ⟨-k, by push_cast; rfl⟩⟩, by
  unfold claim5; rintro _ ⟨k, rfl⟩ R _ _ _ _ _ p q rfl
  rw [← Int.cast_neg, Int.floor_intCast, Int.floor_intCast]; exact LaurentPolynomial.invert_apply p k⟩
theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; rintro R _ _ _ _ _ g p rfl; exact LaurentPolynomial.leftInverse_trunc_toLaurent g⟩

end GapUnblockJA26.Proofs
