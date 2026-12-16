import GapUnblockJA20.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJA20.Proofs
open GapUnblockJA20 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; rintro k _ _ K _ _ _ v - w - ⟨⟨v₁, rfl, hu⟩, w₀, v₀, rfl, e, hl⟩
  obtain rfl : v₀ = v₁ := DFunLike.coe_injective e
  exact ⟨w₀, rfl, hu w₀ (Subtype.ext hl.under_eq)⟩⟩
theorem proof1 : obligation1 := ⟨by
  unfold meaningful1; rintro k _ _ K _ _ _ v ⟨ψ, rfl, hψ⟩ w ⟨ψ₁, rfl, hψ₁⟩
  have h : ∃ w : NumberField.InfinitePlace k, ⇑w = ⇑ψ := ⟨⟨ψ, hψ⟩, rfl⟩
  refine ⟨h, fun hw => ?_⟩
  rw [dite_eq_left h] at hw; obtain ⟨w₀, e, hl, -⟩ := hw
  exact ⟨w₀, h.choose, e, h.choose_spec, Subtype.ext hl.under_eq⟩, by
  unfold claim1; rintro k _ _ K _ _ _ v ⟨ψ, rfl, hψ⟩ w ⟨ψ₁, rfl, hψ₁⟩ hw
  have h : ∃ w : NumberField.InfinitePlace k, ⇑w = ⇑ψ := ⟨⟨ψ, hψ⟩, rfl⟩
  rw [dite_eq_left h] at hw; obtain ⟨w₀, e, hl, hu⟩ := hw
  have hh : ∃ (w₀ : NumberField.InfinitePlace K) (v₀ : NumberField.InfinitePlace k), ⇑w₀ = ⇑ψ₁ ∧ ⇑v₀ = ⇑ψ ∧ w₀.comap (algebraMap k K) = v₀ :=
    ⟨w₀, h.choose, e, h.choose_spec, Subtype.ext hl.under_eq⟩
  rw [dite_eq_left hh]
  have e1 : hh.choose = w₀ := DFunLike.coe_injective (hh.choose_spec.choose_spec.1.trans e.symm)
  have e2 : hh.choose_spec.choose = h.choose := DFunLike.coe_injective (hh.choose_spec.choose_spec.2.1.trans h.choose_spec.symm)
  rw [e2, e1, NumberField.InfinitePlace.inertiaDeg_eq_one ⟨hl, hu⟩]; norm_num⟩
theorem proof2 : obligation2 := ⟨by
  unfold meaningful2; rintro k _ _ K _ _ _ v ⟨ψ, rfl, hψ⟩ w ⟨ψ₁, rfl, hψ₁⟩ -; exact ⟨⟨ψ, hψ⟩, rfl⟩, by
  unfold claim2; rintro k _ _ K _ _ _ v ⟨ψ, rfl, hψ⟩ w ⟨ψ₁, rfl, hψ₁⟩ ⟨w₀, v₀, e, e₀, hl⟩
  have h : ∃ w : NumberField.InfinitePlace k, ⇑w = ⇑ψ := ⟨⟨ψ, hψ⟩, rfl⟩
  have e1 : h.choose = v₀ := DFunLike.coe_injective (h.choose_spec.trans e₀.symm)
  rw [dite_eq_left h, e1]; exact ⟨w₀, e, hl⟩⟩
theorem proof3 : obligation3 := ⟨by
  unfold meaningful3; rintro k _ _ K _ _ _ v ⟨ψ, rfl, hψ⟩ w ⟨ψ₁, rfl, hψ₁⟩
  have h : ∃ w : NumberField.InfinitePlace k, ⇑w = ⇑ψ := ⟨⟨ψ, hψ⟩, rfl⟩; exact ⟨fun _ => h, fun _ => h⟩, by
  unfold claim3; rintro k _ _ K _ _ _ v ⟨ψ, rfl, hψ⟩ w ⟨ψ₁, rfl, hψ₁⟩ ⟨⟨v₁, e₁, hu⟩, hw⟩
  have h : ∃ w : NumberField.InfinitePlace k, ⇑w = ⇑ψ := ⟨⟨ψ, hψ⟩, rfl⟩
  rw [dite_eq_left h] at hw ⊢; obtain ⟨w₀, e, hl⟩ := hw
  obtain rfl : h.choose = v₁ := DFunLike.coe_injective (h.choose_spec.trans e₁.symm)
  exact ⟨w₀, e, hl, hu w₀ (Subtype.ext hl.under_eq)⟩⟩
theorem proof4 : obligation4 := ⟨by
  unfold meaningful4; intro _ _ _ _ _ h; exact h, by
  unfold claim4; intro K _ _ x s _; exact NumberField.mixedEmbedding.norm_negAt _⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; rintro K _ _ _ a ⟨ha, rfl⟩
  rw [JAIntegerLatticeOf, SetLike.mem_coe, NumberField.mixedEmbedding.integerLattice, LinearMap.mem_range]
  exact ⟨⟨a, ha⟩, rfl⟩⟩
theorem proof6 : obligation6 := ⟨by
  unfold meaningful6; intro K _ _ _ I hI
  have h : ∃ J : nonZeroDivisors (Ideal (NumberField.RingOfIntegers K)), {x : K | ∃ y ∈ (J : Ideal (NumberField.RingOfIntegers K)), ((y : NumberField.RingOfIntegers K) : K) = x} = I :=
    ⟨1, Set.ext fun b => ⟨fun ⟨y, _, e⟩ => (hI b).2 (e ▸ y.2), fun hb => ⟨⟨b, (hI b).1 hb⟩, by simp; exact Submodule.mem_top, rfl⟩⟩⟩
  exact h, by
  unfold claim6; intro K _ _ x I hI hx
  have h : ∃ J : nonZeroDivisors (Ideal (NumberField.RingOfIntegers K)), {x : K | ∃ y ∈ (J : Ideal (NumberField.RingOfIntegers K)), ((y : NumberField.RingOfIntegers K) : K) = x} = I :=
    ⟨1, Set.ext fun b => ⟨fun ⟨y, _, e⟩ => (hI b).2 (e ▸ y.2), fun hb => ⟨⟨b, (hI b).1 hb⟩, by simp; exact Submodule.mem_top, rfl⟩⟩⟩
  rw [dite_eq_left h, NumberField.mixedEmbedding.fundamentalCone.mem_idealSet] at hx
  exact NumberField.mixedEmbedding.fundamentalCone.mem_integerSet.2 ⟨hx.1, hx.2.choose, hx.2.choose_spec.2⟩⟩
theorem proof7 : obligation7 := ⟨by
  unfold meaningful7; intro K _ _ _ I hI _
  have h : ∃ J : (FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers K)) K)ˣ, {x : K | x ∈ (J : FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers K)) K)} = I :=
    ⟨1, Set.ext fun b => by
      rw [Set.mem_ofPred_eq, Units.val_one, FractionalIdeal.mem_one_iff]
      exact ⟨fun ⟨y, e⟩ => (hI b).2 (e ▸ y.2), fun hb => ⟨⟨b, (hI b).1 hb⟩, rfl⟩⟩⟩
  exact h, by
  unfold claim7; intro K _ _ _ I hI b
  have h : ∃ J : (FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers K)) K)ˣ, {x : K | x ∈ (J : FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers K)) K)} = I :=
    ⟨1, Set.ext fun b => by
      rw [Set.mem_ofPred_eq, Units.val_one, FractionalIdeal.mem_one_iff]
      exact ⟨fun ⟨y, e⟩ => (hI b).2 (e ▸ y.2), fun hb => ⟨⟨b, (hI b).1 hb⟩, rfl⟩⟩⟩
  rw [dite_eq_left h, SetLike.mem_coe, NumberField.mixedEmbedding.mem_idealLattice, JAIntegerLatticeOf, SetLike.mem_coe,
    NumberField.mixedEmbedding.integerLattice, LinearMap.mem_range]
  constructor
  · rintro ⟨y, hy, rfl⟩
    have : y ∈ I := by rw [← h.choose_spec]; exact hy
    exact ⟨⟨y, (hI y).1 this⟩, rfl⟩
  · rintro ⟨y, rfl⟩
    refine ⟨y, ?_, rfl⟩
    have : (y : K) ∈ I := (hI y).2 y.2
    rw [← h.choose_spec] at this; exact this⟩
theorem proof8 : obligation8 := ⟨by
  unfold meaningful8; intro K _ _ _ I hI
  have h : ∃ J : (FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers K)) K)ˣ, {x : K | x ∈ (J : FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers K)) K)} = I :=
    ⟨1, Set.ext fun b => by
      rw [Set.mem_ofPred_eq, Units.val_one, FractionalIdeal.mem_one_iff]
      exact ⟨fun ⟨y, e⟩ => (hI b).2 (e ▸ y.2), fun hb => ⟨⟨b, (hI b).1 hb⟩, rfl⟩⟩⟩
  exact h, by
  unfold claim8; intro K _ _ _ I hI
  have h : ∃ J : (FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers K)) K)ˣ, {x : K | x ∈ (J : FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers K)) K)} = I :=
    ⟨1, Set.ext fun b => by
      rw [Set.mem_ofPred_eq, Units.val_one, FractionalIdeal.mem_one_iff]
      exact ⟨fun ⟨y, e⟩ => (hI b).2 (e ▸ y.2), fun hb => ⟨⟨b, (hI b).1 hb⟩, rfl⟩⟩⟩
  rw [dite_eq_left h]; exact ENNReal.toReal_pos (NumberField.mixedEmbedding.minkowskiBound_pos K _).ne' (NumberField.mixedEmbedding.minkowskiBound_lt_top K _).ne⟩

end GapUnblockJA20.Proofs
