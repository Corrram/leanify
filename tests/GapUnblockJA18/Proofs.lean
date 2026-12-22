import GapUnblockJA18.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJA18.Proofs
open GapUnblockJA18 Leanify.Types

theorem proof0 : obligation0 := ⟨by
  unfold meaningful0; intros; assumption, by
  unfold claim0; rintro K _ G _ _ ⟨φ, rfl⟩
  have h : ∃ ψ : Valuation K G, ⇑ψ = ⇑φ := ⟨φ, rfl⟩
  have e : h.choose = φ := DFunLike.coe_injective h.choose_spec
  exact ⟨φ.valuationSubring, by rw [dite_eq_left h, e]⟩⟩
theorem proof1 : obligation1 := ⟨by
  unfold meaningful1; intros; assumption, by
  unfold claim1; rintro K _ G _ _ ⟨φ, rfl⟩ x hx
  have h : ∃ ψ : Valuation K G, ⇑ψ = ⇑φ := ⟨φ, rfl⟩
  have e : h.choose = φ := DFunLike.coe_injective h.choose_spec
  rw [dite_eq_left h, e] at hx; exact hx⟩
theorem proof2 : obligation2 := ⟨by
  unfold meaningful2; intros; exact ⟨fun _ => by assumption, fun _ => by assumption⟩, by
  unfold claim2; rintro K _ G _ _ ⟨φ, rfl⟩ _ ⟨A, rfl⟩ x ⟨hA, hx⟩
  have h : ∃ ψ : Valuation K G, ⇑ψ = ⇑φ := ⟨φ, rfl⟩
  have e : h.choose = φ := DFunLike.coe_injective h.choose_spec
  rw [dite_eq_left h, e] at hA
  have hA : A = φ.valuationSubring := SetLike.coe_injective (Set.ext hA)
  have h' : ∃ B : ValuationSubring K, (B : Set K) = A := ⟨A, rfl⟩
  have e' : h'.choose = A := SetLike.coe_injective h'.choose_spec
  rw [dite_eq_left h', e', hA] at hx
  obtain ⟨u, hu, rfl⟩ := hx; exact (Valuation.mem_unitGroup_iff _ _ _).1 hu⟩
theorem proof3 : obligation3 := ⟨by
  unfold meaningful3; intros; exact ⟨fun _ => by assumption, fun _ => by assumption⟩, by
  unfold claim3; rintro K _ G _ _ ⟨φ, rfl⟩ _ ⟨A, rfl⟩ x ⟨hA, hx⟩
  have h : ∃ ψ : Valuation K G, ⇑ψ = ⇑φ := ⟨φ, rfl⟩
  have e : h.choose = φ := DFunLike.coe_injective h.choose_spec
  rw [dite_eq_left h, e] at hA
  have hA : A = φ.valuationSubring := SetLike.coe_injective (Set.ext hA)
  have h' : ∃ B : ValuationSubring K, (B : Set K) = A := ⟨A, rfl⟩
  have e' : h'.choose = A := SetLike.coe_injective h'.choose_spec
  rw [dite_eq_left h', e', hA] at hx
  exact (Valuation.isEquiv_valuation_valuationSubring φ).lt_one_iff_lt_one.2 ((ValuationSubring.mem_nonunits_iff _).1 hx)⟩
theorem proof4 : obligation4 := ⟨by
  unfold meaningful4; intros; assumption, by
  unfold claim4; rintro K _ _ ⟨B, rfl⟩ x hx
  have h : ∃ C : ValuationSubring K, (C : Set K) = B := ⟨B, rfl⟩
  have e : h.choose = B := SetLike.coe_injective h.choose_spec
  rw [dite_eq_left h, e]; exact (ValuationSubring.inv_mem_nonunits_iff _).2 (Or.inr hx)⟩
theorem proof5 : obligation5 := ⟨by
  unfold meaningful5; intros; exact ⟨by assumption, fun _ => by assumption⟩, by
  unfold claim5; rintro K _ _ ⟨B, rfl⟩ x hx
  have h : ∃ C : ValuationSubring K, (C : Set K) = B := ⟨B, rfl⟩
  have e : h.choose = B := SetLike.coe_injective h.choose_spec
  rw [dite_eq_left h, e] at hx ⊢; obtain ⟨u, hu, rfl⟩ := hx; exact ⟨u, ValuationSubring.principal_units_le_units _ hu, rfl⟩⟩
theorem proof6 : obligation6 := ⟨by
  unfold meaningful6; rintro K _ A ⟨B, rfl⟩ P
  refine ⟨fun _ => ⟨B, rfl⟩, fun hP _ => ⟨B, IsLocalRing.maximalIdeal B, inferInstance, rfl, ?_⟩⟩
  have h : ∃ C : ValuationSubring K, (C : Set K) = B := ⟨B, rfl⟩
  have e : h.choose = B := SetLike.coe_injective h.choose_spec
  rw [ValuationSubring.image_maximalIdeal]; ext a
  have := hP a; rw [dite_eq_left h, e] at this; exact this.symm, by
  unfold claim6; rintro K _ _ ⟨B, rfl⟩ P hP a
  have h : ∃ C : ValuationSubring K, (C : Set K) = B := ⟨B, rfl⟩
  have e : h.choose = B := SetLike.coe_injective h.choose_spec
  rw [dite_eq_left h, e] at hP
  have hP' : P = B.nonunits := Set.ext hP
  have key : ∀ (C : ValuationSubring K) (I : Ideal C) (hI : I.IsPrime), (C : Set K) = B → Subtype.val '' (I : Set C) = P →
      ((C.ofPrime I : ValuationSubring K) : Set K) = B := by
    intro C I hI hC hIP
    obtain rfl : C = B := SetLike.coe_injective hC
    obtain rfl : I = IsLocalRing.maximalIdeal C := by
      apply SetLike.coe_injective; apply Set.image_injective.2 Subtype.val_injective
      rw [hIP, hP', ValuationSubring.image_maximalIdeal]
    rw [ValuationSubring.ofPrime_top]
  have hh : ∃ (C : ValuationSubring K) (I : Ideal C), I.IsPrime ∧ (C : Set K) = B ∧ Subtype.val '' (I : Set C) = P :=
    ⟨B, IsLocalRing.maximalIdeal B, inferInstance, rfl, by rw [hP', ValuationSubring.image_maximalIdeal]⟩
  rw [dite_eq_left hh]
  exact (Set.ext_iff.1 (key _ _ hh.choose_spec.choose_spec.1 hh.choose_spec.choose_spec.2.1 hh.choose_spec.choose_spec.2.2) a)⟩
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; rintro R _ G _ _ ⟨φ, rfl⟩ x y; exact φ.map_mul x y⟩
theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; rintro R _ G _ _ - _ - x y ⟨⟨φ, ψ, rfl, rfl, h⟩, hxy⟩; exact (h y x).1 hxy⟩

end GapUnblockJA18.Proofs
