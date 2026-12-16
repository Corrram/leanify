import GapUnblockJA6.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJA6.Proofs
open GapUnblockJA6 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; rintro K _ _ v ⟨w, rfl, -⟩; exact ⟨w.1, rfl, w.2⟩⟩
theorem proof1 : obligation1 := ⟨by
  unfold meaningful1; rintro K _ _ y ⟨w, rfl, -⟩; exact ⟨w, rfl⟩, by
  unfold claim1; rintro K _ _ v ⟨w, rfl, hw⟩
  have h : ∃ φ : NumberField.InfinitePlace K, ⇑φ = ⇑w := ⟨w, rfl⟩
  rw [dite_eq_left h, show h.choose = w from DFunLike.coe_injective h.choose_spec]
  simp [NumberField.InfinitePlace.mult, hw]⟩
theorem proof2 : obligation2 := ⟨by
  unfold meaningful2; rintro K _ _ y ⟨w, rfl, -⟩; exact ⟨w, rfl⟩, by
  unfold claim2; rintro K _ _ v ⟨w, rfl, hw⟩
  have h : ∃ φ : NumberField.InfinitePlace K, ⇑φ = ⇑w := ⟨w, rfl⟩
  rw [dite_eq_left h, show h.choose = w from DFunLike.coe_injective h.choose_spec]
  simp [NumberField.InfinitePlace.mult, NumberField.InfinitePlace.not_isReal_iff_isComplex.2 hw]⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; rintro K _ _ x ⟨u, -, rfl⟩; exact NumberField.RingOfIntegers.isIntegral_coe _⟩
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; rintro K _ _ x y ⟨hx, hy⟩; exact IsIntegral.add hx hy⟩
theorem proof5 : obligation5 := ⟨by
  unfold meaningful5; rintro K _ _ y hy; exact ⟨⟨y, hy⟩, rfl⟩, by
  unfold claim5; rintro K _ _ x hx; split_ifs; exacts [Nat.cast_nonneg _, le_rfl]⟩
theorem proof6 : obligation6 := ⟨by
  unfold meaningful6; rintro K _ _ y ⟨w, h, -⟩; exact ⟨w, h⟩, by
  unfold claim6; rintro K _ _ u ⟨w, hw, hm⟩
  have h : ∃ w, JAIsUnitFamily u w := ⟨w, hw⟩
  have e : h.choose = w := funext fun i => Units.ext (NumberField.RingOfIntegers.ext ((h.choose_spec i).trans (hw i).symm))
  rw [dite_eq_left h, e]; exact NumberField.Units.regOfFamily_ne_zero hm⟩

end GapUnblockJA6.Proofs
