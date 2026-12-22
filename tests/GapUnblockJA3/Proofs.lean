import GapUnblockJA3.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJA3.Proofs
open GapUnblockJA3 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; rintro R _ G _ _ _ a r x rfl; exact HahnSeries.coeff_single_same _ _⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro R _ G _ _ _ a x h; exact h⟩
theorem proof2 : obligation2 := ⟨by
  unfold meaningful2; rintro R _ G _ _ _ z s h rfl; exact h rfl, by
  unfold claim2; intro R _ G _ _ _ a x h; exact HahnSeries.order_le_of_coeff_ne_zero h⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; rintro R _ G _ _ _ a r x ⟨h, rfl⟩; exact HahnSeries.orderTop_single h⟩
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; rintro R _ G _ _ _ a r x rfl; exact HahnSeries.leadingCoeff_of_single⟩
theorem proof5 : obligation5 := ⟨by
  unfold meaningful5; rintro S _ R _ G _ _ _ s t a b ⟨φ, rfl⟩; exact ⟨φ.toAddMonoidHom, rfl⟩, by
  unfold claim5; rintro S _ R _ G _ _ _ x y a f ⟨φ, rfl⟩ rfl
  have h : ∃ ψ : R →+ S, ⇑ψ = ⇑φ := ⟨φ.toAddMonoidHom, rfl⟩
  rw [dite_eq_left h, ← congrFun h.choose_spec (x.coeff a)]; rfl⟩
theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; rintro G _ _ _ R _ r s x y ⟨rfl, rfl⟩; exact (map_mul (HahnSeries.C (Γ := G) (R := R)) r s).symm⟩
theorem proof7 : obligation7 := ⟨by
  unfold meaningful7; rintro R _ A _ B _ s ⟨e, rfl⟩ t a b; exact ⟨e, rfl⟩, by
  unfold claim7; rintro R _ A _ B _ g ⟨e, rfl⟩ a x y rfl
  have h : ∃ ψ : A ↪o B, ⇑ψ = ⇑e := ⟨e, rfl⟩
  rw [dite_eq_left h, ← congrFun h.choose_spec a]; exact HahnSeries.embDomain_coeff⟩

end GapUnblockJA3.Proofs
