import GapUnblockJA1.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJA1.Proofs
open GapUnblockJA1 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; rintro R _ G _ g r x rfl; simp⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; rintro R _ G _ g h x y ⟨rfl, rfl⟩; exact (map_mul _ _ _).symm⟩
theorem proof2 : obligation2 := ⟨by
  unfold meaningful2; rintro S _ R _ G _ s t a b ⟨φ, rfl⟩; exact ⟨φ.toAddMonoidHom, rfl⟩, by
  unfold claim2; rintro S _ R _ G _ x y g f ⟨φ, rfl⟩ rfl
  have h : ∃ ψ : R →+ S, ⇑ψ = ⇑φ := ⟨φ.toAddMonoidHom, rfl⟩
  rw [dite_eq_left h, ← congrFun h.choose_spec (x.coeff g)]; simp⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; rintro R _ G _ H _ φ - g r x rfl; simp⟩
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; rintro R _ G _ g x rfl
  simp [MonoidAlgebra.mem_supported, MonoidAlgebra.of_apply]; exact fun a h => Finset.mem_singleton.1 (Finsupp.support_single_subset h)⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; rintro R _ G _ g h x y rfl; simp⟩
theorem proof6 : obligation6 := ⟨by
  unfold meaningful6; rintro S _ R _ A _ _ G _ t _ a ⟨φ, rfl⟩ b p _; exact ⟨φ, rfl⟩, by
  unfold claim6; rintro S _ R _ A _ _ G _ f _ p ⟨φ, rfl⟩ g x rfl
  have h : ∃ ψ : G →* A, ⇑ψ = ⇑φ := ⟨φ, rfl⟩
  rw [dite_eq_left h, ← congrFun h.choose_spec g]; simp⟩

end GapUnblockJA1.Proofs
