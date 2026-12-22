import GapUnblockJA5.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJA5.Proofs
open GapUnblockJA5 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; rintro H _ G _ a x rfl; simp⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; rintro G _ H _ b x rfl; simp⟩
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; rintro G _ H _ b x rfl; simp⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; rintro H _ G _ a x rfl; simp⟩
theorem proof4 : obligation4 := ⟨by
  unfold meaningful4; rintro G _ H _ L _ s ⟨φ, rfl⟩ t ⟨ψ, rfl⟩ a b p q _; exact ⟨⟨ψ, rfl⟩, ⟨φ, rfl⟩⟩, by
  unfold claim4; rintro G _ H _ L _ f ⟨φ, rfl⟩ g ⟨ψ, rfl⟩ a b x y ⟨rfl, rfl⟩
  have h : (∃ χ : G →+ L, ⇑χ = ⇑φ) ∧ ∃ χ : H →+ L, ⇑χ = ⇑ψ := ⟨⟨φ, rfl⟩, ⟨ψ, rfl⟩⟩
  rw [dite_eq_left h, ← congrFun h.1.choose_spec a, ← congrFun h.2.choose_spec b]; simp⟩

end GapUnblockJA5.Proofs
