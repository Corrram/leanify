import GapUnblockJA25.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJA25.Proofs
open GapUnblockJA25 Leanify.Types

theorem proof0 : obligation0 := ⟨by
  unfold meaningful0; intro R _ M _ _ N _ _ f hf _ _ _; exact ⟨hf.mk' f, rfl⟩, by
  unfold claim0; rintro R _ M _ _ N _ _ f hf m x rfl; simp⟩
theorem proof1 : obligation1 := ⟨by
  unfold meaningful1; rintro R _ M _ _ A _ f hf g hg r x h0 h1 _; exact ⟨hf, hg, h0, fun a m => ⟨h1 a m, (h1 a m).trans (mul_comm _ _)⟩⟩, by
  unfold claim1; rintro R _ M _ _ A _ f hf g ⟨ψ, rfl⟩ r x h0 h1 rfl; simp⟩
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; rintro G _ _ _ _ _ x y g h ⟨rfl, rfl⟩; exact (WithZero.coe_mul g h).symm⟩
theorem proof3 : obligation3 := ⟨by
  unfold meaningful3; rintro G _ H _ f ⟨φ, rfl⟩ _ _ _; exact ⟨φ, rfl⟩, by
  unfold claim3; rintro G _ H _ f ⟨φ, rfl⟩ x g rfl
  have h : ∃ ψ : G →* _, ⇑ψ = ⇑φ := ⟨φ, rfl⟩
  have e : h.choose = φ := DFunLike.coe_injective h.choose_spec
  rw [dite_eq_left h, e]; rfl⟩
theorem proof4 : obligation4 := ⟨by
  unfold meaningful4; rintro G _ H _ f ⟨φ, rfl⟩ _ _ _; exact ⟨φ, rfl⟩, by
  unfold claim4; rintro G _ N _ f ⟨φ, rfl⟩ g x rfl
  have h : ∃ ψ : G →* _, ⇑ψ = ⇑φ := ⟨φ, rfl⟩
  have e : h.choose = φ := DFunLike.coe_injective h.choose_spec
  rw [dite_eq_left h, e]; rfl⟩

end GapUnblockJA25.Proofs
