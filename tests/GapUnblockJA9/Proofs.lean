import GapUnblockJA9.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJA9.Proofs
open GapUnblockJA9 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; rintro s t K _ _ x y ⟨rfl, rfl⟩; exact map_mul _ _ _⟩
theorem proof1 : obligation1 := ⟨by
  unfold meaningful1; rintro K _ _ y z ⟨ψ, rfl, h⟩ s -; exact ⟨⟨ψ, h⟩, rfl⟩, by
  unfold claim1; rintro K _ _ x v ⟨ψ, rfl, hψ⟩ a rfl
  have h : ∃ w : NumberField.InfinitePlace K, ⇑w = ⇑ψ := ⟨⟨ψ, hψ⟩, rfl⟩
  rw [dite_eq_left h, NumberField.mixedEmbedding.normAtPlace_apply]; exact congrFun h.choose_spec a⟩
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; rintro K _ _ x B h; exact h⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; rintro K _ _ x h; exact h.1⟩
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; rintro K _ _ x h; exact h.1⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; rintro K _ _ x h; exact h.2⟩
theorem proof6 : obligation6 := ⟨by
  unfold meaningful6; intro K _ _ y z h; exact h, by
  unfold claim6; rintro K _ _ x a ⟨h, rfl⟩
  have h' : x ∈ NumberField.mixedEmbedding.fundamentalCone.integerSet K := h
  rw [dite_eq_left h']; exact NumberField.mixedEmbedding.fundamentalCone.mixedEmbedding_preimageOfMemIntegerSet ⟨x, h'⟩⟩

end GapUnblockJA9.Proofs
