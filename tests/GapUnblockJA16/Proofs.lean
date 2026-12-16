import GapUnblockJA16.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJA16.Proofs
open GapUnblockJA16 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro G _ _ _ a; exact MulArchimedeanClass.mk_inv a⟩
theorem proof1 : obligation1 := ⟨by
  unfold meaningful1; rintro M _ N _ z ⟨φ, rfl⟩ s t a b p; exact ⟨φ, rfl⟩, by
  unfold claim1; rintro M _ N _ f ⟨φ, rfl⟩ t a b ⟨ht, e⟩
  have h : ∃ ψ : M →+ N, ⇑ψ = ⇑φ := ⟨φ, rfl⟩
  rw [ht, dite_eq_left h] at e
  have e' := AddCon.ker_apply.1 e
  rwa [h.choose_spec] at e'⟩
theorem proof2 : obligation2 := ⟨by
  unfold meaningful2; rintro G _ H _ z ⟨φ, rfl⟩ s hs; exact ⟨⟨φ, rfl⟩, hs⟩, by
  unfold claim2; rintro M _ N _ f ⟨φ, rfl⟩ s ⟨c, hc⟩; exact ⟨AddCon.comap φ (map_add φ) c, fun x y => hc _ _⟩⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; rintro X M _ f x w rfl; simp⟩
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; rintro X N _ g x w rfl; simp⟩

end GapUnblockJA16.Proofs
