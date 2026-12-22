import GapUnblockJA15.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJA15.Proofs
open GapUnblockJA15 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro A _ _ _ a b h; exact Eq.symm h⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro A _ _ _ a; exact ArchimedeanClass.mk_neg a⟩
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro R _ a b h; exact (Associates.mk_eq_mk_iff_associated.1 h).symm.dvd⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intros; rfl⟩
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro A _ _ _ a b; abel⟩
theorem proof5 : obligation5 := ⟨by
  unfold meaningful5; rintro G _ H _ z ⟨φ, rfl⟩ s t a; exact ⟨φ, rfl⟩, by
  unfold claim5; rintro G _ H _ f ⟨φ, rfl⟩ s hs
  have h : ∃ ψ : G →* H, ⇑ψ = ⇑φ := ⟨φ, rfl⟩
  exact ⟨Con.ker h.choose, fun x y => by rw [hs x y, dite_eq_left h]⟩⟩
theorem proof6 : obligation6 := ⟨by
  unfold meaningful6; rintro R _ S _ z ⟨φ, rfl⟩ s t a b p; exact ⟨φ, rfl⟩, by
  unfold claim6; rintro R _ S _ f ⟨φ, rfl⟩ a b p ⟨hp, e⟩
  have h : ∃ ψ : R →+* S, ⇑ψ = ⇑φ := ⟨φ, rfl⟩
  rw [hp, dite_eq_left h]; exact (RingCon.ker_apply _).2 (by rw [h.choose_spec]; exact e)⟩
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; rintro G _ y ⟨c, hc⟩ z s
  obtain rfl : ⇑c = y := funext fun a => funext fun b => propext (hc a b)
  rw [Con.conGen_of_con]⟩
theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; rintro G _ y ⟨c, hc⟩ z s
  obtain rfl : ⇑c = y := funext fun a => funext fun b => propext (hc a b)
  rw [RingCon.ringConGen_of_ringCon]⟩
theorem proof9 : obligation9 := ⟨by
  unfold meaningful9; rintro G _ H _ z ⟨φ, rfl⟩ s hs; exact ⟨⟨φ, rfl⟩, hs⟩, by
  unfold claim9; rintro G _ H _ f ⟨φ, rfl⟩ s ⟨c, hc⟩; exact ⟨Con.comap φ (map_mul φ) c, fun x y => hc _ _⟩⟩

end GapUnblockJA15.Proofs
