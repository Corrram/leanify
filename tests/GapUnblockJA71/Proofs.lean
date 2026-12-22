import GapUnblockJA71.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJA71.Proofs
open GapUnblockJA71 Leanify.Types

theorem proof0 : obligation0 := ⟨by
  unfold meaningful0; intro W _ S hS w; exact fun _ => ⟨hS, hS⟩, by
  unfold claim0; intro W _ S hS w a; exact exists_congr fun h => exists_congr fun i => and_congr_right fun _ => h.choose_spec.choose.isLeftDescent_inv_iff⟩
theorem proof1 : obligation1 := ⟨by
  unfold meaningful1; intro W _ S hS w; exact fun _ => hS, by
  unfold claim1; intro W _ S hS w hw; obtain ⟨i, hi⟩ := hS.choose_spec.choose.exists_leftDescent_of_ne_one hw; exact ⟨i, hS, i, rfl, hi⟩⟩
theorem proof2 : obligation2 := ⟨by
  unfold meaningful2; intro W _ S hS w; exact fun _ => ⟨fun _ => hS, fun _ _ _ _ => ⟨hS, fun _ _ => hS⟩⟩, by
  unfold claim2; intro W _ S hS w D hD s hs m hm n hn
  obtain ⟨h, i, rfl, hi⟩ := (hD s).1 hs
  have e := h.choose_spec.choose.isRightDescent_iff.1 hi
  rw [h.choose_spec.choose_spec i] at e
  rw [hn.trans (dite_eq_left h), hm.trans (dite_eq_left h)]; exact_mod_cast e⟩
theorem proof3 : obligation3 := ⟨by
  unfold meaningful3; intro W _ S hS w; exact fun _ _ _ => ⟨fun _ => hS, fun _ _ _ => hS⟩, by
  unfold claim3; intro W _ S hS w s hs D hD E hE
  rw [hD, hE]; by_cases hi : hS.choose_spec.choose.IsLeftDescent w ⟨s, hs⟩
  · exact .inl ⟨hS, ⟨s, hs⟩, rfl, hi⟩
  · refine .inr ⟨hS, ⟨s, hs⟩, rfl, ?_⟩
    have := (not_congr hS.choose_spec.choose.isLeftDescent_iff_not_isLeftDescent_mul).1 hi
    rw [not_not, hS.choose_spec.choose_spec] at this; exact this⟩
theorem proof4 : obligation4 := ⟨by
  unfold meaningful4; intro W _ S hS w; exact fun _ => ⟨fun _ => hS, fun _ _ _ => hS⟩, by
  unfold claim4; intro W _ S hS w D hD N hN p
  rw [hD, hN]; constructor
  · rintro ⟨h, i, rfl, hi⟩
    refine ⟨⟨h, ?_⟩, i.2⟩
    have := (h.choose_spec.choose.isLeftInversion_simple_iff_isLeftDescent w i).2 hi
    rwa [h.choose_spec.choose_spec] at this
  · rintro ⟨⟨h, hp⟩, hi⟩
    refine ⟨h, ⟨p, hi⟩, rfl, (h.choose_spec.choose.isLeftInversion_simple_iff_isLeftDescent w ⟨p, hi⟩).1 ?_⟩
    rwa [h.choose_spec.choose_spec]⟩
theorem proof5 : obligation5 := ⟨by
  unfold meaningful5; intro W _ S hS w; exact fun _ => ⟨hS, hS⟩, by
  unfold claim5; intro W _ S hS w a; exact exists_congr fun h => h.choose_spec.choose.isLeftInversion_inv_iff.symm⟩
theorem proof6 : obligation6 := ⟨by
  unfold meaningful6; intro W _ S hS w; exact fun _ _ => hS, by
  unfold claim6; intro W _ S hS w N hN t ht; obtain ⟨_, hi⟩ := (hN t).1 ht; exact hi.1.pow_two⟩

end GapUnblockJA71.Proofs
