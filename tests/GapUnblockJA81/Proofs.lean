import GapUnblockJA81.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJA81.Proofs
open GapUnblockJA81 Leanify.Types

theorem lengthE {G : Type} [Group G] {S : Set G} (h : Subgroup.closure S = ⊤) (g : G) :
    JAWordLengthInOf g S = (Group.Generators.ofSet h).wordLength g := dite_eq_left h
theorem distE {G : Type} [Group G] {S : Set G} (h : Subgroup.closure S = ⊤) (g k : G) :
    JAWordDistanceOf g k S = (Group.Generators.ofSet h).groupNorm (g⁻¹ * k) := dite_eq_left h

theorem proof0 : obligation0 := ⟨by
  unfold meaningful0; intro G _ S h _ _ _; exact ⟨h, fun _ _ => ⟨h, fun _ => h⟩⟩, by
  unfold claim0; intro G _ S hS g h m hm n hn; rw [hm.trans (lengthE hS g), hn.trans (lengthE hS h)]; refine (lengthE hS _).trans_le ?_; exact_mod_cast (Group.Generators.ofSet hS).wordLength_mul_le g h⟩
theorem proof1 : obligation1 := ⟨by
  unfold meaningful1; intro G _ S h _; exact ⟨h, h⟩, by
  unfold claim1; intro G _ S hS g; refine (lengthE hS _).trans (Eq.trans ?_ (lengthE hS _).symm); rw [Group.Generators.wordLength_inv]⟩
theorem proof2 : obligation2 := ⟨by
  unfold meaningful2; intro G _ S h _; exact h, by
  unfold claim2; intro G _ S hS g hg; have := (lengthE hS g).symm.trans hg; exact (Group.Generators.ofSet hS).wordLength_eq_zero_iff.1 (by exact_mod_cast this)⟩
theorem proof3 : obligation3 := ⟨by
  unfold meaningful3; intro G _ S h _ _; exact h, by
  unfold claim3; intro G _ S hS s ⟨hs, h1⟩
  refine (lengthE hS s).trans ?_
  have h : (Group.Generators.ofSet hS).wordLength s ≤ 1 := ((Group.Generators.ofSet hS).wordLength_le_iff s).2 ⟨[(⟨s, hs⟩, true)], le_rfl, by simp [Group.Generators.wordProd]⟩
  have h0 : (Group.Generators.ofSet hS).wordLength s ≠ 0 := fun e => h1 ((Group.Generators.ofSet hS).wordLength_eq_zero_iff.1 e)
  exact_mod_cast (show (Group.Generators.ofSet hS).wordLength s = 1 by omega)⟩
theorem proof4 : obligation4 := ⟨by
  unfold meaningful4; intro G _ S h _ _ _; exact ⟨h, h⟩, by
  unfold claim4; intro G _ S hS g h k; refine (distE hS _ _).trans (Eq.trans ?_ (distE hS _ _).symm); rw [show (k * g)⁻¹ * (k * h) = g⁻¹ * h by group]⟩
theorem proof5 : obligation5 := ⟨by
  unfold meaningful5; intro G _ S h _ _; exact ⟨h, h⟩, by
  unfold claim5; intro G _ S hS g h; refine (distE hS _ _).trans (Eq.trans ?_ (distE hS _ _).symm); rw [← map_inv_eq_map, mul_inv_rev, inv_inv]⟩

end GapUnblockJA81.Proofs
