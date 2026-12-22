import GapUnblockJA17.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJA17.Proofs
open GapUnblockJA17 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; rintro H _ K _ G _ V _ _ r f ⟨φ, rfl⟩ s ⟨ρ, hρ⟩ hs; exact ⟨ρ.comp φ, fun g v => by rw [hs]; exact hρ _ _⟩⟩
theorem proof1 : obligation1 := ⟨by
  unfold meaningful1; intro K _ G _ V _ _ s t a b h; exact h, by
  unfold claim1; rintro K _ G _ V _ _ r c g h hr ⟨d, hd, e⟩
  have := (groupCohomology.mem_cocycles₁_iff (A := JArep K r) d).1 hd g h
  rw [← e, ← e, ← e, this]; exact congrArg (· + d g) (QArep_apply K hr g (d h))⟩
theorem proof2 : obligation2 := ⟨by
  unfold meaningful2; intro K _ G _ V _ _ s t h; exact ⟨h, fun _ => h⟩, by
  unfold claim2; rintro K _ G _ V _ _ r c - ⟨d, hd, e⟩; exact ⟨d, groupCohomology.coboundaries₁_le_cocycles₁ _ hd, e⟩⟩
theorem proof3 : obligation3 := ⟨by
  unfold meaningful3; intro K _ G _ V _ _ s t a b h; exact h, by
  unfold claim3; rintro K _ G _ V _ _ r c v g hr rfl; exact congrArg (· - v) (QArep_apply K hr g v)⟩
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; rintro K _ G _ V _ _ r c - ⟨hr, d, hd, e⟩; exact ⟨hr, d, groupCohomology.coboundaries₂_le_cocycles₂ _ hd, e⟩⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; rintro K _ G _ V _ _ r c d - ⟨hr, hc, hd, e⟩; exact ⟨hr, hd, hc, e.symm⟩⟩
theorem proof6 : obligation6 := ⟨by
  unfold meaningful6; intro K _ G _ V _ _ s t h; exact ⟨fun _ => h, fun _ => h⟩, by
  unfold claim6; rintro K _ G _ V _ _ r c - ⟨⟨-, k, hk, hs⟩, d, hd, e⟩
  obtain rfl : k = 1 := by exact_mod_cast hk
  exact ⟨d, (groupCohomology.H1π_eq_zero_iff ⟨d, hd⟩).1 (Subsingleton.elim _ _), e⟩⟩
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; rintro K _ G _ V _ _ r hr ⟨-, h⟩
  have : Subsingleton G := ⟨fun a b => (h a).trans (h b).symm⟩
  exact ⟨hr, 1, by simp, ModuleCat.subsingleton_of_isZero (isZero_groupHomology_succ_of_subsingleton _ 0)⟩⟩
theorem proof8 : obligation8 := ⟨by
  unfold meaningful8; intro K _ G _ V _ _ s t h; exact ⟨h, fun _ => h⟩, by
  unfold claim8; intro K _ G _ V _ _ r c _ hc; exact hc⟩
theorem proof9 : obligation9 := ⟨by
  unfold meaningful9; intro K _ G _ V _ _ s t h; exact ⟨h, fun _ => h⟩, by
  unfold claim9; intro K _ G _ V _ _ r c _ hc; exact groupHomology.boundaries₁_le_cycles₁ _ hc⟩

end GapUnblockJA17.Proofs
