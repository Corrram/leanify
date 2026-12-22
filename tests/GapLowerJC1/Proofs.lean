import GapLowerJC1.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

set_option linter.unusedSimpArgs false

namespace GapLowerJC1.Proofs
open GapLowerJC1 Leanify.Types

theorem proof0 : obligation0 := ⟨by
  unfold meaningful0; intro X _ A hA C hC x B _ _; exact hA, by
  unfold claim0; intro X _ A hA C hC x B h1 h2 h; rw [dite_eq_left hA, LowerSet.coe_erase] at h; subst h; exact fun p hp => ⟨h1 p hp, fun q => h2 (hC q hp)⟩⟩

theorem proof1 : obligation1 := ⟨by
  unfold meaningful1; intro X _ A hA C hC x B _ _; exact hA, by
  unfold claim1; intro X _ A hA C hC x B h1 h2 h; rw [dite_eq_left hA, LowerSet.coe_erase] at h; subst h; exact fun q => q.2 (le_refl x)⟩

theorem proof2 : obligation2 := ⟨by
  unfold meaningful2; intro X _ A hA C hC D B _ _; exact hA, by
  unfold claim2; intro X _ A hA C hC D B h1 h2 h; rw [dite_eq_left hA, LowerSet.coe_sdiff] at h; subst h; have e : C ∩ D = ∅ := h2.trans (by ext z; exact ⟨fun h => h trivial, fun h => h.elim⟩); exact fun p hp => ⟨h1 p hp, fun ⟨d, hd, q⟩ => (e ▸ (⟨hC q hp, hd⟩ : d ∈ C ∩ D) : d ∈ (∅ : Set X))⟩⟩

theorem proof3 : obligation3 := ⟨by
  unfold meaningful3; intro X _ A hA C hC D B _ _; exact hA, by
  unfold claim3; intro X _ A hA C hC D B h1 h2 h; rw [dite_eq_left hA, LowerSet.coe_sdiff] at h; subst h; ext z; exact ⟨fun q => (q.1.2 ⟨z, q.2, le_refl z⟩).elim, fun q => (q trivial).elim⟩⟩

theorem proof4 : obligation4 := ⟨by
  unfold meaningful4; intro X _ A hA C hC x B _ _; exact hA, by
  unfold claim4; intro X _ A hA C hC x B h1 h2 h; rw [dite_eq_left hA, UpperSet.coe_erase] at h; subst h; exact fun p hp => ⟨h1 p hp, fun q => h2 (hC q hp)⟩⟩

theorem proof5 : obligation5 := ⟨by
  unfold meaningful5; intro X _ A hA C hC x B _ _; exact hA, by
  unfold claim5; intro X _ A hA C hC x B h1 h2 h; rw [dite_eq_left hA, UpperSet.coe_erase] at h; subst h; exact fun q => q.2 (le_refl x)⟩

theorem proof6 : obligation6 := ⟨by
  unfold meaningful6; intro X _ A hA C hC D B _ _; exact hA, by
  unfold claim6; intro X _ A hA C hC D B h1 h2 h; rw [dite_eq_left hA, UpperSet.coe_sdiff] at h; subst h; have e : C ∩ D = ∅ := h2.trans (by ext z; exact ⟨fun h => h trivial, fun h => h.elim⟩); exact fun p hp => ⟨h1 p hp, fun ⟨d, hd, q⟩ => (e ▸ (⟨hC q hp, hd⟩ : d ∈ C ∩ D) : d ∈ (∅ : Set X))⟩⟩

theorem proof7 : obligation7 := ⟨by
  unfold meaningful7; intro X _ A hA C hC D B _ _; exact hA, by
  unfold claim7; intro X _ A hA C hC D B h1 h2 h; rw [dite_eq_left hA, UpperSet.coe_sdiff] at h; subst h; ext z; exact ⟨fun q => (q.1.2 ⟨z, q.2, le_refl z⟩).elim, fun q => (q trivial).elim⟩⟩

theorem proof8 : obligation8 := ⟨by
  unfold meaningful8; intro X _ a A h; have e : A = Set.Iic a := Set.ext h; subst e; exact isLowerSet_Iic a, by
  unfold claim8; intro X _ a A h; have e : A = Set.Iic a := Set.ext h; subst e; rw [dite_eq_left (isLowerSet_Iic a), LowerSet.coe_erase]; ext z; exact ⟨fun q => lt_of_le_not_ge q.1 q.2, fun q => ⟨le_of_lt q, not_le_of_gt q⟩⟩⟩

theorem proof9 : obligation9 := ⟨by
  unfold meaningful9; intro X _ a A h; have e : A = Set.Ici a := Set.ext h; subst e; exact isUpperSet_Ici a, by
  unfold claim9; intro X _ a A h; have e : A = Set.Ici a := Set.ext h; subst e; rw [dite_eq_left (isUpperSet_Ici a), UpperSet.coe_erase]; ext z; exact ⟨fun q => lt_of_le_not_ge q.1 q.2, fun q => ⟨le_of_lt q, not_le_of_gt q⟩⟩⟩

end GapLowerJC1.Proofs
