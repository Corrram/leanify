import GapUnblockJA27.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJA27.Proofs
open GapUnblockJA27 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; rintro K _ V _ _ p v rfl; exact ⟨p.rep_nonzero, p.mk_rep.symm⟩⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro K _ V _ _ A h; exact Projectivization.dependent_iff_not_independent.2 h⟩
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro K _ V _ _ A B h hA; exact Projectivization.isCollinear_subset _ _ h hA⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro K _ V _ _ A B h hA
  rw [Projectivization.independent_iff] at hA ⊢
  exact hA.comp (Set.inclusion h) (Set.inclusion_injective h)⟩
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; rintro K _ g n - ⟨k, -, h⟩; exact ⟨k, h⟩⟩
theorem proof5 : obligation5 := ⟨by
  unfold meaningful5; intro K _ g hg b ht
  have hp : g.partDens.get? 0 ≠ none := fun h => ht ⟨0, by norm_num, GenContFract.terminatedAt_iff_partDen_none.2 h⟩
  obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.1 hp
  exact ⟨⟨0, c, by norm_num, hc⟩, fun _ => ⟨1, by norm_num⟩⟩, by
  unfold claim5; rintro K _ g hg b ht rfl
  have hn : g.s.get? 0 ≠ none := fun h => ht ⟨0, by norm_num, h⟩
  obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.1 hn
  rw [Nat.floor_one, Nat.floor_zero, GenContFract.first_den_eq hc, GenContFract.partDen_eq_s_b hc]; rfl⟩

end GapUnblockJA27.Proofs
