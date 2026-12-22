import GapUnblockJA80.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJA80.Proofs
open GapUnblockJA80 Leanify.Types

theorem linearE {K V : Type} [Field K] [AddCommGroup V] [Module K V] (W : Projectivization.Subspace K V) :
    JAProjSubspaceLinearOf (W : Set (Projectivization K V)) = (Projectivization.Subspace.submodule W : Set V) := by
  have h : ∃ U : Projectivization.Subspace K V, (U : Set (Projectivization K V)) = W := ⟨W, rfl⟩
  refine (dite_eq_left h).trans ?_; rw [SetLike.coe_injective h.choose_spec]
theorem projE {K V : Type} [Field K] [AddCommGroup V] [Module K V] (W : Submodule K V) :
    JAProjOfSubspaceOf (β := K) (W : Set V) = (W.projectivization : Set (Projectivization K V)) := by
  have h : ∃ U : Submodule K V, (U : Set V) = W := ⟨W, rfl⟩
  refine (dite_eq_left h).trans ?_; rw [SetLike.coe_injective h.choose_spec]
theorem mem_iff {K V : Type} [Field K] [AddCommGroup V] [Module K V] (W : Projectivization.Subspace K V) (p : Projectivization K V) :
    p ∈ W ↔ p.submodule ≤ Projectivization.Subspace.submodule W := by
  rw [← Submodule.mem_projectivization_iff_submodule_le]; simp

theorem proof0 : obligation0 := ⟨by
  unfold meaningful0; intro K _ V _ _ _ h _ _ _; exact h, by
  unfold claim0; rintro K _ V _ _ _ ⟨W, rfl⟩ p U hU L hL
  refine (mem_iff W p).trans ⟨fun h b hb => ?_, fun h b hb => ?_⟩
  · refine (hU b).2 ?_; change b ∈ JAProjSubspaceLinearOf _; rw [linearE]; exact h ((hL b).1 hb)
  · have := (hU b).1 (h b ((hL b).2 hb)); change b ∈ JAProjSubspaceLinearOf _ at this; rw [linearE] at this; exact this⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; rintro K _ V _ _ _ ⟨W, rfl⟩ p q r L hL M hM N hN hp hq h
  refine (mem_iff W r).2 fun b hb => ?_
  obtain ⟨x, hx, y, hy, rfl⟩ := h b ((hN b).2 hb)
  exact Submodule.add_mem _ ((mem_iff W p).1 hp ((hL x).1 hx)) ((mem_iff W q).1 hq ((hM y).1 hy))⟩
theorem proof2 : obligation2 := ⟨by
  unfold meaningful2; rintro K _ V _ _ _ ⟨W, rfl⟩ A; exact ⟨fun _ => ⟨W, rfl⟩, fun hA _ => ⟨W.projectivization, ((Set.ext hA).trans (projE W)).symm⟩⟩, by
  unfold claim2; rintro K _ V _ _ _ ⟨W, rfl⟩ A hA t
  obtain rfl := (Set.ext hA).trans (projE W)
  refine iff_of_eq (congrArg (t ∈ ·) ((linearE _).trans ?_)); simp⟩
theorem proof3 : obligation3 := ⟨by
  unfold meaningful3; rintro K _ V _ _ _ ⟨W, rfl⟩ U; exact ⟨fun _ => ⟨W, rfl⟩, fun hU _ => ⟨Projectivization.Subspace.submodule W, ((Set.ext hU).trans (linearE W)).symm⟩⟩, by
  unfold claim3; rintro K _ V _ _ _ ⟨W, rfl⟩ U hU t
  obtain rfl := (Set.ext hU).trans (linearE W)
  refine iff_of_eq (congrArg (t ∈ ·) ((projE _).trans ?_)); simp⟩
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; rintro K _ V _ _ _ ⟨W, rfl⟩ S T hT h t ht; exact Projectivization.Subspace.span_le_subspace_iff.2 h ((hT t).1 ht)⟩

end GapUnblockJA80.Proofs
