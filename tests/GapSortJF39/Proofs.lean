import GapSortJF39.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSortJF39.Proofs
open GapSortJF39 Leanify.Types CategoryTheory

/- invariants -/
theorem proof0 : obligation0 := ⟨by unfold meaningful0; intros; rename_i h; exact ⟨⟨⟨0, by simp⟩, h⟩, fun _ => h⟩, by
  unfold claim0; intros; rename_i h; obtain ⟨rfl, rfl⟩ := h; rw [Nat.floor_zero]; exact ⟨groupCohomology.H0Iso _⟩⟩
/- coinvariants -/
theorem proof1 : obligation1 := ⟨by unfold meaningful1; intros; rename_i h; exact ⟨⟨⟨0, by simp⟩, h⟩, fun _ => h⟩, by
  unfold claim1; intros; rename_i h; obtain ⟨rfl, rfl⟩ := h; rw [Nat.floor_zero]; exact ⟨groupHomology.H0Iso _⟩⟩

end GapSortJF39.Proofs
