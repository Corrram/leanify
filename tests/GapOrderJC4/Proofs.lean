import GapOrderJC4.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

set_option linter.unusedSimpArgs false

namespace GapOrderJC4.Proofs
open GapOrderJC4 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X _ a b B hB; exact hB b⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro X _ a b B hB; exact hB b⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro X _ A h; obtain ⟨I, e, h⟩ := h; exact ⟨I, e, h.toIsProper⟩⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro X _ A h; obtain ⟨I, rfl, h⟩ := h; exact I.isIdeal⟩

theorem proof4 : obligation4 := ⟨by
  unfold meaningful4; intro X _ x; have k : ∀ z : ℝ, Leanify.Prelude.isNat z → Leanify.Prelude.isNat (z + 1) := by rintro z ⟨n, rfl⟩; exact ⟨n + 1, by push_cast; rfl⟩
  exact ⟨fun z hz => ⟨hz, k z hz⟩, fun h s => ⟨monotone_nat_of_le_succ fun n => by simpa using h n ⟨n, rfl⟩, fun _ _ h => h⟩⟩, by
  unfold claim4; intro X _ x h s hs p hp; have k : Monotone fun n : ℕ => x n := monotone_nat_of_le_succ fun n => by simpa using h n ⟨n, rfl⟩
  rw [dite_eq_left k] at hs; subst hs; obtain ⟨n, rfl⟩ := hp; exact OmegaCompletePartialOrder.le_ωSup ⟨⟨fun n : ℕ => x n, k⟩⟩ n⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intro X _ A hA t ht h; exact Filter.notMem_hyperfilter_of_finite hA ((ht A).1 h)⟩

end GapOrderJC4.Proofs
