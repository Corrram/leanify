import GapReopenedA4.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapReopenedA4.Proofs
open GapReopenedA4 Leanify.Types

theorem proof0 : obligation0 := ⟨by unfold meaningful0; intro x hx _; obtain ⟨k, rfl⟩ := hx; exact ⟨⟨(k:ℤ), by simp⟩, by positivity⟩, by
  unfold claim0; intro x hx y hy; subst hy; obtain ⟨k, rfl⟩ := hx; simp [Leanify.Permutations.degree, Leanify.Permutations.cyclicShift]⟩
end GapReopenedA4.Proofs
