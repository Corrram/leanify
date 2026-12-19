import GapUnblockJB867.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB867.Proofs
open GapUnblockJB867 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro C _ z
  apply ((CategoryTheory.Nerve.strictSegal C).spineEquiv (z.n + 1)).injective
  exact ((SSet.StrictSegal.ofIsStrictSegal (CategoryTheory.nerve C)).spine_spineToSimplex_apply z.p).trans ((CategoryTheory.Nerve.strictSegal C).spine_spineToSimplex_apply z.p).symm⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro C _ z
  exact Equiv.injective _⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro C _ z
  exact Equiv.surjective _⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro C _ z
  exact (SSet.Truncated.StrictSegal.ofIsStrictSegal ((SSet.truncation (z.n + 1)).obj (CategoryTheory.nerve C))).spine_spineToSimplex_apply (z.n + 1) le_rfl z.p⟩

end GapUnblockJB867.Proofs
