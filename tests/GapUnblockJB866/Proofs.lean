import GapUnblockJB866.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB866.Proofs
open GapUnblockJB866 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro C _ z
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro C _ z
  exact (CategoryTheory.Nerve.strictSegal C).spine_spineToSimplex_apply z.p⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro C _ z
  exact (CategoryTheory.Nerve.strictSegal C).spineToSimplex_spine_apply z.d⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro C _ z
  exact (CategoryTheory.Nerve.strictSegal C).spineToSimplex_map (CategoryTheory.Nerve.strictSegal C) z.p z.f⟩

end GapUnblockJB866.Proofs
