import GapUnblockJB1755.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1755.Proofs
open GapUnblockJB1755 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  exact (SSet.StrictSegalCore.spineToSimplexAux z.h z.p).property⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  exact Equiv.symm_apply_apply _ _⟩

end GapUnblockJB1755.Proofs
