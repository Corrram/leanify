import GapUnblockJB1597.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1597.Proofs
open GapUnblockJB1597 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ z
  exact z.h.toSSet.h₀⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ z
  exact z.h.toSSet.h₁⟩

end GapUnblockJB1597.Proofs
