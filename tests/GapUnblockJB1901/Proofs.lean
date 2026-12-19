import GapUnblockJB1901.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1901.Proofs
open GapUnblockJB1901 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ z
  exact ContinuousMap.mkD_of_continuous (z.f.curry z.x).continuous⟩

end GapUnblockJB1901.Proofs
