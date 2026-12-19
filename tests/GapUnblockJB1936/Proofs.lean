import GapUnblockJB1936.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1936.Proofs
open GapUnblockJB1936 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ _ z
  exact OpenPartialHomeomorph.univBall_apply_zero _ _⟩

end GapUnblockJB1936.Proofs
