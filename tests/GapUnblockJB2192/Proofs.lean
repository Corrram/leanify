import GapUnblockJB2192.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB2192.Proofs
open GapUnblockJB2192 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ z
  exact (z.d.matroid.indep_iff' (I := z.s)).mp z.h⟩

end GapUnblockJB2192.Proofs
