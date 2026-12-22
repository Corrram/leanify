import GapUnblockJB2051.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB2051.Proofs
open GapUnblockJB2051 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ z
  exact ⟨z.p.enorm_eq_zero _,z.p.enorm_eq_zero _⟩⟩

end GapUnblockJB2051.Proofs
