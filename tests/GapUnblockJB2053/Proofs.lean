import GapUnblockJB2053.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB2053.Proofs
open GapUnblockJB2053 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ z
  exact ⟨z.p.enorm_eq_zero _,z.p.enorm_eq_zero _⟩⟩

end GapUnblockJB2053.Proofs
