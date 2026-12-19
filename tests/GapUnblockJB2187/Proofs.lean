import GapUnblockJB2187.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB2187.Proofs
open GapUnblockJB2187 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ z
  exact NormedSpace.expSeries_apply_eq (z.f z.x) z.n⟩

end GapUnblockJB2187.Proofs
