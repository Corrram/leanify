import GapSortJF53.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSortJF53.Proofs
open GapSortJF53 Leanify.Types CategoryTheory AlgebraicGeometry

/- sheafseparated -/
unseal Leanify.Types.JFSetCatOf in
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intros; rename_i h; exact h.isSeparatedFor⟩

end GapSortJF53.Proofs
