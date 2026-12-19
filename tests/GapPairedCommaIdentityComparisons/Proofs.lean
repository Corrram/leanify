import GapPairedCommaIdentityComparisons.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapPairedCommaIdentityComparisons.Proofs
open GapPairedCommaIdentityComparisons Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC S
  let := S.d
  let := S.e
  exact ⟨(Comma.mapLeftId S.L S.R).hom_inv_id, (Comma.mapRightId S.R S.L).hom_inv_id⟩⟩

end GapPairedCommaIdentityComparisons.Proofs
