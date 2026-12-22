import GapUnblockJB1406.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1406.Proofs
open GapUnblockJB1406 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  exact Polynomial.fourierCoeff_toAddCircle_natCast z.p z.n⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  exact Polynomial.fourierCoeff_toAddCircle_eq_zero_of_lt_zero z.p z.k z.hk⟩

end GapUnblockJB1406.Proofs
