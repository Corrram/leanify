import GapEssentialFullSieveInsertionValues.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapEssentialFullSieveInsertionValues.Proofs
open GapEssentialFullSieveInsertionValues Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC S
  let := S.d
  let := S.a
  let := S.b
  exact (Sieve.essSurjFullFunctorGaloisInsertion S.F S.X).l_u_eq S.V⟩

end GapEssentialFullSieveInsertionValues.Proofs
