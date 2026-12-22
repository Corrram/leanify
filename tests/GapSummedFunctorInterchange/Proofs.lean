import GapSummedFunctorInterchange.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSummedFunctorInterchange.Proofs
open GapSummedFunctorInterchange Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC S
  cases S with
  | mk D E B F G X => cases X <;> rfl⟩

end GapSummedFunctorInterchange.Proofs
