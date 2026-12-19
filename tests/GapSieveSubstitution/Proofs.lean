import GapSieveSubstitution.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSieveSubstitution.Proofs
open GapSieveSubstitution Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c S Y f h
  exact CategoryTheory.Sieve.pushforward_le_bind_of_mem S.P S.R f h⟩

end GapSieveSubstitution.Proofs
