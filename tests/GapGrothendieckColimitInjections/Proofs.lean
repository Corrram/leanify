import GapGrothendieckColimitInjections.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapGrothendieckColimitInjections.Proofs
open GapGrothendieckColimitInjections Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c S
  let := S.a
  let := S.b
  let := S.h
  let := S.p
  let := S.q
  exact CategoryTheory.Functor.ι_colimitIsoColimitGrothendieck_hom S.L S.G S.X⟩

end GapGrothendieckColimitInjections.Proofs
