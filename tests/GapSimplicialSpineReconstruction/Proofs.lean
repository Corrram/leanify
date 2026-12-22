import GapSimplicialSpineReconstruction.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSimplicialSpineReconstruction.Proofs
open GapSimplicialSpineReconstruction Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C S
  exact fun i => congrFun (S.t.spineToSimplex_spine S.n) (S.f i)⟩

end GapSimplicialSpineReconstruction.Proofs
