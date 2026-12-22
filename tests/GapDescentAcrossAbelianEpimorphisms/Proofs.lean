import GapDescentAcrossAbelianEpimorphisms.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapDescentAcrossAbelianEpimorphisms.Proofs
open GapDescentAcrossAbelianEpimorphisms Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c S
  let := S.a
  let := S.e
  exact Abelian.comp_epiDesc S.f S.g S.h⟩

end GapDescentAcrossAbelianEpimorphisms.Proofs
