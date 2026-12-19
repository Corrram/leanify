import GapBicategoryMateInversion.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapBicategoryMateInversion.Proofs
open GapBicategoryMateInversion Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c S
  exact (CategoryTheory.Bicategory.mateEquiv (g := S.g) (h := S.h) S.a S.b).symm_apply_apply S.t⟩

end GapBicategoryMateInversion.Proofs
