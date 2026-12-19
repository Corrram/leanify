import GapAdjunctionAdditiveCorrespondence.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapAdjunctionAdditiveCorrespondence.Proofs
open GapAdjunctionAdditiveCorrespondence Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC S
  let := S.c
  let := S.d
  let := S.p
  let := S.h
  exact map_add (S.a.homAddEquiv S.X S.Y) S.f S.g⟩

end GapAdjunctionAdditiveCorrespondence.Proofs
