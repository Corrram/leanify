import GapRightResolutionDownwardArrows.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapRightResolutionDownwardArrows.Proofs
open GapRightResolutionDownwardArrows Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC S
  let := S.a
  let := S.b
  let := S.h
  exact (Localization.isoOfHom S.L S.V S.R.w S.R.hw).hom_inv_id_assoc S.g⟩

end GapRightResolutionDownwardArrows.Proofs
