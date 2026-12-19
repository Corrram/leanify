import GapRightKanBaseChangeCriteria.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapRightKanBaseChangeCriteria.Proofs
open GapRightKanBaseChangeCriteria Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC S
  let := S.d
  let := S.e
  let := S.a
  let := S.v
  let := S.h
  let := S.k
  exact S.w.isIso_ranBaseChange_app_iff S.F⟩

end GapRightKanBaseChangeCriteria.Proofs
