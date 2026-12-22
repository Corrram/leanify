import GapConstantCoproductComparisons.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapConstantCoproductComparisons.Proofs
open GapConstantCoproductComparisons Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c S
  let := S.a
  let := S.b
  let := S.h
  exact CategoryTheory.Limits.map_ι_sigmaConstObjCompIso_hom_app S.F S.X S.i⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C c S
  let := S.a
  let := S.b
  let := S.h
  exact CategoryTheory.Limits.ι_sigmaConstObjCompIso_inv_app S.F S.X S.i⟩

end GapConstantCoproductComparisons.Proofs
