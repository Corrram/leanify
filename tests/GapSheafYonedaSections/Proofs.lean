import GapSheafYonedaSections.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSheafYonedaSections.Proofs
open GapSheafYonedaSections Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC S
  let := S.h
  exact (S.J.yonedaEquiv (X := S.X) (F := S.F)).apply_symm_apply S.x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C hC S
  let := S.h
  exact (GrothendieckTopology.uliftYonedaEquiv.{0} S.J (X := S.X) (F := S.F)).apply_symm_apply S.x⟩

end GapSheafYonedaSections.Proofs
