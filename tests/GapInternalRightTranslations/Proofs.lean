import GapInternalRightTranslations.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapInternalRightTranslations.Proofs
open GapInternalRightTranslations Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c a S
  let _ := S.g
  exact (inferInstance : CategoryTheory.IsIso (CategoryTheory.GrpObj.mulRight S.x).hom)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C c a S
  let _ := S.g
  exact (inferInstance : CategoryTheory.IsIso (CategoryTheory.AddGrpObj.addRight S.x).hom)⟩

end GapInternalRightTranslations.Proofs
