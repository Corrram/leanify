import GapLocalizedTensorUnits.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapLocalizedTensorUnits.Proofs
open GapLocalizedTensorUnits Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c S
  let _ := S.m
  let _ := S.w
  let _ := S.l
  exact ((CategoryTheory.Localization.Monoidal.leftUnitor S.L S.W S.e).app S.X).isIso_hom⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C c S
  let _ := S.m
  let _ := S.w
  let _ := S.l
  exact ((CategoryTheory.Localization.Monoidal.rightUnitor S.L S.W S.e).app S.X).isIso_hom⟩

end GapLocalizedTensorUnits.Proofs
