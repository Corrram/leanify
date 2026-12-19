import GapSheafTransportSections.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSheafTransportSections.Proofs
open GapSheafTransportSections Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c S
  let _ := S.h
  exact (((CategoryTheory.sheafSections S.J C).obj (Opposite.op S.X)).mapIso ((CategoryTheory.Equivalence.sheafCongr.unitIso S.J S.K S.e C).app S.F)).isIso_hom⟩

end GapSheafTransportSections.Proofs
