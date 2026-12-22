import GapKanFactorizations.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapKanFactorizations.Proofs
open GapKanFactorizations Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c A
  let _ := A.h
  exact CategoryTheory.Functor.descOfIsLeftKanExtension_fac A.H A.a A.G A.b⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C c A
  let _ := A.h
  exact CategoryTheory.Functor.liftOfIsRightKanExtension_fac A.H A.a A.G A.b⟩

end GapKanFactorizations.Proofs
