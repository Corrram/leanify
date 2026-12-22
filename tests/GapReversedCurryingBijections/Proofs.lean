import GapReversedCurryingBijections.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapReversedCurryingBijections.Proofs
open GapReversedCurryingBijections Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro C c ⟨D,E,F⟩
  exact congrArg (fun G => (⟨D,E,G⟩ : Leanify.Types.JFRvCrByQCurriedOf C)) (CategoryTheory.Functor.curryingFlipEquiv.left_inv F)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro C c ⟨D,E,F⟩
  exact congrArg (fun G => (⟨D,E,G⟩ : Leanify.Types.JFRvCrByQProductOf C)) (CategoryTheory.Functor.curryingFlipEquiv.right_inv F)⟩

end GapReversedCurryingBijections.Proofs
