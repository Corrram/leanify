import GapExactFunctorArrowComparisons.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapExactFunctorArrowComparisons.Proofs
open GapExactFunctorArrowComparisons Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c a S
  let _ := S.ab
  let _ := S.add
  let _ := S.left
  let _ := S.right
  exact (inferInstance : CategoryTheory.IsIso (CategoryTheory.Abelian.PreservesCoimageImageComparison.iso S.F S.f).hom)⟩

end GapExactFunctorArrowComparisons.Proofs
