import GapExactFunctorImages.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapExactFunctorImages.Proofs
open GapExactFunctorImages Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c a A
  let _ := A.ab
  let _ := A.add
  let _ := A.left
  let _ := A.right
  exact (inferInstance : CategoryTheory.IsIso (CategoryTheory.Abelian.PreservesImage.iso A.F A.f).hom)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C c a A
  let _ := A.ab
  let _ := A.add
  let _ := A.left
  let _ := A.right
  exact (inferInstance : CategoryTheory.IsIso (CategoryTheory.Abelian.PreservesCoimage.iso A.F A.f).hom)⟩

end GapExactFunctorImages.Proofs
