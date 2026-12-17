import GapBicategoryAdjunction.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapBicategoryAdjunction.Proofs
open GapBicategoryAdjunction Leanify.Types CategoryTheory

theorem adjoints {B : Type} [Leanify.Types.SmallBicategory B] (A : JFBKAdjOf B) :
    JFBKAdjointOf (JFBKRightOf A) (JFBKLeftOf A) :=
  ⟨_,_,_,_,rfl,rfl,⟨A.2.2.adj⟩⟩


theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intros
  subst_vars
  apply adjoints⟩

end GapBicategoryAdjunction.Proofs
