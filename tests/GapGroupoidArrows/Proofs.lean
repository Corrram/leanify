import GapGroupoidArrows.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapGroupoidArrows.Proofs
open GapGroupoidArrows Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro A X Y f
  infer_instance⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C hC A
  exact (CategoryTheory.Quotient.functor (FreeGroupoid.homRel C)).map_surjective (X := A.1.as) (Y := A.2.1.as) A.2.2⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro C c A
  exact Bicategory.Comonad.counit_comul A.hom⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro C c A
  exact A.2.2.adj.left_triangle⟩

end GapGroupoidArrows.Proofs
