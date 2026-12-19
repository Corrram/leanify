import GapPushoutProductUnitMaps.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapPushoutProductUnitMaps.Proofs
open GapPushoutProductUnitMaps Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC A
  let _ := A.a
  let _ := A.b
  let _ := A.c
  let _ := A.p
  let _ := A.i
  exact (CategoryTheory.MonoidalCategory.Arrow.PushoutProduct.leftUnitor A.X).inv_hom_id⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C hC A
  let _ := A.a
  let _ := A.b
  let _ := A.c
  let _ := A.p
  let _ := A.i
  exact (CategoryTheory.MonoidalCategory.Arrow.PushoutProduct.rightUnitor A.X).inv_hom_id⟩

end GapPushoutProductUnitMaps.Proofs
