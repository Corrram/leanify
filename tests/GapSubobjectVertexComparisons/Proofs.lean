import GapSubobjectVertexComparisons.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSubobjectVertexComparisons.Proofs
open GapSubobjectVertexComparisons Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC A
  let _ := A.a
  let _ := A.b
  exact (CategoryTheory.Subobject.botCoeIsoInitial (B := A.X)).hom_inv_id⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C hC A
  let _ := A.a
  exact (CategoryTheory.Subobject.botCoeIsoZero (B := A.X)).hom_inv_id⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro C hC A
  let _ := A.a
  exact (CategoryTheory.Subobject.existsIsoImage A.f A.S).hom_inv_id⟩

end GapSubobjectVertexComparisons.Proofs
