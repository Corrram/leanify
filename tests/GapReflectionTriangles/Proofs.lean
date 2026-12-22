import GapReflectionTriangles.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapReflectionTriangles.Proofs
open GapReflectionTriangles Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC A
  let _ := A.2.2.1
  exact (reflectorAdjunction A.2.1).right_triangle_components A.2.2.2⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C hC A
  let _ := A.2.2.1
  exact (coreflectorAdjunction A.2.1).left_triangle_components A.2.2.2⟩

end GapReflectionTriangles.Proofs
