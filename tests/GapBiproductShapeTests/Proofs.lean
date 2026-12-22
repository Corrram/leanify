import GapBiproductShapeTests.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapBiproductShapeTests.Proofs
open GapBiproductShapeTests Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c z A h
  let _ := A.z
  let _ := A.fp
  exact h.preserves⟩

end GapBiproductShapeTests.Proofs
