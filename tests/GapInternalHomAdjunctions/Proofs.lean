import GapInternalHomAdjunctions.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapInternalHomAdjunctions.Proofs
open GapInternalHomAdjunctions Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c m h X Y
  exact (CategoryTheory.ihom.adjunction X).left_triangle_components Y⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C c m h X Y
  exact (CategoryTheory.ihom.adjunction X).right_triangle_components Y⟩

end GapInternalHomAdjunctions.Proofs
