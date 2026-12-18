import GapQuiverVertices.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapQuiverVertices.Proofs
open GapQuiverVertices Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro X l A i h
  exact ⟨A.2.2.left_le i h,A.2.2.le_right i h⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro R Q h
  subst Q
  exact fun X => ⟨@ReflQuiver.id R _ X⟩⟩

end GapQuiverVertices.Proofs
