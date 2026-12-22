import GapLiftedUniversalVertices.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapLiftedUniversalVertices.Proofs
open GapLiftedUniversalVertices Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC A
  exact ⟨(CategoryTheory.Under.isLimitToUnder A.h).lift_self, (CategoryTheory.Under.isLimitLiftCone A.t A.f A.h).lift_self⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C hC A
  exact ⟨(CategoryTheory.Over.isColimitToOver A.h).desc_self, (CategoryTheory.Over.isColimitLiftCocone A.t A.f A.h).desc_self⟩⟩

end GapLiftedUniversalVertices.Proofs
