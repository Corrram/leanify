import GapSpecifiedSplittings.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSpecifiedSplittings.Proofs
open GapSpecifiedSplittings Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c X Y f A _
  exact A.2.2.2.id⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C c X Y f A _
  exact A.2.2.2.id⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro C c X Y f A _
  exact A.2.2.2.isImage.lift_fac⟩

end GapSpecifiedSplittings.Proofs
