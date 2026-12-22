import GapCompositeAdjointComparisons.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapCompositeAdjointComparisons.Proofs
open GapCompositeAdjointComparisons Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c S
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C c S
  exact ((CategoryTheory.Adjunction.leftAdjointCompIso S.a S.b S.c S.e).app S.X).isIso_hom⟩

end GapCompositeAdjointComparisons.Proofs
