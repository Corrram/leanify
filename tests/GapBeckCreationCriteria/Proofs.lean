import GapBeckCreationCriteria.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapBeckCreationCriteria.Proofs
open GapBeckCreationCriteria Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro C c D d F ⟨h, ⟨u⟩⟩
  exact ⟨CategoryTheory.Monad.monadicOfCreatesGSplitCoequalizers (CategoryTheory.Adjunction.ofIsRightAdjoint F)⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro C c D d F ⟨h, ⟨u⟩⟩
  exact ⟨CategoryTheory.Comonad.comonadicOfCreatesFSplitEqualizers (CategoryTheory.Adjunction.ofIsLeftAdjoint F)⟩⟩

end GapBeckCreationCriteria.Proofs
