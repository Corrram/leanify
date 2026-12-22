import GapSuccessiveAdjoints.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSuccessiveAdjoints.Proofs
open GapSuccessiveAdjoints Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC A
  let _ := A.2.property
  exact ⟨(CategoryTheory.Adjunction.ofIsRightAdjoint A.2.val).rightAdjointUniq (CategoryTheory.Adjunction.ofIsLeftAdjoint A.2.val.leftAdjoint)⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C hC A
  let _ := A.2.property
  exact ⟨(CategoryTheory.Adjunction.ofIsLeftAdjoint A.2.val).leftAdjointUniq (CategoryTheory.Adjunction.ofIsRightAdjoint A.2.val.rightAdjoint)⟩⟩

end GapSuccessiveAdjoints.Proofs
