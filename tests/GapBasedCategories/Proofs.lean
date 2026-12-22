import GapBasedCategories.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapBasedCategories.Proofs
open GapBasedCategories Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intros
  rename_i A x h X e
  subst X
  change x.1 = A at h
  subst A
  exact ⟨x.2,rfl⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intros
  rename_i F
  exact F.2.2.w⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro C inst T
  exact T.2.2.2.2.isHomLift'⟩

end GapBasedCategories.Proofs
