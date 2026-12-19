import GapReversedUniversalSquares.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapReversedUniversalSquares.Proofs
open GapReversedUniversalSquares Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c A
  let _ := A.h
  exact inferInstanceAs (CategoryTheory.IsIso (CategoryTheory.Limits.pullbackIsoOpPushout A.f A.g).hom.unop)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C c A
  let _ := A.h
  exact inferInstanceAs (CategoryTheory.IsIso (CategoryTheory.Limits.pushoutIsoOpPullback A.f A.g).hom.unop)⟩

end GapReversedUniversalSquares.Proofs
