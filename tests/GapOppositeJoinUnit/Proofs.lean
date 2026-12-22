import GapOppositeJoinUnit.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapOppositeJoinUnit.Proofs
open GapOppositeJoinUnit Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC A
  exact ((CategoryTheory.Join.opEquiv C A.1).unitIso.app A.2).hom_inv_id⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C hC A
  exact ((CategoryTheory.Join.opEquiv C A.1).unitIso.app A.2).inv_hom_id⟩

end GapOppositeJoinUnit.Proofs
