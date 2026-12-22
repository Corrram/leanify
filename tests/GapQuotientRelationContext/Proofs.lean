import GapQuotientRelationContext.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapQuotientRelationContext.Proofs
open GapQuotientRelationContext Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC S
  exact Quot.sound (HomRel.CompClosure.intro S.A S.B S.u S.f S.g S.v S.h)⟩

end GapQuotientRelationContext.Proofs
