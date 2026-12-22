import GapPrehypercoverIntersections.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapPrehypercoverIntersections.Proofs
open GapPrehypercoverIntersections Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC S
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C hC S
  let := S.h
  exact Limits.pullback.condition (f := S.E.f S.i) (g := S.F.f S.j)⟩

end GapPrehypercoverIntersections.Proofs
