import GapRestrictedSlicePullbackComposites.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapRestrictedSlicePullbackComposites.Proofs
open GapRestrictedSlicePullbackComposites Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c S
  let := S.m
  let := S.i
  let := S.s
  let := S.a
  let := S.b
  let := S.p
  let := S.q
  exact MorphismProperty.Over.pullbackComp_left_fst_fst S.f S.g S.A⟩

end GapRestrictedSlicePullbackComposites.Proofs
