import GapCompositeSpanLifting.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapCompositeSpanLifting.Proofs
open GapCompositeSpanLifting Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC S
  let := S.p
  let := S.q
  let := S.a
  let := S.b
  let := S.h
  let := S.i
  let := S.j
  exact ⟨Span.SpanBicat.compLift_hom_πₗ (S₁ := S.L) (S₂ := S.R) S.T S.f S.g S.l S.m S.r, Span.SpanBicat.compLift_hom_πᵣ (S₁ := S.L) (S₂ := S.R) S.T S.f S.g S.l S.m S.r⟩⟩

end GapCompositeSpanLifting.Proofs
