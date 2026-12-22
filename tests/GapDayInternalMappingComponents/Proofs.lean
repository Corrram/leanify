import GapDayInternalMappingComponents.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapDayInternalMappingComponents.Proofs
open GapDayInternalMappingComponents Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC S
  let := S.m
  let := S.v
  let := S.n
  let := S.w
  exact S.a.map_app_comp_π S.f S.b S.X S.Y⟩

end GapDayInternalMappingComponents.Proofs
