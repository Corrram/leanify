import GapFiberwiseColimitLimitNaturality.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapFiberwiseColimitLimitNaturality.Proofs
open GapFiberwiseColimitLimitNaturality Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC S
  let := S.a
  let := S.j
  let := S.h
  let := S.k
  let := S.p
  exact (Limits.fiberwiseColimitLimitIso S.K).hom.naturality S.f⟩

end GapFiberwiseColimitLimitNaturality.Proofs
