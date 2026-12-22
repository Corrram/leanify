import GapUnblockJB1412.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1412.Proofs
open GapUnblockJB1412 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  exact (taylorWithinEval_self z.f z.n Set.univ z.x).trans (z.h.trans (Complex.exp_def z.w))⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  exact fun t => taylor_within_zero_eval z.f Set.univ z.x t⟩

end GapUnblockJB1412.Proofs
