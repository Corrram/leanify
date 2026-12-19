import GapUnblockJB1953.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1953.Proofs
open GapUnblockJB1953 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ z
  exact ⟨MeasurableSet.compl (z.f.le z.i z.s z.hs), MeasurableSet.compl (z.f.le z.i z.s z.hs)⟩⟩

end GapUnblockJB1953.Proofs
