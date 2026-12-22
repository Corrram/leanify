import GapUnblockJB215.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB215.Proofs
open GapUnblockJB215 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X L
  exact L.L.has_color⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro X F
  exact F.F.distinct_colors⟩

end GapUnblockJB215.Proofs
