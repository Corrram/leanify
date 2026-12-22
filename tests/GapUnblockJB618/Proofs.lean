import GapUnblockJB618.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB618.Proofs
open GapUnblockJB618 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ _ z
  exact FormalMultilinearSeries.apply_order_ne_zero z.property⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ _ z n hn
  exact FormalMultilinearSeries.apply_eq_zero_of_lt_order hn⟩

end GapUnblockJB618.Proofs
