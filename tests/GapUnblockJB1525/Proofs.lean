import GapUnblockJB1525.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1525.Proofs
open GapUnblockJB1525 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ z
  let _ := z.t
  exact RingTopology.coinduced_continuous (Localization.monoidOf z.M).toFun⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ z
  let _ := z.t
  exact z.h.preimage (RingTopology.coinduced_continuous (Localization.monoidOf z.M).toFun)⟩

end GapUnblockJB1525.Proofs
