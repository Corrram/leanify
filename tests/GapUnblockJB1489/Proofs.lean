import GapUnblockJB1489.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1489.Proofs
open GapUnblockJB1489 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ z
  exact CofiniteTopology.isClosed_iff.mpr (Or.inr (z.h.image _))⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ z
  exact (CofiniteTopology.isClosed_iff.mpr (Or.inr (z.h.image _))).isOpen_compl⟩

end GapUnblockJB1489.Proofs
