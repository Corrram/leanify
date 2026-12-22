import GapUnblockJB1599.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1599.Proofs
open GapUnblockJB1599 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ z
  let _ := z.tx
  constructor⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ z
  let _ := z.tx
  exact (Topology.WithGeneratedByTopology.equiv (X := z.X) (Y := E)).surjective⟩

end GapUnblockJB1599.Proofs
