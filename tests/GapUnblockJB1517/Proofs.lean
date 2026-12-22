import GapUnblockJB1517.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1517.Proofs
open GapUnblockJB1517 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ z
  let _ := z.tx
  let _ := z.h
  exact (Topology.IsGeneratedBy.homeomorph (X := z.X) (Y := E)).continuous⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ z
  let _ := z.tx
  let _ := z.h
  exact (Topology.IsGeneratedBy.homeomorph (X := z.X) (Y := E)).symm.continuous⟩

end GapUnblockJB1517.Proofs
