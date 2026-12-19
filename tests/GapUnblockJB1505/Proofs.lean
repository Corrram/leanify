import GapUnblockJB1505.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1505.Proofs
open GapUnblockJB1505 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ z
  let _ := z.I.adicTopology
  exact (z.I.openAddSubgroup z.n).zero_mem⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ z
  let _ := z.I.adicTopology
  exact fun hx hy => (z.I.openAddSubgroup z.n).sub_mem hx hy⟩

end GapUnblockJB1505.Proofs
