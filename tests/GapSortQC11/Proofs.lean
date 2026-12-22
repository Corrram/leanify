import GapSortQC11.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

set_option linter.unusedSimpArgs false

namespace GapSortQC11.Proofs
open GapSortQC11 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro V G H _ v E F e b hb; obtain ⟨rfl, rfl⟩ := e; exact hb.1⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro V G H h; subst h; exact (SimpleGraph.IsContained.of_le H.2.spanningCoe_le)⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intros; rfl⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro V G H _ A B e; subst e; rfl⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intros; rfl⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intro V G v; exact SimpleGraph.Subgraph.singletonSubgraph_connected⟩

end GapSortQC11.Proofs
