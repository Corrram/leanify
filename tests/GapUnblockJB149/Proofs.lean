import GapUnblockJB149.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB149.Proofs
open GapUnblockJB149 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X _ p
  exact p.2.2.1.mem_baseSet_at _⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro p
  exact ChartedSpace.mem_chart_source _⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro X _ V
  exact V.2.2.subset_iUnion⟩

end GapUnblockJB149.Proofs
