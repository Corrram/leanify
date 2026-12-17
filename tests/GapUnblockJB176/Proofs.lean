import GapUnblockJB176.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB176.Proofs
open GapUnblockJB176 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X _ A
  exact fun x => ⟨A.chartAt x, A.chart_mem_atlas x, A.mem_chart_source x⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro p
  exact fun _ h => p.2.2.2.source_subset_preimage_source h⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro g
  let := g.top
  let := g.add
  let := g.scal
  exact g.d.g.symm⟩

end GapUnblockJB176.Proofs
