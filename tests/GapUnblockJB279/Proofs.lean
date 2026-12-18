import GapUnblockJB279.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB279.Proofs
open GapUnblockJB279 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; rintro @⟨H,M,h,c⟩ p
  exact ⟨c.chartAt p,c.chart_mem_atlas p,c.mem_chart_source p⟩⟩

end GapUnblockJB279.Proofs
