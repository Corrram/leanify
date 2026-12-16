import GapGraphJC3.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

set_option linter.unusedSimpArgs false

namespace GapGraphJC3.Proofs
open GapGraphJC3 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro V E G h H k i; refine Graph.ext k.vertexSet_eq fun e x y => ⟨fun l => k.le.isLink_mono l, fun l => i.isLink_of_mem_mem l ?_ ?_⟩ <;> rw [k.vertexSet_eq]; exacts [l.left_mem, l.right_mem]⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro V E G h H k x y W hW h1; obtain ⟨hx, e, l⟩ := h1; exact ⟨e, (k.isInducedSubgraph.le.isLink_iff (k.closed l.inc_left ((hW x).1 hx))).2 l⟩⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro V E G h F; exact ⟨Graph.deleteEdges_le, rfl⟩⟩

end GapGraphJC3.Proofs
