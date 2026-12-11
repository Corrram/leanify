import GapGraphs.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapGraphs.Proofs
open GapGraphs Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro V G v w h; exact h.symm⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro V G v; exact G.irrefl⟩
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro V G A hA B hB; exact hA.subset hB⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro V G A hA B hB; exact Set.Pairwise.mono hB hA⟩
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro V G; exact SimpleGraph.isVertexCover_univ⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intro V G h; exact h.preconnected⟩
theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intro V; exact SimpleGraph.IsCompleteMultipartite.top⟩
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intro V; exact SimpleGraph.preconnected_top⟩
theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; intro V v; exact SimpleGraph.connected_starGraph v⟩
theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9; intro V G u v w h; exact h.1⟩
theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10; intro V G u v h; exact h⟩
theorem proof11 : obligation11 := ⟨True.intro, by
  unfold claim11; intro V G v hv w; exact hv w⟩
theorem proof12 : obligation12 := ⟨True.intro, by
  unfold claim12; intro V G v hv w hw; exact hv (Ne.symm hw)⟩
theorem proof13 : obligation13 := ⟨True.intro, by
  unfold claim13; intro V G A B h; exact h.symm⟩
theorem proof14 : obligation14 := ⟨True.intro, by
  unfold claim14; intro V G; exact SimpleGraph.IsContained.refl G⟩
theorem proof15 : obligation15 := ⟨True.intro, by
  unfold claim15; intro V G H h; exact h⟩
theorem proof16 : obligation16 := ⟨True.intro, by
  unfold claim16; intro R _ I _ _ G; classical exact SimpleGraph.isSymm_adjMatrix G⟩
theorem proof17 : obligation17 := ⟨True.intro, by
  unfold claim17; intro R _ I _ _ G; classical exact SimpleGraph.trace_adjMatrix R G⟩

end GapGraphs.Proofs
