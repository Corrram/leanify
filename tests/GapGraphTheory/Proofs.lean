import GapGraphTheory.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, or about a graph, a
matrix or a polynomial built on such types, so its statement is Mathlib's and its proof is an
instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapGraphTheory.Proofs
open GapGraphTheory Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro V G v w h; exact (SimpleGraph.mem_support (G := _)).mpr ⟨w, h⟩⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro V v w; exact SimpleGraph.edge_comm v w⟩
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro V G; show (SimpleGraph.emptyGraph V).IsContained G; rw [SimpleGraph.emptyGraph_eq_bot]; exact SimpleGraph.IsContained.of_le bot_le⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro X _ a b h; exact (SimpleGraph.mem_support (G := _)).mpr ⟨b, SimpleGraph.hasse_adj.mpr (Or.inl h)⟩⟩
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro M _ S u g h; exact (SimpleGraph.mem_support (G := _)).mpr ⟨u * g, (SimpleGraph.mulCayley_adj' S u (u * g)).mpr ⟨fun e => h.2 e.symm, g, h.1, Or.inl rfl⟩⟩⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intro M _ S u g h; exact (SimpleGraph.mem_support (G := _)).mpr ⟨u + g, (SimpleGraph.addCayley_adj' S u (u + g)).mpr ⟨fun e => h.2 e.symm, g, h.1, Or.inl rfl⟩⟩⟩
theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intro M _ S u g h
  refine (SimpleGraph.mem_support (G := _)).mpr ⟨-g + u, ?_⟩
  rw [SimpleGraph.circulantGraph, SimpleGraph.fromRel_adj]
  refine ⟨fun e => h.2 (by simpa using e), Or.inl ?_⟩
  have e2 : u - (-g + u) = g := by simp [sub_eq_add_neg]
  rw [e2]; exact h.1⟩
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intro R _ I _ _ G; classical exact SimpleGraph.isSymm_lapMatrix R G⟩
theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; intro R _ I _ _ G; classical exact SimpleGraph.isSymm_degMatrix R G⟩
theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9; intro R _ I _ _ G; classical exact SimpleGraph.isAdjMatrix_adjMatrix R G⟩
theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10; intro V G A B h; exact h.symm⟩
theorem proof11 : obligation11 := ⟨True.intro, by
  unfold claim11; intro V G A B; exact SimpleGraph.IsContained.of_le SimpleGraph.between_le⟩
theorem proof12 : obligation12 := ⟨True.intro, by
  unfold claim12; intro V G A B; exact SimpleGraph.between_comm⟩
theorem proof13 : obligation13 := ⟨True.intro, by
  unfold claim13; intro V G x; exact SimpleGraph.IsContained.of_le (G.deleteIncidenceSet_le x)⟩
theorem proof14 : obligation14 := ⟨True.intro, by
  unfold claim14; intro V G h; exact h.edgeDisjointTriangles⟩
theorem proof15 : obligation15 := ⟨True.intro, by
  unfold claim15; intro k hk V G h; exact h.preconnected (Nat.floor_pos.mpr hk.2).ne'⟩
theorem proof16 : obligation16 := ⟨True.intro, by
  unfold claim16; intro V G k hk u; exact SimpleGraph.IsEdgeReachable.refl u⟩
theorem proof17 : obligation17 := ⟨True.intro, by
  unfold claim17; intro V G; exact SimpleGraph.isClique_universalVerts G⟩
theorem proof18 : obligation18 := ⟨True.intro, by
  unfold claim18; intro V v; show v ∈ (SimpleGraph.completeGraph V).center; rw [SimpleGraph.completeGraph_eq_top, SimpleGraph.center_top]; trivial⟩
theorem proof19 : obligation19 := ⟨True.intro, by
  unfold claim19; intro V W f G u v h; exact (SimpleGraph.mem_support (G := _)).mpr ⟨v, h⟩⟩

end GapGraphTheory.Proofs
