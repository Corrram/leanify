import GapGraphs3.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapGraphs3.Proofs
open GapGraphs3 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro V G A B hAB n hn h; exact SimpleGraph.CliqueFreeOn.subset (G := G) (fun x hx => hAB x hx) h⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro V G A B hAB n hn h t ht; exact @h t (fun x hx => hAB x (ht hx))⟩
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro V G A n hn h t _; exact h t⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro V v hv; obtain ⟨w, hw⟩ := hv; exact (hw : False).elim⟩
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro V _ G A h M hM; exact SimpleGraph.tutte.mp ⟨M, hM⟩ A h⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intro V G v w w' _ h; exact (h : False).elim⟩
theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intro m hm n hn V G h
  exact SimpleGraph.partitionable_iff_colorable.mpr
    (SimpleGraph.Colorable.mono (Nat.floor_le_floor hn.2) (SimpleGraph.partitionable_iff_colorable.mp h))⟩
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intro V G H h; exact SimpleGraph.IsIndContained.isContained h⟩
theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; intro V G; exact SimpleGraph.IsIndContained.rfl⟩
theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9; intro V G H; exact SimpleGraph.IsContained.of_le SimpleGraph.killCopies_le_left⟩
theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10; intro V _ _ G H h; exact_mod_cast SimpleGraph.copyCount_pos.mpr h⟩
theorem proof11 : obligation11 := ⟨True.intro, by
  unfold claim11; intro V _ _ G H; exact_mod_cast SimpleGraph.copyCount_le_labelledCopyCount⟩
theorem proof12 : obligation12 := ⟨True.intro, by
  unfold claim12; intro V G s; classical exact SimpleGraph.replaceVertex_self G s⟩
theorem proof13 : obligation13 := ⟨True.intro, by
  unfold claim13; intro V H K n hn h; exact_mod_cast SimpleGraph.IsContained.extremalNumber_le h⟩
theorem proof14 : obligation14 := ⟨True.intro, by
  unfold claim14; intro V H
  exact (SimpleGraph.isGLB_turanDensity H).2 (by rintro x ⟨n, -, rfl⟩; positivity)⟩
theorem proof15 : obligation15 := ⟨True.intro, by
  unfold claim15; intro r hr V _ _ G h
  show G.CliqueFreeOn _ ⌊r + 1⌋₊
  rw [Nat.floor_add_one hr.2]
  classical exact (SimpleGraph.cliqueFreeOn_univ (G := G)).mpr (SimpleGraph.IsExtremal.prop h)⟩
theorem proof16 : obligation16 := ⟨True.intro, by
  unfold claim16; intro d e hde V _ _ G h; classical exact SimpleGraph.FarFromTriangleFree.mono h hde⟩
theorem proof17 : obligation17 := ⟨True.intro, by
  unfold claim17; intro V _ _ G A h; obtain ⟨t, rfl, ht⟩ := h; exact (SimpleGraph.isMaximumClique_iff.mp ht).1⟩
theorem proof18 : obligation18 := ⟨True.intro, by
  unfold claim18; intro V _ _ G A h; obtain ⟨t, rfl, ht⟩ := h; exact ht.isIndepSet⟩
theorem proof19 : obligation19 := ⟨True.intro, by
  unfold claim19; intro V _ _ G H h; classical exact SimpleGraph.IsExtremal.prop h⟩

end GapGraphs3.Proofs
