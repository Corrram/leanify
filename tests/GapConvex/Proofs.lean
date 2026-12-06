import GapConvex.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapConvex.Proofs
open GapConvex Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X _ A hA B hB; exact hA.of_subset hB⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro X _ A hA; exact hA.perfect_closure.acc⟩
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro X _ A B h; exact h.symm⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro X _ A hA; exact hA.isSeqClosed⟩
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro X _ A S hS t ht; exact (hS t).mpr (subset_seqClosure ht)⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intro X _ A B h; exact h.symm⟩
theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intro X _ A C hC t ht; exact (hC t).mpr (subset_coborder ht)⟩
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intro X _ x C hC; exact (hC x).mpr mem_irreducibleComponent⟩
theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; intro X _ A x y h; exact h.symm⟩
theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9; intro X _ A x hx C hC; exact (hC x).mpr (mem_pathComponentIn_self hx)⟩
theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10; intro R _ _ _ a ha; subst ha; exact IsTopologicallyNilpotent.zero⟩
theorem proof11 : obligation11 := ⟨True.intro, by
  unfold claim11; intro X _ Y _ f h; exact h.2.isStrictMap h.1⟩
theorem proof12 : obligation12 := ⟨True.intro, by
  unfold claim12; intro X _ Y f hf; exact hf.isSeparatedMap⟩
theorem proof13 : obligation13 := ⟨True.intro, by
  unfold claim13; intro X _ Y f hf; exact hf.IsLocallyInjective⟩
theorem proof14 : obligation14 := ⟨True.intro, by
  unfold claim14; intro X _ Y _ f hf x; exact hf x⟩
theorem proof15 : obligation15 := ⟨True.intro, by
  unfold claim15; intro X _ Y _ f hf x; exact hf x⟩
theorem proof16 : obligation16 := ⟨True.intro, by
  unfold claim16; intros; assumption⟩
theorem proof17 : obligation17 := ⟨True.intro, by
  unfold claim17; intro X _ A hA; exact hA.baireMeasurableSet⟩
theorem proof18 : obligation18 := ⟨True.intro, by
  unfold claim18; intro E _ _ A hA x hx; exact hA.starConvex hx⟩
theorem proof19 : obligation19 := ⟨True.intro, by
  unfold claim19; intro E _ _ A hA; exact hA.convex⟩
theorem proof20 : obligation20 := ⟨True.intro, by
  unfold claim20; intro E _ _ A hA B hB; exact hA.inter hB⟩
theorem proof21 : obligation21 := ⟨True.intro, by
  unfold claim21; intro E _ _ A hA B hAB; exact hA.mono hAB⟩
theorem proof22 : obligation22 := ⟨True.intro, by
  unfold claim22; intro E _ _ A x; exact gauge_nonneg x⟩

end GapConvex.Proofs
