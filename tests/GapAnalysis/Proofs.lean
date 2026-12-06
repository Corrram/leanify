import GapAnalysis.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapAnalysis.Proofs
open GapAnalysis Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X _ _ A; exact isDiscrete_iff_discreteTopology.mpr inferInstance⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro X _ A hA; exact hA.isPreirreducible⟩
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro X _ _ A; exact TopologicalSpace.IsSeparable.of_separableSpace A⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro X _ A hA; exact hA.isCountablyCompact⟩
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro X _ A hA; exact hA.isSeqCompact⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intro X _ _ A hA; exact hA.isComplete⟩
theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intro X _ A hA h; exact h.isConstructible hA⟩
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intro X _ A hA; exact hA.stableUnderSpecialization⟩
theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; intro X _ A hA; exact hA.stableUnderGeneralization⟩
theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9; intro X _ x; exact Joined.refl x⟩
theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10; intro X _ A x h; exact h.isClosed⟩
theorem proof11 : obligation11 := ⟨True.intro, by
  unfold claim11; intro X _ x; exact mem_pathComponent_self x⟩
theorem proof12 : obligation12 := ⟨True.intro, by
  unfold claim12; intro X _ A a ha; exact subset_nhdsKer ha⟩
theorem proof13 : obligation13 := ⟨True.intro, by
  unfold claim13; intro X _ x; exact mem_measurableAtom_self x⟩
theorem proof14 : obligation14 := ⟨True.intro, by
  unfold claim14; intro X _ A; exact Metric.hausdorffDist_self_zero⟩
theorem proof15 : obligation15 := ⟨True.intro, by
  unfold claim15; intro X _ Y _ f hf A x; exact hf.continuousWithinAt⟩
theorem proof16 : obligation16 := ⟨True.intro, by
  unfold claim16; intro X _ Y _ _ _ f hf; exact hf.lowerSemicontinuous⟩
theorem proof17 : obligation17 := ⟨True.intro, by
  unfold claim17; intro X _ Y _ _ _ f hf; exact hf.upperSemicontinuous⟩
theorem proof18 : obligation18 := ⟨True.intro, by
  unfold claim18; intro X _ Y _ f hf; exact hf.continuous⟩
theorem proof19 : obligation19 := ⟨True.intro, by
  unfold claim19; intro X _ Y _ f hf; exact hf.isQuotientMap⟩
theorem proof20 : obligation20 := ⟨True.intro, by
  unfold claim20; intro X _ Y _ f hf; exact hf.isLocalHomeomorph⟩
theorem proof21 : obligation21 := ⟨True.intro, by
  unfold claim21; intro X _ Y _ f hf; exact hf.dense⟩
theorem proof22 : obligation22 := ⟨True.intro, by
  unfold claim22; intro X _ Y _ f hf; exact hf.isDenseInducing⟩
theorem proof23 : obligation23 := ⟨True.intro, by
  unfold claim23; intro X _ Y _ f hf; exact hf.continuous⟩
theorem proof24 : obligation24 := ⟨True.intro, by
  unfold claim24; intro X _ Y _ f hf; exact hf.continuous⟩
theorem proof25 : obligation25 := ⟨True.intro, by
  unfold claim25; intro X _ Y _ f hf; exact hf.continuous⟩
theorem proof26 : obligation26 := ⟨True.intro, by
  unfold claim26; intro X _ Y _ f hf; exact hf.specializingMap⟩
theorem proof27 : obligation27 := ⟨True.intro, by
  unfold claim27; intro X _ Y _ f hf; exact hf.generalizingMap⟩

end GapAnalysis.Proofs
