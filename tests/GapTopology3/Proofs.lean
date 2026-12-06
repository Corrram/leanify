import GapTopology3.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapTopology3.Proofs
open GapTopology3 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X _ Y _ f A a h; exact h.lowerSemicontinuousWithinAt A⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro X _ Y _ f A a h; exact h.upperSemicontinuousWithinAt A⟩
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro X _ _ Y _ f hf; exact hf.isRightContinuous⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro X _ _ Y _ f hf; exact hf.isLeftContinuous⟩
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro X _ _ Y _ f hf; exact hf.isRightContinuous⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intro X _ _ Y _ f hf; exact hf.isLeftContinuous⟩
theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intro X _ Y _ f hf; exact hf.seqContinuous⟩
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intro X _ Y _ f A hf; exact hf.locallyLipschitzOn⟩
theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; intro X _ _ Y _ f; exact HasCompactMulSupport.of_compactSpace f⟩
theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9; intro X _ Y _ f; exact isClosed_mulTSupport f⟩
theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10; intro X _ Y _ f A a h; exact h.isLocalExtrOn A⟩
theorem proof11 : obligation11 := ⟨True.intro, by
  unfold claim11; intro X _ Y _ f A B a ⟨h, hBA⟩; exact h.mono hBA⟩
theorem proof12 : obligation12 := ⟨True.intro, by
  unfold claim12; intro X _ Y _ f A B a ⟨h, hBA⟩; exact h.mono hBA⟩
theorem proof13 : obligation13 := ⟨True.intro, by
  unfold claim13; intro X _ Y _ f A a h; exact Or.inr h⟩
theorem proof14 : obligation14 := ⟨True.intro, by
  unfold claim14; intro X _ Y _ _ _ f hf a; exact hf.leftLim_le le_rfl⟩
theorem proof15 : obligation15 := ⟨True.intro, by
  unfold claim15; intro X _ Y _ _ _ f hf a; exact hf.le_rightLim le_rfl⟩
theorem proof16 : obligation16 := ⟨True.intro, by
  unfold claim16; intro X _ Y _ f A B ⟨h, hBA⟩ a b ha hb
  exact (h a b (hBA a ha) (hBA b hb)).mono (Set.inter_subset_inter_left _ hBA)⟩
theorem proof17 : obligation17 := ⟨True.intro, by
  unfold claim17; intro X _ Y _ f A a; exact variationOnFromTo.self (f := f) (s := A) (a := a)⟩
theorem proof18 : obligation18 := ⟨True.intro, by
  unfold claim18; intro X _ Y _ f hf x; exact ⟨Set.univ, Filter.univ_mem, Set.Finite.subset hf Set.inter_subset_right⟩⟩
theorem proof19 : obligation19 := ⟨True.intro, by
  unfold claim19; intro X _ A hA; exact hA.isLocallyConstructible⟩
theorem proof20 : obligation20 := ⟨True.intro, by
  unfold claim20; intro X _ _ A hA; exact hA.isClopenable⟩
theorem proof21 : obligation21 := ⟨True.intro, by
  unfold claim21; intro X _ A x hx; exact CantorBendixson.perfectKernel_subset A hx⟩
theorem proof22 : obligation22 := ⟨True.intro, by
  unfold claim22; intro X _ A hA; exact CantorBendixson.isClosed_perfectKernel hA⟩
theorem proof23 : obligation23 := ⟨True.intro, by
  unfold claim23; intro X _ A hA B hB t ht; exact hA t (fun x hx => hB x (ht hx))⟩
theorem proof24 : obligation24 := ⟨True.intro, by
  unfold claim24; intro X _ A hA; exact Scott.IsOpen.isUpperSet (α := X) hA⟩
theorem proof25 : obligation25 := ⟨True.intro, by
  unfold claim25; intro X _ A; exact Set.infsep_nonneg⟩
theorem proof26 : obligation26 := ⟨True.intro, by
  unfold claim26; intro X _ _ A B C ⟨h, hAB⟩; exact h.mono_left hAB⟩
theorem proof27 : obligation27 := ⟨True.intro, by
  unfold claim27; intro X _ A hA x; exact ⟨Set.univ, Filter.univ_mem, A, hA, rfl⟩⟩
theorem proof28 : obligation28 := ⟨True.intro, by
  unfold claim28; intro X _ A B C ⟨h, hCA⟩; exact h.mono hCA (fun _ hx => hx)⟩
theorem proof29 : obligation29 := ⟨True.intro, by
  unfold claim29; intro X _ A B ⟨h, hAB⟩ a
  obtain ⟨S, hS⟩ := h a
  refine ⟨Set.inclusion hAB '' S, ?_⟩
  rw [hS]
  show sInf (Subtype.val '' S) = sInf (Subtype.val '' (Set.inclusion hAB '' S))
  rw [Set.image_image]⟩

end GapTopology3.Proofs
