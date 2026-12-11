import GapSpaces.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSpaces.Proofs
open GapSpaces Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro G _ _ _; infer_instance⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro G _ _ _; infer_instance⟩
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro G _ _ _; infer_instance⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro K _; infer_instance⟩
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro M _ _ _; infer_instance⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intro M _ _ _; infer_instance⟩
theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intro R _ _ _; infer_instance⟩
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intro R _ _ _; infer_instance⟩
theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; intro R _ _ _; infer_instance⟩
theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9; intro X _ _ _; infer_instance⟩
theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10; intro X _ _ _; infer_instance⟩
theorem proof11 : obligation11 := ⟨True.intro, by
  unfold claim11; intro X _ _ _ a; exact isClosed_Ici⟩
theorem proof12 : obligation12 := ⟨True.intro, by
  unfold claim12; intro X _ _ _ a; exact isClosed_Iic⟩
theorem proof13 : obligation13 := ⟨True.intro, by
  unfold claim13; intro L _ _ _; infer_instance⟩
theorem proof14 : obligation14 := ⟨True.intro, by
  unfold claim14; intro L _ _ _; infer_instance⟩
theorem proof15 : obligation15 := ⟨True.intro, by
  unfold claim15; intro X _ _; infer_instance⟩
theorem proof16 : obligation16 := ⟨True.intro, by
  unfold claim16; intro X _ _; infer_instance⟩
theorem proof17 : obligation17 := ⟨True.intro, by
  unfold claim17; intro X _ _; infer_instance⟩
theorem proof18 : obligation18 := ⟨True.intro, by
  unfold claim18; intro X _ _; infer_instance⟩
theorem proof19 : obligation19 := ⟨True.intro, by
  unfold claim19; intro X _ _; infer_instance⟩
theorem proof20 : obligation20 := ⟨True.intro, by
  unfold claim20; intro X _ _; infer_instance⟩
theorem proof21 : obligation21 := ⟨True.intro, by
  unfold claim21; intro X _ _; infer_instance⟩
theorem proof22 : obligation22 := ⟨True.intro, by
  unfold claim22; intro X _ _; exact Nontrivial.of_nontrivialTopology X⟩
theorem proof23 : obligation23 := ⟨True.intro, by
  unfold claim23; intro X _ _ _; infer_instance⟩
theorem proof24 : obligation24 := ⟨True.intro, by
  unfold claim24; intro X _ _ x; exact measurableSet_singleton x⟩
theorem proof25 : obligation25 := ⟨True.intro, by
  unfold claim25; intro X _ _; infer_instance⟩
theorem proof26 : obligation26 := ⟨True.intro, by
  unfold claim26; intro G _ _ _ _; infer_instance⟩
theorem proof27 : obligation27 := ⟨True.intro, by
  unfold claim27; intro G _ _ _ _; infer_instance⟩
theorem proof28 : obligation28 := ⟨True.intro, by
  unfold claim28; intro G _ _ _ _; infer_instance⟩
theorem proof29 : obligation29 := ⟨True.intro, by
  unfold claim29; intro G _ _ _ _; infer_instance⟩
theorem proof30 : obligation30 := ⟨True.intro, by
  unfold claim30; intro G _ _ _ _; infer_instance⟩
theorem proof31 : obligation31 := ⟨True.intro, by
  unfold claim31; intro G _ _ _ _; infer_instance⟩

end GapSpaces.Proofs
