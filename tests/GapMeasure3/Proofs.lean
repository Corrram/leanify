import GapMeasure3.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapMeasure3.Proofs
open GapMeasure3 Leanify.Types
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X _ _ _ _; exact inferInstance⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro X _ _ _ _; exact inferInstance⟩
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro X _ _ _ _; exact inferInstance⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro X _ _ _ _; exact inferInstance⟩
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro X _; exact inferInstance⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intro X _ _ A hA; exact hA.analyticSet⟩
theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intro X _ _ _ _ A hA; exact hA.analyticSet⟩
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intro X _ Y _ f hf A hA; exact hA.image_of_continuous hf⟩
theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; intro X _ A hA B hAB; refine ⟨A, subset_rfl, ?_, hA⟩; rw [Set.disjoint_iff_inter_eq_empty, Set.inter_comm]; exact hAB.trans (Set.eq_empty_of_forall_notMem fun _ hx => hx trivial)⟩
theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9; intro X _ _ x; exact add_zero x⟩
theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10; intro X _ _ x; exact zero_add x⟩
theorem proof11 : obligation11 := ⟨True.intro, by
  unfold claim11; intro X _ _ x y; exact add_comm x y⟩
theorem proof12 : obligation12 := ⟨True.intro, by
  unfold claim12; intro X _ _ x y; exact add_comm x y⟩
theorem proof13 : obligation13 := ⟨True.intro, by
  unfold claim13; intro X _ _ x; exact mul_one x⟩
theorem proof14 : obligation14 := ⟨True.intro, by
  unfold claim14; intro X _ _ x; exact one_mul x⟩
theorem proof15 : obligation15 := ⟨True.intro, by
  unfold claim15; intro X _ _ x y; exact mul_comm x y⟩
theorem proof16 : obligation16 := ⟨True.intro, by
  unfold claim16; intro X _ _ x y; exact mul_comm x y⟩
theorem proof17 : obligation17 := ⟨True.intro, by
  unfold claim17; intro G _ _ _ _ X _ _ _ g f hf; have : f = fun x => g • x := funext hf; subst this; exact measurable_const_smul g⟩
theorem proof18 : obligation18 := ⟨True.intro, by
  unfold claim18; intro G _ _ _ _ X _ _ _ g f hf; have : f = fun x => g • x := funext hf; subst this; exact measurable_const_smul g⟩

end GapMeasure3.Proofs
