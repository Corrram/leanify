import GapActions.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapActions.Proofs
open GapActions Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro S _ x y z u hu v hv w hw; subst hu hv hw; exact Shelf.self_distrib⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro R _ x y; exact Rack.right_inv x y⟩
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro Q _ x; exact Quandle.fix⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro R _ h x y; exact h x y⟩
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro G _ P _; exact Torsor.nonempty⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intro G _ X _ x; rfl⟩
theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intro L _ M _ _ m; exact add_zero m⟩
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intro R _ M _ _ _ m; exact add_zero m⟩
theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; intro R _ M _ _ _ m; exact zero_add m⟩
theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9; intro R _ M _ _ _ m; exact sub_self m⟩
theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10; intro K _ A _ _ _ a; exact mul_one a⟩
theorem proof11 : obligation11 := ⟨True.intro, by
  unfold claim11; intro R _ A _ _ _ a; exact one_mul a⟩
theorem proof12 : obligation12 := ⟨True.intro, by
  unfold claim12; intro K _ L _ _ _ x; exact lie_self x⟩
theorem proof13 : obligation13 := ⟨True.intro, by
  unfold claim13; intro K _ L _ _ _ x; exact lie_self x⟩
theorem proof14 : obligation14 := ⟨True.intro, by
  unfold claim14; intro K _ L _ _ _ x; exact lie_self x⟩
theorem proof15 : obligation15 := ⟨True.intro, by
  unfold claim15; intro K _ L _ _ _ x y; exact (lie_skew x y).symm⟩
theorem proof16 : obligation16 := ⟨True.intro, by
  unfold claim16; intro G _ X _ _ g x; exact inv_smul_smul g x⟩
theorem proof17 : obligation17 := ⟨True.intro, by
  unfold claim17; intro G _ X _ _ x y; exact MulAction.exists_smul_eq G x y⟩
theorem proof18 : obligation18 := ⟨True.intro, by
  unfold claim18; intro M _ a h; subst h; exact isAddUnit_zero⟩
theorem proof19 : obligation19 := ⟨True.intro, by
  unfold claim19; intro M _ a h; exact ⟨h.1, h.2⟩⟩
theorem proof20 : obligation20 := ⟨True.intro, by
  unfold claim20; intro M _ a h; exact ⟨h.1, h.2⟩⟩
theorem proof21 : obligation21 := ⟨True.intro, by
  unfold claim21; intro M _ a b h; exact h.comm b⟩
theorem proof22 : obligation22 := ⟨True.intro, by
  unfold claim22; intro M _ a b h; exact h.comm b⟩
theorem proof23 : obligation23 := ⟨True.intro, by
  unfold claim23; intro M _ a h; exact h.isPrimal⟩
theorem proof24 : obligation24 := ⟨True.intro, by
  unfold claim24; intro M _ A B h c hc; exact Set.centralizer_subset h hc⟩
theorem proof25 : obligation25 := ⟨True.intro, by
  unfold claim25; intro M _ A c hc; exact Set.addCenter_subset_addCentralizer A hc⟩
theorem proof26 : obligation26 := ⟨True.intro, by
  unfold claim26; intro G _ _ a; exact mul_one a⟩

end GapActions.Proofs
