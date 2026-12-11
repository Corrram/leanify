import GapAnalysis3.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapAnalysis3.Proofs
open GapAnalysis3 Leanify.Types
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X _ a; exact CStarRing.norm_star_mul_self⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro X _ a b; exact norm_mul_le a b⟩
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro X _ a b; exact mul_comm a b⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro X _ a b; exact mul_comm a b⟩
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro X _ _ a; exact norm_star a⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intro X _ _ a; exact CStarRing.norm_star_mul_self⟩
theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intro X _ _ _ _ x y z h; subst h; exact norm_inf_le_add x y⟩
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intro X _ _; exact inferInstance⟩
theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; intro X _ _ _ _ _ _ _; exact inferInstance⟩
theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9; intro X _ _ _ _ _ _; exact inferInstance⟩
theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10; intro X _ _ _ A h; exact MontelSpace.isCompact_of_isClosed_of_isVonNBounded ℝ h.1 h.2⟩
theorem proof11 : obligation11 := ⟨True.intro, by
  unfold claim11; intro X _ _ _; exact inferInstance⟩
theorem proof12 : obligation12 := ⟨True.intro, by
  unfold claim12; intro X _ _ A h; exact h.1⟩
theorem proof13 : obligation13 := ⟨True.intro, by
  unfold claim13; intro X _ _ A h; exact h.2⟩
theorem proof14 : obligation14 := ⟨True.intro, by
  unfold claim14; intro X _ _ A h; exact (NormedSpace.isVonNBounded_iff ℝ).2 h⟩
theorem proof15 : obligation15 := ⟨True.intro, by
  unfold claim15; intro X _ _ A hA B hB; exact Bornology.IsVonNBounded.subset hB hA⟩
theorem proof16 : obligation16 := ⟨True.intro, by
  unfold claim16; intro X _ _ A hA B hB; exact AmpleSet.union hA hB⟩
theorem proof17 : obligation17 := ⟨True.intro, by
  unfold claim17; intro X _ _ A hA B hB; exact Convex.convexJoin hA hB⟩
theorem proof18 : obligation18 := ⟨True.intro, by
  unfold claim18; intro X _ _ A B; exact convexJoin_comm A B⟩
theorem proof19 : obligation19 := ⟨True.intro, by
  unfold claim19; intro X _ _ A; exact balancedHull.balanced A⟩
theorem proof20 : obligation20 := ⟨True.intro, by
  unfold claim20; intro X _ _ A x hx; exact balancedCore_subset A hx⟩
theorem proof21 : obligation21 := ⟨True.intro, by
  unfold claim21; intro X _ _ A; exact balancedCore_balanced A⟩
theorem proof22 : obligation22 := ⟨True.intro, by
  unfold claim22; intro X _ _ A x hx; exact intrinsicInterior_subset hx⟩
theorem proof23 : obligation23 := ⟨True.intro, by
  unfold claim23; intro X _ _ A hA x hx; exact hA.closure_subset (intrinsicClosure_subset_closure hx)⟩
theorem proof24 : obligation24 := ⟨True.intro, by
  unfold claim24; intro X _ _ A hA x hx; exact intrinsicFrontier_subset hA hx⟩
theorem proof25 : obligation25 := ⟨True.intro, by
  unfold claim25; intro X _ _ A x hx; exact exposedPoints_subset hx⟩
theorem proof26 : obligation26 := ⟨True.intro, by
  unfold claim26; intro X _ _ A x hx; exact exposedPoints_subset_extremePoints hx⟩
theorem proof27 : obligation27 := ⟨True.intro, by
  unfold claim27; intro X _ _ A; exact IsExtreme.rfl⟩
theorem proof28 : obligation28 := ⟨True.intro, by
  unfold claim28; intro X _ _ A B hAB C hBC; exact IsExtreme.trans hAB hBC⟩
theorem proof29 : obligation29 := ⟨True.intro, by
  unfold claim29; intro X _ _ A hA x; exact gaugeRescale_self_apply hA.1 hA.2 x⟩
theorem proof30 : obligation30 := ⟨True.intro, by
  unfold claim30; intro X _ _ x y h; subst h; exact NormedSpace.normalize_normalize x⟩
theorem proof31 : obligation31 := ⟨True.intro, by
  unfold claim31; intro X _ _ x h; subst h; exact NormedSpace.normalize_zero_eq_zero⟩
theorem proof32 : obligation32 := ⟨True.intro, by
  unfold claim32; intro X _ _ Y _ _ f; exact (isCompactOperator_iff_exists_mem_nhds_image_subset_compact f).2 ⟨Set.univ, Filter.univ_mem, Set.univ, isCompact_univ, Set.subset_univ _⟩⟩
theorem proof33 : obligation33 := ⟨True.intro, by
  unfold claim33; intro R _ x h; subst h; exact NormedSpace.exp_zero⟩
theorem proof34 : obligation34 := ⟨True.intro, by
  unfold claim34; intro A _ x y z hz h; subst hz; exact Commute.exp_left h⟩
theorem proof35 : obligation35 := ⟨True.intro, by
  unfold claim35; intro E _ _; exact inferInstance⟩
theorem proof36 : obligation36 := ⟨True.intro, by
  unfold claim36; intro K _; exact inferInstance⟩
theorem proof37 : obligation37 := ⟨True.intro, by
  unfold claim37; intro K _ i hi h; subst hi; have h2 : (RCLike.I : K) * RCLike.I = -1 := RCLike.I_mul_I_of_nonzero h; show (RCLike.I : K) * RCLike.I + 1 = 0; rw [h2]; exact neg_add_cancel 1⟩

end GapAnalysis3.Proofs
