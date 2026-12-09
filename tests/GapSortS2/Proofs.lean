import GapSortS2.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSortS2.Proofs
open GapSortS2 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intros; subst_vars; simp [List.alternatingSum_cons]⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intros; subst_vars; simp [List.alternatingProd_cons, div_eq_mul_inv]⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intros; subst_vars; simp [List.getI_cons_zero]⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro X a b n hn w hw; subst hw; simp [CoxeterSystem.length_alternatingWord]; exact SFloorIntCast hn.1 hn.2⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intros; simp [Polynomial.coeffList_zero]⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intros; assumption⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intros; subst_vars; positivity⟩
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intro X f x n hn; simp [List.length_iterate]; exact SFloorIntCast hn.1 hn.2⟩

theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; intros; rfl⟩
theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9; intro n hn X l; unfold List.rdrop; exact_mod_cast (List.length_take_le _ _).trans (Nat.sub_le _ _)⟩

theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10; intro n hn X l; rw [List.rtake_eq_reverse_take_reverse, List.length_reverse]; exact le_trans (by exact_mod_cast List.length_take_le _ _) (Nat.floor_le hn.2)⟩
theorem proof11 : obligation11 := ⟨True.intro, by
  unfold claim11; intros; rename_i h; exact h.toIsWeaklyRegular⟩

theorem proof12 : obligation12 := ⟨True.intro, by
  unfold claim12; intro X s t a ha b hb c hc; subst ha hb hc; show ((Multiset.card (s + t) : ℕ) : ℝ) = (Multiset.card s : ℝ) + (Multiset.card t : ℝ); exact_mod_cast Multiset.card_add s t⟩
theorem proof13 : obligation13 := ⟨True.intro, by
  unfold claim13; intros; simp⟩

theorem proof14 : obligation14 := ⟨True.intro, by
  unfold claim14; intro X s t a ha c hc; subst ha hc; classical exact_mod_cast Multiset.card_le_card (Multiset.sub_le_self s t)⟩
theorem proof15 : obligation15 := ⟨True.intro, by
  unfold claim15; intro X s t h; exact_mod_cast Multiset.card_le_card h⟩

theorem proof16 : obligation16 := ⟨True.intro, by
  unfold claim16; intro X s t h; exact Multiset.subset_of_le h⟩
theorem proof17 : obligation17 := ⟨True.intro, by
  unfold claim17; intros; subst_vars; classical exact Multiset.le_union_left⟩

theorem proof18 : obligation18 := ⟨True.intro, by
  unfold claim18; intros; subst_vars; classical exact Multiset.inter_le_left⟩
end GapSortS2.Proofs
