import GapWithdrawn.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapWithdrawn.Proofs
open GapWithdrawn Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intros; rename_i h; exact h.1 h.2⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intros; assumption⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intros; rename_i h; apply h⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intros; assumption⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intros; assumption⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intros; assumption⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intros; assumption⟩
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intros; assumption⟩

theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; intros; assumption⟩
theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9; intros; rfl⟩

theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10; intros; rfl⟩
theorem proof11 : obligation11 := ⟨True.intro, by
  unfold claim11; intros; assumption⟩

theorem proof12 : obligation12 := ⟨True.intro, by
  unfold claim12; intros; assumption⟩
theorem proof13 : obligation13 := ⟨True.intro, by
  unfold claim13; intros; rename_i h; intro g hg; exact hg h⟩

theorem proof14 : obligation14 := ⟨True.intro, by
  unfold claim14; intros; assumption⟩
theorem proof15 : obligation15 := ⟨True.intro, by
  unfold claim15; intros; rename_i h; intro g hg; exact hg h⟩

theorem proof16 : obligation16 := ⟨True.intro, by
  unfold claim16; intros; assumption⟩
theorem proof17 : obligation17 := ⟨True.intro, by
  unfold claim17; intros; assumption⟩

theorem proof18 : obligation18 := ⟨True.intro, by
  unfold claim18; intros; infer_instance⟩
theorem proof19 : obligation19 := ⟨True.intro, by
  unfold claim19; intros; rename_i h; exact h.1⟩

theorem proof20 : obligation20 := ⟨True.intro, by
  unfold claim20; intros; rename_i h; exact h.1⟩
theorem proof21 : obligation21 := ⟨True.intro, by
  unfold claim21; intros; assumption⟩

theorem proof22 : obligation22 := ⟨True.intro, by
  unfold claim22; intros; simp⟩
theorem proof23 : obligation23 := ⟨True.intro, by
  unfold claim23; intros; rename_i h; exact OneOneReducible.to_many_one h⟩

theorem proof24 : obligation24 := ⟨True.intro, by
  unfold claim24; intros; exact manyOneReducible_refl _⟩
theorem proof25 : obligation25 := ⟨True.intro, by
  unfold claim25; intros; rename_i h; exact h.1⟩

theorem proof26 : obligation26 := ⟨True.intro, by
  unfold claim26; intros; rename_i h; exact h.1⟩
theorem proof27 : obligation27 := ⟨True.intro, by
  unfold claim27; intro X Y f A B S hS x y h; exact (hS x y).mpr (Set.mk_mem_prod h.1 h.2)⟩

theorem proof28 : obligation28 := ⟨True.intro, by
  unfold claim28; intros; rfl⟩
theorem proof29 : obligation29 := ⟨True.intro, by
  unfold claim29; intros; rfl⟩

theorem proof30 : obligation30 := ⟨True.intro, by
  unfold claim30; intros; rfl⟩
theorem proof31 : obligation31 := ⟨True.intro, by
  unfold claim31; intro R _ x y c
  exact_mod_cast Polynomial.natDegree_add_le_of_degree_le ((Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_sub_C_le _)) ((Polynomial.natDegree_C _).le.trans zero_le_one)⟩

end GapWithdrawn.Proofs
