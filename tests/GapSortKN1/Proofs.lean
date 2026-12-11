import GapSortKN1.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSortKN1.Proofs
open GapSortKN1 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intros; exact Sym2.eq_swap⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intros; subst_vars; exact Sym2.mem_mk_left _ _⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intros; exact Sym2.mk_isDiag_iff.mpr rfl⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intros; exact Sym2.diag_isDiag _⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro X x D h; exact (h _).mpr (Sym2.mem_diagSet.mpr (Sym2.diag_isDiag _))⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intros; subst_vars; rfl⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intro X r x y h; split; exact Sym2.fromRel_prop.mpr h.2; exact absurd (⟨fun a b => h.1 a b⟩ : Std.Symm r) ‹_›⟩
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intros X A x y h; exact (Sym2.toRel_symm A).symm _ _ h⟩

theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; intros X e x h; exact h⟩
theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9; intros; subst_vars; rfl⟩

theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10; intros; subst_vars; rfl⟩
theorem proof11 : obligation11 := ⟨True.intro, by
  unfold claim11; intros; subst_vars; rfl⟩

theorem proof12 : obligation12 := ⟨True.intro, by
  unfold claim12; intros; subst_vars; rfl⟩
theorem proof13 : obligation13 := ⟨True.intro, by
  unfold claim13; intro X e; rw [Sym2.card_toMultiset]; norm_num⟩

theorem proof14 : obligation14 := ⟨True.intro, by
  unfold claim14; intros X A x hx y hy; exact Set.mk_mem_sym2_iff.mpr ⟨hx, hy⟩⟩
theorem proof15 : obligation15 := ⟨by unfold meaningful15; intro X l a h; subst h; exact ⟨⟨2, by norm_num⟩, ⟨l.length + 1, by push_cast; ring⟩⟩, by
  unfold claim15; intro X l a h; subst h; rw [List.length_sym2]; simp only [Leanify.Prelude.binom]; rw [show ((l.length : ℝ) + 1) = ((l.length + 1 : ℕ) : ℝ) by push_cast; ring, Nat.floor_natCast, Nat.floor_ofNat]⟩

theorem proof16 : obligation16 := ⟨by unfold meaningful16; intro X s a h; subst h; exact ⟨⟨2, by norm_num⟩, ⟨s.card + 1, by push_cast; ring⟩⟩, by
  unfold claim16; intro X s a h; subst h; rw [Multiset.card_sym2]; simp only [Leanify.Prelude.binom]; rw [show ((s.card : ℝ) + 1) = ((s.card + 1 : ℕ) : ℝ) by push_cast; ring, Nat.floor_natCast, Nat.floor_ofNat]⟩
theorem proof17 : obligation17 := ⟨True.intro, by
  unfold claim17; intros; rfl⟩

end GapSortKN1.Proofs
