import GapSortS4.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSortS4.Proofs
open GapSortS4 Leanify.Types

theorem proof0 : obligation0 := ⟨by unfold meaningful0; intros; rename_i n hn a x s hs; exact ⟨SNatOfInt hn.1 (by linarith [hn.2]), SNatOfInt hn.1 (by linarith [hn.2])⟩, by
  unfold claim0; intros; rename_i n hn a x s hs; subst hs; exact Polynomial.mem_nthRoots (Nat.floor_pos.mpr hn.2)⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intros; rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intros; subst_vars; positivity⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro L hL b hb d hd M hM t ht hMeq; subst ht hMeq; rw [List.map_cons, Nat.ofDigits_cons]; push_cast; rw [SFloorIntCast hd.1 hd.2, SFloorIntCast hb.1 hb.2]⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro n hn m hm h; simp [List.Ico.length]; rw [Nat.cast_sub (Nat.floor_le_floor h), SFloorIntCast hm.1 hm.2, SFloorIntCast hn.1 hn.2]⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; simp⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intros; subst_vars; simp [List.map_map, Function.comp_def, Nat.isZeckendorfRep_zeckendorf]⟩
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intros; assumption⟩

theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; intro n hn; simp; exact SFloorIntCast hn.1 hn.2⟩
theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9; intro s hs c hc; subst hc; exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Multiset.multinomial_pos _).ne'⟩

theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10; intros; subst_vars; positivity⟩
theorem proof11 : obligation11 := ⟨True.intro, by
  unfold claim11; intros; subst_vars; simp⟩

theorem proof12 : obligation12 := ⟨True.intro, by
  unfold claim12; intros; subst_vars; simp⟩
theorem proof13 : obligation13 := ⟨True.intro, by
  unfold claim13; intros; subst_vars; simp [PowerSeries.coeff_one_X]⟩

theorem proof14 : obligation14 := ⟨True.intro, by
  unfold claim14; intros; simp [PowerSeries.constantCoeff_C]⟩
theorem proof15 : obligation15 := ⟨True.intro, by
  unfold claim15; intros; simp [Polynomial.coeff_coe]⟩

theorem proof16 : obligation16 := ⟨True.intro, by
  unfold claim16; intro n hn m hm R _ f h; have h' : ⌊m⌋₊ < ⌊n⌋₊ := (Nat.floor_lt hm.2).mpr (by rw [SFloorIntCast hn.1 hn.2]; exact h); rw [PowerSeries.coeff_trunc, ite_eq_left h']⟩
theorem proof17 : obligation17 := ⟨by unfold meaningful17; intros; rename_i a n hn; exact SNatOfInt hn.1 hn.2, by
  unfold claim17; intro R _ a n hn; simp [PowerSeries.coeff_mk]; rw [SFloorIntCast hn.1 hn.2]⟩

theorem proof18 : obligation18 := ⟨True.intro, by
  unfold claim18; intros; subst_vars; simp [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_derivative]⟩
end GapSortS4.Proofs
