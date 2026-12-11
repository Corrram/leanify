import GapMiscMP1.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapMiscMP1.Proofs
open GapMiscMP1 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro R _ X a p h; subst h; simp⟩
theorem proof1 : obligation1 := ⟨by unfold meaningful1; intros; assumption, by
  unfold claim1; intro R _ X a n hn p h; subst h; simp⟩

theorem proof2 : obligation2 := ⟨by unfold meaningful2; intros; assumption, by
  unfold claim2; intro R _ X n hn p; obtain ⟨k, rfl⟩ := hn
  exact ⟨k, rfl, by simpa using MvPolynomial.homogeneousComponent_isHomogeneous k p⟩⟩
theorem proof3 : obligation3 := ⟨by unfold meaningful3; intros; assumption, by
  unfold claim3; intro R _ X _ n hn p h; subst h
  have := Fintype.ofFinite X; convert MvPolynomial.esymm_isSymmetric X R _⟩

theorem proof4 : obligation4 := ⟨by unfold meaningful4; intros; assumption, by
  unfold claim4; intro R _ X _ n hn p h; subst h
  have := Fintype.ofFinite X; convert MvPolynomial.psum_isSymmetric X R _⟩
theorem proof5 : obligation5 := ⟨by unfold meaningful5; intros; assumption, by
  unfold claim5; intro R _ X _ n hn p h; subst h
  have := Fintype.ofFinite X; classical
  convert MvPolynomial.hsymm_isSymmetric X R _⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intro R _ X p hp; exact (MvPolynomial.mem_symmetricSubalgebra p).2 hp⟩
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intro R _ X i p h; subst h; exact Ideal.subset_span ⟨i, rfl⟩⟩

theorem proof8 : obligation8 := ⟨by unfold meaningful8; intros; assumption, by
  unfold claim8; intro R _ X n hn p hp; obtain ⟨m, rfl⟩ := hn; obtain ⟨k, hk, hp⟩ := hp
  have hkm : k = m := by exact_mod_cast hk
  subst hkm; rw [Nat.floor_natCast]; exact (MvPolynomial.mem_homogeneousSubmodule k p).2 hp⟩
theorem proof9 : obligation9 := ⟨by unfold meaningful9; intros; assumption, by
  unfold claim9; intro R _ X n hn p hp; obtain ⟨m, rfl⟩ := hn; rw [Nat.floor_natCast]
  rw [MvPolynomial.mem_restrictTotalDegree]; exact_mod_cast hp⟩

theorem proof10 : obligation10 := ⟨by unfold meaningful10; intros; assumption, by
  unfold claim10; intro R _ X n hn p hp w; obtain ⟨m, rfl⟩ := hn; rw [Nat.floor_natCast] at hp
  classical
  have h2 : MvPolynomial.degreeOf w p ≤ m := by
    rw [MvPolynomial.mem_restrictDegree_iff_sup] at hp; rw [MvPolynomial.degreeOf_def]; exact hp w
  exact_mod_cast h2⟩
theorem proof11 : obligation11 := ⟨True.intro, by
  unfold claim11; intro R _ X s p h; subst h; exact MvPolynomial.mem_degreesLE.2 le_rfl⟩

theorem proof12 : obligation12 := ⟨True.intro, by
  unfold claim12; intro R _ X p S h; rw [MvPolynomial.mem_restrictSupport_iff]; intro w hw; exact (h w).2 hw⟩
theorem proof13 : obligation13 := ⟨True.intro, by
  unfold claim13; intro K _ X A x p hp hx
  simpa using MvPolynomial.mem_zeroLocus_iff.1 hx p (Ideal.subset_span hp)⟩

theorem proof14 : obligation14 := ⟨True.intro, by
  unfold claim14; intro K _ X V x hx p hp; simpa using MvPolynomial.mem_vanishingIdeal_iff.1 hp x hx⟩
theorem proof15 : obligation15 := ⟨True.intro, by
  unfold claim15; intro K _ _ X _ x p h; subst h
  have := Fintype.ofFinite K; have := Fintype.ofFinite X; classical
  convert MvPolynomial.eval_indicator_apply_eq_one x⟩

theorem proof16 : obligation16 := ⟨True.intro, by
  unfold claim16; intro R _ X q i x p h; subst h; exact MvPolynomial.eval_toMvPolynomial (f := x) (i := i) (p := q)⟩
theorem proof17 : obligation17 := ⟨by unfold meaningful17; intros; assumption, by
  unfold claim17; intro R _ n hn q hq; obtain ⟨m, rfl⟩ := hn; rw [Nat.floor_natCast]
  exact Polynomial.mem_degreeLE.2 (Polynomial.degree_le_natDegree.trans (by exact_mod_cast hq))⟩

end GapMiscMP1.Proofs
