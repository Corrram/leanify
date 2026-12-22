import GapSortQC20.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

set_option linter.unusedSimpArgs false

namespace GapSortQC20.Proofs
open GapSortQC20 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro p; exact DyckWord.IsNested.nest⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro p; simp [QCDyckSemilengthOf, QCDyckNestOf]⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro p h; rw [dite_eq_left h]; exact DyckWord.nest_denest p h⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro p h; exact Nat.cast_lt.2 (DyckWord.semilength_insidePart_lt h)⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro p h; exact Nat.cast_lt.2 (DyckWord.semilength_outsidePart_lt h)⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intro p h; exact Nat.cast_pos.2 (DyckWord.firstReturn_pos h)⟩

theorem proof6 : obligation6 := ⟨by
  unfold meaningful6; intro G _ A h; exact ⟨⟨h.2, h.1⟩, h.2, h.1⟩, by
  unfold claim6; classical
  intro G _ A h; obtain ⟨⟨x, hx⟩, hf⟩ := h; have h : (finsetOf A).Nonempty := ⟨x, (SMemFinsetOf hf x).2 hx⟩
  have := Finset.nonneg_addConst h h
  exact (by exact_mod_cast this : (1 : ℝ) ≤ ((Finset.addConst (finsetOf A) (finsetOf A) : ℚ≥0) : ℝ))⟩

theorem proof7 : obligation7 := ⟨by
  unfold meaningful7; intro G _ A h; exact ⟨⟨h.2, h.1⟩, h.2, h.1⟩, by
  unfold claim7; classical
  intro G _ A h; obtain ⟨⟨x, hx⟩, hf⟩ := h; have h : (finsetOf A).Nonempty := ⟨x, (SMemFinsetOf hf x).2 hx⟩
  have := Finset.one_le_mulConst h h
  exact (by exact_mod_cast this : (1 : ℝ) ≤ ((Finset.mulConst (finsetOf A) (finsetOf A) : ℚ≥0) : ℝ))⟩

theorem proof8 : obligation8 := ⟨by
  unfold meaningful8; intro G _ A h; exact ⟨⟨h.2, h.1⟩, h.2, h.1⟩, by
  unfold claim8; classical
  intro G _ A h; obtain ⟨⟨x, hx⟩, hf⟩ := h; have h : (finsetOf A).Nonempty := ⟨x, (SMemFinsetOf hf x).2 hx⟩
  have := Finset.nonneg_subConst h h
  exact (by exact_mod_cast this : (1 : ℝ) ≤ ((Finset.subConst (finsetOf A) (finsetOf A) : ℚ≥0) : ℝ))⟩

theorem proof9 : obligation9 := ⟨by
  unfold meaningful9; intro G _ A h; exact ⟨⟨h.2, h.1⟩, h.2, h.1⟩, by
  unfold claim9; classical
  intro G _ A h; obtain ⟨⟨x, hx⟩, hf⟩ := h; have h : (finsetOf A).Nonempty := ⟨x, (SMemFinsetOf hf x).2 hx⟩
  have := Finset.one_le_divConst h h
  exact (by exact_mod_cast this : (1 : ℝ) ≤ ((Finset.divConst (finsetOf A) (finsetOf A) : ℚ≥0) : ℝ))⟩

theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10; intro X _ _ A; exact_mod_cast (Finset.dens_le_one (s := finsetOf A))⟩

theorem proof11 : obligation11 := ⟨True.intro, by
  unfold claim11; intro X _ f hf; have := Fintype.ofFinite X; classical exact ⟨_, congrArg DFunLike.coe (Equiv.Perm.truncSwapFactors (Equiv.ofBijective f hf)).out.2.1, (Equiv.Perm.truncSwapFactors (Equiv.ofBijective f hf)).out.2.2⟩⟩

end GapSortQC20.Proofs
