import GapOrder3.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapOrder3.Proofs
open GapOrder3 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X _ A B h s hs; exact h.2.subset hs⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro X _ A hA B; exact hA.not_superChain⟩
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro X _ A B hB s hs; exact (hB s).2 (subset_succChain hs)⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro X _ A hA
  have h : A = maxChainLE := Set.ext hA
  rw [h]
  exact maxChain_spec⟩
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro X _ A B hB hA s hs; exact (hB s).2 (Set.mem_sUnion_of_mem hs hA)⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intro X _ A B C hC D hD a
  rw [hC a, hD a]
  show a ∈ infsOf A B ↔ a ∈ infsOf B A
  unfold infsOf
  rw [Set.infs_comm]⟩
theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intro X _ A B a ha b hb C hC; exact (hC _).2 (Set.sup_mem_sups ha hb)⟩
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; rintro X _ a t ⟨ht, hat⟩
  have h : t = ⊤ := isTop_iff_eq_top.1 ht
  subst h
  exact Order.radical_le_coatom (covBy_top_iff.1 hat)⟩
theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; intro X _ _ x y h; exact JordanHolderLattice.lt_of_isMaximal h⟩
theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9; rintro X _ _ x y z hne ⟨hx, hy⟩; exact JordanHolderLattice.sup_eq_of_isMaximal hx hy hne⟩
theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10; intro X _ _ h; exact inferInstance⟩
theorem proof11 : obligation11 := ⟨True.intro, by
  unfold claim11; intro X _ A; exact CovBySMul.rfl⟩
theorem proof12 : obligation12 := ⟨True.intro, by
  unfold claim12; rintro X _ K L A B ⟨h, hKL⟩; exact CovBySMul.mono hKL h⟩
theorem proof13 : obligation13 := ⟨True.intro, by
  unfold claim13; intro X _ A B h; exact CovByVAdd.of_subset h⟩
theorem proof14 : obligation14 := ⟨True.intro, by
  unfold claim14; intro X _ K A h; exact h.one_mem⟩
theorem proof15 : obligation15 := ⟨True.intro, by
  unfold claim15; intro X _ K A h; exact h.one_le⟩
theorem proof16 : obligation16 := ⟨True.intro, by
  unfold claim16; intro X _ _; exact Nat.cast_nonneg _⟩
theorem proof17 : obligation17 := ⟨True.intro, by
  unfold claim17; intro X _ u a
  classical
  exact UV.compress_self u a⟩
theorem proof18 : obligation18 := ⟨True.intro, by
  unfold claim18; intro X _ S hS T hT; exact hS.mono hT⟩
theorem proof19 : obligation19 := ⟨True.intro, by
  unfold claim19; intro X _ A hA x h
  exact (Set.PartiallyWellOrderedOn.iff_forall_not_isBadSeq _ _).1 hA _ h⟩

end GapOrder3.Proofs
