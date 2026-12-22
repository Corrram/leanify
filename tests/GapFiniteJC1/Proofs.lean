import GapFiniteJC1.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

set_option linter.unusedSimpArgs false

namespace GapFiniteJC1.Proofs
open GapFiniteJC1 Leanify.Types

theorem defined0 : wellDefined0 := trivial

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro K _ _ _ a b s hs t ht; subst hs ht; rw [sign_mul]; simp⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro x h; rw [sign_neg h]; simp⟩

theorem proof2 : obligation2 := ⟨by
  unfold meaningful2; intro X r; exact r.iseqv, by
  unfold claim2; intro X r; rw [dite_eq_left r.iseqv]; exact Setoid.isPartition_classes _⟩

theorem proof3 : obligation3 := ⟨by
  unfold meaningful3; rintro n ⟨⟨z, rfl⟩, h⟩; have h0 : (1:ℤ) ≤ z := by exact_mod_cast h
  lift z to ℕ using by omega
  have h1 : 0 < ⌊((z:ℤ):ℝ)⌋₊ := by rw [Int.cast_natCast, Nat.floor_natCast]; omega
  exact ⟨⟨h1, by simp⟩, ⟨_, dite_eq_left h1⟩⟩, by
  unfold claim3; rintro n ⟨⟨z, rfl⟩, h⟩; have h0 : (1:ℤ) ≤ z := by exact_mod_cast h
  lift z to ℕ using by omega
  have h1 : 0 < ⌊((z:ℤ):ℝ)⌋₊ := by rw [Int.cast_natCast, Nat.floor_natCast]; omega
  have key : ∀ (m : Multiset ℝ) (_ : m = if h : 0 < ⌊((z:ℤ):ℝ)⌋₊ then ((PNat.factorMultiset ⟨⌊((z:ℤ):ℝ)⌋₊, h⟩ : PrimeMultiset) : Multiset ℕ).map (fun k : ℕ => (k : ℝ)) else 0) (hc : ∃ t : PrimeMultiset, m = (t : Multiset ℕ).map fun n : ℕ => (n : ℝ)), (((Classical.choose hc).prod : ℕ) : ℝ) = ((z:ℤ):ℝ) := by
    intro m hm hc
    have e := Classical.choose_spec hc
    generalize Classical.choose hc = t at e
    rw [hm, dite_eq_left h1] at e
    have e1 := Multiset.map_injective Nat.cast_injective e
    have e2 := PrimeMultiset.coeNat_injective e1
    rw [← e2]; exact (congrArg (fun n : ℕ+ => ((n : ℕ) : ℝ)) (PNat.prod_factorMultiset ⟨⌊((z:ℤ):ℝ)⌋₊, h1⟩)).trans (by simp)
  have hc : ∃ t : PrimeMultiset, (if h : 0 < ⌊((z:ℤ):ℝ)⌋₊ then ((PNat.factorMultiset ⟨⌊((z:ℤ):ℝ)⌋₊, h⟩ : PrimeMultiset) : Multiset ℕ).map (fun k : ℕ => (k : ℝ)) else 0) = (t : Multiset ℕ).map fun n : ℕ => (n : ℝ) := ⟨_, dite_eq_left h1⟩
  rw [dite_eq_left hc]
  exact key _ rfl hc⟩

theorem proof4 : obligation4 := ⟨by
  unfold meaningful4; intros; constructor <;> assumption, by
  unfold claim4; intro d e n hn h; subst h; exact congrArg Nat.cast (d.rowLen_transpose _)⟩

theorem proof5 : obligation5 := ⟨by
  unfold meaningful5; intro d; exact ⟨0, Nat.cast_zero⟩, by
  unfold claim5; intro d; simp [YoungDiagram.length_rowLens]⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intro d; exact congrArg Nat.cast d.card_transpose⟩

theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intro X I l x y h; by_contra hne; obtain ⟨i, hi⟩ := l.proper; have := congrFun h i; rw [Combinatorics.Line.apply_none _ _ _ hi, Combinatorics.Line.apply_none _ _ _ hi] at this; exact hne this⟩

theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; intro t n h; subst h; rw [BinaryTree.numLeaves_eq_numNodes_succ]; push_cast; rfl⟩

theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9; intro t; exact Nat.cast_le.2 t.height_le_numNodes⟩

theorem proof10 : obligation10 := ⟨by
  unfold meaningful10; intros; assumption, by
  unfold claim10; rintro t n ⟨k, rfl⟩ T hT; rw [hT t, Nat.floor_natCast, BinaryTree.mem_treesOfNumNodesEq]; exact Nat.cast_inj.symm⟩

theorem proof11 : obligation11 := ⟨True.intro, by
  unfold claim11; intro t; refine Nat.cast_le.2 ?_; cases t with
  | nil => exact le_rfl
  | node a l r => simp only [BinaryTree.left, BinaryTree.numNodes]; omega⟩

theorem proof12 : obligation12 := ⟨True.intro, by
  unfold claim12; intro t; refine Nat.cast_le.2 ?_; cases t with
  | nil => exact le_rfl
  | node a l r => simp only [BinaryTree.right, BinaryTree.numNodes]; omega⟩

theorem proof13 : obligation13 := ⟨True.intro, by
  unfold claim13; intro x y K h; exact h x⟩

theorem proof14 : obligation14 := ⟨True.intro, by
  unfold claim14; intro x; trivial⟩

end GapFiniteJC1.Proofs
