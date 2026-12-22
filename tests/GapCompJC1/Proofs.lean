import GapCompJC1.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

set_option linter.unusedSimpArgs false

namespace GapCompJC1.Proofs
open GapCompJC1 Leanify.Types

theorem defined0 : wellDefined0 := trivial

-- m5len
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; rintro _ - ⟨n, c⟩ rfl; exact_mod_cast c.length_le⟩

-- m5part
theorem proof1 : obligation1 := ⟨by
  unfold meaningful1; rintro _ - ⟨n, c⟩ rfl _ rfl _ ⟨⟨i, rfl⟩, h1, h2⟩ _; exact ⟨i, rfl, by exact_mod_cast h1, by exact_mod_cast h2⟩, by
  unfold claim1; rintro _ - ⟨n, c⟩ rfl _ rfl _ ⟨⟨i, rfl⟩, h1, h2⟩ _ rfl
  have h1' : 1 ≤ i := by exact_mod_cast h1
  have h2' : i ≤ c.length := by exact_mod_cast h2
  have h : ⌊(i : ℝ)⌋₊ - 1 < c.length := by rw [Nat.floor_natCast]; omega
  rw [dite_eq_left h]; exact_mod_cast c.one_le_blocksFun _⟩

-- m5sum
theorem proof2 : obligation2 := ⟨by
  unfold meaningful2; rintro _ - ⟨n, c⟩ rfl _ rfl _; exact ⟨_, rfl⟩, by
  unfold claim2; rintro _ - ⟨n, c⟩ rfl _ rfl _ rfl; simp⟩

-- m5ones
theorem proof3 : obligation3 := ⟨by
  unfold meaningful3; rintro _ h _ _; exact h, by
  unfold claim3; rintro _ - ⟨n, c⟩ rfl; dsimp only; generalize hm : ⌊(n : ℝ)⌋₊ = m; rw [Nat.floor_natCast] at hm; subst hm; rw [Nat.cast_inj, ← Composition.eq_ones_iff_length]; exact ⟨fun h => by rw [h], fun h => eq_of_heq (Sigma.mk.inj h).2⟩⟩

-- m5single
theorem proof4 : obligation4 := ⟨by
  unfold meaningful4; rintro _ ⟨⟨n, rfl⟩, h⟩ _ _; exact ⟨n, rfl, by exact_mod_cast h⟩, by
  unfold claim4; rintro _ ⟨-, h⟩ ⟨n, c⟩ rfl
  have hn : 0 < n := by exact_mod_cast h
  dsimp only; generalize hm : ⌊(n : ℝ)⌋₊ = m; rw [Nat.floor_natCast] at hm; subst hm; rw [dite_eq_left hn, Nat.cast_eq_one, ← Composition.eq_single_iff_length hn]; exact ⟨fun h => by rw [h], fun h => eq_of_heq (Sigma.mk.inj h).2⟩⟩

-- m5reverse
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; rintro _ - ⟨n, c⟩ rfl; rfl⟩

-- m5reverse
theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; rintro _ - ⟨n, c⟩ rfl; simp⟩

-- m5append
theorem proof7 : obligation7 := ⟨by
  unfold meaningful7; rintro _ h _ k _ _ _ _; exact ⟨k, h⟩, by
  unfold claim7; rintro _ - _ - ⟨m, c⟩ rfl ⟨n, d⟩ rfl; simp [k, add_comm]⟩

-- m5index
theorem proof8 : obligation8 := ⟨by
  unfold meaningful8; rintro _ - ⟨n, c⟩ rfl _ ⟨⟨j, rfl⟩, h1, h2⟩ _; refine ⟨⟨j, rfl, by exact_mod_cast h1, by exact_mod_cast h2⟩, ?_⟩; rintro rfl; split_ifs
  · exact ⟨_, rfl⟩
  · exact ⟨0, by simp⟩, by
  unfold claim8; rintro _ - ⟨n, c⟩ rfl _ ⟨⟨j, rfl⟩, h1, h2⟩ _ rfl
  have h1' : 1 ≤ j := by exact_mod_cast h1
  have h2' : j ≤ n := by exact_mod_cast h2
  generalize hm : ⌊(j : ℝ)⌋₊ = m; rw [Nat.floor_natCast] at hm; subst hm
  have h : j - 1 < n := by omega
  rw [dite_eq_left h, Nat.floor_natCast]
  have := c.lt_sizeUpTo_index_succ ⟨j - 1, h⟩
  have k : j ≤ c.sizeUpTo (c.index ⟨j - 1, h⟩ + 1) := by simp only [Fin.val_succ] at this; omega
  exact_mod_cast k⟩

-- m5partial
theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9; rintro _ - ⟨n, c⟩ rfl _ ⟨i, -, rfl⟩; exact_mod_cast Nat.lt_succ_iff.1 i.2⟩

-- m5gather
theorem proof10 : obligation10 := ⟨by
  unfold meaningful10; rintro _ - ⟨n, c⟩ rfl _ rfl d h; exact_mod_cast h, by
  unfold claim10; rintro _ - ⟨n, c⟩ rfl _ rfl ⟨m, d⟩ h
  have h1 : m = c.length := by exact_mod_cast h
  subst h1; rw [dite_eq_left rfl]; simp [Composition.length_gather]⟩

-- m5ofcomp
theorem proof11 : obligation11 := ⟨True.intro, by
  unfold claim11; rintro _ - ⟨n, c⟩ rfl; exact ⟨n, _, rfl, rfl⟩⟩

-- m5indiscrete
theorem proof12 : obligation12 := ⟨by
  unfold meaningful12; rintro _ ⟨h, -⟩ _ _ _; exact h, by
  unfold claim12; rintro _ ⟨-, h⟩ ⟨n, c⟩ rfl h1
  have hn : 0 < n := by exact_mod_cast h
  have h2 : c = Composition.single n hn := (Composition.eq_single_iff_length hn).2 (by exact_mod_cast h1)
  dsimp only; generalize hm : ⌊(n : ℝ)⌋₊ = m; rw [Nat.floor_natCast] at hm; subst hm; subst h2; simp [Nat.Partition.ofComposition, Nat.Partition.indiscrete_parts hn.ne']⟩

-- m5euler
theorem proof13 : obligation13 := ⟨True.intro, by
  unfold claim13; rintro _ ⟨n, rfl⟩; rw [Nat.floor_natCast]; exact_mod_cast Nat.Partition.card_odds_eq_card_distincts _⟩

-- m5odddistinct
theorem proof14 : obligation14 := ⟨True.intro, by
  unfold claim14; rintro n - _ ⟨-, k, p, hp, rfl⟩; exact ⟨k, p, (Finset.mem_inter.1 hp).2, rfl⟩⟩

-- m5odddistinct
theorem proof15 : obligation15 := ⟨True.intro, by
  unfold claim15; rintro n - _ ⟨-, k, p, hp, rfl⟩; exact ⟨k, p, (Finset.mem_inter.1 hp).1, rfl⟩⟩

-- m5restricted
theorem proof16 : obligation16 := ⟨True.intro, by
  unfold claim16; rintro n - A B hAB _ ⟨-, k, p, hp, rfl⟩; classical exact ⟨k, p, by simp only [Nat.Partition.restricted, Finset.mem_filter] at hp ⊢; exact ⟨hp.1, fun i hi => hAB _ (hp.2 i hi)⟩, rfl⟩⟩

-- m5copies
theorem proof17 : obligation17 := ⟨by
  unfold meaningful17; trivial, by
  unfold claim17; rintro n - _ ⟨-, j, hj, k, p, hp, rfl⟩; have : j = 2 := by exact_mod_cast hj
  subst this; rw [Nat.Partition.countRestricted_two] at hp; exact ⟨k, p, hp, rfl⟩⟩

-- m5conjugate
theorem proof18 : obligation18 := ⟨by
  unfold meaningful18; rintro _ - _ ⟨k, p, -, h⟩; exact ⟨k, p, h⟩, by
  unfold claim18; rintro _ - _ ⟨k, p, rfl, rfl⟩
  have all : ∀ (k : ℕ) (p : k.Partition), JCIntPartitionConjugateOf (p.parts.map (fun i : ℕ => (i : ℝ))) = p.conjugate.parts.map (fun i : ℕ => (i : ℝ)) := by
    intro k p
    have key : ∀ (l : ℕ) (q : l.Partition), q.parts.map (fun i : ℕ => (i : ℝ)) = p.parts.map (fun i : ℕ => (i : ℝ)) → q.conjugate.parts.map (fun i : ℕ => (i : ℝ)) = p.conjugate.parts.map (fun i : ℕ => (i : ℝ)) := by
      intro l q h
      have h1 : q.parts = p.parts := Multiset.map_injective Nat.cast_injective h
      have h2 : l = k := by rw [← q.parts_sum, h1, p.parts_sum]
      subst h2; rw [Nat.Partition.ext h1]
    have H : ∃ (l : ℕ) (q : l.Partition), q.parts.map (fun i : ℕ => (i : ℝ)) = p.parts.map (fun i : ℕ => (i : ℝ)) := ⟨k, p, rfl⟩
    unfold JCIntPartitionConjugateOf; rw [dite_eq_left H]; exact key _ _ H.choose_spec.choose_spec
  exact ⟨k, p.conjugate, rfl, (all k p).symm⟩⟩

-- m5conjugate
theorem proof19 : obligation19 := ⟨by
  unfold meaningful19; rintro _ - _ ⟨k, p, rfl, rfl⟩
  have all : ∀ (k : ℕ) (p : k.Partition), JCIntPartitionConjugateOf (p.parts.map (fun i : ℕ => (i : ℝ))) = p.conjugate.parts.map (fun i : ℕ => (i : ℝ)) := by
    intro k p
    have key : ∀ (l : ℕ) (q : l.Partition), q.parts.map (fun i : ℕ => (i : ℝ)) = p.parts.map (fun i : ℕ => (i : ℝ)) → q.conjugate.parts.map (fun i : ℕ => (i : ℝ)) = p.conjugate.parts.map (fun i : ℕ => (i : ℝ)) := by
      intro l q h
      have h1 : q.parts = p.parts := Multiset.map_injective Nat.cast_injective h
      have h2 : l = k := by rw [← q.parts_sum, h1, p.parts_sum]
      subst h2; rw [Nat.Partition.ext h1]
    have H : ∃ (l : ℕ) (q : l.Partition), q.parts.map (fun i : ℕ => (i : ℝ)) = p.parts.map (fun i : ℕ => (i : ℝ)) := ⟨k, p, rfl⟩
    unfold JCIntPartitionConjugateOf; rw [dite_eq_left H]; exact key _ _ H.choose_spec.choose_spec
  exact ⟨⟨k, p, rfl⟩, k, p.conjugate, (all k p).symm⟩, by
  unfold claim19; rintro _ - _ ⟨k, p, rfl, rfl⟩
  have all : ∀ (k : ℕ) (p : k.Partition), JCIntPartitionConjugateOf (p.parts.map (fun i : ℕ => (i : ℝ))) = p.conjugate.parts.map (fun i : ℕ => (i : ℝ)) := by
    intro k p
    have key : ∀ (l : ℕ) (q : l.Partition), q.parts.map (fun i : ℕ => (i : ℝ)) = p.parts.map (fun i : ℕ => (i : ℝ)) → q.conjugate.parts.map (fun i : ℕ => (i : ℝ)) = p.conjugate.parts.map (fun i : ℕ => (i : ℝ)) := by
      intro l q h
      have h1 : q.parts = p.parts := Multiset.map_injective Nat.cast_injective h
      have h2 : l = k := by rw [← q.parts_sum, h1, p.parts_sum]
      subst h2; rw [Nat.Partition.ext h1]
    have H : ∃ (l : ℕ) (q : l.Partition), q.parts.map (fun i : ℕ => (i : ℝ)) = p.parts.map (fun i : ℕ => (i : ℝ)) := ⟨k, p, rfl⟩
    unfold JCIntPartitionConjugateOf; rw [dite_eq_left H]; exact key _ _ H.choose_spec.choose_spec
  change JCIntPartitionConjugateOf (JCIntPartitionConjugateOf _) = _; rw [all, all, Nat.Partition.conjugate_conjugate]⟩

end GapCompJC1.Proofs
