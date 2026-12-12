import GapOptOP1.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapOptOP1.Proofs
open GapOptOP1 Leanify.Types

theorem proof0 : obligation0 := ⟨by
  unfold meaningful0; intro X _ _ x z hz; subst hz; refine ⟨⟨_, rfl⟩, ?_⟩; rw [Nat.floor_natCast, Encodable.encodek]; rfl, by
  unfold claim0; intro X _ _ x z hz; subst hz; rw [Nat.floor_natCast, Encodable.encodek]; rfl⟩
theorem proof1 : obligation1 := ⟨by
  unfold meaningful1; intro X _ _ x z hz; exact ⟨x, hz.symm⟩, by
  unfold claim1; intro X _ _ x z hz; subst hz; rw [Nat.floor_natCast, Encodable.decode₂_encode]; rfl⟩

theorem proof2 : obligation2 := ⟨by unfold meaningful2; intro X _ Y _ f l x h; exact List.ne_nil_of_mem h, by
  unfold claim2; intro X _ Y _ f l x h; classical
  unfold Option.getD; split
  · rename_i a heq; exact List.argmax_mem heq
  · rename_i heq; exact absurd (List.argmax_eq_none.mp heq) (List.ne_nil_of_mem h)⟩
theorem proof3 : obligation3 := ⟨by unfold meaningful3; intro X _ Y _ f l x h; exact List.ne_nil_of_mem h, by
  unfold claim3; intro X _ Y _ f l x h; classical
  unfold Option.getD; split
  · rename_i a heq; exact List.argmin_mem heq
  · rename_i heq; exact absurd (List.argmin_eq_none.mp heq) (List.ne_nil_of_mem h)⟩

theorem proof4 : obligation4 := ⟨by
  unfold meaningful4; intro n hn h
  obtain ⟨k, rfl⟩ := hn
  obtain ⟨_, _, y, ⟨m, rfl⟩, hk⟩ := h
  have h4 : (2 * 2 : ℕ) ∣ k := by
    have : (k : ℤ) = 4 * m := by exact_mod_cast hk
    exact Int.natCast_dvd_natCast.mp ⟨m, by omega⟩
  refine ⟨⟨k, rfl⟩, ?_⟩
  rw [Nat.floor_natCast, Option.isSome_iff_ne_none]
  intro hs
  rw [← Nat.squarefree_iff_minSqFac] at hs
  exact absurd (Nat.isUnit_iff.mp (hs 2 h4)) (by norm_num), by
  unfold claim4; intro n hn h
  obtain ⟨k, rfl⟩ := hn
  obtain ⟨_, _, y, ⟨m, rfl⟩, hk⟩ := h
  have h4 : (2 * 2 : ℕ) ∣ k := by
    have : (k : ℤ) = 4 * m := by exact_mod_cast hk
    exact Int.natCast_dvd_natCast.mp ⟨m, by omega⟩
  rw [Nat.floor_natCast]
  have hp := Nat.minSqFac_has_prop k
  rcases e : k.minSqFac with _ | d
  · rw [e] at hp
    exact absurd (Nat.isUnit_iff.mp (hp 2 h4)) (by norm_num)
  · rw [e] at hp
    have h1 := hp.2.2 2 Nat.prime_two h4
    have h2 := hp.1.two_le
    simp only [Option.getD_some]
    norm_cast
    omega⟩
theorem proof5 : obligation5 := ⟨by unfold meaningful5; intro X _ Y f hf x; exact ⟨hf, x, rfl⟩, by
  unfold claim5; intro X _ Y f hf x; rw [Function.partialInv_left hf]; rfl⟩

theorem proof6 : obligation6 := ⟨by
  unfold meaningful6; intro X _ A s x hx hc
  classical
  obtain ⟨h1, h2⟩ := hc
  have hc1 : Multiset.card s = 1 := by exact_mod_cast h1
  obtain ⟨a, rfl⟩ := Multiset.card_eq_one.mp hc1
  have hxa : x = a := by
    have h3 : Multiset.count x {a} = 1 := by exact_mod_cast h2
    rw [Multiset.count_singleton] at h3
    split_ifs at h3 with hh
    exact hh
  subst hxa
  exact ⟨x, ⟨Multiset.mem_singleton_self x, hx⟩, fun y hy => Multiset.mem_singleton.mp hy.1⟩, by
  unfold claim6; intro X _ A s x hx hc
  classical
  obtain ⟨h1, h2⟩ := hc
  have hc1 : Multiset.card s = 1 := by exact_mod_cast h1
  obtain ⟨a, rfl⟩ := Multiset.card_eq_one.mp hc1
  have hxa : x = a := by
    have h3 : Multiset.count x {a} = 1 := by exact_mod_cast h2
    rw [Multiset.count_singleton] at h3
    split_ifs at h3 with hh
    exact hh
  subst hxa
  have hd : ∃! y, y ∈ ({x} : Multiset X) ∧ y ∈ A :=
    ⟨x, ⟨Multiset.mem_singleton_self x, hx⟩, fun y hy => Multiset.mem_singleton.mp hy.1⟩
  show Leanify.Types.OPFindOf {x} A = x
  unfold Leanify.Types.OPFindOf
  split
  · rw [Multiset.find?_singleton]; simp [hx]
  · contradiction⟩

theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intro X Y f g D x h; have := (h x (f x)).mpr rfl; simp only [Leanify.Types.OPPartialOf] at this; split_ifs at this with hd; exact hd⟩

theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; intros; subst_vars; rfl⟩
theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9; intro X x y h; exact Option.some.inj h⟩

theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10; intros; subst_vars; rfl⟩
theorem proof11 : obligation11 := ⟨True.intro, by
  unfold claim11; intros; subst_vars; rfl⟩

end GapOptOP1.Proofs
