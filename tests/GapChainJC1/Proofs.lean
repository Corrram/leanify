import GapChainJC1.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

set_option linter.unusedSimpArgs false

namespace GapChainJC1.Proofs
open GapChainJC1 Leanify.Types

-- r5trans
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; rintro X _ ⟨R, c⟩ rfl _ rfl _ rfl ht hl
  have : SetRel.IsTrans {p : X × X | R p.1 p.2} := ⟨fun a b c h k => ht a b c h k⟩
  exact c.rel_of_lt (i := 0) (j := Fin.last _) (by rw [Fin.lt_def]; replace hl : 1 ≤ c.length := (by exact_mod_cast hl); simp; omega)⟩

-- r5list
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; rintro X R ⟨_, c⟩ rfl _ rfl; simp⟩

-- r5snoc
theorem proof2 : obligation2 := ⟨by
  unfold meaningful2; rintro X R ⟨_, c⟩ rfl _ rfl y h; exact h, by
  unfold claim2; rintro X R ⟨_, c⟩ rfl _ rfl y h; dsimp only at h; rw [dite_eq_left h]⟩

-- r5snoc
theorem proof3 : obligation3 := ⟨by
  unfold meaningful3; rintro X R ⟨_, c⟩ rfl _ rfl y h; exact h, by
  unfold claim3; rintro X R ⟨_, c⟩ rfl _ rfl y h; dsimp only at h; rw [dite_eq_left h]; simp⟩

-- r5cons
theorem proof4 : obligation4 := ⟨by
  unfold meaningful4; rintro X R ⟨_, c⟩ rfl _ rfl y h; exact h, by
  unfold claim4; rintro X R ⟨_, c⟩ rfl _ rfl y h; dsimp only at h; rw [dite_eq_left h]⟩

-- r5cons
theorem proof5 : obligation5 := ⟨by
  unfold meaningful5; rintro X R ⟨_, c⟩ rfl _ rfl y h; exact h, by
  unfold claim5; rintro X R ⟨_, c⟩ rfl _ rfl y h; dsimp only at h; rw [dite_eq_left h]; simp⟩

-- r5erase
theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; rintro X R ⟨_, c⟩ rfl; simp⟩

-- r5reverse
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; rintro X R ⟨_, c⟩ rfl; exact c.head_reverse⟩

-- r5reverse
theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; rintro X R ⟨_, c⟩ rfl; simp⟩

-- r5append
theorem proof9 : obligation9 := ⟨by
  unfold meaningful9; rintro X R ⟨_, c⟩ rfl ⟨_, d⟩ hd _ rfl _ rfl _ rfl _ rfl h; dsimp only at hd; subst hd; exact ⟨rfl, h⟩, by
  unfold claim9; rintro X R ⟨_, c⟩ rfl ⟨_, d⟩ hd _ rfl _ rfl _ rfl _ rfl h; dsimp only at hd; subst hd; rw [dite_eq_left ⟨rfl, h⟩]; simp⟩

-- r5smash
theorem proof10 : obligation10 := ⟨by
  unfold meaningful10; rintro X R ⟨_, c⟩ rfl ⟨_, d⟩ hd _ rfl _ rfl _ rfl _ rfl h; dsimp only at hd; subst hd; exact ⟨rfl, h⟩, by
  unfold claim10; rintro X R ⟨_, c⟩ rfl ⟨_, d⟩ hd _ rfl _ rfl _ rfl _ rfl h; dsimp only at hd; subst hd; rw [dite_eq_left ⟨rfl, h⟩]; simp [RelSeries.smash]⟩

-- p5equi
theorem proof11 : obligation11 := ⟨True.intro, by
  unfold claim11; rintro X A _ ⟨A, P, rfl, rfl, h⟩ _ ⟨B, hB, rfl⟩ _ ⟨D, hD, rfl⟩; unfold cardOf; rw [Set.ncard_coe_finset, Set.ncard_coe_finset]; exact_mod_cast h hB hD⟩

-- p5part
theorem proof12 : obligation12 := ⟨True.intro, by
  unfold claim12; rintro X A _ ⟨A, P, rfl, rfl, h⟩; exact A.finite_toSet⟩

-- p5part
theorem proof13 : obligation13 := ⟨True.intro, by
  unfold claim13; rintro X A _ ⟨A, P, rfl, rfl, -⟩; classical
  refine ⟨⟨{C | ∃ c ∈ P.parts, (c : Set X) = C}, sSupIndep_iff_pairwiseDisjoint.2 ?_, ?_, ?_⟩, rfl⟩
  · rintro _ ⟨c, hc, rfl⟩ _ ⟨d, hd, rfl⟩ h; exact Finset.disjoint_coe.2 (P.disjoint hc hd (fun e => h (by rw [e])))
  · rintro ⟨c, hc, h⟩; exact P.ne_bot hc (Finset.coe_eq_empty.1 h)
  · ext x; constructor
    · rintro ⟨_, ⟨c, hc, rfl⟩, hx⟩; exact P.le hc hx
    · intro hx; obtain ⟨c, hc, hxc⟩ := P.exists_mem hx; exact ⟨c, ⟨c, hc, rfl⟩, hxc⟩⟩

-- p5uniform
theorem proof14 : obligation14 := ⟨True.intro, by
  unfold claim14; rintro ε δ h X G _ ⟨A, P, rfl, k⟩; classical exact ⟨A, P, rfl, k.mono h⟩⟩

-- p5energy
theorem proof15 : obligation15 := ⟨by
  unfold meaningful15; rintro X _ G _ ⟨A, P, -, h, -⟩ _; exact ⟨A, P, h⟩, by
  unfold claim15; rintro X _ G _ ⟨A, P, -, h, -⟩ _ rfl; classical
  rw [dite_eq_left ⟨A, P, h⟩]; exact ⟨by exact_mod_cast Finpartition.energy_nonneg _ _, by exact_mod_cast Finpartition.energy_le_one _ _⟩⟩

-- p5atoms
theorem proof16 : obligation16 := ⟨by
  unfold meaningful16; intro X _ A F C D; exact ⟨A.toFinite, F.toFinite, fun C _ => C.toFinite⟩, by
  unfold claim16; intro X _ A F 𝒞 h𝒞 C hC x hx y hy B hB hxB
  have H : A.Finite ∧ F.Finite ∧ ∀ C ∈ F, C.Finite := ⟨A.toFinite, F.toFinite, fun C _ => C.toFinite⟩
  have h1 := (h𝒞 C).1 hC
  rw [dite_eq_left H] at h1
  obtain ⟨c, hc, rfl⟩ := h1
  classical
  obtain ⟨-, Q, -, rfl⟩ := Finpartition.mem_atomise.1 hc
  have hm : (B.toFinite.toFinset) ∈ (H.2.1.toFinset.image (fun C => if k : C.Finite then k.toFinset else ∅)) := Finset.mem_image.2 ⟨B, by simpa using hB, by simp [B.toFinite]⟩
  simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hx hy
  have := (hy.2 _ hm).1 ((hx.2 _ hm).2 (by simpa using hxB)); simpa using this⟩

end GapChainJC1.Proofs
