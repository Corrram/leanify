import GapUnblockJB37.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB37.Proofs
open GapUnblockJB37 Leanify.Types

theorem proof0 : obligation0 := ⟨by
  unfold meaningful0; intro x _ E _ _ _ z h _ _; exact h, by
  unfold claim0; intro r hr E _ _ _ D H b hb h
  rw [hb, dite_eq_left H]
  refine Function.locallyFinsuppWithin.logCounting_nonneg (fun z => ?_) hr
  have := h z; rw [H.choose_spec z] at this
  exact_mod_cast this⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; rintro M _ _ N _ _ f x D ⟨d, hd⟩ hf
  let F : ContMDiffMap (QTModelOf M) (QTModelOf N) M N ((⊤ : ℕ∞) : WithTop ℕ∞) := ⟨f, hf⟩
  exact ⟨hfdifferential (f := F) (rfl : F x = f x) d, fun g => hd (g.comp F)⟩⟩
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; rintro I _ _ B _ P ⟨_, π, hπ⟩ A hA D hD h
  obtain ⟨J, hJ, rfl⟩ := (hπ A).1 hA
  obtain ⟨K, hK, rfl⟩ := (hπ D).1 hD
  have := π.disjoint_coe_of_mem hJ hK (fun e => h (congrArg _ e))
  rw [Set.disjoint_iff_inter_eq_empty.1 this]; ext; exact ⟨fun k => k.elim, fun k => k trivial⟩⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; rintro I _ _ B _ P ⟨hB, π, hπ⟩ A hA p hp
  obtain ⟨J, hJ, rfl⟩ := (hπ A).1 hA
  rw [← JBBox_coe hB]; exact π.le_of_mem hJ hp⟩
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; rintro I _ _ B hB P ⟨_, π, hπ⟩ h
  refine ⟨hB, π, hπ, fun x hx => ?_⟩
  obtain ⟨A, hA, hxA⟩ := h x (by rw [← JBBox_coe hB]; exact hx)
  obtain ⟨J, hJ, rfl⟩ := (hπ A).1 hA
  exact ⟨J, hJ, hxA⟩⟩
theorem proof5 : obligation5 := ⟨by
  unfold meaningful5; intro E _ _ F _ _ z hz s _; exact ⟨0, by simp, (hz.of_le (by exact_mod_cast le_top)).contDiffAt⟩, by
  unfold claim5; intro E _ _ F _ _ f _ x y
  have h : ∀ j : ℕ, j = 0 → iteratedFDeriv ℝ j f x (fun _ => y) = f x := by
    intro j hj; subst hj; simp
  exact h _ Nat.floor_zero⟩
theorem proof6 : obligation6 := ⟨by
  unfold meaningful6; rintro x E _ _ F _ _ s hs t a _ ⟨k, rfl⟩ p
  have h : ∃ j : ℕ, (k : ℝ) = j ∧ ContDiffAt ℝ j s t := ⟨k, rfl, (hs.of_le (by exact_mod_cast le_top)).contDiffAt⟩
  exact ⟨h, fun _ => ⟨h, ⟨k, by simp⟩, Or.inr (Nat.cast_nonneg k)⟩⟩, by
  unfold claim6; rintro a E _ _ F _ _ f _ x y _ ⟨k, rfl⟩ u rfl
  have h : ∀ j : ℕ, j = k → iteratedFDeriv ℝ j f x (fun _ => a • y) = a ^ k • iteratedFDeriv ℝ j f x (fun _ => y) := by
    intro j hj; subst hj
    simpa using (iteratedFDeriv ℝ j f x).map_smul_univ (fun _ => a) (fun _ => y)
  have e : Leanify.Prelude.zpow a k = a ^ k := by simp [Leanify.Prelude.zpow]
  rw [e]; exact h _ (Nat.floor_natCast k)⟩

end GapUnblockJB37.Proofs
