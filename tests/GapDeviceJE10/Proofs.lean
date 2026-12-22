import GapDeviceJE10.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapDeviceJE10.Proofs
open GapDeviceJE10 Leanify.Types CategoryTheory

theorem je_nat {x : ℝ} (h : Leanify.Prelude.isInt x ∧ 0 ≤ x) : Leanify.Prelude.isNat x := by
  obtain ⟨⟨k, rfl⟩, h0⟩ := h
  exact ⟨k.toNat, by exact_mod_cast Int.toNat_of_nonneg (by exact_mod_cast h0)⟩
theorem je_floor_succ {m n : ℝ} (h : n = m + 1) : ⌊m⌋ + 1 = ⌊n⌋ := by rw [h, Int.floor_add_one]
macro "je_m" : tactic => `(tactic| (
  intros
  repeat' first | refine And.intro ?_ ?_ | intro _
  all_goals first
    | assumption
    | exact je_nat (by assumption)
    | exact je_nat (And.left (by assumption))
    | exact And.left (by assumption)
    | exact And.right (by assumption)
    | exact ⟨0, by simp⟩
    | (simp_all; done)
    | linarith
    | infer_instance))

theorem je_iota {I C : Type} [CategoryTheory.Category.{0} I] [CategoryTheory.Category.{0} C] [CategoryTheory.Abelian C]
    (E : CategoryTheory.Abelian.SpectralObject C I) {i j k l : I} (f : i ⟶ j) (g : j ⟶ k) (h : k ⟶ l) (b c : ℤ) (e : b + 1 = c) :
    ∃ w : E.ιE f g h (b - 1) b (b + 1) (by omega) rfl ≫ E.δFromOpcycles f g h b c e = 0,
      (ShortComplex.mk (E.ιE f g h (b - 1) b (b + 1) (by omega) rfl) (E.δFromOpcycles f g h b c e) w).Exact := by
  subst e; exact ⟨_, E.kernelSequenceOpcyclesE_exact f g h (b - 1) b (b + 1) (by omega) rfl⟩

/- specpi -/
theorem proof0 : obligation0 := ⟨by unfold meaningful0; je_m, by
  unfold claim0; intro m hm n hn I _ C _ _ E i j k l f g h X Y Z u v h1 h2; rw [dite_eq_left (je_floor_succ hn.2)] at h1; cases h1; cases h2
  have e := je_floor_succ hn.2; obtain h0 : ⌊n⌋ - 1 = ⌊m⌋ := by omega
  have key := E.cokernelSequenceCyclesE_exact f g h (⌊n⌋ - 1) ⌊n⌋ (⌊n⌋ + 1) (by omega) rfl
  generalize_proofs at *; revert key; generalize ⌊n⌋ - 1 = q at *; subst h0; exact fun key => ⟨_, key⟩⟩
/- speciota -/
theorem proof1 : obligation1 := ⟨by unfold meaningful1; je_m, by
  unfold claim1; intro m hm n hn I _ C _ _ E i j k l f g h X Y Z u v h1 h2; rw [dite_eq_left (je_floor_succ hn.2)] at h2; cases h1; cases h2
  exact je_iota E f g h _ _ (je_floor_succ hn.2)⟩
/- specpsi -/
theorem proof2 : obligation2 := ⟨by unfold meaningful2; je_m, by
  unfold claim2; intro m hm n hn I _ C _ _ E i j k l f g h hz; rw [dite_eq_left (je_floor_succ hn.2)]; exact (E.isZero_opcycles f g _ hz).eq_of_tgt _ _⟩
/- specd -/
theorem proof3 : obligation3 := ⟨by unfold meaningful3; je_m, by
  unfold claim3; intro m hm n hn I _ C _ _ E i j k l p q f g h u v hz; exact hz.eq_of_tgt _ _⟩
/- specpage -/
theorem proof4 : obligation4 := ⟨by unfold meaningful4; je_m, by
  unfold claim4; intro n hn I _ C _ _ E i j f A; rintro rfl; exact ⟨E.EIsoH f _ _ _ _ _⟩⟩
/- speccycid -/
theorem proof5 : obligation5 := ⟨by unfold meaningful5; je_m, by
  unfold claim5; intro n hn I _ C _ _ E i j f A; rintro rfl; exact ⟨E.cyclesIsoH f ⌊n⌋ (⌊n⌋ + 1) rfl⟩⟩

end GapDeviceJE10.Proofs
