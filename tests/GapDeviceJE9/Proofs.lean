import GapDeviceJE9.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapDeviceJE9.Proofs
open GapDeviceJE9 Leanify.Types CategoryTheory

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

/- speciso -/
theorem proof0 : obligation0 := ⟨by unfold meaningful0; je_m, by
  unfold claim0; intro n hn I _ C _ _ E i j k l f g h hf; have := hf; exact E.isZero_H_map_mk₁_of_isIso _ f⟩
/- specto -/
theorem proof1 : obligation1 := ⟨by unfold meaningful1; je_m, by
  unfold claim1; intro n hn I _ C _ _ E i j k l f g h; infer_instance⟩
/- specfrom -/
theorem proof2 : obligation2 := ⟨by unfold meaningful2; je_m, by
  unfold claim2; intro n hn I _ C _ _ E i j k l f g h; infer_instance⟩
/- speczero -/
theorem proof3 : obligation3 := ⟨by unfold meaningful3; je_m, by
  unfold claim3; intro n hn I _ C _ _ E i j k l f g h hz; exact E.isZero_E_of_isZero_H f g h _ _ _ hz (by omega) rfl⟩
/- speccyczero -/
theorem proof4 : obligation4 := ⟨by unfold meaningful4; je_m, by
  unfold claim4; intro n hn I _ C _ _ E i j k l f g h hz; exact E.isZero_cycles f g _ hz⟩
/- specopczero -/
theorem proof5 : obligation5 := ⟨by unfold meaningful5; je_m, by
  unfold claim5; intro n hn I _ C _ _ E i j k l f g h hz; exact E.isZero_opcycles f g _ hz⟩
/- speccycles -/
theorem proof6 : obligation6 := ⟨by unfold meaningful6; je_m, by
  unfold claim6; intro m hm n hn I _ C _ _ E i j k l f g h X Y Z u v; rintro ⟨h1, h2⟩; rw [dite_eq_left (je_floor_succ hn.2)] at h2; cases h1; cases h2
  exact ⟨_, E.kernelSequenceCycles_exact f g _ _ (je_floor_succ hn.2)⟩⟩
/- specopcycles -/
theorem proof7 : obligation7 := ⟨by unfold meaningful7; je_m, by
  unfold claim7; intro m hm n hn I _ C _ _ E i j k l f g h X Y Z u v; rintro ⟨h1, h2⟩; rw [dite_eq_left (je_floor_succ hn.2)] at h1; cases h1; cases h2
  exact ⟨_, E.cokernelSequenceOpcycles_exact f g _ _ (je_floor_succ hn.2)⟩⟩

end GapDeviceJE9.Proofs
