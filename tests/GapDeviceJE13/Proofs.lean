import GapDeviceJE13.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapDeviceJE13.Proofs
open GapDeviceJE13 Leanify.Types CategoryTheory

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

/- modhtp -/
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro C _ _ _ _ X hX Y hY f g h; have := hX; have := hY; exact HomotopicalAlgebra.leftHomotopyRel_iff_rightHomotopyRel⟩
/- modltrans -/
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro C _ _ _ _ X hX Y hY f g h; have := hX; have := hY; exact fun ⟨a, b⟩ => a.trans b⟩
/- modrtrans -/
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro C _ _ _ _ X hX Y hY f g h; have := hX; have := hY; exact fun ⟨a, b⟩ => a.trans b⟩
/- modres -/
theorem proof3 : obligation3 := ⟨by unfold meaningful3; je_m, by
  unfold claim3; intro C _ _ _ _ X hX; rw [dite_eq_left hX]; exact (HomotopicalAlgebra.CofibrantObject.bifibrantResolutionObj ⟨X, hX⟩).2.2⟩
/- modresc -/
theorem proof4 : obligation4 := ⟨by unfold meaningful4; je_m, by
  unfold claim4; intro C _ _ _ _ X hX; rw [dite_eq_left hX]; exact (HomotopicalAlgebra.CofibrantObject.bifibrantResolutionObj ⟨X, hX⟩).2.1⟩
/- modincl -/
theorem proof5 : obligation5 := ⟨by unfold meaningful5; je_m, by
  unfold claim5; intro C _ _ _ _ X hX; rw [dite_eq_left hX]; infer_instance⟩
/- modwe -/
theorem proof6 : obligation6 := ⟨by unfold meaningful6; je_m, by
  unfold claim6; intro C _ _ _ _ X hX; rw [dite_eq_left hX]; infer_instance⟩

end GapDeviceJE13.Proofs
