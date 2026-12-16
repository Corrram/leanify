import GapDeviceJE17.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapDeviceJE17.Proofs
open GapDeviceJE17 Leanify.Types CategoryTheory

theorem je_nat {x : ℝ} (h : Leanify.Prelude.isInt x ∧ 0 ≤ x) : Leanify.Prelude.isNat x := by
  obtain ⟨⟨k, rfl⟩, h0⟩ := h
  exact ⟨k.toNat, by exact_mod_cast Int.toNat_of_nonneg (by exact_mod_cast h0)⟩
theorem je_floor_succ {m n : ℝ} (h : n = m + 1) : ⌊m⌋ + 1 = ⌊n⌋ := by rw [h, Int.floor_add_one]
theorem je_int_add {x y : ℝ} (h : Leanify.Prelude.isInt x) (k : Leanify.Prelude.isInt y) : Leanify.Prelude.isInt (x + y) := by
  obtain ⟨a, rfl⟩ := h; obtain ⟨b, rfl⟩ := k; exact ⟨a + b, by push_cast; ring⟩
theorem je_int_succ {x : ℝ} (h : Leanify.Prelude.isInt x) : Leanify.Prelude.isInt (x + 1) := je_int_add h ⟨1, by simp⟩
theorem je_int_pred {x : ℝ} (h : Leanify.Prelude.isInt x) : Leanify.Prelude.isInt (x - 1) := by
  obtain ⟨a, rfl⟩ := h; exact ⟨a - 1, by push_cast; ring⟩
theorem je_nat_succ {x : ℝ} (h : Leanify.Prelude.isInt x ∧ 0 ≤ x) : Leanify.Prelude.isNat (x + 1) :=
  je_nat ⟨je_int_succ h.1, by linarith [h.2]⟩
macro "je_m" : tactic => `(tactic| (
  intros
  repeat' first | refine And.intro ?_ ?_ | intro _
  all_goals first
    | assumption
    | exact je_nat (by assumption)
    | exact je_nat (And.left (by assumption))
    | exact And.left (by assumption)
    | exact And.right (by assumption)
    | exact je_int_succ (by assumption)
    | exact je_int_pred (by assumption)
    | exact je_int_add (by assumption) (by assumption)
    | exact je_nat_succ (by assumption)
    | exact ⟨0, Nat.cast_zero⟩
    | exact ⟨1, Nat.cast_one⟩
    | (simp_all; done)
    | linarith
    | infer_instance))

/- truncge -/
theorem proof0 : obligation0 := ⟨by unfold meaningful0; je_m, by
  unfold claim0; intro n hn C _ _ _ _ t X ; infer_instance⟩
/- trunclt -/
theorem proof1 : obligation1 := ⟨by unfold meaningful1; je_m, by
  unfold claim1; intro n hn C _ _ _ _ t X ; rw [Int.floor_add_one]; exact t.isLE_of_iso ((t.truncLEIsoTruncLT _ _ rfl).app X) _⟩
/- truncgtge -/
theorem proof2 : obligation2 := ⟨by unfold meaningful2; je_m, by
  unfold claim2; intro n hn C _ _ _ _ t X Y; rintro rfl; rw [Int.floor_add_one]; exact ⟨((t.truncGTIsoTruncGE _ _ rfl).app X).symm⟩⟩
/- trunclelt -/
theorem proof3 : obligation3 := ⟨by unfold meaningful3; je_m, by
  unfold claim3; intro n hn C _ _ _ _ t X Y; rintro rfl; rw [Int.floor_add_one]; exact ⟨((t.truncLEIsoTruncLT _ _ rfl).app X).symm⟩⟩
/- truncgezero -/
theorem proof4 : obligation4 := ⟨by unfold meaningful4; je_m, by
  unfold claim4; intro n hn C _ _ _ _ t X h; rw [Int.floor_add_one]; have := h; exact t.isZero_truncGE_obj_of_isLE _ _ rfl X⟩
/- truncgele -/
theorem proof5 : obligation5 := ⟨by unfold meaningful5; je_m, by
  unfold claim5; intro m hm n hn C _ _ _ _ t X Y Z; rintro ⟨rfl, rfl⟩; exact ⟨Iso.refl _⟩⟩
/- tbounded -/
theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intro C _ _ _ _ t X ; rfl⟩
/- trunclege -/
theorem proof7 : obligation7 := ⟨by unfold meaningful7; je_m, by
  unfold claim7; intro m hm n hn C _ _ _ _ t X Y Z; rintro ⟨rfl, rfl⟩; exact ⟨(t.truncGELEIsoLEGE _ _).app X⟩⟩
/- trunctritwo -/
theorem proof8 : obligation8 := ⟨by unfold meaningful8; je_m, by
  unfold claim8; intro m hm n hn C _ _ _ _ t X h; rw [dite_eq_left (Int.floor_le_floor h)]; exact t.triangleLTLTGELT_distinguished _ _ _ X⟩

end GapDeviceJE17.Proofs
