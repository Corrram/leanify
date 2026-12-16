import GapDeviceJE15.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapDeviceJE15.Proofs
open GapDeviceJE15 Leanify.Types CategoryTheory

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

/- homdelta -/
theorem proof0 : obligation0 := ⟨by unfold meaningful0; je_m, by
  unfold claim0; intro n hn C _ _ _ _ D _ _ F hF T hT X Y; rintro ⟨rfl, ⟨e⟩, h⟩
  have : F.IsHomological := hF; let := Functor.ShiftSequence.tautological F ℤ
  replace h := h.of_iso (F.mapIso e)
  exact (F.homologySequence_exact₃ T hT ⌊n⌋ _ rfl).mono_g (h.eq_of_src _ _)⟩
/- homdeltaepi -/
theorem proof1 : obligation1 := ⟨by unfold meaningful1; je_m, by
  unfold claim1; intro n hn C _ _ _ _ D _ _ F hF T hT X Y; rintro ⟨rfl, ⟨e⟩, h⟩
  have : F.IsHomological := hF; let := Functor.ShiftSequence.tautological F ℤ
  replace h := h.of_iso (F.mapIso e); rw [Int.floor_add_one] at h
  exact (F.homologySequence_exact₁ T hT ⌊n⌋ _ rfl).epi_f (h.eq_of_tgt _ _)⟩
/- homdeltazero -/
theorem proof2 : obligation2 := ⟨by unfold meaningful2; je_m, by
  unfold claim2; intro n hn C _ _ _ _ D _ _ F hF T hT h
  have : F.IsHomological := hF; let := Functor.ShiftSequence.tautological F ℤ
  have : IsSplitMono T.mor₁ := h
  exact (F.homologySequence_mono_shift_map_mor₁_iff T hT ⌊n⌋ _ rfl).1 inferInstance⟩
/- homspectral -/
theorem proof3 : obligation3 := ⟨by unfold meaningful3; je_m, by
  unfold claim3; intro n hn D _ _ I _ C _ _ _ _ F hF E S i j f X Y; rintro ⟨rfl, rfl, ⟨e⟩⟩
  rw [dite_eq_left hF]; exact ⟨F.mapIso e⟩⟩
/- trispectral -/
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro C _ _ _ _ D _ _ _ _ F G I _ E S i j f X; rintro ⟨rfl, rfl, rfl⟩; rfl⟩

end GapDeviceJE15.Proofs
