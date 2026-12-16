import GapDeviceJE6.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapDeviceJE6.Proofs
open GapDeviceJE6 Leanify.Types CategoryTheory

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

/- tplus -/
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro n hn C _ _ _ _ t X h; exact ⟨⌊n⌋, h⟩⟩
/- tminus -/
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro C _ _ _ _ t X h; exact ⟨0, ((t.mem_heart_iff X).1 h).1⟩⟩
/- theart -/
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro C _ _ _ _ t X h; rw [Int.floor_zero]; exact ((t.mem_heart_iff X).1 h).2⟩
/- ttrunc -/
theorem proof3 : obligation3 := ⟨by unfold meaningful3; je_m, by
  unfold claim3; intro n hn C _ _ _ _ t X; infer_instance⟩
/- ttruncgt -/
theorem proof4 : obligation4 := ⟨by unfold meaningful4; je_m, by
  unfold claim4; intro n hn C _ _ _ _ t X; rw [Int.floor_add_one]; infer_instance⟩
/- ttrunciso -/
theorem proof5 : obligation5 := ⟨by unfold meaningful5; je_m, by
  unfold claim5; intro n hn C _ _ _ _ t X h; exact (t.isLE_iff_isIso_truncLEι_app _ X).1 h⟩
/- ttruncproj -/
theorem proof6 : obligation6 := ⟨by unfold meaningful6; je_m, by
  unfold claim6; intro n hn C _ _ _ _ t X h; rw [Int.floor_add_one] at h; exact (t.isGE_iff_isIso_truncGTπ_app _ _ rfl X).1 h⟩
/- ttriangle -/
theorem proof7 : obligation7 := ⟨by unfold meaningful7; je_m, by
  unfold claim7; intro n hn C _ _ _ _ t X; exact t.triangleLEGT_distinguished _ X⟩
/- ttruncgelt -/
theorem proof8 : obligation8 := ⟨by unfold meaningful8; je_m, by
  unfold claim8; intro m hm n hn C _ _ _ _ t X; infer_instance⟩
/- tzero -/
theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9; rintro m ⟨a, rfl⟩ n ⟨b, rfl⟩ C _ _ _ _ t X Y f ⟨h, hX, hY⟩
  simp only [Int.floor_intCast] at hX hY
  exact t.zero_of_isLE_of_isGE f a b (by exact_mod_cast h) hX hY⟩
/- tcompare -/
theorem proof10 : obligation10 := ⟨by unfold meaningful10; intro x hx y hy C _ _ _ _ s t a b p q; refine ⟨fun h => ⟨⟨h, hy, hx⟩, fun _ => hy⟩, fun _ => hx⟩, by
  unfold claim10; intro m hm n hn C _ _ _ _ t A B X a b; rintro ⟨h, h1, h2⟩
  rw [dite_eq_left (Int.floor_le_floor h)] at h1
  cases h1; cases h2
  exact congrArg (fun u => (⟨_, _, u⟩ : ArrowsOf C)) (t.natTransTruncLEOfLE_ι_app _ _ (Int.floor_le_floor h) X).symm⟩

end GapDeviceJE6.Proofs
