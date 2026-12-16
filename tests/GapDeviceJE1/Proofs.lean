import GapDeviceJE1.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapDeviceJE1.Proofs
open GapDeviceJE1 Leanify.Types CategoryTheory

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

theorem je_sd {C : Type} [CategoryTheory.Category.{0} C] (X : SimplicialObject C) {N I : ℕ} (h : I ≤ N) :
    X.σ (Fin.ofNat (N + 1) I) ≫ X.δ (Fin.ofNat (N + 2) I) = 𝟙 _ :=
  X.δ_comp_σ_self' (by ext; simp [Fin.ofNat, Nat.mod_eq_of_lt (show I < N + 1 by omega), Nat.mod_eq_of_lt (show I < N + 2 by omega)])
theorem je_csd {C : Type} [CategoryTheory.Category.{0} C] (X : CosimplicialObject C) {N I : ℕ} (h : I ≤ N) :
    X.δ (Fin.ofNat (N + 2) I) ≫ X.σ (Fin.ofNat (N + 1) I) = 𝟙 _ :=
  X.δ_comp_σ_self' (by ext; simp [Fin.ofNat, Nat.mod_eq_of_lt (show I < N + 1 by omega), Nat.mod_eq_of_lt (show I < N + 2 by omega)])

/- simpobj -/
theorem proof0 : obligation0 := ⟨by unfold meaningful0; je_m, by
  unfold claim0; intros; rfl⟩
/- faceepi -/
theorem proof1 : obligation1 := ⟨by unfold meaningful1; je_m, by
  unfold claim1; intro n hn i hi C _ X Y A B f; rintro ⟨h, e⟩; cases e; have : Epi (X.σ (Fin.ofNat (⌊n⌋₊ + 1) ⌊i⌋₊) ≫ X.δ (Fin.ofNat (⌊n⌋₊ + 2) ⌊i⌋₊)) := by rw [je_sd X (Nat.floor_le_floor h)]; infer_instance
  exact epi_of_epi (X.σ (Fin.ofNat (⌊n⌋₊ + 1) ⌊i⌋₊)) _⟩
/- degmono -/
theorem proof2 : obligation2 := ⟨by unfold meaningful2; je_m, by
  unfold claim2; intro n hn i hi C _ X Y A B f; rintro ⟨h, e⟩; cases e; have : Mono (X.σ (Fin.ofNat (⌊n⌋₊ + 1) ⌊i⌋₊) ≫ X.δ (Fin.ofNat (⌊n⌋₊ + 2) ⌊i⌋₊)) := by rw [je_sd X (Nat.floor_le_floor h)]; infer_instance
  exact mono_of_mono _ (X.δ (Fin.ofNat (⌊n⌋₊ + 2) ⌊i⌋₊))⟩
/- simpopp -/
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro n hn i hi C _ X Y A B f; rintro rfl; exact ⟨SimplicialObject.opFunctorCompOpFunctorIso.app X⟩⟩
/- simpimage -/
theorem proof4 : obligation4 := ⟨by unfold meaningful4; je_m, by
  unfold claim4; intro n hn C _ D _ F X Y; rintro rfl; rfl⟩
/- facedeg -/
theorem proof5 : obligation5 := ⟨by unfold meaningful5; je_m, by
  unfold claim5; intro n hn i hi C _ X A B s d; rintro ⟨h, e1, e2⟩; cases e1; cases e2; exact je_sd X (Nat.floor_le_floor h)⟩
/- cosimpobj -/
theorem proof6 : obligation6 := ⟨by unfold meaningful6; je_m, by
  unfold claim6; intros; rfl⟩
/- cofacemono -/
theorem proof7 : obligation7 := ⟨by unfold meaningful7; je_m, by
  unfold claim7; intro n hn i hi C _ X A B f; rintro ⟨h, e⟩; cases e; have : Mono (X.δ (Fin.ofNat (⌊n⌋₊ + 2) ⌊i⌋₊) ≫ X.σ (Fin.ofNat (⌊n⌋₊ + 1) ⌊i⌋₊)) := by rw [je_csd X (Nat.floor_le_floor h)]; infer_instance
  exact mono_of_mono _ (X.σ (Fin.ofNat (⌊n⌋₊ + 1) ⌊i⌋₊))⟩
/- codegepi -/
theorem proof8 : obligation8 := ⟨by unfold meaningful8; je_m, by
  unfold claim8; intro n hn i hi C _ X A B f; rintro ⟨h, e⟩; cases e; have : Epi (X.δ (Fin.ofNat (⌊n⌋₊ + 2) ⌊i⌋₊) ≫ X.σ (Fin.ofNat (⌊n⌋₊ + 1) ⌊i⌋₊)) := by rw [je_csd X (Nat.floor_le_floor h)]; infer_instance
  exact epi_of_epi (X.δ (Fin.ofNat (⌊n⌋₊ + 2) ⌊i⌋₊)) _⟩
/- constcoface -/
theorem proof9 : obligation9 := ⟨by unfold meaningful9; je_m, by
  unfold claim9; intro n hn i hi C _ X A B f; rintro ⟨h, rfl, e⟩
  have e' : (⟨A, A, 𝟙 A⟩ : ArrowsOf C) = ⟨A, B, f⟩ := e
  cases e'; infer_instance⟩
/- constface -/
theorem proof10 : obligation10 := ⟨by unfold meaningful10; je_m, by
  unfold claim10; intro n hn i hi C _ X A B f; rintro ⟨h, rfl, e⟩
  have e' : (⟨A, A, 𝟙 A⟩ : ArrowsOf C) = ⟨A, B, f⟩ := e
  cases e'; infer_instance⟩

end GapDeviceJE1.Proofs
