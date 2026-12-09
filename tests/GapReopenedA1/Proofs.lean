import GapReopenedA1.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapReopenedA1.Proofs
open GapReopenedA1 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intros; exact smul_add _ _ _⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intros; exact smul_mul' _ _ _⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intros; exact mul_le_mul_right (by assumption) _⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intros; exact mul_le_mul_left (by assumption) _⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intros; exact tsub_le_self⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intros; exact sdiv_self _⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intros; subst_vars; exact sdiv_smul _ _⟩
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intro _ _ _ _ x s h; exact (h x).mpr (AddAction.mem_orbit_self x)⟩

theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; intros; assumption⟩
theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9; intros; assumption⟩

theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10; intros; rfl⟩
theorem proof11 : obligation11 := ⟨True.intro, by
  unfold claim11; intros; exact BooleanRing.mul_self _⟩

theorem proof12 : obligation12 := ⟨True.intro, by
  unfold claim12; intros; exact BooleanRing.add_self _⟩
theorem proof13 : obligation13 := ⟨True.intro, by
  unfold claim13; intros; rw [show (2:ℕ) = 1 + 1 from rfl, npow_add, npow_one]⟩

end GapReopenedA1.Proofs
