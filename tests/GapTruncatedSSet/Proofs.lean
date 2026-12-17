import GapTruncatedSSet.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapTruncatedSSet.Proofs
open GapTruncatedSSet Leanify.Types CategoryTheory

theorem natural_index {x : ℝ} (h : Leanify.Prelude.isInt x ∧ 0 ≤ x) : Leanify.Prelude.isNat x := by
  obtain ⟨⟨k, rfl⟩, h0⟩ := h
  exact ⟨k.toNat, by exact_mod_cast Int.toNat_of_nonneg (by exact_mod_cast h0)⟩

theorem sk_iso (T : JFHTruncatedOf) (X : LZSSetOf) (n : ℝ) (h : JFHLevelOf n T ∧ X = JFHExtskOf T) : JFHTruncIsoOf T (JFHTruncateOf X n) := by
  obtain ⟨hn, rfl⟩ := h
  change (T.1 : ℝ) = n at hn
  subst n
  unfold JFHTruncateOf
  rw [Nat.floor_natCast]
  exact ⟨rfl, ⟨(asIso ((SSet.skAdj T.1).unit.app T.2)).symm⟩⟩

theorem cosk_iso (T : JFHTruncatedOf) (X : LZSSetOf) (n : ℝ) (h : JFHLevelOf n T ∧ X = JFHExtcoskOf T) : JFHTruncIsoOf T (JFHTruncateOf X n) := by
  obtain ⟨hn, rfl⟩ := h
  change (T.1 : ℝ) = n at hn
  subst n
  unfold JFHTruncateOf
  rw [Nat.floor_natCast]
  exact ⟨rfl, ⟨asIso ((SSet.coskAdj T.1).counit.app T.2)⟩⟩
theorem proof0 : obligation0 := ⟨by unfold meaningful0; intros; first | assumption | exact natural_index (by assumption), by
  unfold claim0
  intros
  apply sk_iso
  assumption⟩

theorem proof1 : obligation1 := ⟨by unfold meaningful1; intros; first | assumption | exact natural_index (by assumption), by
  unfold claim1
  intros
  apply cosk_iso
  assumption⟩

end GapTruncatedSSet.Proofs
