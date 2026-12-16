import GapDeviceJE14.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapDeviceJE14.Proofs
open GapDeviceJE14 Leanify.Types CategoryTheory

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

/- trifunctor -/
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro C _ _ _ _ D _ _ _ _ F T hT; exact F.functor.map_distinguished T hT⟩
/- trifunobj -/
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; rintro C _ _ _ _ D _ _ _ _ F T S G X ⟨rfl, rfl, rfl⟩; rfl⟩
/- trspectri -/
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro I _ C _ _ _ _ E i j k f g; exact E.triangle_distinguished f g⟩
/- trspecmor -/
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intros; rfl⟩

end GapDeviceJE14.Proofs
