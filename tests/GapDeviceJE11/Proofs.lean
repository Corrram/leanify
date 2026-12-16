import GapDeviceJE11.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapDeviceJE11.Proofs
open GapDeviceJE11 Leanify.Types CategoryTheory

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

/- precolonepi -/
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro C _ _ r s X; infer_instance⟩
/- pretocolon -/
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro C _ _ r s; infer_instance⟩
/- preses -/
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro C _ _ r X Y Z i q; rintro ⟨h1, h2⟩; cases h1; cases h2; exact ⟨_, r.shortExact_shortComplexObj X⟩⟩
/- precolon -/
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro C _ _ r s t P Q R X u v q w; rintro rfl h1 h2 h3 h4; cases h3; cases h1; cases h2; cases h4; exact Abelian.Preradical.colon_ι_app_π_app _ _ _⟩
/- prezero -/
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; rintro C _ _ r F G X ⟨rfl, h, rfl⟩
  have : IsIso (r.π.app X) := (r.shortExact_shortComplexObj X).isIso_g_iff.2 h
  exact ⟨(asIso (r.π.app X)).symm⟩⟩

end GapDeviceJE11.Proofs
