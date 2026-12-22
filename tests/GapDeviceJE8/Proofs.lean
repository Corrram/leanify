import GapDeviceJE8.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapDeviceJE8.Proofs
open GapDeviceJE8 Leanify.Types CategoryTheory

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

/- derfun -/
theorem proof0 : obligation0 := ⟨by unfold meaningful0; intro x hx C _ _ D _ _ F t a b h; exact ⟨⟨hx, fun _ => hx⟩, fun _ => h⟩, by
  unfold claim0; rintro n hn C _ _ D _ _ F A X Y h ⟨rfl, rfl⟩
  let := HasDerivedCategory.standard C; let := HasDerivedCategory.standard D
  have := h.1; have := h.2.1; have := h.2.2
  rw [dite_eq_left h]; exact ⟨(F.mapDerivedCategorySingleFunctor ⌊n⌋).app A⟩⟩
/- derfactor -/
theorem proof1 : obligation1 := ⟨by unfold meaningful1; intro C _ _ D _ _ F hF K L X Y h; have := h.1; exact ⟨inferInstance, fun _ => h⟩, by
  unfold claim1; rintro C _ _ D _ _ F hF K L X Y h ⟨rfl, rfl, rfl⟩
  let := HasDerivedCategory.standard C; let := HasDerivedCategory.standard D
  have := h.1; have := h.2.1; have := h.2.2
  have e : HCCochainMapOf K F = (F.mapHomologicalComplex _).obj K := by unfold HCCochainMapOf; rw [dite_eq_left (inferInstance : F.PreservesZeroMorphisms)]
  rw [dite_eq_left h, e]; exact ⟨F.mapDerivedCategoryFactors.app K⟩⟩
/- pluscomplex -/
theorem proof2 : obligation2 := ⟨by unfold meaningful2; intro C _ _ D _ _ F hF K h; have := hF; infer_instance, by
  unfold claim2; rintro C _ _ D _ _ F hF K ⟨a, h⟩
  have := hF; have := h
  have e : HCCochainMapOf K F = (F.mapHomologicalComplex _).obj K := by unfold HCCochainMapOf; rw [dite_eq_left (inferInstance : F.PreservesZeroMorphisms)]
  rw [e]; exact ⟨a, (inferInstance : CochainComplex.IsStrictlyGE ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) a)⟩⟩

end GapDeviceJE8.Proofs
