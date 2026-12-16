import GapDeviceJE20.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapDeviceJE20.Proofs
open GapDeviceJE20 Leanify.Types CategoryTheory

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

/- preidem -/
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; rintro C _ _ r F G X Y rfl rfl ⟨h, rfl⟩; have := h.isIso_whiskerLeft_r_ι; exact (inferInstance : IsIso ((Functor.whiskerLeft r.r r.ι).app X))⟩
/- preradical -/
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; rintro C _ _ r F G X Y rfl rfl ⟨h, rfl⟩; exact ((Abelian.Preradical.isRadical_iff_isZero _ r).1 h).obj X⟩
/- preradmono -/
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; rintro C _ _ r F G X Y rfl rfl ⟨h, rfl⟩; exact (r.shortExact_shortComplexObj _).isIso_g_iff.2 (((Abelian.Preradical.isRadical_iff_isZero _ r).1 h).obj X)⟩
/- modmap -/
theorem proof3 : obligation3 := ⟨by unfold meaningful3; je_m, by
  unfold claim3; intro C _ _ _ _ X hX Y hY f hf; refine Eq.mpr (congrArg (fun g => HomotopicalAlgebra.WeakEquivalence g) (dite_eq_left ⟨hX, hY⟩)) ?_; have := hX; have := hY; have : HomotopicalAlgebra.WeakEquivalence f := hf
  have : HomotopicalAlgebra.WeakEquivalence (HomotopicalAlgebra.CofibrantObject.homMk f) := (HomotopicalAlgebra.CofibrantObject.weakEquivalence_homMk_iff f).2 this
  have : HomotopicalAlgebra.WeakEquivalence (HomotopicalAlgebra.CofibrantObject.bifibrantResolutionMap (X₁ := ⟨X, hX⟩) (X₂ := ⟨Y, hY⟩) (HomotopicalAlgebra.CofibrantObject.homMk f)).hom := (HomotopicalAlgebra.BifibrantObject.weakEquivalence_homMk_iff _).1 (inferInstance : HomotopicalAlgebra.WeakEquivalence (HomotopicalAlgebra.CofibrantObject.bifibrantResolutionMap (X₁ := ⟨X, hX⟩) (X₂ := ⟨Y, hY⟩) (HomotopicalAlgebra.CofibrantObject.homMk f)))
  infer_instance⟩

end GapDeviceJE20.Proofs
