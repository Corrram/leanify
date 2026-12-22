import GapDeviceJE23.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapDeviceJE23.Proofs
open GapDeviceJE23 Leanify.Types CategoryTheory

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

/- cechobject -/
theorem proof0 : obligation0 := ⟨by unfold meaningful0; je_m, by
  unfold claim0; intro C _ _ A S; rintro rfl; rw [Nat.floor_zero]; have : Unique (Fin (0 + 1)) := inferInstanceAs (Unique (Fin 1))
  exact ⟨Limits.productUniqueIso (β := Fin (0 + 1)) fun _ => A⟩⟩
/- altmap -/
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro C _ _ X Y K f hf; have : Mono (C := SimplicialObject C) f := hf
  have h : ∀ n, Mono (NatTrans.app f n) := fun n => inferInstance
  have : ∀ n, Mono ((AlgebraicTopology.AlternatingFaceMapComplex.map f).f n) := fun n => h _
  exact HomologicalComplex.mono_of_mono_f _ this⟩
/- mooremap -/
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro C _ _ X Y K f hf; have : Mono (C := SimplicialObject C) f := hf
  have h : ∀ n, Mono (NatTrans.app f n) := fun n => inferInstance
  have h2 : ∀ n, Mono (((AlgebraicTopology.alternatingFaceMapComplex C).map f).f n) := fun n => h _
  have : Mono ((AlgebraicTopology.alternatingFaceMapComplex C).map f) := HomologicalComplex.mono_of_mono_f _ h2
  have e := (AlgebraicTopology.inclusionOfMooreComplex C).naturality f
  have : Mono (AlgebraicTopology.inclusionOfMooreComplexMap X) := (AlgebraicTopology.DoldKan.splitMonoInclusionOfMooreComplexMap X).mono
  have k : Mono ((AlgebraicTopology.normalizedMooreComplex C).map f ≫ AlgebraicTopology.inclusionOfMooreComplexMap Y) := by
    change Mono ((AlgebraicTopology.normalizedMooreComplex C).map f ≫ (AlgebraicTopology.inclusionOfMooreComplex C).app Y); rw [e]; exact mono_comp (AlgebraicTopology.inclusionOfMooreComplexMap X) _
  exact mono_of_mono _ (AlgebraicTopology.inclusionOfMooreComplexMap Y)⟩
/- moorehtp -/
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro C _ _ X Y K f; exact ⟨AlgebraicTopology.DoldKan.homotopyEquivNormalizedMooreComplexAlternatingFaceMapComplex, rfl⟩⟩

end GapDeviceJE23.Proofs
