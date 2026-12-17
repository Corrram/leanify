import GapUnblockJA72.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJA72.Proofs
open GapUnblockJA72 Leanify.Types

/-- A property of characters that one character with the values of `f` has holds for the character of the definitions. -/
theorem chosen {f : ℝ → ℂ} {N : ℝ} (h : JADirichletCharacterOf f N) {m : ℕ} [NeZero m] (ψ : DirichletCharacter ℂ m) (hm : (m : ℝ) = N)
    (hψ : ∀ n : ℤ, f n = ψ n) (P : ∀ k : ℕ, DirichletCharacter ℂ k → Prop) (hp : P m ψ) : P h.choose h.choose_spec.choose_spec.choose := by
  have key : ∀ (k : ℕ) (φ : DirichletCharacter ℂ k), (k : ℝ) = N → (∀ n : ℤ, f n = φ n) → P k φ := by
    intro k φ hk hφ
    obtain rfl : k = m := by exact_mod_cast hk.trans hm.symm
    have e : φ = ψ := MulChar.ext' fun a => by
      obtain ⟨z, rfl⟩ := ZMod.intCast_surjective a; rw [← hφ, ← hψ]
    rw [e]; exact hp
  exact key _ _ h.choose_spec.choose_spec.choose_spec.1 h.choose_spec.choose_spec.choose_spec.2
theorem conductor_eq {f : ℝ → ℂ} {N : ℝ} {m : ℕ} [i : NeZero m] (ψ : DirichletCharacter ℂ m) (hm : (m : ℝ) = N) (hψ : ∀ n : ℤ, f n = ψ n) :
    JADirichletConductorOf f N = ψ.conductor := by
  have h : JADirichletCharacterOf f N := ⟨m, i, ψ, hm, hψ⟩
  exact (dite_eq_left h).trans (chosen h ψ hm hψ (fun _ φ => (φ.conductor : ℝ) = ψ.conductor) rfl)

theorem proof0 : obligation0 := ⟨by
  unfold meaningful0; rintro N - χ ⟨h, -⟩; exact h, by
  unfold claim0; rintro N - χ ⟨h, hp⟩
  refine (dite_eq_left h).trans ?_
  rw [(DirichletCharacter.isPrimitive_def _).1 hp]; exact h.choose_spec.choose_spec.choose_spec.1⟩
theorem proof1 : obligation1 := ⟨by
  unfold meaningful1; intro N _ χ h _ _; exact h, by
  unfold claim1; rintro N - χ h ψ hψ _ ⟨a, rfl⟩ ha
  have hv := h.choose_spec.choose_spec.choose_spec.2 a
  rw [hψ a, congrFun (dite_eq_left h) _, hv]; simp only [Int.floor_intCast]
  refine DirichletCharacter.primitiveCharacter_apply_of_isCoprime _ ?_
  have hu : IsUnit (a : ZMod h.choose) := by by_contra hu; exact ha (hv.trans ((MulChar.map_nonunit _ hu).trans (by simp)))
  exact ((ZMod.coe_int_isUnit_iff_isCoprime a _).1 hu).symm⟩
theorem proof2 : obligation2 := ⟨by
  unfold meaningful2; intro N _ χ h _; exact ⟨fun _ => h, fun _ _ => h⟩, by
  unfold claim2; rintro N - χ h ψ hψ d hd
  have hn := h.choose_spec.choose
  have hc : NeZero h.choose_spec.choose_spec.choose.conductor := ⟨DirichletCharacter.conductor_ne_zero _⟩
  have hv : ∀ n : ℤ, ψ n = h.choose_spec.choose_spec.choose.primitiveCharacter n := fun n => by
    rw [hψ n, congrFun (dite_eq_left h) _]; simp only [Int.floor_intCast]
  have hd' := (hd.trans (dite_eq_left h)).symm
  have h' : JADirichletCharacterOf ψ d := ⟨_, hc, _, hd', hv⟩
  exact ⟨h', chosen h' _ hd' hv (fun _ φ => φ.IsPrimitive) (DirichletCharacter.primitiveCharacter_isPrimitive _)⟩⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; rintro N - χ ⟨m, i, φ, -, hφ⟩ _ ⟨a, rfl⟩ h
  have h1 : φ (-1) = -1 := by have := hφ (-1); push_cast at this h; rw [← this, h]
  rw [← Int.cast_neg, hφ, hφ, Int.cast_neg, ← neg_one_mul, map_mul, h1, neg_one_mul]⟩

end GapUnblockJA72.Proofs
