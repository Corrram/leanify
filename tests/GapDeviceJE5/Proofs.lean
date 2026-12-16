import GapDeviceJE5.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapDeviceJE5.Proofs
open GapDeviceJE5 Leanify.Types CategoryTheory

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

/- trirot -/
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro C _ _ _ _ T hT 
  exact Pretriangulated.rot_of_distTriang T hT⟩
/- triinvrot -/
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro C _ _ _ _ T hT 
  exact Pretriangulated.inv_rot_of_distTriang T hT⟩
/- trirotinv -/
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro C _ _ _ _ T hT 
  exact ⟨(Pretriangulated.rotCompInvRot.app T).symm⟩⟩
/- trishift -/
theorem proof3 : obligation3 := ⟨by unfold meaningful3; je_m, by
  unfold claim3; intro n hn C _ _ _ _ T hT
  exact Pretriangulated.Triangle.shift_distinguished T hT _⟩
/- tricontr -/
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro C _ _ _ _ T hT X
  exact Pretriangulated.contractible_distinguished X⟩
/- trisplit -/
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intro C _ _ _ _ T hT X Y
  exact Pretriangulated.binaryBiproductTriangle_distinguished X Y⟩
/- triiso -/
theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intro C _ _ _ _ T hT h
  exact (Pretriangulated.Triangle.isZero₃_iff_isIso₁ T hT).2 h⟩
/- trimono -/
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intro C _ _ _ _ T hT h
  exact (Pretriangulated.Triangle.mor₃_eq_zero_iff_mono₁ T hT).1 h⟩
/- objshift -/
theorem proof8 : obligation8 := ⟨by unfold meaningful8; je_m, by
  unfold claim8; intro n hn C _ _ _ _ T hT X h
  exact (Limits.IsZero.iff_id_eq_zero X).2 ((shiftFunctor C ⌊n⌋).map_injective (h.eq_of_src _ _))⟩
/- trizero -/
theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9; intro C _ _ _ _ T hT X Y Z f g; rintro ⟨h1, h2⟩; cases h1; cases h2
  exact Pretriangulated.comp_distTriang_mor_zero₁₂ T hT⟩
/- trimk -/
theorem proof10 : obligation10 := ⟨by unfold meaningful10; intro C _ _ _ _ T X Y Z W u v w h1 h2 h3; cases h1; cases h2; cases h3; rfl, by
  unfold claim10; intro C _ _ _ _ T X Y Z W u v w h1 h2 h3; cases h1; cases h2; cases h3
  rw [dite_eq_left rfl]; simp only [eqToHom_refl, Category.comp_id]; rfl⟩
/- trithree -/
theorem proof11 : obligation11 := ⟨True.intro, by
  unfold claim11; rintro C _ _ _ _ T hT S hS ⟨T', S', φ⟩ ⟨h1, h2⟩ i1 i2; obtain rfl : T' = T := h1; obtain rfl : S' = S := h2
  exact Pretriangulated.isIso₃_of_isIso₁₂ φ hT hS i1 i2⟩

end GapDeviceJE5.Proofs
