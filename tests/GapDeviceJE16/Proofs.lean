import GapDeviceJE16.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapDeviceJE16.Proofs
open GapDeviceJE16 Leanify.Types CategoryTheory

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

/- trishiftadd -/
theorem proof0 : obligation0 := ⟨by unfold meaningful0; je_m, by
  unfold claim0; rintro m ⟨a, rfl⟩ n ⟨b, rfl⟩ C _ _ _ _ T S U ⟨⟨e⟩, ⟨k⟩⟩
  rw [← Int.cast_add]; simp only [Int.floor_intCast] at *
  rw [Int.floor_intCast] at e k
  exact ⟨(Pretriangulated.Triangle.shiftFunctorAdd' C a b _ rfl).app T ≪≫ (Pretriangulated.Triangle.shiftFunctor C b).mapIso e ≪≫ k⟩⟩
/- trishiftzero -/
theorem proof1 : obligation1 := ⟨by unfold meaningful1; je_m, by
  unfold claim1; intro C _ _ _ _ T _ _; rw [Int.floor_zero]; exact ⟨(Pretriangulated.Triangle.shiftFunctorZero C).app T⟩⟩
/- triinvrotrot -/
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; rintro C _ _ _ _ T S _ rfl; exact ⟨Pretriangulated.invRotCompRot.app T⟩⟩
/- triisotwo -/
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; rintro C _ _ _ _ T hT S hS ⟨T', S', φ⟩ ⟨h1, h2⟩ i1 i2; obtain rfl : T' = T := h1; obtain rfl : S' = S := h2
  have i3 := Pretriangulated.isIso₃_of_isIso₁₂ φ hT hS i1 i2
  have := Pretriangulated.Triangle.isIso_of_isIsos φ i1 i2 i3; exact ⟨asIso φ⟩⟩
/- triisothree -/
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; rintro C _ _ _ _ T hT S hS ⟨T', S', φ⟩ ⟨h1, h2⟩ i1 i3; obtain rfl : T' = T := h1; obtain rfl : S' = S := h2
  have i2 := Pretriangulated.isIso₂_of_isIso₁₃ φ hT hS i1 i3
  have := Pretriangulated.Triangle.isIso_of_isIsos φ i1 i2 i3; exact ⟨asIso φ⟩⟩
/- trimaprot -/
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; rintro C _ _ _ _ D _ _ _ _ F T S U V rfl ⟨rfl, rfl⟩; exact ⟨(F.functor.mapTriangleRotateIso.app T).symm⟩⟩
/- trimapinvrot -/
theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; rintro C _ _ _ _ D _ _ _ _ F T S U V rfl ⟨rfl, rfl⟩; exact ⟨(F.functor.mapTriangleInvRotateIso.app T).symm⟩⟩
/- trimapshift -/
theorem proof7 : obligation7 := ⟨by unfold meaningful7; je_m, by
  unfold claim7; rintro n hn C _ _ _ _ D _ _ _ _ F T S U V rfl ⟨⟨e⟩, ⟨k⟩⟩
  exact ⟨F.functor.mapTriangle.mapIso e.symm ≪≫ (F.functor.mapTriangleCommShiftIso ⌊n⌋).app T ≪≫ k⟩⟩

end GapDeviceJE16.Proofs
