import GapDeviceJE34.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapDeviceJE34.Proofs
open GapDeviceJE34 Leanify.Types CategoryTheory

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

theorem je_arrow {C : Type*} [Category* C] {X Y : C} {f g : X ⟶ Y} (h : (⟨X, ⟨Y, f⟩⟩ : Σ X Y : C, X ⟶ Y) = ⟨X, ⟨Y, g⟩⟩) : f = g := by
  simpa using h
theorem je_self {C : Type*} [Category* C] {K A : C} {p : K ⟶ K} {f : A ⟶ A} (h : (⟨K, ⟨K, p⟩⟩ : Σ X Y : C, X ⟶ Y) = ⟨A, ⟨A, f⟩⟩) :
    ∃ e : K = A, p = eqToHom e ≫ f ≫ eqToHom e.symm := by
  obtain rfl : K = A := congrArg Sigma.fst h
  exact ⟨rfl, by simpa using h⟩
theorem je_isoarrow {C : Type*} [Category* C] {X Y A B : C} {u : X ⟶ Y} {f : A ⟶ B} (h : (⟨X, ⟨Y, u⟩⟩ : Σ X Y : C, X ⟶ Y) = ⟨A, ⟨B, f⟩⟩) (hf : IsIso f) : IsIso u := by
  cases h; exact hf
theorem je_isocomp {C : Type*} [Category* C] {X Y Z A B D : C} {u : X ⟶ Y} {v : Y ⟶ Z} {f : A ⟶ B} {g : B ⟶ D}
    (hu : (⟨X, ⟨Y, u⟩⟩ : Σ X Y : C, X ⟶ Y) = ⟨A, ⟨B, f⟩⟩) (hv : (⟨Y, ⟨Z, v⟩⟩ : Σ X Y : C, X ⟶ Y) = ⟨B, ⟨D, g⟩⟩) (h : IsIso (f ≫ g)) : IsIso (u ≫ v) := by
  cases hu; cases hv; exact h
theorem je_idcomp {C : Type*} [Category* C] {X Y A B : C} {u : X ⟶ Y} {v : Y ⟶ X} {f : A ⟶ B} {g : B ⟶ A}
    (hu : (⟨X, ⟨Y, u⟩⟩ : Σ X Y : C, X ⟶ Y) = ⟨A, ⟨B, f⟩⟩) (hv : (⟨Y, ⟨X, v⟩⟩ : Σ X Y : C, X ⟶ Y) = ⟨B, ⟨A, g⟩⟩) (h : f ≫ g = 𝟙 A) : u ≫ v = 𝟙 X := by
  cases hu; obtain rfl := je_arrow hv; exact h
theorem je_zerocomp {C : Type*} [Category* C] [Limits.HasZeroMorphisms C] {X Y Z A B D : C} {u : X ⟶ Y} {v : Y ⟶ Z} {f : A ⟶ B} {g : B ⟶ D}
    (hu : (⟨X, ⟨Y, u⟩⟩ : Σ X Y : C, X ⟶ Y) = ⟨A, ⟨B, f⟩⟩) (hv : (⟨Y, ⟨Z, v⟩⟩ : Σ X Y : C, X ⟶ Y) = ⟨B, ⟨D, g⟩⟩) (h : f ≫ g = 0) : u ≫ v = 0 := by
  cases hu; cases hv; exact h
theorem je_exact {C : Type*} [Category* C] [Limits.HasZeroMorphisms C] {X Y Z A B D : C} {u : X ⟶ Y} {v : Y ⟶ Z} {f : A ⟶ B} {g : B ⟶ D}
    (hu : (⟨X, ⟨Y, u⟩⟩ : Σ X Y : C, X ⟶ Y) = ⟨A, ⟨B, f⟩⟩) (hv : (⟨Y, ⟨Z, v⟩⟩ : Σ X Y : C, X ⟶ Y) = ⟨B, ⟨D, g⟩⟩) (w : f ≫ g = 0)
    (h : (ShortComplex.mk f g w).Exact) : ∃ w : u ≫ v = 0, (ShortComplex.mk u v w).Exact := by
  cases hu; cases hv; exact ⟨w, h⟩
theorem je_square {C : Type*} [Category* C] {K L M N A B D E : C} {i : K ⟶ M} {j : L ⟶ N} {a : K ⟶ L} {b : M ⟶ N} {i' : A ⟶ D} {j' : B ⟶ E} {a' : A ⟶ B} {b' : D ⟶ E}
    (hi : (⟨K, ⟨M, i⟩⟩ : Σ X Y : C, X ⟶ Y) = ⟨A, ⟨D, i'⟩⟩) (hj : (⟨L, ⟨N, j⟩⟩ : Σ X Y : C, X ⟶ Y) = ⟨B, ⟨E, j'⟩⟩)
    (ha : (⟨K, ⟨L, a⟩⟩ : Σ X Y : C, X ⟶ Y) = ⟨A, ⟨B, a'⟩⟩) (hb : (⟨M, ⟨N, b⟩⟩ : Σ X Y : C, X ⟶ Y) = ⟨D, ⟨E, b'⟩⟩) (h : i' ≫ b' = a' ≫ j') : i ≫ b = a ≫ j := by
  cases hi; cases hj; obtain rfl := je_arrow ha; obtain rfl := je_arrow hb; exact h

/- cyweq -/
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; rintro C _ _ _ _ A ⟨_, P⟩ rfl ⟨_, Q⟩ hQ X u v; exact inferInstanceAs (HomotopicalAlgebra.WeakEquivalence P.i₀)⟩
/- cyproj -/
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; rintro C _ _ _ _ A ⟨_, P⟩ rfl ⟨_, Q⟩ hQ X u v ⟨hu, hv⟩; exact je_idcomp hu hv P.i₁_π⟩
/- cygoodcof -/
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; rintro C _ _ _ _ A ⟨_, P⟩ rfl ⟨_, Q⟩ hQ X u v ⟨hA, hP⟩; have := hA; have := hP; exact inferInstanceAs (HomotopicalAlgebra.Cofibration P.i₀)⟩
/- cygoodI -/
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; rintro C _ _ _ _ A ⟨_, P⟩ rfl ⟨_, Q⟩ hQ X u v ⟨hA, hP⟩; have := hA; have := hP; exact inferInstanceAs (HomotopicalAlgebra.IsCofibrant P.I)⟩
/- cyverygoodfib -/
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; rintro C _ _ _ _ A ⟨_, P⟩ rfl ⟨_, Q⟩ hQ X u v ⟨hA, hP⟩; have := hA; have := hP; exact inferInstanceAs (HomotopicalAlgebra.IsFibrant P.I)⟩
/- cysymm -/
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; rintro C _ _ _ _ A ⟨_, P⟩ rfl ⟨_, Q⟩ hQ X u v hP; have := hP; exact inferInstanceAs P.symm.IsGood⟩
/- cytrans -/
theorem proof6 : obligation6 := ⟨by unfold meaningful6; rintro C _ _ _ _ A ⟨_, P⟩ rfl ⟨_, Q⟩ hQ X u v ⟨hA, hP, hg⟩; cases hQ; exact ⟨rfl, hA, hg⟩, by
  unfold claim6; rintro C _ _ _ _ A ⟨_, P⟩ rfl ⟨_, Q⟩ hQ X u v ⟨hA, hP, hg⟩; cases hQ; have hA : HomotopicalAlgebra.IsCofibrant _ := hA; have hP : P.IsGood := hP; have hg : Q.IsGood := hg
  have key : ∀ R : JECylinderOf C, R = ⟨_, P.trans Q⟩ → R.2.IsGood := by rintro _ rfl; exact inferInstanceAs (P.trans Q).IsGood
  exact key _ (dite_eq_left ⟨rfl, hA, hg⟩)⟩
/- lhrefl -/
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; rintro C _ _ _ _ X Y Z f g e h ⟨_, P⟩ rfl ⟨_, Q⟩ hQ; refine ⟨rfl, rfl, rfl, ?_⟩; simp only [eqToHom_refl, Category.id_comp, Category.comp_id]; exact ⟨.refl P f⟩⟩
/- lhsymm -/
theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; rintro C _ _ _ _ X Y Z f g e h ⟨_, P⟩ rfl ⟨_, Q⟩ hQ ⟨h1, _, _, _, H⟩; cases h1; refine ⟨rfl, rfl, rfl, ?_⟩; simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at H ⊢; exact H.map (·.symm)⟩
/- lhpost -/
theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9; rintro C _ _ _ _ X Y Z f g e h ⟨_, P⟩ rfl ⟨_, Q⟩ hQ ⟨_, _, _, H⟩; refine ⟨rfl, rfl, rfl, ?_⟩; simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at H ⊢; exact H.map (·.postcomp h)⟩
/- lhweq -/
theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10; rintro C _ _ _ _ X Y Z f g e h ⟨_, P⟩ rfl ⟨_, Q⟩ hQ ⟨⟨_, _, _, H⟩, hf⟩; simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at H; obtain ⟨H⟩ := H; exact H.weakEquivalence_iff.1 hf⟩
/- lhany -/
theorem proof11 : obligation11 := ⟨True.intro, by
  unfold claim11; rintro C _ _ _ _ X Y Z f g e h ⟨_, P⟩ rfl ⟨_, Q⟩ hQ ⟨hX, hY, hP, H⟩; have := hX; have := hY; have := hP; refine ⟨rfl, rfl, rfl, ?_⟩; simp only [eqToHom_refl, Category.id_comp, Category.comp_id]; exact ⟨H.leftHomotopy P⟩⟩

end GapDeviceJE34.Proofs
