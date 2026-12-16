import GapDeviceJE36.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapDeviceJE36.Proofs
open GapDeviceJE36 Leanify.Types CategoryTheory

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

theorem je_equiv {C D : Type*} [Category* C] [Category* D] {F : C ⥤ D} {G : D ⥤ C} (h : F ⋙ G = 𝟭 C) (k : G ⋙ F = 𝟭 D) : F.IsEquivalence :=
  (CategoryTheory.Equivalence.mk F G (eqToIso h.symm) (eqToIso k)).isEquivalence_functor

theorem je_holoc {C : Type} [Leanify.Types.SmallCategory C] [HomotopicalAlgebra.ModelCategory C] {D : Type*} [Category* D]
    (F : HomotopicalAlgebra.BifibrantObject.HoCat C ⥤ D) {X Y : C} (f : X ⟶ Y) (h : HomotopicalAlgebra.WeakEquivalence f) :
    IsIso (((HomotopicalAlgebra.CofibrantObject.HoCat.resolution (C := C) ⋙ HomotopicalAlgebra.CofibrantObject.HoCat.bifibrantResolution (C := C)) ⋙ F).map f) := by
  have h1 := (HomotopicalAlgebra.CofibrantObject.HoCat.localizerMorphismResolution C).map f ((HomotopicalAlgebra.weakEquivalence_iff _).1 h)
  have h2 : IsIso (HomotopicalAlgebra.CofibrantObject.HoCat.bifibrantResolution.map (HomotopicalAlgebra.CofibrantObject.HoCat.resolution.map f)) :=
    Localization.inverts _ (HomotopicalAlgebra.weakEquivalences (HomotopicalAlgebra.CofibrantObject.HoCat C)) _ h1
  have := h2; exact F.map_isIso (HomotopicalAlgebra.CofibrantObject.HoCat.bifibrantResolution.map (HomotopicalAlgebra.CofibrantObject.HoCat.resolution.map f))

/- lcmk -/
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; rintro C _ _ _ _ X Y Z f g h ⟨hX, H⟩; have := hX; exact (HomotopicalAlgebra.LeftHomotopyClass.mk_eq_mk_iff f g).1 (by simpa using H)⟩
/- rcmk -/
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; rintro C _ _ _ _ X Y Z f g h ⟨hX, H⟩; have := hX; exact (HomotopicalAlgebra.RightHomotopyClass.mk_eq_mk_iff f g).1 (by simpa using H)⟩
/- lcrc -/
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; rintro C _ _ _ _ X Y Z f g h ⟨hX, hY, H⟩; have := hX; have := hY; have H1 := (HomotopicalAlgebra.LeftHomotopyClass.mk_eq_mk_iff f g).1 (by simpa using H)
  rw [HomotopicalAlgebra.RightHomotopyClass.sound H1.rightHomotopyRel]⟩
/- lcpost -/
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; rintro C _ _ _ _ X Y Z f g h H; have H1 : HomotopicalAlgebra.LeftHomotopyClass.mk f = HomotopicalAlgebra.LeftHomotopyClass.mk g := by simpa using H
  rw [← HomotopicalAlgebra.LeftHomotopyClass.postcomp_mk, H1, HomotopicalAlgebra.LeftHomotopyClass.postcomp_mk]⟩
/- holoc -/
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro C _ _ _ _ X Y f g α _ _ hα h; exact je_holoc _ f h⟩
/- holoceq -/
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intro C _ _ _ _ X Y f g α _ _ hα h; exact ((HomotopicalAlgebra.LeftHomotopyRel.factorsThroughLocalization (C := C)) h).map_eq_of_isInvertedBy _ (fun _ _ k hk => je_holoc _ k ((HomotopicalAlgebra.weakEquivalence_iff _).2 hk))⟩
/- hoincl -/
theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intro C _ _ _ _ α _ iα hα β _ iβ hβ
  have e1 := je_equiv hα.1 hα.2; have e2 := je_equiv hα.2 hα.1; have e3 := je_equiv hβ.1 hβ.2; have e4 := je_equiv hβ.2 hβ.1
  infer_instance⟩
/- hoinclf -/
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intro C _ _ _ _ α _ iα hα β _ iβ hβ
  have e1 := je_equiv hα.1 hα.2; have e2 := je_equiv hα.2 hα.1; have e3 := je_equiv hβ.1 hβ.2; have e4 := je_equiv hβ.2 hβ.1
  infer_instance⟩
/- horesess -/
theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; intro C _ _ _ _ α _ iα hα β _ iβ hβ
  have e1 := je_equiv hα.1 hα.2; have e2 := je_equiv hα.2 hα.1; have e3 := je_equiv hβ.1 hβ.2; have e4 := je_equiv hβ.2 hβ.1
  have := Localization.essSurj (HomotopicalAlgebra.CofibrantObject.HoCat.bifibrantResolution (C := C)) (HomotopicalAlgebra.weakEquivalences (HomotopicalAlgebra.CofibrantObject.HoCat C)); infer_instance⟩
/- horesadj -/
theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9; intro C _ _ _ _ α _ iα hα β _ iβ hβ
  have e1 := je_equiv hα.1 hα.2; have e2 := je_equiv hα.2 hα.1; have e3 := je_equiv hβ.1 hβ.2; have e4 := je_equiv hβ.2 hβ.1
  have := (HomotopicalAlgebra.CofibrantObject.HoCat.adj (C := C)).isLeftAdjoint; infer_instance⟩

end GapDeviceJE36.Proofs
