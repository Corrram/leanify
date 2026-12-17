import GapDeviceJE56.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapDeviceJE56.Proofs
open GapDeviceJE56 Leanify.Types CategoryTheory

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

attribute [local instance] jeHasExt
section
universe u
variable {C : Type u} [Leanify.Types.SmallCategory C] [Abelian C]
theorem je_comp {X Y Z : C} {p q : ℕ} (a : Abelian.Ext.{u} X Y p) (b : Abelian.Ext.{u} Y Z q) :
    JEExtCompOf ⟨X, Y, p, a⟩ ⟨Y, Z, q, b⟩ = ⟨X, Z, p + q, a.comp b rfl⟩ := dite_eq_left rfl
theorem je_deg {X Y Z : C} {p q k : ℕ} (a : Abelian.Ext.{u} X Y p) (b : Abelian.Ext.{u} Y Z q) (h : p + q = k) :
    JEExtCompOf ⟨X, Y, p, a⟩ ⟨Y, Z, q, b⟩ = ⟨X, Z, k, a.comp b h⟩ := by subst h; exact je_comp a b
theorem je_add {X Y : C} {p : ℕ} (a b : Abelian.Ext.{u} X Y p) :
    JEExtAddOf ⟨X, Y, p, a⟩ ⟨X, Y, p, b⟩ = ⟨X, Y, p, a + b⟩ := dite_eq_left ⟨rfl, rfl, rfl⟩
theorem je_triv {X Y : C} {p : ℕ} {a : Abelian.Ext.{u} X Y p} {e : JEExtClassOf C} (h : e = ⟨X, Y, p, a⟩) : JEExtTrivialOf e ↔ a = 0 := by
  subst h; exact Iff.rfl
theorem je_eq {X Y : C} {p : ℕ} {a b : Abelian.Ext.{u} X Y p} : (⟨X, Y, p, a⟩ : JEExtClassOf C) = ⟨X, Y, p, b⟩ ↔ a = b :=
  ⟨fun h => eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj h).2)).2)).2, fun h => by rw [h]⟩
end

section
universe u v
variable {C : Type u} [Leanify.Types.SmallCategory C] [Abelian C] {D : Type v} [Leanify.Types.SmallCategory D] [Abelian D]
theorem je_map {X Y : C} {p : ℕ} (a : Abelian.Ext.{u} X Y p) (F : UFunctorOf C D) [h1 : F.Additive] [h2 : Limits.PreservesFiniteLimits F] [h3 : Limits.PreservesFiniteColimits F] :
    JEExtMapOf (D := D) ⟨X, Y, p, a⟩ F = ⟨F.obj X, F.obj Y, p, a.mapExactFunctor F⟩ := dite_eq_left (⟨h1, h2, h3⟩ : JEExactFunctorOf F)
end

theorem je_tri {C D : Type*} [Category* C] [Category* D] [Limits.HasZeroMorphisms D] (F : C ⥤ D) {X Y Z A B E : C} {f : X ⟶ Y} {g : Y ⟶ Z} {u : A ⟶ B} {v : B ⟶ E}
    (hf : (⟨X, ⟨Y, f⟩⟩ : Σ X Y : C, X ⟶ Y) = ⟨A, ⟨B, u⟩⟩) (hg : (⟨Y, ⟨Z, g⟩⟩ : Σ X Y : C, X ⟶ Y) = ⟨B, ⟨E, v⟩⟩) {w : F.map u ≫ F.map v = 0}
    (h : (ShortComplex.mk (F.map u) (F.map v) w).Exact) : ∃ w : F.map f ≫ F.map g = 0, (ShortComplex.mk (F.map f) (F.map g) w).Exact := by
  cases hf; cases hg; exact ⟨w, h⟩

/- nctri1 -/
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro C _ _ _ _ F T X Y Z W f g h hF hT hg hf; have := hF; exact je_tri F hf hg (F.map_distinguished_exact T hT)⟩
/- nctri2 -/
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro C _ _ _ _ F T X Y Z W f g h hF hT hg hh; have := hF; exact je_tri F hg hh (F.map_distinguished_exact T.rotate (Pretriangulated.rot_of_distTriang T hT))⟩
/- ncext -/
theorem proof2 : obligation2 := ⟨by unfold meaningful2; je_m, by
  unfold claim2; intro C _ _ F X Y f a c hF hc; subst hc; have := hF.1; have := hF.2.1; have := hF.2.2; exact (je_map _ F).trans (je_eq.2 (Abelian.Ext.mapExactFunctor_mk₀ F f))⟩
/- nctriv -/
theorem proof3 : obligation3 := ⟨by unfold meaningful3; je_m, by
  unfold claim3; intro C _ _ F X Y f a c hF ha; obtain ⟨_, _, p, a⟩ := a; have := hF.1; have := hF.2.1; have := hF.2.2; exact (je_triv (je_map a F)).2 (by rw [show a = 0 from ha]; exact Abelian.Ext.mapExactFunctor_zero F _ _ _)⟩

end GapDeviceJE56.Proofs
