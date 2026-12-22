import GapDeviceJE46.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapDeviceJE46.Proofs
open GapDeviceJE46 Leanify.Types CategoryTheory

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

open Opposite in
theorem je_v0 (X : SSet.{0}) (t : X.obj (op (SimplexCategory.mk 1))) : (X.spine 1 t).vertex 0 = X.δ 1 t := by
  rw [SSet.spine_vertex, SimplicialObject.δ]; congr 3; ext i; fin_cases i; rfl
open Opposite in
theorem je_v1 (X : SSet.{0}) (t : X.obj (op (SimplexCategory.mk 1))) : (X.spine 1 t).vertex 1 = X.δ 0 t := by
  rw [SSet.spine_vertex, SimplicialObject.δ]; congr 3; ext i; fin_cases i; rfl

open Opposite in
theorem je_e0 (X : LZSSetOf) (t : (X : SSet.{0}).obj (op (SimplexCategory.mk 1))) :
    (⟨X, 0, (SSet.spine (X : SSet.{0}) 1 t).vertex (Fin.ofNat (1 + 1) ⌊(0 : ℝ)⌋₊)⟩ : JESimplexOf) = ⟨X, 0, SimplicialObject.δ (X : SSet.{0}) 1 t⟩ := by
  rw [Nat.floor_zero]; exact congrArg (fun a => (⟨X, 0, a⟩ : JESimplexOf)) (je_v0 X t)
open Opposite in
theorem je_e1 (X : LZSSetOf) (t : (X : SSet.{0}).obj (op (SimplexCategory.mk 1))) :
    (⟨X, 0, (SSet.spine (X : SSet.{0}) 1 t).vertex (Fin.ofNat (1 + 1) ⌊(1 : ℝ)⌋₊)⟩ : JESimplexOf) = ⟨X, 0, SimplicialObject.δ (X : SSet.{0}) 0 t⟩ := by
  rw [Nat.floor_one]; exact congrArg (fun a => (⟨X, 0, a⟩ : JESimplexOf)) (je_v1 X t)
theorem je_sx {X : LZSSetOf} {d : ℕ} {a b : (X : SSet.{0}).obj (Opposite.op (SimplexCategory.mk d))} (h : (⟨X, d, a⟩ : JESimplexOf) = ⟨X, d, b⟩) : a = b :=
  eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj h).2)).2
theorem je_src {X : SSet.{0}} {a b c d : X.obj (Opposite.op (SimplexCategory.mk 0))} (e : SSet.Edge a b) (e2 : SSet.Edge c d) (h : e.edge = e2.edge) : a = c ∧ b = d :=
  ⟨e.src_eq.symm.trans ((congrArg _ h).trans e2.src_eq), e.tgt_eq.symm.trans ((congrArg _ h).trans e2.tgt_eq)⟩

/- edgeex -/
theorem proof0 : obligation0 := ⟨by
  unfold meaningful0; intros
  (repeat' first | refine And.intro ?_ ?_ | intro _) <;> first
    | exact ⟨0, Nat.cast_zero⟩ | exact ⟨1, Nat.cast_one⟩ | exact Nat.cast_nonneg (α := ℝ) _
    | exact Nat.one_le_cast.2 (Nat.le_of_eq (Eq.symm ‹JEEdgeSimplexOf _›)), by
  unfold claim0; rintro Y X x hx y hy z hz w hw s hs ⟨h, rfl, rfl⟩; obtain ⟨X1, d, t⟩ := s; obtain rfl : d = 1 := h
  exact ⟨rfl, X1, _, _, SSet.Edge.mk' t, je_e0 X1 t, je_e1 X1 t, rfl⟩⟩
/- edgeuniq -/
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; rintro Y X x hx y hy z hz w hw s hs ⟨⟨_, X1, a, b, e, rfl, rfl, rfl⟩, _, X2, c, d, e2, rfl, rfl, h3⟩; obtain rfl := congrArg Sigma.fst h3
  exact congrArg (fun a => (⟨X1, 0, a⟩ : JESimplexOf)) (je_src e e2 (je_sx h3)).1⟩
/- edgeuniqt -/
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; rintro Y X x hx y hy z hz w hw s hs ⟨⟨_, X1, a, b, e, rfl, rfl, rfl⟩, _, X2, c, d, e2, rfl, rfl, h3⟩; obtain rfl := congrArg Sigma.fst h3
  exact congrArg (fun a => (⟨X1, 0, a⟩ : JESimplexOf)) (je_src e e2 (je_sx h3)).2⟩
/- edgeid -/
theorem proof3 : obligation3 := ⟨by unfold meaningful3; intros; (repeat' first | refine And.intro ?_ ?_ | intro _) <;> first | exact ⟨0, Nat.cast_zero⟩ | exact Nat.cast_nonneg (α := ℝ) _, by
  unfold claim3; rintro Y X ⟨X1, d, x⟩ hx h; obtain rfl : d = 0 := by exact_mod_cast (show ((d : ℕ) : ℝ) = 0 from h)
  refine ⟨rfl, X1, x, x, SSet.Edge.id x, rfl, rfl, ?_⟩
  have k : (⟨X1, 0 + 1, (X1 : SSet.{0}).map (SimplexCategory.σ (Fin.ofNat (0 + 1) ⌊(0 : ℝ)⌋₊)).op x⟩ : JESimplexOf) = ⟨X1, 1, (SSet.Edge.id x).edge⟩ := by rw [Nat.floor_zero]; rfl
  exact k⟩
/- edgemap -/
theorem proof4 : obligation4 := ⟨by unfold meaningful4; je_m, by
  unfold claim4; rintro Y X x hx y hy z hz w hw s hs a ha b hb t ht f ⟨⟨_, X1, c, d, e, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩; cases hx
  have k : ∀ (m : ℕ) (a : (X1 : SSet.{0}).obj (Opposite.op (SimplexCategory.mk m))), JESimplexImageOf (X := X1) ⟨X1, m, a⟩ f = ⟨Y, m, f.app _ a⟩ := fun m a => by
    exact (dite_eq_left rfl : JESimplexImageOf (X := X1) ⟨X1, m, a⟩ f = _).trans (by simp; rfl)
  exact ⟨by rw [k], Y, _, _, e.map f, k _ _, k _ _, k _ _⟩⟩

end GapDeviceJE46.Proofs
