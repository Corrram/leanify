import GapDeviceJE45.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapDeviceJE45.Proofs
open GapDeviceJE45 Leanify.Types CategoryTheory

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

theorem je_bd (n d : ℕ) (hd : n + 1 ≤ d) (x : (SSet.stdSimplex.obj (SimplexCategory.mk (n + 1)) : SSet.{0}).nonDegenerate d)
    (hx : x.1 ∈ (SSet.boundary (n + 1)).obj _) : False := by
  have h1 : d ≤ n + 1 := Nat.le_of_lt_succ (SSet.dim_lt_of_nonDegenerate _ x (n + 2))
  obtain rfl : d = n + 1 := le_antisymm h1 hd
  obtain ⟨x, hx2⟩ := x
  rw [SSet.stdSimplex.nonDegenerate_top_dim] at hx2
  cases hx2; exact SSet.stdSimplex.notMem_boundary _ hx
theorem je_opl {X : SSet.{0}} (A B : X.Subcomplex) (h : A.op ≤ B.op) : A ≤ B := by
  intro n x hx
  exact h n (a := SSet.opObjEquiv.symm x) hx

/- skmem -/
theorem proof0 : obligation0 := ⟨by unfold meaningful0; je_m, by
  unfold claim0; rintro S m hm n hn i hi X ⟨_, A⟩ hA ⟨_, B⟩ hB ⟨_, d, x⟩ hx ⟨hA2, hd, h⟩; cases hx; cases hA2
  refine ⟨rfl, SSet.mem_skeleton _ _ ?_⟩
  subst hd; exact Nat.lt_succ_of_le (Nat.le_floor h)⟩
/- sknd -/
theorem proof1 : obligation1 := ⟨by unfold meaningful1; je_m, by
  unfold claim1; rintro S m hm n hn i hi X ⟨_, A⟩ hA ⟨_, B⟩ hB ⟨_, d, x⟩ hx ⟨hA2, hd, hnd, ⟨_, h⟩⟩; cases hx; cases hA2
  have h1 := Nat.lt_succ_iff.1 ((SSet.mem_skeleton_obj_iff_of_nonDegenerate _ ⟨x, hnd⟩ _).1 h)
  subst hd; exact (Nat.le_floor_iff hn.2).1 h1⟩
/- skle -/
theorem proof2 : obligation2 := ⟨by unfold meaningful2; je_m, by
  unfold claim2; rintro S m hm n hn i hi X ⟨_, A⟩ hA ⟨_, B⟩ hB x hx ⟨h1, h2, h⟩; cases h1; cases h2; exact ⟨rfl, OrderHom.monotone _ (Nat.succ_le_succ (Nat.floor_le_floor h))⟩⟩
/- hornbd -/
theorem proof3 : obligation3 := ⟨by unfold meaningful3; je_m, by
  unfold claim3; rintro S m hm n hn i hi X ⟨_, A⟩ hA ⟨_, B⟩ hB ⟨_, h1, h2⟩; cases h1; cases h2; refine ⟨rfl, ?_⟩
  rw [SSet.horn_eq_iSup]; exact iSup_le fun j => SSet.face_singleton_compl_le_boundary _⟩
/- facebd -/
theorem proof4 : obligation4 := ⟨by unfold meaningful4; je_m, by
  unfold claim4; rintro S m hm n hn i hi X ⟨_, A⟩ hA ⟨_, B⟩ hB hin hiS ⟨h1, h2⟩; cases h1; cases h2; refine ⟨rfl, ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, (k : ℝ) = i := by obtain ⟨⟨z, rfl⟩, h0⟩ := hi; exact ⟨z.toNat, by exact_mod_cast Int.toNat_of_nonneg (by exact_mod_cast h0)⟩
  have hk : k < ⌊n⌋₊ + 1 := Nat.lt_succ_of_le (Nat.le_floor hin)
  refine le_trans ((SSet.stdSimplex.face_le_face_iff _ _).2 ?_) (SSet.face_singleton_compl_le_boundary ⟨k, hk⟩)
  intro j hj; rw [Finset.mem_compl, Finset.mem_singleton]; rintro rfl; exact hiS (by simpa using hj)⟩
/- bdsk -/
theorem proof5 : obligation5 := ⟨by unfold meaningful5; je_m, by
  unfold claim5; rintro n hn X rfl; rw [Nat.floor_add_one hn.2]; refine congrArg (Sigma.mk _) (le_antisymm ?_ ?_)
  · rw [SSet.Subcomplex.le_iff_contains_nonDegenerate]; intro d x hx; refine SSet.mem_skeleton _ _ ?_
    by_contra hd; exact je_bd _ _ (not_lt.1 hd) x hx
  · rw [SSet.Subcomplex.le_iff_contains_nonDegenerate]; intro d x hx
    have h1 := (SSet.mem_skeleton_obj_iff_of_nonDegenerate _ x _).1 hx
    rw [SSet.boundary_obj_eq_univ d _ h1]; trivial⟩
/- prodle -/
theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; rintro Z Y X ⟨_, A⟩ hA ⟨_, B⟩ hB ⟨_, D⟩ hD ⟨_, E⟩ hE U hU V hV ⟨⟨_, h⟩, ⟨_, k⟩, rfl, rfl⟩; cases hA; cases hB; cases hD; cases hE; exact ⟨rfl, SSet.Subcomplex.prod_monotone h k⟩⟩
/- prodpp -/
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; rintro Z Y X ⟨_, A⟩ hA ⟨_, B⟩ hB ⟨_, D⟩ hD ⟨_, E⟩ hE U hU V hV ⟨rfl, rfl⟩; exact ⟨rfl, SSet.Subcomplex.prod_le_unionProd _ _⟩⟩
/- opple -/
theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; rintro Z Y X ⟨_, A⟩ hA ⟨_, B⟩ hB ⟨_, D⟩ hD ⟨_, E⟩ hE U hU V hV ⟨rfl, rfl⟩; cases hA; cases hB
  exact ⟨fun ⟨_, h⟩ => ⟨rfl, je_opl _ _ h⟩, fun ⟨_, h⟩ => ⟨rfl, fun _ _ hx => h _ hx⟩⟩⟩

end GapDeviceJE45.Proofs
