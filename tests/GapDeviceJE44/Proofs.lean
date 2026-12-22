import GapDeviceJE44.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapDeviceJE44.Proofs
open GapDeviceJE44 Leanify.Types CategoryTheory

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

theorem je_un {X : LZSSetOf} (A B : SSet.Subcomplex (X : SSet.{0})) : JESubcomplexUnionOf ⟨X, A⟩ ⟨X, B⟩ = (⟨X, A ⊔ B⟩ : JESubcomplexOf) := dite_eq_left rfl
theorem je_int {X : LZSSetOf} (A B : SSet.Subcomplex (X : SSet.{0})) : JESubcomplexInterOf ⟨X, A⟩ ⟨X, B⟩ = (⟨X, A ⊓ B⟩ : JESubcomplexOf) := dite_eq_left rfl
theorem je_im {X Y : LZSSetOf} (A : SSet.Subcomplex (X : SSet.{0})) (f : X ⟶ Y) : JESubcomplexImageOf ⟨X, A⟩ f = (⟨Y, SSet.Subcomplex.image A f⟩ : JESubcomplexOf) := dite_eq_left rfl
theorem je_pre {X Y : LZSSetOf} (A : SSet.Subcomplex (Y : SSet.{0})) (f : X ⟶ Y) : JESubcomplexPreimageOf ⟨Y, A⟩ f = (⟨X, SSet.Subcomplex.preimage A f⟩ : JESubcomplexOf) := dite_eq_left rfl
theorem je_le {D U V : JESubcomplexOf} (e : U = V) : JESubcomplexLEOf D U ↔ JESubcomplexLEOf D V := by rw [e]
theorem je_leX {X : LZSSetOf} (A B : SSet.Subcomplex (X : SSet.{0})) : JESubcomplexLEOf ⟨X, B⟩ ⟨X, A⟩ ↔ A ≤ B := ⟨fun ⟨_, h⟩ => h, fun h => ⟨rfl, h⟩⟩

/- sgen -/
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; rintro X ⟨_, A⟩ rfl ⟨_, B⟩ hB ⟨_, D⟩ hD ⟨_, m, x⟩ hx; cases hB; cases hD; cases hx
  exact ⟨fun ⟨_, h⟩ => ⟨rfl, (SSet.Subcomplex.ofSimplex_le_iff _ _).1 h⟩, fun ⟨_, h⟩ => ⟨rfl, (SSet.Subcomplex.ofSimplex_le_iff _ _).2 h⟩⟩⟩
/- sunion -/
theorem proof1 : obligation1 := ⟨by unfold meaningful1; rintro X ⟨_, A⟩ rfl ⟨_, B⟩ hB _ _; cases hB; exact rfl, by
  unfold claim1; rintro X ⟨_, A⟩ rfl ⟨_, B⟩ hB ⟨_, D⟩ hD ; cases hB; cases hD
  refine (je_le (je_un A B)).trans ((je_leX _ _).trans ?_)
  exact sup_le_iff.trans (and_congr (je_leX _ _).symm (je_leX _ _).symm)⟩
/- sinterx -/
theorem proof2 : obligation2 := ⟨by unfold meaningful2; rintro X ⟨_, A⟩ rfl ⟨_, B⟩ hB _ _ _ _; cases hB; exact rfl, by
  unfold claim2; rintro X ⟨_, A⟩ rfl ⟨_, B⟩ hB D hD ⟨_, m, x⟩ hx h; cases hB; cases hx; obtain rfl := h.trans (je_int A B)
  exact ⟨fun ⟨_, h⟩ => ⟨⟨rfl, h.1⟩, ⟨rfl, h.2⟩⟩, fun ⟨⟨_, h⟩, ⟨_, k⟩⟩ => ⟨rfl, h, k⟩⟩⟩
/- santi -/
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; rintro X ⟨_, A⟩ rfl ⟨_, B⟩ hB ⟨⟨_, h⟩, ⟨_, k⟩⟩; cases hB; exact congrArg (Sigma.mk _) (le_antisymm h k)⟩
/- simg -/
theorem proof4 : obligation4 := ⟨by unfold meaningful4; je_m, by
  unfold claim4; rintro Y X ⟨_, A⟩ hA B hB ⟨_, D⟩ hD _ _ f h; cases hA; cases hD; obtain rfl := h.trans (je_pre D f)
  exact (je_le (je_im A f)).trans ((je_leX _ _).trans ((SSet.Subcomplex.image_le_iff _ _ _).trans (je_leX _ _).symm))⟩
/- simgr -/
theorem proof5 : obligation5 := ⟨by unfold meaningful5; je_m, by
  unfold claim5; rintro Y X ⟨_, A⟩ hA _ _ D hD _ _ f rfl; cases hA; exact (je_le (je_im A f)).2 ((je_leX _ _).2 (SSet.Subcomplex.image_le_range _ _))⟩
/- sepi -/
theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; rintro Y X ⟨_, A⟩ hA ⟨_, B⟩ hB ⟨_, D⟩ hD ⟨_, E⟩ hE f ⟨h, h2⟩; cases hE; cases h2; have := h; exact ⟨rfl, le_top.trans (SSet.Subcomplex.range_eq_top f).ge⟩⟩
/- sincl -/
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intro Y X A _; exact inferInstanceAs (Mono A.2.ι)⟩
/- sinclr -/
theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; rintro Y X ⟨_, A⟩ _; exact congrArg (Sigma.mk _) (by ext n x; simp [SSet.Subcomplex.range])⟩

end GapDeviceJE44.Proofs
