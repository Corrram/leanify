import GapDeviceJE32.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapDeviceJE32.Proofs
open GapDeviceJE32 Leanify.Types CategoryTheory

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

theorem je_pi (X : SSet.{0}) (a : X.obj (Opposite.op (SimplexCategory.mk 0))) :
    X.map (SimplexCategory.const (SimplexCategory.mk 0) (SimplexCategory.mk 0) 0).op a = a := by
  rw [show SimplexCategory.const (SimplexCategory.mk 0) (SimplexCategory.mk 0) 0 = 𝟙 _ from SimplexCategory.hom_zero_zero _]
  simp

theorem je_compimage {X Y : LZSSetOf} (f : X ⟶ Y) (c : SSet.π₀ X) : JEComponentImageOf (⟨X, c⟩ : JEComponentOf) f = ⟨Y, SSet.mapπ₀ f c⟩ := dite_eq_left rfl
theorem je_simpimage {X Y : LZSSetOf} (f : X ⟶ Y) (m : ℕ) (s : X.obj (Opposite.op (SimplexCategory.mk m))) :
    JESimplexImageOf (⟨X, m, s⟩ : JESimplexOf) f = ⟨Y, m, f.app _ s⟩ := dite_eq_left rfl

/- p0edge -/
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; rintro X x hx y hy ⟨X, a, b, rfl, rfl, ⟨e⟩⟩
  exact congrArg (Sigma.mk X) ((congrArg SSet.π₀.mk (je_pi X a)).trans ((SSet.π₀.sound e).trans (congrArg SSet.π₀.mk (je_pi X b)).symm))⟩
/- p0conn -/
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; rintro X x hx y hy ⟨_, c⟩ hc ⟨_, d⟩ hd h; cases hc; cases hd
  have hs := ((SSet.isConnected_iff _).1 h).1; exact congrArg (Sigma.mk _) (@Subsingleton.elim _ hs c d)⟩
/- p0surj -/
theorem proof2 : obligation2 := ⟨by unfold meaningful2; je_m, by
  unfold claim2; rintro X x hx y hy ⟨_, c⟩ hc d hd; cases hc
  obtain ⟨a, rfl⟩ := SSet.π₀.mk_surjective c; exact ⟨⟨_, 0, a⟩, rfl, (congrArg (Sigma.mk _) (congrArg SSet.π₀.mk (je_pi _ a))).symm⟩⟩
/- p0map -/
theorem proof3 : obligation3 := ⟨by unfold meaningful3; rintro X Y f x hx y hy c hc; exact ⟨fun _ => hx, fun _ => hc⟩, by
  unfold claim3; rintro X Y f ⟨_, m, s⟩ hx y hy c hc; rintro ⟨rfl, rfl⟩; cases hx
  refine (je_compimage f _).trans ((congrArg (Sigma.mk Y) ((SSet.mapπ₀_mk f _).trans (congrArg SSet.π₀.mk ?_))).trans (congrArg JEComponentMkOf (je_simpimage f m s)).symm)
  exact ConcreteCategory.congr_hom (f.naturality _) s⟩
/- p0inj -/
theorem proof4 : obligation4 := ⟨by unfold meaningful4; rintro X Y f x hx y hy c hc d hd h; exact ⟨hc, hd⟩, by
  unfold claim4; rintro X Y f x hx y hy ⟨_, c⟩ hc ⟨_, d⟩ hd ⟨hf, h⟩; cases hc; cases hd
  replace h := (je_compimage f c).symm.trans (h.trans (je_compimage f d))
  have h2 : SSet.mapπ₀ f c = SSet.mapπ₀ f d := eq_of_heq (Sigma.mk.inj h).2
  have h3 := congrArg (SSet.mapπ₀ (inv f)) h2
  rw [← SSet.mapπ₀_comp_apply, ← SSet.mapπ₀_comp_apply, IsIso.hom_inv_id, SSet.mapπ₀_id_apply, SSet.mapπ₀_id_apply] at h3
  exact congrArg (Sigma.mk _) h3⟩
/- relmapiso -/
theorem proof5 : obligation5 := ⟨by unfold meaningful5; rintro n hn A B X Y C _ _ _ R i j a b ⟨hi, hj⟩ h _; exact ⟨⟨hi, hj, rfl, rfl, rfl, rfl, by simpa using h⟩, je_nat hn⟩, by
  unfold claim5; rintro n hn A B X Y C _ _ _ R i j a b ⟨hi, hj⟩ h ⟨ha, hb⟩
  have hh : JEPairSquareOf i j a b := ⟨hi, hj, rfl, rfl, rfl, rfl, by simpa using h⟩
  rw [dite_eq_left hh]
  have key : ∀ (P Q : SSetPair.{0}) (l : P.left ⟶ Q.left) (r : P.right ⟶ Q.right) (w : l ≫ Q.hom = P.hom ≫ r), IsIso l → IsIso r → IsIso (SSetPair.homologyMap (SSetPair.homMk l r w) R ⌊n⌋₊) := by
    intro P Q l r w hl hr
    have : IsIso (SSetPair.homMk l r w) := ⟨SSetPair.homMk (inv l) (inv r) (by rw [IsIso.inv_comp_eq, ← Category.assoc]; exact ((IsIso.comp_inv_eq r).2 w).symm), by ext : 1; exacts [IsIso.hom_inv_id l, IsIso.hom_inv_id r], by ext : 1; exacts [IsIso.inv_hom_id l, IsIso.inv_hom_id r]⟩
    exact inferInstanceAs (IsIso ((SSetPair.homologyFunctor R ⌊n⌋₊).map (SSetPair.homMk l r w)))
  have := key (@SSetPair.of _ _ i hi) (@SSetPair.of _ _ j hj) _ _ hh.arrow.choose_spec.choose_spec.1 (je_isoarrow hh.arrow.choose_spec.choose_spec.2.1.symm ha) (je_isoarrow hh.arrow.choose_spec.choose_spec.2.2.symm hb)
  infer_instance⟩

end GapDeviceJE32.Proofs
