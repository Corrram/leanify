import GapDeviceJE47.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapDeviceJE47.Proofs
open GapDeviceJE47 Leanify.Types CategoryTheory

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

/- exdeg -/
theorem proof0 : obligation0 := ⟨by unfold meaningful0; rintro m hm n hn C _ _ X Y Z W ⟨_, _, p, a⟩ ⟨⟨h1, h2⟩, ha⟩ ⟨_, _, q, b⟩ ⟨⟨h3, h4⟩, hb⟩ ⟨_, _, r, c⟩ ⟨h5, h6⟩ u v ; cases h1; cases h2; cases h3; cases h4; exact rfl, by
  unfold claim0; rintro m hm n hn C _ _ X Y Z W ⟨_, _, p, a⟩ ⟨⟨h1, h2⟩, ha⟩ ⟨_, _, q, b⟩ ⟨⟨h3, h4⟩, hb⟩ ⟨_, _, r, c⟩ ⟨h5, h6⟩ u v h; cases h1; cases h2; cases h3; cases h4; obtain rfl := h.trans (je_comp a b); rw [← ha, ← hb]; exact Nat.cast_add _ _⟩
/- exassoc -/
theorem proof1 : obligation1 := ⟨by unfold meaningful1; rintro m hm n hn C _ _ X Y Z W ⟨_, _, p, a⟩ ⟨⟨h1, h2⟩, ha⟩ ⟨_, _, q, b⟩ ⟨⟨h3, h4⟩, hb⟩ ⟨_, _, r, c⟩ ⟨h5, h6⟩ u v ; cases h1; cases h2; cases h3; cases h4; cases h5; cases h6; refine ⟨⟨rfl, fun _ => rfl⟩, fun ⟨hu, hv⟩ => ?_⟩; obtain rfl := hu.trans (je_comp a b); obtain rfl := hv.trans (je_comp b c); exact ⟨rfl, rfl⟩, by
  unfold claim1; rintro m hm n hn C _ _ X Y Z W ⟨_, _, p, a⟩ ⟨⟨h1, h2⟩, ha⟩ ⟨_, _, q, b⟩ ⟨⟨h3, h4⟩, hb⟩ ⟨_, _, r, c⟩ ⟨h5, h6⟩ u v ⟨hu, hv⟩; cases h1; cases h2; cases h3; cases h4; cases h5; cases h6; obtain rfl := hu.trans (je_comp a b); obtain rfl := hv.trans (je_comp b c)
  exact (je_deg _ _ (add_assoc p q r)).trans ((je_eq.2 (Abelian.Ext.comp_assoc a b c rfl rfl (add_assoc p q r))).trans (je_comp _ _).symm)⟩
/- exmk -/
theorem proof2 : obligation2 := ⟨by unfold meaningful2; rintro n hn C _ _ X Y Z ⟨_, _, p, a⟩ ⟨⟨h1, h2⟩, ha⟩ ⟨_, _, q, b⟩ ⟨⟨h3, h4⟩, hb⟩ c u v f g ; cases h1; cases h2; cases h3; cases h4; rintro ⟨rfl, rfl⟩; exact rfl, by
  unfold claim2; rintro n hn C _ _ X Y Z ⟨_, _, p, a⟩ ⟨⟨h1, h2⟩, ha⟩ ⟨_, _, q, b⟩ ⟨⟨h3, h4⟩, hb⟩ c u v f g ⟨hu, hv⟩; subst hu hv; exact (je_deg _ _ (zero_add 0)).trans (je_eq.2 (Abelian.Ext.mk₀_comp_mk₀ f g))⟩
/- exadd -/
theorem proof3 : obligation3 := ⟨by unfold meaningful3; rintro n hn C _ _ X Y Z ⟨_, _, p, a⟩ ⟨⟨h1, h2⟩, ha⟩ ⟨_, _, q, b⟩ ⟨⟨h3, h4⟩, hb⟩ c u v f g ; cases h1; cases h2; cases h3; cases h4; obtain rfl : q = p := (by exact_mod_cast hb.trans ha.symm); exact ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩⟩, by
  unfold claim3; rintro n hn C _ _ X Y Z ⟨_, _, p, a⟩ ⟨⟨h1, h2⟩, ha⟩ ⟨_, _, q, b⟩ ⟨⟨h3, h4⟩, hb⟩ c u v f g ; cases h1; cases h2; cases h3; cases h4; obtain rfl : q = p := by exact_mod_cast hb.trans ha.symm
  exact (je_add a b).trans ((je_eq.2 (add_comm a b)).trans (je_add b a).symm)⟩
/- exneg -/
theorem proof4 : obligation4 := ⟨by unfold meaningful4; rintro n hn C _ _ X Y Z ⟨_, _, p, a⟩ ⟨⟨h1, h2⟩, ha⟩ ⟨_, _, q, b⟩ ⟨⟨h3, h4⟩, hb⟩ c u v f g ; exact ⟨rfl, rfl, rfl⟩, by
  unfold claim4; rintro n hn C _ _ X Y Z ⟨_, _, p, a⟩ ⟨⟨h1, h2⟩, ha⟩ ⟨_, _, q, b⟩ ⟨⟨h3, h4⟩, hb⟩ c u v f g ; exact (je_triv (je_add a (-a))).2 (add_neg_cancel a)⟩
/- exaddcomp -/
theorem proof5 : obligation5 := ⟨by unfold meaningful5; rintro n hn C _ _ X Y Z ⟨_, _, p, a⟩ ⟨⟨h1, h2⟩, ha⟩ ⟨_, _, q, b⟩ ⟨⟨h3, h4⟩, hb⟩ c u v f g ; cases h1; cases h2; cases h3; cases h4; obtain rfl : q = p := (by exact_mod_cast hb.trans ha.symm); refine ⟨fun hc => ⟨(by subst hc; rfl), fun _ => (by subst hc; rfl)⟩, fun ⟨hc, hu, hv⟩ => ?_⟩; subst hc; obtain rfl := hu.trans (je_comp _ _); obtain rfl := hv.trans (je_comp _ _); exact ⟨⟨⟨rfl, rfl, rfl⟩, (congrArg (fun e : JEExtClassOf C => e.2.1) (je_add a b)).symm⟩, ⟨rfl, rfl, rfl⟩⟩, by
  unfold claim5; rintro n hn C _ _ X Y Z ⟨_, _, p, a⟩ ⟨⟨h1, h2⟩, ha⟩ ⟨_, _, q, b⟩ ⟨⟨h3, h4⟩, hb⟩ c u v f g ⟨hc, hu, hv⟩; cases h1; cases h2; cases h3; cases h4; obtain rfl : q = p := by exact_mod_cast hb.trans ha.symm
  subst hc
  obtain rfl := hu.trans (je_comp _ _); obtain rfl := hv.trans (je_comp _ _)
  refine (congrArg (fun e => JEExtCompOf e _) (je_add a b)).trans ((je_comp _ _).trans ((je_eq.2 (Abelian.Ext.add_comp _ _ _ _)).trans (je_add _ _).symm))⟩
/- exproj -/
theorem proof6 : obligation6 := ⟨by unfold meaningful6; je_m, by
  unfold claim6; rintro n hn C _ _ X Y Z ⟨_, _, p, a⟩ ⟨⟨h1, h2⟩, ha⟩ ⟨_, _, q, b⟩ ⟨⟨h3, h4⟩, hb⟩ c u v f g ⟨hP, h⟩; cases h1; cases h2; cases h3; cases h4; obtain ⟨k, rfl⟩ : ∃ k, p = k + 1 := Nat.exists_eq_succ_of_ne_zero (by rintro rfl; rw [← ha] at h; norm_num at h)
  have := hP; exact Abelian.Ext.eq_zero_of_projective a⟩
/- exinj -/
theorem proof7 : obligation7 := ⟨by unfold meaningful7; je_m, by
  unfold claim7; rintro n hn C _ _ X Y Z ⟨_, _, p, a⟩ ⟨⟨h1, h2⟩, ha⟩ ⟨_, _, q, b⟩ ⟨⟨h3, h4⟩, hb⟩ c u v f g ⟨hP, h⟩; cases h1; cases h2; cases h3; cases h4; obtain ⟨k, rfl⟩ : ∃ k, p = k + 1 := Nat.exists_eq_succ_of_ne_zero (by rintro rfl; rw [← ha] at h; norm_num at h)
  have := hP; exact Abelian.Ext.eq_zero_of_injective a⟩

end GapDeviceJE47.Proofs
