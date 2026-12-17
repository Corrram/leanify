import GapDeviceJE48.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapDeviceJE48.Proofs
open GapDeviceJE48 Leanify.Types CategoryTheory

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
universe u
variable {C : Type u} [Leanify.Types.SmallCategory C] [Abelian C]
theorem je_sc {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z} {S : JEShortComplexOf C} (h : S = JEShortMkOf f g) (hS : S.ShortExact) :
    ∃ w : f ≫ g = 0, S = ShortComplex.mk f g w := by
  by_cases hz : JECompositeZeroOf f g
  · obtain ⟨_, w⟩ := hz
    have w : f ≫ g = 0 := by simpa using w
    exact ⟨w, h.trans ((dite_eq_left (⟨rfl, by simpa using w⟩ : JECompositeZeroOf f g)).trans (by simp))⟩
  · have h1 := h.trans (dite_eq_right hz)
    subst h1
    have hm : Mono (0 : X ⟶ Y) := hS.mono_f
    have h0 : f = 0 := by
      have : 𝟙 X = 0 := by rw [← cancel_mono (0 : X ⟶ Y)]; simp
      rw [← Category.id_comp f, this, Limits.zero_comp]
    exact absurd ⟨rfl, by simp [h0]⟩ hz
theorem je_sh {S : JEShortComplexOf C} (h : S.ShortExact) : JEExtOfShortOf S = ⟨S.X₃, S.X₁, 1, h.extClass⟩ := dite_eq_left h
theorem je_split (S : ShortComplex C) (h : S.ShortExact) : h.extClass = 0 ↔ IsSplitEpi S.g := by
  constructor
  · intro h0
    obtain ⟨x, hx⟩ := Abelian.Ext.covariant_sequence_exact₃ S.X₃ h (Abelian.Ext.mk₀ (𝟙 S.X₃)) (zero_add 1) (by rw [h0, Abelian.Ext.comp_zero])
    obtain ⟨s, rfl⟩ := (Abelian.Ext.mk₀_bijective _ _).2 x
    rw [Abelian.Ext.mk₀_comp_mk₀] at hx
    exact ⟨⟨⟨s, (Abelian.Ext.mk₀_bijective _ _).1 hx⟩⟩⟩
  · intro h0
    calc h.extClass = (Abelian.Ext.mk₀ (section_ S.g ≫ S.g)).comp h.extClass (zero_add 1) := by simp
      _ = (Abelian.Ext.mk₀ (section_ S.g)).comp ((Abelian.Ext.mk₀ S.g).comp h.extClass (zero_add 1)) (zero_add 1) := by rw [Abelian.Ext.mk₀_comp_mk₀_assoc]
      _ = 0 := by rw [h.comp_extClass, Abelian.Ext.comp_zero]
end

/- exseq3 -/
theorem proof0 : obligation0 := ⟨by unfold meaningful0; rintro n hn C _ _ W X Y Z f g S ⟨_, _, p, a⟩ ⟨⟨h1, h2⟩, ha⟩ ⟨_, _, q, b⟩ ⟨⟨h3, h4⟩, hb⟩ ⟨_, _, r, c⟩ ⟨⟨h5, h6⟩, hc⟩ s u v ; refine fun h0 => ⟨⟨rfl, by simpa using h0⟩, fun hS hE => ⟨hE, fun hs hu hv => ?_⟩⟩; cases h1; cases h2; cases h3; cases h4; cases h5; cases h6; obtain ⟨w, rfl⟩ := je_sc hS hE; obtain rfl := hs.trans (je_sh hE); subst hu hv; exact ⟨rfl, fun _ d hd => hd.1.2.symm⟩, by
  unfold claim0; rintro n hn C _ _ W X Y Z f g S ⟨_, _, p, a⟩ ⟨⟨h1, h2⟩, ha⟩ ⟨_, _, q, b⟩ ⟨⟨h3, h4⟩, hb⟩ ⟨_, _, r, c⟩ ⟨⟨h5, h6⟩, hc⟩ s u v h0 hS hE hs hu hv h; cases h1; cases h2; cases h3; cases h4; cases h5; cases h6; obtain ⟨w, rfl⟩ := je_sc hS hE; obtain rfl := hs.trans (je_sh hE); subst hu hv
  obtain ⟨x, hx⟩ := Abelian.Ext.covariant_sequence_exact₃ _ hE a rfl ((je_triv (je_comp a _)).1 h)
  exact ⟨⟨_, _, p, x⟩, ⟨⟨rfl, rfl⟩, ha⟩, ((je_deg x _ (add_zero p)).trans (je_eq.2 hx)).symm⟩⟩
/- exseq2 -/
theorem proof1 : obligation1 := ⟨by unfold meaningful1; rintro n hn C _ _ W X Y Z f g S ⟨_, _, p, a⟩ ⟨⟨h1, h2⟩, ha⟩ ⟨_, _, q, b⟩ ⟨⟨h3, h4⟩, hb⟩ ⟨_, _, r, c⟩ ⟨⟨h5, h6⟩, hc⟩ s u v ; refine fun h0 => ⟨⟨rfl, by simpa using h0⟩, fun hS hE => ⟨hE, fun hs hu hv => ?_⟩⟩; cases h1; cases h2; cases h3; cases h4; cases h5; cases h6; obtain ⟨w, rfl⟩ := je_sc hS hE; obtain rfl := hs.trans (je_sh hE); subst hu hv; exact ⟨rfl, fun _ d hd => hd.1.2.symm⟩, by
  unfold claim1; rintro n hn C _ _ W X Y Z f g S ⟨_, _, p, a⟩ ⟨⟨h1, h2⟩, ha⟩ ⟨_, _, q, b⟩ ⟨⟨h3, h4⟩, hb⟩ ⟨_, _, r, c⟩ ⟨⟨h5, h6⟩, hc⟩ s u v h0 hS hE hs hu hv h; cases h1; cases h2; cases h3; cases h4; cases h5; cases h6; obtain ⟨w, rfl⟩ := je_sc hS hE; obtain rfl := hs.trans (je_sh hE); subst hu hv
  obtain ⟨x, hx⟩ := Abelian.Ext.covariant_sequence_exact₂ _ hE b ((je_triv (je_deg b _ (add_zero q))).1 h)
  exact ⟨⟨_, _, q, x⟩, ⟨⟨rfl, rfl⟩, hb⟩, ((je_deg x _ (add_zero q)).trans (je_eq.2 hx)).symm⟩⟩
/- exseq1 -/
theorem proof2 : obligation2 := ⟨by unfold meaningful2; rintro n hn C _ _ W X Y Z f g S ⟨_, _, p, a⟩ ⟨⟨h1, h2⟩, ha⟩ ⟨_, _, q, b⟩ ⟨⟨h3, h4⟩, hb⟩ ⟨_, _, r, c⟩ ⟨⟨h5, h6⟩, hc⟩ s u v ; refine fun h0 => ⟨⟨rfl, by simpa using h0⟩, fun hS hE => ⟨hE, fun hs hu hv => ?_⟩⟩; cases h1; cases h2; cases h3; cases h4; cases h5; cases h6; obtain ⟨w, rfl⟩ := je_sc hS hE; obtain rfl := hs.trans (je_sh hE); subst hu hv; exact ⟨rfl, fun _ d hd => hd.1.2.symm⟩, by
  unfold claim2; rintro n hn C _ _ W X Y Z f g S ⟨_, _, p, a⟩ ⟨⟨h1, h2⟩, ha⟩ ⟨_, _, q, b⟩ ⟨⟨h3, h4⟩, hb⟩ ⟨_, _, r, c⟩ ⟨⟨h5, h6⟩, hc⟩ s u v h0 hS hE hs hu hv h; cases h1; cases h2; cases h3; cases h4; cases h5; cases h6; obtain ⟨w, rfl⟩ := je_sc hS hE; obtain rfl := hs.trans (je_sh hE); subst hu hv
  obtain rfl : r = p + 1 := by have h := hc; rw [← ha] at h; exact_mod_cast h
  obtain ⟨x, hx⟩ := Abelian.Ext.covariant_sequence_exact₁ _ hE c ((je_triv (je_deg c _ (add_zero _))).1 h) rfl
  exact ⟨⟨_, _, p, x⟩, ⟨⟨rfl, rfl⟩, ha⟩, ((je_comp x _).trans (je_eq.2 hx)).symm⟩⟩
/- excomp0 -/
theorem proof3 : obligation3 := ⟨by unfold meaningful3; rintro n hn C _ _ W X Y Z f g S ⟨_, _, p, a⟩ ⟨⟨h1, h2⟩, ha⟩ ⟨_, _, q, b⟩ ⟨⟨h3, h4⟩, hb⟩ ⟨_, _, r, c⟩ ⟨⟨h5, h6⟩, hc⟩ s u v ; refine fun h0 => ⟨⟨rfl, by simpa using h0⟩, fun hS hE => ⟨hE, fun hs hu hv => ?_⟩⟩; cases h1; cases h2; cases h3; cases h4; cases h5; cases h6; obtain ⟨w, rfl⟩ := je_sc hS hE; obtain rfl := hs.trans (je_sh hE); subst hu hv; exact rfl, by
  unfold claim3; rintro n hn C _ _ W X Y Z f g S ⟨_, _, p, a⟩ ⟨⟨h1, h2⟩, ha⟩ ⟨_, _, q, b⟩ ⟨⟨h3, h4⟩, hb⟩ ⟨_, _, r, c⟩ ⟨⟨h5, h6⟩, hc⟩ s u v h0 hS hE hs hu hv ; cases h1; cases h2; cases h3; cases h4; cases h5; cases h6; obtain ⟨w, rfl⟩ := je_sc hS hE; obtain rfl := hs.trans (je_sh hE); subst hu hv
  exact (je_triv (je_deg _ _ (zero_add 1))).2 hE.comp_extClass⟩
/- exsplit -/
theorem proof4 : obligation4 := ⟨by unfold meaningful4; rintro C _ _ W X Y Z f g S; exact fun h0 => ⟨rfl, by simpa using h0⟩, by
  unfold claim4; rintro C _ _ W X Y Z f g S h0 hS hE; obtain ⟨w, rfl⟩ := je_sc hS hE
  exact (je_triv (je_sh hE)).trans (je_split _ hE)⟩

end GapDeviceJE48.Proofs
