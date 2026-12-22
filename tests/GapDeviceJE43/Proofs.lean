import GapDeviceJE43.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapDeviceJE43.Proofs
open GapDeviceJE43 Leanify.Types CategoryTheory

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

theorem je_dd {C I : Type*} [Category* C] [Abelian C] [Category* I] (E : Abelian.SpectralObject C I) {i₀ i₁ i₂ i₃ i₄ i₅ i₆ i₇ : I}
    (f₁ : i₀ ⟶ i₁) (f₂ : i₁ ⟶ i₂) (f₃ : i₂ ⟶ i₃) (f₄ : i₃ ⟶ i₄) (f₅ : i₄ ⟶ i₅) (f₆ : i₅ ⟶ i₆) (f₇ : i₆ ⟶ i₇)
    (m a b b' a' c c' : ℤ) (h₁ : m + 1 = a) (h₂ : a + 1 = b) (h₃ : b + 1 = b') (h₄ : a' + 1 = b) (h₅ : b + 1 = c) (h₆ : c + 1 = c')
    {L M N : C} (e₁ : L = E.E f₅ f₆ f₇ m a b h₁ h₂) (e₂ : E.E f₃ f₄ f₅ a b b' h₂ h₃ = M) (e₃ : M = E.E f₃ f₄ f₅ a' b c h₄ h₅)
    (e₄ : E.E f₁ f₂ f₃ b c c' h₅ h₆ = N) :
    (eqToHom e₁ ≫ E.d f₃ f₄ f₅ f₆ f₇ m a b b' h₁ h₂ h₃ ≫ eqToHom e₂) ≫ (eqToHom e₃ ≫ E.d f₁ f₂ f₃ f₄ f₅ a' b c c' h₄ h₅ h₆ ≫ eqToHom e₄) = 0 := by
  obtain rfl : a' = a := by lia
  subst h₃ h₅ e₁ e₂ e₄
  simp

/- sxcycE -/
theorem proof0 : obligation0 := ⟨by unfold meaningful0; je_m, by
  unfold claim0; intro n hn I _ C _ _ E i j k l f g h X Y Z u v hu hv
  have h1 : ⌊n⌋ + 1 = ⌊n + 1⌋ := (Int.floor_add_one n).symm
  have h0 : ⌊n - 1⌋ + 1 = ⌊n⌋ := by rw [Int.floor_sub_one]; ring
  rw [dite_eq_left h0] at hu; generalize ⌊n - 1⌋ = m at h0 hu; obtain rfl : m = ⌊n⌋ - 1 := by lia
  exact je_exact hu hv _ (E.cokernelSequenceCyclesE_exact f g h _ _ _ (by lia) rfl)⟩
/- sxcycEz -/
theorem proof1 : obligation1 := ⟨by unfold meaningful1; je_m, by
  unfold claim1; intro n hn I _ C _ _ E i j k l f g h X Y Z u v hu hv
  have h1 : ⌊n⌋ + 1 = ⌊n + 1⌋ := (Int.floor_add_one n).symm
  have h0 : ⌊n - 1⌋ + 1 = ⌊n⌋ := by rw [Int.floor_sub_one]; ring
  rw [dite_eq_left h0] at hu; generalize ⌊n - 1⌋ = m at h0 hu; obtain rfl : m = ⌊n⌋ - 1 := by lia
  exact je_zerocomp hu hv (E.δToCycles_πE f g h _ _ _ (by lia) rfl)⟩
/- sxopcE -/
theorem proof2 : obligation2 := ⟨by unfold meaningful2; je_m, by
  unfold claim2; intro n hn I _ C _ _ E i j k l f g h X Y Z u v hu hv
  have h1 : ⌊n⌋ + 1 = ⌊n + 1⌋ := (Int.floor_add_one n).symm
  have h0 : ⌊n - 1⌋ + 1 = ⌊n⌋ := by rw [Int.floor_sub_one]; ring
  rw [dite_eq_left h1] at hv; generalize ⌊n + 1⌋ = m at h1 hv; subst h1
  exact je_exact hu hv _ (E.kernelSequenceOpcyclesE_exact f g h _ _ _ (by lia) rfl)⟩
/- sxcopcE -/
theorem proof3 : obligation3 := ⟨by unfold meaningful3; je_m, by
  unfold claim3; intro n hn I _ C _ _ E i j k l f g h p q W X Y Z u v w hp hq hu hv hw
  have h1 : ⌊n⌋ + 1 = ⌊n + 1⌋ := (Int.floor_add_one n).symm
  have h0 : ⌊n - 1⌋ + 1 = ⌊n⌋ := by rw [Int.floor_sub_one]; ring
  subst hp; cases hu; cases hv; cases hw
  exact ⟨_, E.cokernelSequenceOpcyclesE_exact f g h _ rfl _ _ _ (by lia) rfl⟩⟩
/- sxkcycE -/
theorem proof4 : obligation4 := ⟨by unfold meaningful4; je_m, by
  unfold claim4; intro n hn I _ C _ _ E i j k l f g h p q W X Y Z u v w hp hq hu hv hw
  have h1 : ⌊n⌋ + 1 = ⌊n + 1⌋ := (Int.floor_add_one n).symm
  have h0 : ⌊n - 1⌋ + 1 = ⌊n⌋ := by rw [Int.floor_sub_one]; ring
  subst hq; cases hu; cases hv; cases hw
  exact ⟨_, E.kernelSequenceCyclesE_exact f g h _ rfl _ _ _ (by lia) rfl⟩⟩
/- sxdd -/
theorem proof5 : obligation5 := ⟨by unfold meaningful5; intro x hx; intros; exact ⟨⟨⟨je_int_succ hx, rfl⟩, hx⟩, fun _ => ⟨⟨je_int_add hx ⟨2, by norm_num⟩, by ring⟩, je_int_succ hx⟩⟩, by
  unfold claim5; intro n hn I _ C _ _ E a b c d i j k l f g h p q r s X Y Z u v hu hv
  have h1 : ⌊n⌋ + 1 = ⌊n + 1⌋ := (Int.floor_add_one n).symm
  have h2 : ⌊n + 1⌋ + 1 = ⌊n + 2⌋ := by rw [show n + 2 = (n + 1) + 1 by ring, Int.floor_add_one (n + 1)]
  rw [dite_eq_left h1] at hu; rw [dite_eq_left h2] at hv
  exact je_zerocomp hu hv (je_dd E f g h p q r s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)⟩

end GapDeviceJE43.Proofs
