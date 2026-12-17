import GapDeviceJE50.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapDeviceJE50.Proofs
open GapDeviceJE50 Leanify.Types CategoryTheory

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

section
universe u
variable {C : Type u} [Leanify.Types.SmallCategory C] [Preadditive C]
open CochainComplex.HomComplex
theorem je_hdeg {K L M : UCochainComplexOf C} {p q k : ℤ} (a : Cochain (K : CochainComplex C ℤ) L p) (b : Cochain (L : CochainComplex C ℤ) M q) (h : p + q = k) :
    JEHomCochainCompOf ⟨K, L, p, a⟩ ⟨L, M, q, b⟩ = ⟨K, M, k, a.comp b h⟩ := by subst h; exact dite_eq_left rfl
theorem je_heq {K L : UCochainComplexOf C} {p : ℤ} {a b : Cochain (K : CochainComplex C ℤ) L p} (h : a = b) : (⟨K, L, p, a⟩ : JEHomCochainOf C) = ⟨K, L, p, b⟩ := by rw [h]
theorem je_hsub {K L : UCochainComplexOf C} {p : ℤ} (a b : Cochain (K : CochainComplex C ℤ) L p) :
    JEHomCochainSubOf ⟨K, L, p, a⟩ ⟨K, L, p, b⟩ = ⟨K, L, p, a - b⟩ := dite_eq_left ⟨rfl, rfl, rfl⟩
theorem je_coc {z w : JEHomCochainOf C} (h : z = w) : JEHomCocycleOf z ↔ JEHomCocycleOf w := by rw [h]
theorem je_cob {z w : JEHomCochainOf C} (h : z = w) : JEHomCoboundaryOf z ↔ JEHomCoboundaryOf w := by rw [h]
theorem je_hd {K L : UCochainComplexOf C} {p k : ℤ} (a : Cochain (K : CochainComplex C ℤ) L p) (h : p + 1 = k) :
    JEHomCochainDOf ⟨K, L, p, a⟩ = ⟨K, L, k, δ p k a⟩ := by subst h; rfl
end

/- ccdd -/
theorem proof0 : obligation0 := ⟨by unfold meaningful0; je_m, by
  unfold claim0; rintro m hm n hn k hk C _ _ K L M N ⟨_, _, p, z⟩ ⟨⟨h1, h2⟩, hz⟩ ⟨_, _, q, w⟩ ⟨⟨h3, h4⟩, hw⟩ ⟨_, _, r, t⟩ ⟨⟨h5, h6⟩, ht⟩ u v ; exact (CochainComplex.HomComplex.Cocycle.mem_iff _ _ rfl _).2 (CochainComplex.HomComplex.δ_δ _ _ _ _)⟩
/- cccob -/
theorem proof1 : obligation1 := ⟨by unfold meaningful1; je_m, by
  unfold claim1; rintro m hm n hn k hk C _ _ K L M N ⟨_, _, p, z⟩ ⟨⟨h1, h2⟩, hz⟩ ⟨_, _, q, w⟩ ⟨⟨h3, h4⟩, hw⟩ ⟨_, _, r, t⟩ ⟨⟨h5, h6⟩, ht⟩ u v ⟨j, hj, y, hy⟩; exact (CochainComplex.HomComplex.Cocycle.mem_iff _ _ rfl _).2 (by rw [← hy]; exact CochainComplex.HomComplex.δ_δ _ _ _ _)⟩
/- ccassoc -/
theorem proof2 : obligation2 := ⟨by unfold meaningful2; rintro m hm n hn k hk C _ _ K L M N ⟨_, _, p, z⟩ ⟨⟨h1, h2⟩, hz⟩ ⟨_, _, q, w⟩ ⟨⟨h3, h4⟩, hw⟩ ⟨_, _, r, t⟩ ⟨⟨h5, h6⟩, ht⟩ u v ; cases h1; cases h2; cases h3; cases h4; cases h5; cases h6; refine ⟨⟨rfl, fun _ => rfl⟩, fun ⟨hu, hv⟩ => ?_⟩; obtain rfl := hu.trans (je_hdeg z w rfl); obtain rfl := hv.trans (je_hdeg w t rfl); exact ⟨rfl, rfl⟩, by
  unfold claim2; rintro m hm n hn k hk C _ _ K L M N ⟨_, _, p, z⟩ ⟨⟨h1, h2⟩, hz⟩ ⟨_, _, q, w⟩ ⟨⟨h3, h4⟩, hw⟩ ⟨_, _, r, t⟩ ⟨⟨h5, h6⟩, ht⟩ u v ⟨hu, hv⟩; cases h1; cases h2; cases h3; cases h4; cases h5; cases h6; obtain rfl := hu.trans (je_hdeg z w rfl); obtain rfl := hv.trans (je_hdeg w t rfl)
  exact (je_hdeg _ _ (add_assoc p q r)).trans ((je_heq (CochainComplex.HomComplex.Cochain.comp_assoc z w t rfl rfl (add_assoc p q r))).trans (je_hdeg _ _ rfl).symm)⟩
/- cccomp -/
theorem proof3 : obligation3 := ⟨by unfold meaningful3; rintro m hm n hn k hk C _ _ K L M N ⟨_, _, p, z⟩ ⟨⟨h1, h2⟩, hz⟩ ⟨_, _, q, w⟩ ⟨⟨h3, h4⟩, hw⟩ ⟨_, _, r, t⟩ ⟨⟨h5, h6⟩, ht⟩ u v ; cases h1; cases h2; cases h3; cases h4; cases h5; cases h6; exact fun _ => rfl, by
  unfold claim3; rintro m hm n hn k hk C _ _ K L M N ⟨_, _, p, z⟩ ⟨⟨h1, h2⟩, hz⟩ ⟨_, _, q, w⟩ ⟨⟨h3, h4⟩, hw⟩ ⟨_, _, r, t⟩ ⟨⟨h5, h6⟩, ht⟩ u v ⟨hz2, hw2⟩; cases h1; cases h2; cases h3; cases h4; cases h5; cases h6; refine (je_coc (je_hdeg z w rfl)).2 ((CochainComplex.HomComplex.Cocycle.mem_iff _ (p + q + 1) rfl _).2 ?_)
  have a1 := (CochainComplex.HomComplex.Cocycle.mem_iff _ (p + 1) rfl _).1 hz2; have a2 := (CochainComplex.HomComplex.Cocycle.mem_iff _ (q + 1) rfl _).1 hw2
  rw [CochainComplex.HomComplex.δ_comp z w rfl (p + 1) (q + 1) (p + q + 1) rfl rfl rfl, a1, a2]; simp⟩
/- ccof -/
theorem proof4 : obligation4 := ⟨by unfold meaningful4; je_m, by
  unfold claim4; rintro C _ _ K L f g ⟨_, _, p, z⟩ ⟨⟨h1, h2⟩, hz⟩ ⟨_, _, q, w⟩ ⟨⟨h3, h4⟩, hw⟩ ; exact (CochainComplex.HomComplex.Cocycle.ofHom f).2⟩
/- cchtpy -/
theorem proof5 : obligation5 := ⟨by unfold meaningful5; rintro C _ _ K L f g ⟨_, _, p, z⟩ ⟨⟨h1, h2⟩, hz⟩ ⟨_, _, q, w⟩ ⟨⟨h3, h4⟩, hw⟩ ; rintro ⟨hu, hv⟩; rw [hu, hv]; exact ⟨rfl, rfl, rfl⟩, by
  unfold claim5; rintro C _ _ K L f g ⟨_, _, p, z⟩ ⟨⟨h1, h2⟩, hz⟩ ⟨_, _, q, w⟩ ⟨⟨h3, h4⟩, hw⟩ ⟨hu, hv⟩; rw [hu, hv]; refine Iff.trans ?_ (je_cob (je_hsub _ _)).symm
  constructor
  · rintro ⟨H⟩; obtain ⟨y, hy⟩ := CochainComplex.HomComplex.Cochain.equivHomotopy f g H; exact ⟨-1, by norm_num, y, by rw [hy, add_sub_cancel_right]⟩
  · rintro ⟨j, hj, y, hy⟩; obtain rfl : j = -1 := by have : j + 1 = 0 := hj; lia
    exact ⟨(CochainComplex.HomComplex.Cochain.equivHomotopy f g).symm ⟨y, by rw [hy, sub_add_cancel]⟩⟩⟩
/- cczero -/
theorem proof6 : obligation6 := ⟨by unfold meaningful6; je_m, by
  unfold claim6; rintro C _ _ K L f g ⟨_, _, p, z⟩ ⟨⟨h1, h2⟩, hz⟩ ⟨_, _, q, w⟩ ⟨⟨h3, h4⟩, hw⟩ hc; cases h1; cases h2; obtain rfl : p = 0 := by exact_mod_cast hz
  exact ⟨CochainComplex.HomComplex.Cocycle.homOf ⟨z, hc⟩, je_heq (CochainComplex.HomComplex.Cocycle.cochain_ofHom_homOf_eq_coe ⟨z, hc⟩).symm⟩⟩

end GapDeviceJE50.Proofs
