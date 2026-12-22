import GapDeviceJE24.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapDeviceJE24.Proofs
open GapDeviceJE24 Leanify.Types CategoryTheory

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

theorem je_epi_r {C : Type} [Category.{0} C] {X Y Z : C} (f : X ⟶ Y) (h : Y = Z) (k : Epi f) : Epi (f ≫ eqToHom h) := by
  subst h; simpa using k
theorem je_pi {C : Type} [Category.{0} C] [Abelian C] [Limits.HasCoproducts.{0} C] (P : SSetPair.{0}) (R : C) : Epi (P.chainComplexπ R) := inferInstance
theorem je_mono_r {C : Type} [Category.{0} C] {X Y Z : C} (f : X ⟶ Y) (h : Y = Z) (k : Mono f) : Mono (f ≫ eqToHom h) := by
  subst h; simpa using k
theorem je_epi_l {C : Type} [Category.{0} C] {X Y Z : C} (f : Y ⟶ Z) (h : X = Y) (k : Epi f) : Epi (eqToHom h ≫ f) := by
  subst h; simpa using k
theorem je_mono_l {C : Type} [Category.{0} C] {X Y Z : C} (f : Y ⟶ Z) (h : X = Y) (k : Mono f) : Mono (eqToHom h ≫ f) := by
  subst h; simpa using k

/- sshom -/
theorem proof0 : obligation0 := ⟨by unfold meaningful0; je_m, by
  unfold claim0; intro n hn X Y C _ _ _ R f K A; have : Limits.HasCoproducts.{0} C := inferInstance
  rintro ⟨rfl, rfl⟩; rw [← HCChainHomologyObj_eq (show HCChainHasHomologyOf _ n from (inferInstance : HomologicalComplex.HasHomology _ ⌊n⌋₊))]; exact ⟨Iso.refl _⟩⟩
/- sshomiso -/
theorem proof1 : obligation1 := ⟨by unfold meaningful1; je_m, by
  unfold claim1; intro n hn X Y C _ _ _ R f _; have : Limits.HasCoproducts.{0} C := inferInstance
  intro hf; have : IsIso f := hf; exact (inferInstance : IsIso (HomologicalComplex.homologyMap (SSet.chainComplexMap f R) ⌊n⌋₊))⟩
/- sshomzero -/
theorem proof2 : obligation2 := ⟨by unfold meaningful2; je_m, by
  unfold claim2; intro n hn X Y C _ _ _ R f _; have : Limits.HasCoproducts.{0} C := inferInstance
  intro hR; exact (HomologicalComplex.homologyFunctor C _ _).map_isZero (((SSet.chainComplexFunctor C).map_isZero hR).obj X)⟩
/- sssummand -/
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro X C _ _ _ R x hx; have : Limits.HasCoproducts.{0} C := inferInstance
  exact (inferInstance : Mono (Limits.Sigma.ι (fun _ : x.1.obj (Opposite.op (SimplexCategory.mk x.2.1)) => R) x.2.2))⟩
/- relpi -/
theorem proof4 : obligation4 := ⟨by unfold meaningful4; je_m, by
  unfold claim4; intro n hn A X C _ _ _ R i hi; have : Limits.HasCoproducts.{0} C := inferInstance
  rw [dite_eq_left hi]; exact je_epi_r _ _ (je_pi _ _)⟩
/- relhpi -/
theorem proof5 : obligation5 := ⟨by unfold meaningful5; je_m, by
  unfold claim5; intro n hn A X C _ _ _ R i hi; have : Limits.HasCoproducts.{0} C := inferInstance
  intro h; rw [dite_eq_left hi]; have := hi
  have := ((SSetPair.of i).homology_exact₂ R ⌊n⌋₊).mono_g (h.eq_of_src _ _); exact je_mono_r _ _ this⟩
/- reldelta -/
theorem proof6 : obligation6 := ⟨by unfold meaningful6; je_m, by
  unfold claim6; intro n hn A X C _ _ _ R i hi; have : Limits.HasCoproducts.{0} C := inferInstance
  intro h; rw [dite_eq_left ⟨hi, (Nat.floor_add_one hn.2).symm⟩]; have := hi
  have := ((SSetPair.of i).homology_exact₃ R ⌊n + 1⌋₊ ⌊n⌋₊ (Nat.floor_add_one hn.2).symm).mono_g (h.eq_of_src _ _); exact je_mono_l _ _ this⟩
/- reldeltaepi -/
theorem proof7 : obligation7 := ⟨by unfold meaningful7; je_m, by
  unfold claim7; intro n hn A X C _ _ _ R i hi; have : Limits.HasCoproducts.{0} C := inferInstance
  intro h; rw [dite_eq_left ⟨hi, (Nat.floor_add_one hn.2).symm⟩]; have := hi
  have := ((SSetPair.of i).homology_exact₁ R ⌊n + 1⌋₊ ⌊n⌋₊ (Nat.floor_add_one hn.2).symm).epi_f (h.eq_of_tgt _ _); exact je_epi_l _ _ this⟩

end GapDeviceJE24.Proofs
