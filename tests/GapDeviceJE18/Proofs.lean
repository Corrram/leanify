import GapDeviceJE18.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapDeviceJE18.Proofs
open GapDeviceJE18 Leanify.Types CategoryTheory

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

theorem je_zero {C : Type} [CategoryTheory.Category.{0} C] [Abelian C] [HasDerivedCategory C] (K Z : CochainComplex C ℤ) (hZ : Limits.IsZero Z) (h : K.Acyclic) :
    Limits.IsZero (DerivedCategory.Q.obj K) := by
  have : QuasiIso (hZ.from_ K) := ⟨fun i => by
    rw [quasiIsoAt_iff_isIso_homologyMap]
    exact ⟨0, (h i).isZero_homology.eq_of_src _ _, ((HomologicalComplex.homologyFunctor C _ i).map_isZero hZ).eq_of_src _ _⟩⟩
  have := (DerivedCategory.isIso_Q_map_iff_quasiIso C (hZ.from_ K)).2 this
  exact (DerivedCategory.Q.map_isZero hZ).of_iso (asIso (DerivedCategory.Q.map (hZ.from_ K)))
theorem je_dernat {C D : Type} [CategoryTheory.Category.{0} C] [CategoryTheory.Category.{0} D] [Abelian C] [Abelian D] [HasDerivedCategory C] [HasDerivedCategory D]
    {F G : C ⥤ D} [F.Additive] [G.Additive] [Limits.PreservesFiniteLimits F] [Limits.PreservesFiniteColimits F] [Limits.PreservesFiniteLimits G] [Limits.PreservesFiniteColimits G]
    (τ : F ⟶ G) [IsIso τ] (X : DerivedCategory C) : IsIso ((NatTrans.mapDerivedCategory τ).app X) := by
  obtain ⟨K, ⟨e⟩⟩ := (inferInstance : (DerivedCategory.Q (C := C)).EssSurj).mem_essImage X
  rw [← NatTrans.isIso_app_iff_of_iso _ e, NatTrans.mapDerivedCategory_app_Q_obj]
  have : IsIso ((NatTrans.mapHomologicalComplex τ (ComplexShape.up ℤ)).app K) := by
    have : ∀ i, IsIso (((NatTrans.mapHomologicalComplex τ (ComplexShape.up ℤ)).app K).f i) := fun i => (inferInstance : IsIso (τ.app (K.X i)))
    exact HomologicalComplex.Hom.isIso_of_components _
  infer_instance

/- dercocone -/
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro n hn C _ _ K L f _
  let := HasDerivedCategory.standard C
  exact DerivedCategory.mappingCocone_triangle_distinguished f⟩
/- derqsingle -/
theorem proof1 : obligation1 := ⟨by unfold meaningful1; je_m, by
  unfold claim1; intro n hn C _ _ K L f A X; rintro ⟨rfl, rfl⟩
  let := HasDerivedCategory.standard C
  exact ⟨((DerivedCategory.singleFunctorIsoCompQ C ⌊n⌋).app A).symm⟩⟩
/- dersingledelta -/
theorem proof2 : obligation2 := ⟨by unfold meaningful2; intro _ _ _ _ _ _ _ _ _ h; exact h, by
  unfold claim2; intro C _ _ T X Y Z f g h; rintro ⟨rfl, hY⟩
  let := HasDerivedCategory.standard C
  rw [dite_eq_left h]
  exact (Pretriangulated.Triangle.isZero₂_iff_isIso₃ _ h.2.singleTriangle_distinguished).1 ((DerivedCategory.singleFunctor C 0).map_isZero hY)⟩
/- dersesdelta -/
theorem proof3 : obligation3 := ⟨by unfold meaningful3; intro _ _ _ _ _ _ _ _ _ h; exact h, by
  unfold claim3; intro C _ _ T K L M u v h; rintro ⟨rfl, hL⟩
  let := HasDerivedCategory.standard C
  rw [dite_eq_left h]
  refine (Pretriangulated.Triangle.isZero₂_iff_isIso₃ _ (DerivedCategory.triangleOfSES_distinguished h.2)).1 ?_
  exact je_zero _ _ (Limits.isZero_zero _) hL⟩
/- snakecomplex -/
theorem proof4 : obligation4 := ⟨by unfold meaningful4; je_m, by
  unfold claim4; intro n hn C _ _ S K L M u v h; rintro ⟨rfl, hL⟩; rw [dite_eq_left h]
  exact (HomologicalComplex.HomologySequence.snakeInput h.2 ⌊n⌋ (⌊n⌋ + 1) rfl).isIso_δ (hL _).isZero_homology (hL _).isZero_homology⟩
/- dernat -/
theorem proof5 : obligation5 := ⟨by unfold meaningful5; je_m, by
  unfold claim5; intro C _ _ D _ _ F G τ X _ hF hG h
  rw [dite_eq_left ⟨hF, hG⟩]; have := hF.1; have := hF.2.1; have := hF.2.2; have := hG.1; have := hG.2.1; have := hG.2.2; have : @IsIso (_ ⥤ _) Functor.category _ _ τ := h
  let := HasDerivedCategory.standard C; let := HasDerivedCategory.standard D
  have : IsIso ((NatTrans.mapDerivedCategory τ).app X) := je_dernat τ X
  infer_instance⟩

end GapDeviceJE18.Proofs
