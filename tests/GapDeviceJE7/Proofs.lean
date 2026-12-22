import GapDeviceJE7.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapDeviceJE7.Proofs
open GapDeviceJE7 Leanify.Types CategoryTheory

theorem je_nat {x : ℝ} (h : Leanify.Prelude.isInt x ∧ 0 ≤ x) : Leanify.Prelude.isNat x := by
  obtain ⟨⟨k, rfl⟩, h0⟩ := h
  exact ⟨k.toNat, by exact_mod_cast Int.toNat_of_nonneg (by exact_mod_cast h0)⟩
theorem je_floor_succ {m n : ℝ} (h : n = m + 1) : ⌊m⌋ + 1 = ⌊n⌋ := by rw [h, Int.floor_add_one]
macro "je_m" : tactic => `(tactic| (
  intros
  repeat' first | refine And.intro ?_ ?_ | intro _
  all_goals first
    | assumption
    | exact je_nat (by assumption)
    | exact je_nat (And.left (by assumption))
    | exact And.left (by assumption)
    | exact And.right (by assumption)
    | exact ⟨0, by simp⟩
    | (simp_all; done)
    | linarith
    | infer_instance))

/- derqis -/
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro n hn C _ _ X Y K L f
  let := HasDerivedCategory.standard C
  exact ⟨fun h => ⟨inferInstance, inferInstance, (DerivedCategory.isIso_Q_map_iff_quasiIso C f).1 h⟩, fun ⟨_, _, h⟩ => (DerivedCategory.isIso_Q_map_iff_quasiIso C f).2 h⟩⟩
/- derhom -/
theorem proof1 : obligation1 := ⟨by unfold meaningful1; intros; exact ⟨fun _ => ⟨by assumption, inferInstance⟩, fun _ => by assumption⟩, by
  unfold claim1; intro n hn C _ _ X Y K L f A; rintro ⟨rfl, rfl⟩
  let := HasDerivedCategory.standard C
  rw [← HCCochainHomologyObj_eq (show HCCochainHasHomologyOf K n from (inferInstance : HomologicalComplex.HasHomology K ⌊n⌋))]
  exact ⟨(DerivedCategory.homologyFunctorFactors C ⌊n⌋).app K⟩⟩
/- derstalk -/
theorem proof2 : obligation2 := ⟨by unfold meaningful2; je_m, by
  unfold claim2; intro n hn C _ _ X Y K L f A; rintro rfl
  let := HasDerivedCategory.standard C
  exact ⟨(DerivedCategory.homologyFunctor C ⌊n⌋).mapIso ((DerivedCategory.singleFunctorIsoCompQ C ⌊n⌋).app A) ≪≫ (DerivedCategory.homologyFunctorFactors C ⌊n⌋).app _ ≪≫ HomologicalComplex.singleObjHomologySelfIso _ _ A⟩⟩
/- derle -/
theorem proof3 : obligation3 := ⟨by unfold meaningful3; rintro x ⟨k, rfl⟩; intros; exact ⟨k + 1, by push_cast; ring⟩, by
  unfold claim3; intro n hn C _ _ X Y K L f h
  let := HasDerivedCategory.standard C
  exact DerivedCategory.isZero_of_isLE X ⌊n⌋ _ (by rw [Int.floor_add_one]; omega)⟩
/- derge -/
theorem proof4 : obligation4 := ⟨by unfold meaningful4; rintro x ⟨k, rfl⟩; intros; exact ⟨k - 1, by push_cast; ring⟩, by
  unfold claim4; intro n hn C _ _ X Y K L f h
  let := HasDerivedCategory.standard C
  exact DerivedCategory.isZero_of_isGE X ⌊n⌋ _ (by rw [Int.floor_sub_one]; omega)⟩
/- derminus -/
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intro n hn C _ _ X Y K L f h; exact ⟨⌊n⌋, h⟩⟩
/- dershift -/
theorem proof6 : obligation6 := ⟨by unfold meaningful6; je_m, by
  unfold claim6; intro n hn C _ _ X Y K L f; rintro ⟨a, h⟩
  let := HasDerivedCategory.standard C
  have := h
  exact ⟨a - ⌊n⌋, DerivedCategory.TStructure.t.isGE_shift X a ⌊n⌋ (a - ⌊n⌋) (by omega)⟩⟩
/- dercone -/
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intro n hn C _ _ X Y K L f
  let := HasDerivedCategory.standard C
  exact DerivedCategory.mappingCone_triangle_distinguished f⟩
/- derplus -/
theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; intro n hn C _ _ X Y K L f; rintro ⟨a, h⟩
  let := HasDerivedCategory.standard C
  have := h
  exact ⟨a, (inferInstance : (DerivedCategory.Q.obj (K : CochainComplex C ℤ)).IsGE a)⟩⟩
/- deriso -/
theorem proof9 : obligation9 := ⟨by unfold meaningful9; je_m, by
  unfold claim9; intro n hn C _ _ X Y f hf A B g e; cases e; have := hf; infer_instance⟩
/- derdelta -/
theorem proof10 : obligation10 := ⟨by unfold meaningful10; je_m, by
  unfold claim10; intro n hn C _ _ T hT Y; rintro ⟨rfl, h⟩
  let := HasDerivedCategory.standard C
  exact (DerivedCategory.HomologySequence.exact₃ T hT ⌊n⌋ _ rfl).mono_g (h.eq_of_src _ _)⟩
/- derthird -/
theorem proof11 : obligation11 := ⟨by unfold meaningful11; je_m, by
  unfold claim11; intro n hn C _ _ T hT Y; rintro ⟨h, rfl⟩
  let := HasDerivedCategory.standard C
  exact (DerivedCategory.homologyFunctor C ⌊n⌋).map_isZero ((Pretriangulated.Triangle.isZero₃_iff_isIso₁ T hT).2 h)⟩
/- dersingle -/
theorem proof12 : obligation12 := ⟨by unfold meaningful12; intro _ _ _ _ _ _ _ _ _ h; exact h, by
  unfold claim12; rintro C _ _ T X Y Z f g h rfl
  let := HasDerivedCategory.standard C
  rw [dite_eq_left h]; exact h.2.singleTriangle_distinguished⟩
/- derses -/
theorem proof13 : obligation13 := ⟨by unfold meaningful13; intro _ _ _ _ _ _ _ _ _ h; exact h, by
  unfold claim13; rintro C _ _ T K L M u v h rfl
  let := HasDerivedCategory.standard C
  rw [dite_eq_left h]; exact DerivedCategory.triangleOfSES_distinguished h.2⟩

end GapDeviceJE7.Proofs
