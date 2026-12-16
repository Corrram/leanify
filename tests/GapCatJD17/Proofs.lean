import GapCatJD17.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapCatJD17.Proofs
open GapCatJD17 Leanify.Types CategoryTheory

theorem iso_iota {C I J : Type} [Leanify.Types.SmallCategory C] [HasCoproductsOf C] (X : I → C) (p : I → J) (i : I) (hp : Function.Injective p) :
    IsIso (GradedObject.ιMapObj (C := C) X p i (p i) rfl) := by
  refine ⟨GradedObject.descMapObj (C := C) X p (fun i' h => eqToHom (congrArg X (hp h))), ?_, ?_⟩
  · simp
  · apply GradedObject.mapObj_ext
    intro i' h
    obtain rfl := hp h
    simp
/- gradedhas -/
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intros
  intro j
  infer_instance⟩
/- gradediota -/
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C _ _ I J X Y f p _ i hp
  exact iso_iota X p i hp⟩
/- gradedobj -/
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro C _ _ I J X Y f p j i ⟨hp, hj⟩
  subst hj
  have := iso_iota X p i hp
  exact ⟨(asIso (GradedObject.ιMapObj (C := C) X p i (p i) rfl)).symm⟩⟩
/- gradedmap -/
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro C _ _ I J X Y f p j i ⟨hp, hj, hf⟩
  subst hj
  have := iso_iota X p i hp
  have := iso_iota Y p i hp
  have e := GradedObject.ι_mapMap (C := C) (X := X) (Y := Y) f p i (p i) rfl
  have h : IsIso (GradedObject.ιMapObj (C := C) X p i (p i) rfl ≫ GradedObject.mapMap (C := C) (X := X) (Y := Y) f p (p i)) := by
    rw [e]; infer_instance
  exact IsIso.of_isIso_comp_left (GradedObject.ιMapObj (C := C) X p i (p i) rfl) _⟩
/- gradedtensorable -/
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  intros
  intro j
  infer_instance⟩
/- gradedtensorat -/
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5
  intro C _ _ _ M _ X Y Z n h
  rw [h]⟩
/- gradediotatensor -/
theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6
  intro C _ _ _ M _ X Y Z m n ⟨h, hZ⟩
  subst hZ
  exact ⟨@asIso _ _ _ _ _ h⟩⟩
/- gradedsingle -/
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7
  intro C _ _ _ M _ Z n A h
  subst h
  simp [GradedObject.single]⟩
/- gradedsingleother -/
theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8
  classical
  intro C _ _ _ M _ Z m n A ⟨h, hn⟩
  subst h
  exact ⟨GradedObject.isInitialSingleObjApply n A m hn⟩⟩
/- gradedunit -/
theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9
  classical
  intro C _ _ _ M _ Z m n ⟨h, hn⟩
  subst h
  exact ⟨GradedObject.isInitialSingleObjApply 0 (MonoidalCategoryStruct.tensorUnit C) m (fun h0 => hn (by rw [h0, zero_add]))⟩⟩
/- gradedtensorhom -/
theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10
  intro C _ _ _ M _ X Y f g n h
  obtain rfl : f = fun i => 𝟙 (X i) := funext fun q => (h q).1
  obtain rfl : g = fun i => 𝟙 (Y i) := funext fun q => (h q).2
  have e := congrFun (GradedObject.Monoidal.id_tensorHom_id (I := M) (C := C) X Y) n
  have h' : IsIso (GradedObject.Monoidal.tensorHom (I := M) (C := C) (𝟙 X) (𝟙 Y) n) := by
    rw [e]; exact (inferInstanceAs (IsIso (𝟙 (GradedObject.Monoidal.tensorObj (I := M) (C := C) X Y n))))
  exact h'⟩

end GapCatJD17.Proofs
