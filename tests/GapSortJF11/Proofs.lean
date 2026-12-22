import GapSortJF11.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSortJF11.Proofs
open GapSortJF11 Leanify.Types CategoryTheory

/- sheafiso -/
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro C _ A _ J F G α h; have := h.1; exact (CategoryTheory.Presheaf.isSheaf_of_iso_iff (CategoryTheory.asIso (JFPreMap C α))).1 h.2⟩
/- isoinverted -/
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro C _ A _ J F G α h; have := h; exact CategoryTheory.MorphismProperty.of_isIso (CategoryTheory.GrothendieckTopology.W J) (JFPreMap C α)⟩
/- invertedsheaves -/
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro C _ A _ J F G α h
  have e := (CategoryTheory.GrothendieckTopology.W_sheafToPresheaf_map_iff_isIso J (F₁ := ⟨F, h.1⟩) (F₂ := ⟨G, h.2.1⟩) ⟨α⟩).1 h.2.2
  exact inferInstanceAs (IsIso ((CategoryTheory.sheafToPresheaf J A).map (X := ⟨F, h.1⟩) (Y := ⟨G, h.2.1⟩) ⟨α⟩))⟩
/- sheafification -/
theorem proof3 : obligation3 := ⟨by unfold meaningful3; intros; rename_i h; exact h, by
  unfold claim3; intro C _ A _ J F G α h; have := h
  exact VDDite (fun P => CategoryTheory.Presheaf.IsSheaf J (JFPre C P)) ⟨uop_built, h⟩ ((CategoryTheory.presheafToSheaf J A).obj (JFPre C F)).property⟩
/- sheafifymorphism -/
theorem proof4 : obligation4 := ⟨by unfold meaningful4; intros; rename_i h; exact h.1, by
  unfold claim4; intro C _ A _ J F G α h; have := h.1
  have e : IsIso (CategoryTheory.toSheafify J (JFPre C F)) := CategoryTheory.isIso_toSheafify J h.2
  refine VDDite (fun f => IsIso f) ⟨uop_built, h.1⟩ ?_; infer_instance⟩
/- sheafifyinverted -/
theorem proof5 : obligation5 := ⟨by unfold meaningful5; intros; rename_i h; exact h, by
  unfold claim5; intro C _ A _ J F G α h; have := h
  have k := CategoryTheory.GrothendieckTopology.W_toSheafify J (JFPre C F)
  have key : ∀ (G : UFunctorOf Cᵒᵖ A) (p : F = (UOppositeOf.toOp (C := C) (O := Cᵒᵖ)).comp (JFPre C F)) (e : (UOppositeOf.toOp (C := C) (O := Cᵒᵖ)).comp (CategoryTheory.sheafify J (JFPre C F)) = G),
      CategoryTheory.GrothendieckTopology.W J (JFPreMap C (CategoryTheory.eqToHom p ≫ CategoryTheory.Functor.whiskerLeft (UOppositeOf.toOp (C := C) (O := Cᵒᵖ)) (CategoryTheory.toSheafify J (JFPre C F)) ≫ CategoryTheory.eqToHom e)) := by
    rintro _ p rfl
    have q : CategoryTheory.eqToHom p ≫ CategoryTheory.Functor.whiskerLeft (UOppositeOf.toOp (C := C) (O := Cᵒᵖ)) (CategoryTheory.toSheafify J (JFPre C F)) ≫ CategoryTheory.eqToHom rfl = CategoryTheory.Functor.whiskerLeft (UOppositeOf.toOp (C := C) (O := Cᵒᵖ)) (CategoryTheory.toSheafify J (JFPre C F)) := (CategoryTheory.Category.id_comp _).trans (CategoryTheory.Category.comp_id _)
    rw [q]; exact k
  exact VDDite (fun f => CategoryTheory.GrothendieckTopology.W J (JFPreMap C f)) ⟨uop_built, h⟩ (key _ _ _)⟩
/- weaksheafify -/
theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intro C _ A _ J F G α h; have := h; exact (inferInstance : CategoryTheory.HasWeakSheafify J A)⟩
/- globalsections -/
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intro C _ A _ J F G α h; exact h.1⟩
/- sheafcoarser -/
theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; intros; rename_i h; exact fun E X S hS => h.2 E S (h.1 X hS)⟩

end GapSortJF11.Proofs
