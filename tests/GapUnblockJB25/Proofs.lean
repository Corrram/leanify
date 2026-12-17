import GapUnblockJB25.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB25.Proofs
open GapUnblockJB25 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; rintro X _ C D K ⟨_, rfl⟩ e ⟨n, i, rfl⟩
  rw [Set.disjoint_iff_inter_eq_empty.1 (Topology.RelCWComplex.disjointBase n i)]; exact Set.ext fun a => ⟨fun h => absurd h (Set.notMem_empty a), fun h => absurd trivial h⟩⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro S T f h; have := h; exact CategoryTheory.isIso_of_reflects_iso f Sequential.sequentialToTop⟩
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro S T f h; have := h; exact CategoryTheory.isIso_of_reflects_iso f CompactlyGenerated.compactlyGeneratedToTop⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro S T f h
  refine (TopCat.epi_iff_surjective _).2 fun y => ?_
  by_contra hy
  let _ : TopologicalSpace Prop := ⊤
  have : IndiscreteTopology Prop := ⟨rfl⟩
  let g (p : T → Prop) : T ⟶ AlexDisc.of Prop := CategoryTheory.ConcreteCategory.ofHom (C := AlexDisc) ⟨p, continuous_of_indiscreteTopology⟩
  have h1 : CategoryTheory.CategoryStruct.comp f (g fun z => ∃ x, CategoryTheory.ConcreteCategory.hom f x = z) = CategoryTheory.CategoryStruct.comp f (g fun _ => True) := by
    ext x; exact (iff_of_true ⟨x, rfl⟩ trivial : (∃ z, CategoryTheory.ConcreteCategory.hom f z = CategoryTheory.ConcreteCategory.hom f x) ↔ True)
  have h2 := CategoryTheory.ConcreteCategory.congr_hom ((CategoryTheory.cancel_epi f).1 h1) y
  exact hy (of_eq_true h2)⟩
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro S T f h
  refine (TopCat.epi_iff_surjective _).2 fun y => ?_
  by_contra hy
  let _ : UniformSpace Prop := ⊤
  let g (p : T → Prop) : T ⟶ UniformSpaceCat.of Prop := CategoryTheory.ConcreteCategory.ofHom (C := UniformSpaceCat) ⟨p, le_top⟩
  have h1 : CategoryTheory.CategoryStruct.comp f (g fun z => ∃ x, CategoryTheory.ConcreteCategory.hom f x = z) = CategoryTheory.CategoryStruct.comp f (g fun _ => True) := by
    ext x; exact (iff_of_true ⟨x, rfl⟩ trivial : (∃ z, CategoryTheory.ConcreteCategory.hom f z = CategoryTheory.ConcreteCategory.hom f x) ↔ True)
  have h2 := CategoryTheory.ConcreteCategory.congr_hom ((CategoryTheory.cancel_epi f).1 h1) y
  exact hy (of_eq_true h2)⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intro S T f h; have := h; exact CategoryTheory.isIso_of_reflects_iso f (CategoryTheory.forget₂ CpltSepUniformSpace.{0} UniformSpaceCat.{0})⟩
open CategoryTheory in
/-- The unit of a reflection at an object of the full subcategory is an isomorphism. -/
theorem unit_iso {C D : Type*} [Category C] [Category D] {F : C ⥤ D} {G : D ⥤ C} (h : F ⊣ G) [G.Full] [G.Faithful] (Y : D) :
    IsIso (h.unit.app (G.obj Y)) :=
  isIso_of_comp_hom_eq_id (G.map (h.counit.app Y)) (h.right_triangle_components Y)
theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; rintro Y _ rfl
  exact unit_iso UniformSpaceCat.adj Y⟩
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intro S T f h; have := h; exact CategoryTheory.Functor.map_isIso UniformSpaceCat.completionFunctor f⟩
theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; exact fun V W f => f.2⟩
theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9; intro V W f h
  have := h
  refine AddMonoidHomClass.isometry_of_norm ((CategoryTheory.forget₂ SemiNormedGrp₁.{0} SemiNormedGrp.{0}).map f).hom fun x => le_antisymm (f.2 x) ?_
  have e : (CategoryTheory.inv f) (f x) = x := congrArg (fun g => (CategoryTheory.ConcreteCategory.hom g) x) (CategoryTheory.IsIso.hom_inv_id f)
  calc ‖x‖ = ‖(CategoryTheory.inv f) (f x)‖ := by rw [e]
    _ ≤ ‖f x‖ := (CategoryTheory.inv f).2 _⟩

end GapUnblockJB25.Proofs
