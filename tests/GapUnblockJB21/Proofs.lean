import GapUnblockJB21.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB21.Proofs
open GapUnblockJB21 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro S T f h; have := h; exact CategoryTheory.Functor.map_isIso ProfiniteGrp.profiniteCompletion f⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro G h
  have : Finite G := h
  exact Finite.of_surjective _ (ProfiniteGrp.toLimit_surjective G)⟩
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; exact fun V W f => SemiNormedGrp.explicitCokernelπ_surjective⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; exact fun V W f => SemiNormedGrp.normNoninc_explicitCokernelπ f⟩
theorem proof4 : obligation4 := ⟨by
  unfold meaningful4; exact fun _ _ _ _ _ h => h, by
  unfold claim4; intro U V W f g h; rw [dite_eq_left h]; exact SemiNormedGrp.explicitCokernelDesc_norm_le h⟩
theorem proof5 : obligation5 := ⟨by
  unfold meaningful5; exact fun _ _ _ _ _ h _ => h, by
  unfold claim5; intro U V W f g h hg y; rw [dite_eq_left h]
  obtain ⟨x, rfl⟩ := hg y
  exact ⟨SemiNormedGrp.explicitCokernelπ f x, SemiNormedGrp.explicitCokernelπ_desc_apply x⟩⟩
theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; exact fun V W f => NormedAddGroupHom.NormNoninc.normNoninc_iff_norm_le_one⟩
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; exact fun V => inferInstanceAs (CompleteSpace (UniformSpace.Completion V))⟩
theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; exact fun V => inferInstanceAs (T0Space (UniformSpace.Completion V))⟩
theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9; exact fun V => UniformSpace.Completion.coe_isometry⟩
theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10; exact fun V W f => NormedAddGroupHom.norm_completion f.hom⟩
theorem proof11 : obligation11 := ⟨by
  unfold meaningful11; exact fun _ _ _ h1 h2 _ => ⟨h1, h2⟩, by
  unfold claim11; intro V W f h1 h2 h y
  have := h1; have := h2
  rw [dite_eq_left (⟨h1, h2⟩ : CompleteSpace W.carrier ∧ T0Space W.carrier)]
  obtain ⟨x, rfl⟩ := h y
  exact ⟨SemiNormedGrp.completion.incl x, congrArg (fun g => (CategoryTheory.ConcreteCategory.hom g) x) (SemiNormedGrp.completion.lift_comp_incl f)⟩⟩
theorem proof12 : obligation12 := ⟨by
  unfold meaningful12; exact fun _ _ _ _ _ h _ => h, by
  unfold claim12; intro E _ F _ f h hs y
  rw [dite_eq_left h]
  obtain ⟨x, rfl⟩ := hs y
  exact ⟨x, congrFun (Classical.choose_spec h) x⟩⟩
open CategoryTheory in
/-- A morphism of pairs with two isomorphisms as components is one. -/
theorem pair_iso {X Y : TopPair.{0}} (f : X ⟶ Y) (h1 : IsIso (TopPair.Hom.fst f)) (h2 : IsIso (TopPair.Hom.snd f)) : IsIso f := by
  have := h1; have := h2
  have : IsIso f.hom := Arrow.isIso_of_isIso_left_of_isIso_right f.hom
  have : IsIso ((MorphismProperty.Comma.forget (𝟭 TopCat) (𝟭 TopCat) TopCat.isEmbedding ⊤ ⊤).map f) := this
  exact isIso_of_reflects_iso f (MorphismProperty.Comma.forget _ _ _ _ _)
theorem proof13 : obligation13 := ⟨True.intro, by
  unfold claim13; exact fun X Y f h => pair_iso f h.1 h.2⟩
theorem proof14 : obligation14 := ⟨True.intro, by
  unfold claim14; exact fun X => (TopCat.mono_iff_injective _).2 X.isEmbedding_map.injective⟩
open CategoryTheory in
/-- Two morphisms to a pair that agree after the inclusion of the pair of its first space and the empty space are equal. -/
theorem pair_j (X : TopPair.{0}) : Mono (TopPair.j X) := by
  refine ⟨fun g h e => ?_⟩
  have e1 : TopPair.Hom.fst g = TopPair.Hom.fst h := by
    have := congrArg TopPair.Hom.fst e
    change TopPair.Hom.fst g ≫ 𝟙 _ = TopPair.Hom.fst h ≫ 𝟙 _ at this
    simpa using this
  refine MorphismProperty.Comma.Hom.ext ?_ e1
  ext x; exact (TopPair.Hom.snd g x).elim
theorem proof15 : obligation15 := ⟨True.intro, by
  unfold claim15; exact fun X => pair_j X⟩
theorem proof16 : obligation16 := ⟨True.intro, by
  unfold claim16; exact fun X => inferInstanceAs (CategoryTheory.IsIso (CategoryTheory.CategoryStruct.id X))⟩
theorem proof17 : obligation17 := ⟨True.intro, by
  unfold claim17; intro X _ A hA
  exact TopCat.isIso_of_bijective_of_isOpenMap _ ⟨Subtype.val_injective, fun x => ⟨⟨x, (hA x).2 trivial⟩, rfl⟩⟩ (by
    have : A = Set.univ := Set.ext hA
    subst this; exact isOpen_univ.isOpenMap_subtype_val)⟩
theorem proof18 : obligation18 := ⟨True.intro, by
  unfold claim18; exact fun X Y f g ⟨h⟩ => ⟨h.symm⟩⟩
theorem proof19 : obligation19 := ⟨True.intro, by
  unfold claim19; exact fun X Y f g h ⟨⟨a⟩, ⟨b⟩⟩ => ⟨a.trans b⟩⟩

end GapUnblockJB21.Proofs
