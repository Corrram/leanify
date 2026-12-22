import GapUnblockJB30.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB30.Proofs
open GapUnblockJB30 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro S h; have : Finite (JBProfiniteQuotLimitOf S).toTop := h
  exact Finite.of_equiv _ (CompHausLike.homeoOfIso (Profinite.isoAsLimitConeLift S)).toEquiv.symm⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro S T R f g h x
  obtain ⟨y, hy⟩ := h (CategoryTheory.ConcreteCategory.hom f x)
  exact ⟨⟨(x, y), hy.symm⟩, rfl⟩⟩
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro S T R f g h a b hab
  have ha := a.2; have hb := b.2
  have h2 : a.1.2 = b.1.2 := hab
  refine Subtype.ext (Prod.ext (h ?_) h2)
  exact ha.trans ((congrArg (CategoryTheory.ConcreteCategory.hom g) h2).trans hb.symm)⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro S T R f g h x
  obtain ⟨y, hy⟩ := h (CategoryTheory.ConcreteCategory.hom f x)
  exact ⟨⟨(x, y), hy.symm⟩, rfl⟩⟩
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro S T R f g h a b hab
  have ha := a.2; have hb := b.2
  have h2 : a.1.2 = b.1.2 := hab
  refine Subtype.ext (Prod.ext (h ?_) h2)
  exact ha.trans ((congrArg (CategoryTheory.ConcreteCategory.hom g) h2).trans hb.symm)⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intro S; infer_instance⟩
theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intro X Y f h; have := h; exact CategoryTheory.Functor.map_isIso topToLocale f⟩
theorem jbcounitmono (L : Locale.{0}) : CategoryTheory.Mono (Locale.adjunctionTopToLocalePT.counit.app L) := by
  constructor
  intro Z g h e
  have e2 := congrArg (fun k => k.unop) e
  apply Quiver.Hom.unop_inj
  apply CategoryTheory.ConcreteCategory.hom_ext
  intro u
  obtain ⟨u, w, rfl⟩ := u
  exact CategoryTheory.ConcreteCategory.congr_hom e2 w
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intro X L h; subst h
  have hm := jbcounitmono L
  have t := Locale.adjunctionTopToLocalePT.right_triangle_components L
  have : Locale.pt.IsRightAdjoint := Locale.adjunctionTopToLocalePT.isRightAdjoint
  have h1 : CategoryTheory.Mono (Locale.pt.map (Locale.adjunctionTopToLocalePT.counit.app L)) := inferInstance
  have h2 : CategoryTheory.IsIso (Locale.pt.map (Locale.adjunctionTopToLocalePT.counit.app L)) := by
    have : CategoryTheory.IsSplitEpi (Locale.pt.map (Locale.adjunctionTopToLocalePT.counit.app L)) := ⟨⟨_, t⟩⟩
    exact CategoryTheory.isIso_of_mono_of_isSplitEpi _
  exact CategoryTheory.isIso_of_comp_hom_eq_id _ t⟩
theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; intro L M f h; have := h; exact CategoryTheory.Functor.map_isIso Locale.pt f⟩
theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9; intro X L h; subst h
  have hm := jbcounitmono (topToLocale.obj X)
  have t := Locale.adjunctionTopToLocalePT.left_triangle_components X
  have : CategoryTheory.IsSplitEpi (Locale.adjunctionTopToLocalePT.counit.app (topToLocale.obj X)) := ⟨⟨_, t⟩⟩
  exact CategoryTheory.isIso_of_mono_of_isSplitEpi _⟩
theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10; intro L F _ _; exact jbcounitmono L⟩
theorem proof11 : obligation11 := ⟨True.intro, by
  unfold claim11; intro Y X h; subst h
  exact inferInstanceAs (CategoryTheory.IsIso (DeltaGenerated.coreflectorAdjunction.counit.app (DeltaGenerated.deltaGeneratedToTop.obj X)))⟩
theorem jbdeltamono (X : TopCat.{0}) : CategoryTheory.Mono (DeltaGenerated.coreflectorAdjunction.counit.app X) := by
  rw [TopCat.mono_iff_injective]
  exact fun a b h => h
theorem proof12 : obligation12 := ⟨True.intro, by
  unfold claim12; intro X; exact jbdeltamono X⟩
theorem proof13 : obligation13 := ⟨True.intro, by
  unfold claim13; intro X Y f h
  have := h; have := jbdeltamono X
  have n := DeltaGenerated.coreflectorAdjunction.counit.naturality f
  have m := CategoryTheory.mono_comp (DeltaGenerated.coreflectorAdjunction.counit.app X) f
  have m2 : CategoryTheory.Mono (CategoryTheory.CategoryStruct.comp (DeltaGenerated.deltaGeneratedToTop.map (TopCat.toDeltaGenerated.map f)) (DeltaGenerated.coreflectorAdjunction.counit.app Y)) := by
    have e : _ = CategoryTheory.CategoryStruct.comp (DeltaGenerated.coreflectorAdjunction.counit.app X) f := n
    rw [← e] at m; exact m
  exact CategoryTheory.mono_of_mono _ (DeltaGenerated.coreflectorAdjunction.counit.app Y)⟩
theorem proof14 : obligation14 := ⟨by
  unfold meaningful14; intro x y z h; have := h; exact (TopCat.homeoOfIso (CategoryTheory.asIso z)).isEmbedding, by
  unfold claim14; intro A X f h
  have := h
  have e : Topology.IsEmbedding (CategoryTheory.ConcreteCategory.hom (C := TopCat.{0}) f) := (TopCat.homeoOfIso (CategoryTheory.asIso f)).isEmbedding
  have e2 : JBTopPairOfEmbOf f = TopPair.of f e := by unfold JBTopPairOfEmbOf; rw [dite_eq_left e]
  have : ∀ P : TopPair.{0}, P = TopPair.of f e → CategoryTheory.IsIso (TopPair.map (X := P)) := by rintro _ rfl; exact h
  exact this _ e2⟩

end GapUnblockJB30.Proofs
