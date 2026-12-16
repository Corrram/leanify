import GapCatJD48.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapCatJD48.Proofs
open GapCatJD48 Leanify.Types CategoryTheory


section
variable {C E : Type} [Leanify.Types.SmallCategory C] [TypeFamilyOf C E] [VDFunctorFamilyOf C E]
theorem in_surj (F : C ⥤ FintypeCat.{0}) (i : F ⋙ FintypeCat.incl ≅ VDFun C E) {X : C} (x : E) (hx : fibreIndexOf (ι := C) x = X) :
    ∃ y : F.obj X, VDIn (E := E) X (i.hom.app X y) = x := by
  subst hx
  obtain ⟨y, hy⟩ : ∃ y, i.hom.app (fibreIndexOf (ι := C) x) y = (famEquivOf C E x).2 := by
    refine ⟨i.inv.app _ (famEquivOf C E x).2, ?_⟩
    have q := congrArg (fun t => t (famEquivOf C E x).2) (i.inv_hom_id_app (fibreIndexOf (ι := C) x))
    exact q
  exact ⟨y, (congrArg (VDIn (E := E) _) hy).trans (VDIn_self x)⟩
theorem in_inj (F : C ⥤ FintypeCat.{0}) (i : F ⋙ FintypeCat.incl ≅ VDFun C E) {X : C} {y z : F.obj X}
    (h : VDIn (E := E) X (i.hom.app X y) = VDIn (E := E) X (i.hom.app X z)) : y = z := by
  have h := VDIn_injective X h
  have q := fun w => congrArg (fun t => t w) (i.hom_inv_id_app X)
  have h := congrArg (i.inv.app X) h
  exact (q y).symm.trans (h.trans (q z))
theorem fiberFunctor_of_iso [PreGaloisCategory C] {F G : C ⥤ FintypeCat.{0}} (e : G ≅ F) [PreGaloisCategory.FiberFunctor G] : PreGaloisCategory.FiberFunctor F where
  preservesTerminalObjects := Limits.preservesLimitsOfShape_of_natIso e
  preservesPullbacks := Limits.preservesLimitsOfShape_of_natIso e
  preservesFiniteCoproducts := ⟨fun _ => Limits.preservesColimitsOfShape_of_natIso e⟩
  preservesEpis := ⟨fun f hf => by
    have : F.map f = e.inv.app _ ≫ G.map f ≫ e.hom.app _ := by simp
    rw [this]
    infer_instance⟩
  preservesQuotientsByFiniteGroups _ _ _ := Limits.preservesColimitsOfShape_of_natIso e
  reflectsIsos := reflectsIsomorphisms_of_iso e
theorem fiberFunctor_of_fam [PreGaloisCategory C] [JDFiberFunctorOf C E] (F : C ⥤ FintypeCat.{0}) (i : F ⋙ FintypeCat.incl ≅ VDFun C E) :
    Nonempty (PreGaloisCategory.FiberFunctor F) := by
  obtain ⟨G, ⟨e⟩, ⟨h⟩⟩ := JDFiberFunctorOf.exists_fiber (C := C) (E := E)
  exact ⟨fiberFunctor_of_iso (((Functor.FullyFaithful.ofFullyFaithful FintypeCat.incl).whiskeringRight C).preimageIso (e ≪≫ i.symm))⟩
end
/- fundgalois -/
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro C _ _ E _ _ _ G _ _ _ _ a X _ x y ⟨h, _⟩
  exact h⟩
/- fundnat -/
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro C _ _ E _ _ _ G _ _ _ _ a X _ x y ⟨_, F, m, i, h, k⟩
  exact ⟨F, m, i, h, k.toIsNaturalSMul⟩⟩
/- fundtrans -/
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro C _ _ E _ _ _ G _ _ _ _ a X hX x y ⟨_, F, m, i, h, k⟩ ⟨⟨_, hx⟩, ⟨_, hy⟩⟩
  obtain ⟨u, hu⟩ := in_surj F i x hx
  obtain ⟨v, hv⟩ := in_surj F i y hy
  obtain ⟨hF⟩ := fiberFunctor_of_fam F i
  have : PreGaloisCategory.IsConnected X := hX
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G u v
  exact ⟨g, by rw [← hu, h, hg, hv]⟩⟩
/- fundfaithful -/
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro C _ _ E _ _ _ G _ _ _ _ a g ⟨_, F, m, i, h, k⟩ hg
  exact k.non_trivial' g (fun X x => in_inj F i ((h g X x).symm.trans (hg _)))⟩

end GapCatJD48.Proofs
