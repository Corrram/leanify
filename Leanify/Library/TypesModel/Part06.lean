import Leanify.Library.TypesModel.Base

namespace Leanify.Types
variable {α β : Type}

section
open CategoryTheory CategoryTheory.Limits
/-- A local section over the composite of two functors. -/
structure PresheafDirectImageData (X : Type) [SmallCategory X] where
  Y : Type
  Z : Type
  [a : SmallCategory Y]
  [b : SmallCategory Z]
  F : X ⥤ Y
  G : Y ⥤ Z
  R : Xᵒᵖ ⥤ RingCat.{0}
  S : Yᵒᵖ ⥤ RingCat.{0}
  T : Zᵒᵖ ⥤ RingCat.{0}
  f : R ⟶ F.op ⋙ S
  g : S ⟶ G.op ⋙ T
  M : PresheafOfModules.{0} T
  U : Xᵒᵖ
  z : M.obj (G.op.obj (F.op.obj U))
/-- Double presheaf pushforward datum. -/
noncomputable abbrev PresheafDoubleImage (X : Type) [SmallCategory X] : Type 1 :=
  PresheafDirectImageData X
/-- Section of a double presheaf pushforward. -/
noncomputable abbrev PresheafDoubleImageValue (X : Type) [SmallCategory X] : Type 1 :=
  Σ d : PresheafDirectImageData X, letI := d.a; letI := d.b; d.M.obj (d.G.op.obj (d.F.op.obj d.U))
noncomputable abbrev PresheafDoubleImageCompare {X : Type} [SmallCategory X] (x : PresheafDoubleImage X) : PresheafDoubleImageValue X := letI := x.a; letI := x.b; ⟨x,((PresheafOfModules.pushforwardComp x.f x.g).hom.app x.M).app x.U x.z⟩
noncomputable abbrev PresheafDoubleImageInput {X : Type} [SmallCategory X] (x : PresheafDoubleImage X) : PresheafDoubleImageValue X := letI := x.a; letI := x.b; ⟨x,x.z⟩
end
section
open CategoryTheory CategoryTheory.Limits
/-- A map of module presheaves and two composable extensions of scalars. -/
structure PresheafInverseImageData (X : Type) [SmallCategory X] where
  Y : Type
  Z : Type
  [a : SmallCategory Y]
  [b : SmallCategory Z]
  F : X ⥤ Y
  G : Y ⥤ Z
  R : Xᵒᵖ ⥤ RingCat.{0}
  S : Yᵒᵖ ⥤ RingCat.{0}
  T : Zᵒᵖ ⥤ RingCat.{0}
  f : R ⟶ F.op ⋙ S
  g : S ⟶ G.op ⋙ T
  M : PresheafOfModules.{0} R
  N : PresheafOfModules.{0} R
  h : M ⟶ N
/-- Double presheaf pullback diagram. -/
noncomputable abbrev PresheafDoublePullback (X : Type) [SmallCategory X] : Type 1 :=
  PresheafInverseImageData X
/-- Comparison arrow of double pullbacks. -/
noncomputable abbrev PresheafDoublePullbackArrow (X : Type) [SmallCategory X] : Type 1 :=
  Σ d : PresheafInverseImageData X, letI := d.a; letI := d.b; (((PresheafOfModules.pullback d.f ⋙ PresheafOfModules.pullback d.g).obj d.M) ⟶ (PresheafOfModules.pullback (F := d.F ⋙ d.G) (d.f ≫ Functor.whiskerLeft d.F.op d.g)).obj d.N)
noncomputable abbrev PresheafDoublePullbackThenCompare {X : Type} [SmallCategory X] (x : PresheafDoublePullback X) : PresheafDoublePullbackArrow X := letI := x.a; letI := x.b; let e := PresheafOfModules.pullbackComp.{0} x.f x.g; ⟨x, (PresheafOfModules.pullback x.f ⋙ PresheafOfModules.pullback x.g).map x.h ≫ e.hom.app x.N⟩
noncomputable abbrev PresheafDoublePullbackAfterCompare {X : Type} [SmallCategory X] (x : PresheafDoublePullback X) : PresheafDoublePullbackArrow X := letI := x.a; letI := x.b; let e := PresheafOfModules.pullbackComp.{0} x.f x.g; ⟨x,e.hom.app x.M ≫ (PresheafOfModules.pullback (F := x.F ⋙ x.G) (x.f ≫ Functor.whiskerLeft x.F.op x.g)).map x.h⟩
end
section
open CategoryTheory CategoryTheory.Limits
/-- A morphism of presheaves of modules. -/
structure PresheafIdentityData (X : Type) [SmallCategory X] where
  R : Xᵒᵖ ⥤ RingCat.{0}
  M : PresheafOfModules.{0} R
  N : PresheafOfModules.{0} R
  h : M ⟶ N
/-- Module presheaf arrow. -/
noncomputable abbrev PresheafIdentityInput (X : Type) [SmallCategory X] : Type 1 :=
  PresheafIdentityData X
/-- Parallel module presheaf arrow. -/
noncomputable abbrev PresheafIdentityValue (X : Type) [SmallCategory X] : Type 1 :=
  Σ d : PresheafIdentityData X, d.M ⟶ d.N
noncomputable abbrev PresheafIdentityOriginal {X : Type} [SmallCategory X] (x : PresheafIdentityInput X) : PresheafIdentityValue X := ⟨x,x.h⟩
noncomputable abbrev PresheafIdentityPullback {X : Type} [SmallCategory X] (x : PresheafIdentityInput X) : PresheafIdentityValue X := let e := PresheafOfModules.pullbackId.{0} x.R; ⟨x,e.inv.app x.M ≫ (PresheafOfModules.pullback.{0} (F := 𝟭 X) (𝟙 x.R)).map x.h ≫ e.hom.app x.N⟩
noncomputable abbrev PresheafIdentityPushforward {X : Type} [SmallCategory X] (x : PresheafIdentityInput X) : PresheafIdentityValue X := let e := PresheafOfModules.pushforwardId.{0} x.R; ⟨x,e.inv.app x.M ≫ (PresheafOfModules.pushforward.{0} (F := 𝟭 X) (𝟙 x.R)).map x.h ≫ e.hom.app x.N⟩
end
section JBWhiskeredBiconesModels
open CategoryTheory CategoryTheory.Limits
/-- a bicone and a change of index -/
abbrev JBWhiskerBiconeCone : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ z : HasZeroMorphisms C, letI := z; Σ I : Type, Σ F : I → C, Σ J : Type, Bicone F × (J ≃ I)
noncomputable abbrev JBWhiskerBiconeConeProperty (x : JBWhiskerBiconeCone) : Prop := by
  rcases x with ⟨C,c,z,I,F,J,a,g⟩
  exact let e := Bicone.whiskerToCone a g; e.hom ≫ e.inv = 𝟙 _
/-- a bicone and a change of index -/
abbrev JBWhiskerBiconeCocone : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ z : HasZeroMorphisms C, letI := z; Σ I : Type, Σ F : I → C, Σ J : Type, Bicone F × (J ≃ I)
noncomputable abbrev JBWhiskerBiconeCoconeProperty (x : JBWhiskerBiconeCocone) : Prop := by
  rcases x with ⟨C,c,z,I,F,J,a,g⟩
  exact let e := Bicone.whiskerToCocone a g; e.inv ≫ e.hom = 𝟙 _
end JBWhiskeredBiconesModels
section JBBiconeForgetfulMapsModels
open CategoryTheory CategoryTheory.Limits
/-- a bicone with its underlying cone -/
abbrev JBForgetBiconeCone : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ z : HasZeroMorphisms C, letI := z; Σ I : Type, Σ F : I → C, Bicone F
noncomputable abbrev JBForgetBiconeConeProperty (x : JBForgetBiconeCone) : Prop := by
  rcases x with ⟨C,c,z,I,F,a⟩
  exact Bicone.toConeFunctor.map (𝟙 a) = 𝟙 _
/-- a bicone with its underlying cocone -/
abbrev JBForgetBiconeCocone : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ z : HasZeroMorphisms C, letI := z; Σ I : Type, Σ F : I → C, Bicone F
noncomputable abbrev JBForgetBiconeCoconeProperty (x : JBForgetBiconeCocone) : Prop := by
  rcases x with ⟨C,c,z,I,F,a⟩
  exact Bicone.toCoconeFunctor.map (𝟙 a) = 𝟙 _
end JBBiconeForgetfulMapsModels
section JBBiconeIsomorphismsModels
open CategoryTheory CategoryTheory.Limits
/-- an isomorphism respecting the bicone legs -/
abbrev JBBiconeExtIso : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ z : HasZeroMorphisms C, letI := z; Σ I : Type, Σ F : I → C, Σ a : Bicone F, Σ d : Bicone F, {e : a.pt ≅ d.pt // (∀ j, a.ι j ≫ e.hom = d.ι j) ∧ (∀ j, e.hom ≫ d.π j = a.π j)}
noncomputable abbrev JBBiconeExtIsoProperty (x : JBBiconeExtIso) : Prop := by
  rcases x with ⟨C,c,z,I,F,a,d,e,h,k⟩
  exact let e := Bicones.ext e h k; e.hom ≫ e.inv = 𝟙 _
/-- a category with biproducts of a given shape -/
abbrev JBBiconeColimIso : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ z : HasZeroMorphisms C, letI := z; Σ I : Type, PLift (HasBiproductsOfShape I C)
noncomputable abbrev JBBiconeColimIsoProperty (x : JBBiconeColimIso) : Prop := by
  rcases x with ⟨C,c,z,I,⟨h⟩⟩
  exact let e := HasBiproductsOfShape.colimIsoLim (J := I) (C := C); e.hom ≫ e.inv = 𝟙 _
end JBBiconeIsomorphismsModels
section JBKernelArrowComparisonsModels
open CategoryTheory CategoryTheory.Limits
/-- isomorphic arrows with chosen kernels -/
abbrev JBKernelForkMapComparison : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ z : HasZeroMorphisms C, letI := z; Σ X : C, Σ Y : C, Σ f : X ⟶ Y, Σ g : X ⟶ Y, Σ a : KernelFork f, Σ d : KernelFork g, IsLimit a × IsLimit d × (Arrow.mk f ≅ Arrow.mk g)
noncomputable abbrev JBKernelForkMapComparisonProperty (x : JBKernelForkMapComparison) : Prop := by
  rcases x with ⟨C,c,z,X,Y,f,g,a,d,h,k,e⟩
  exact let e := KernelFork.mapIsoOfIsLimit h k e; e.hom ≫ e.inv = 𝟙 _
/-- isomorphic arrows with chosen cokernels -/
abbrev JBCokernelCoforkMapComparison : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ z : HasZeroMorphisms C, letI := z; Σ X : C, Σ Y : C, Σ f : X ⟶ Y, Σ g : X ⟶ Y, Σ a : CokernelCofork f, Σ d : CokernelCofork g, IsColimit a × IsColimit d × (Arrow.mk f ≅ Arrow.mk g)
noncomputable abbrev JBCokernelCoforkMapComparisonProperty (x : JBCokernelCoforkMapComparison) : Prop := by
  rcases x with ⟨C,c,z,X,Y,f,g,a,d,h,k,e⟩
  exact let e := CokernelCofork.mapIsoOfIsColimit h k e; e.inv ≫ e.hom = 𝟙 _
end JBKernelArrowComparisonsModels
section JBZeroArrowFactorizationsModels
open CategoryTheory CategoryTheory.Limits
/-- two objects and the zero arrow between them -/
abbrev JBKernelForkZeroArrow : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ z : HasZeroMorphisms C, letI := z; C × C
noncomputable abbrev JBKernelForkZeroArrowProperty (x : JBKernelForkZeroArrow) : Prop := by
  rcases x with ⟨C,c,z,X,Y⟩
  exact let h := KernelFork.IsLimit.ofι' (𝟙 X) (show 𝟙 X ≫ (0 : X ⟶ Y) = 0 from Category.id_comp _) (fun k _ => ⟨k, Category.comp_id _⟩); h.lift (KernelFork.ofι (𝟙 X) (show 𝟙 X ≫ (0 : X ⟶ Y) = 0 from Category.id_comp _)) = 𝟙 _
/-- two objects and the zero arrow between them -/
abbrev JBCokernelCoforkZeroArrow : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ z : HasZeroMorphisms C, letI := z; C × C
noncomputable abbrev JBCokernelCoforkZeroArrowProperty (x : JBCokernelCoforkZeroArrow) : Prop := by
  rcases x with ⟨C,c,z,X,Y⟩
  exact let h := CokernelCofork.IsColimit.ofπ' (𝟙 Y) (show (0 : X ⟶ Y) ≫ 𝟙 Y = 0 from Category.comp_id _) (fun k _ => ⟨k, Category.id_comp _⟩); h.desc (CokernelCofork.ofπ (𝟙 Y) (show (0 : X ⟶ Y) ≫ 𝟙 Y = 0 from Category.comp_id _)) = 𝟙 _
end JBZeroArrowFactorizationsModels
section JBFiniteChainEndpointsModels
open CategoryTheory CategoryTheory.Limits
/-- a point of a finite nonempty chain -/
abbrev JBFinInitialArrow : Type _ := Σ n : ℕ, Fin (n+1)
noncomputable abbrev JBFinInitialArrowProperty (x : JBFinInitialArrow) : Prop := by
  rcases x with ⟨n,k⟩
  exact ∀ f : (0 : Fin (n+1)) ⟶ k, f = (Fin.isInitialZero (n+1)).to k
/-- a point of a finite nonempty chain -/
abbrev JBFinTerminalArrow : Type _ := Σ n : ℕ, Fin (n+1)
noncomputable abbrev JBFinTerminalArrowProperty (x : JBFinTerminalArrow) : Prop := by
  rcases x with ⟨n,k⟩
  exact ∀ f : k ⟶ Fin.last n, f = (Fin.isTerminalLast n).from k
end JBFiniteChainEndpointsModels
section JBTransfiniteSegmentsModels
open CategoryTheory CategoryTheory.Limits
/-- a transfinite composition with a chosen stage -/
abbrev JBTransfiniteiic : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ X : C, Σ Y : C, Σ f : X ⟶ Y, Σ J : Type, Σ o : LinearOrder J, letI := o; Σ b : OrderBot J, letI := b; Σ s : SuccOrder J, letI := s; Σ w : PLift (WellFoundedLT J), letI := w.down; TransfiniteCompositionOfShape J f × J
noncomputable abbrev JBTransfiniteiicProperty (x : JBTransfiniteiic) : Prop := by
  rcases x with ⟨C,c,X,Y,f,J,o,b,s,⟨w⟩,d,j⟩
  exact let a := d.iic j; a.isoBot.inv ≫ a.incl.app ⊥ = d.F.map (homOfLE bot_le : ⊥ ⟶ j)
/-- a transfinite composition with a chosen stage -/
abbrev JBTransfiniteici : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ X : C, Σ Y : C, Σ f : X ⟶ Y, Σ J : Type, Σ o : LinearOrder J, letI := o; Σ b : OrderBot J, letI := b; Σ s : SuccOrder J, letI := s; Σ w : PLift (WellFoundedLT J), letI := w.down; TransfiniteCompositionOfShape J f × J
noncomputable abbrev JBTransfiniteiciProperty (x : JBTransfiniteici) : Prop := by
  rcases x with ⟨C,c,X,Y,f,J,o,b,s,⟨w⟩,d,j⟩
  exact let a := d.ici j; a.isoBot.inv ≫ a.incl.app ⊥ = d.incl.app j
end JBTransfiniteSegmentsModels
section JBTransfinitePresentationsModels
open CategoryTheory CategoryTheory.Limits
/-- a transfinite composite with an order automorphism -/
abbrev JBTransfiniteReindex : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ X : C, Σ Y : C, Σ f : X ⟶ Y, Σ J : Type, Σ o : LinearOrder J, letI := o; Σ b : OrderBot J, letI := b; Σ s : SuccOrder J, letI := s; Σ w : PLift (WellFoundedLT J), letI := w.down; TransfiniteCompositionOfShape J f × (J ≃o J)
noncomputable abbrev JBTransfiniteReindexProperty (x : JBTransfiniteReindex) : Prop := by
  rcases x with ⟨C,c,X,Y,f,J,o,b,s,⟨w⟩,d,e⟩
  exact let a := d.ofOrderIso e; a.isoBot.inv ≫ a.incl.app ⊥ = f
/-- a finite string of composable arrows -/
abbrev JBTransfiniteFinite : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ n : ℕ, ComposableArrows C n
noncomputable abbrev JBTransfiniteFiniteProperty (x : JBTransfiniteFinite) : Prop := by
  rcases x with ⟨C,c,n,g⟩
  exact let a := TransfiniteCompositionOfShape.ofComposableArrows g; a.isoBot.inv ≫ a.incl.app ⊥ = g.hom
end JBTransfinitePresentationsModels
section JBContinuousSegmentColimitsModels
open CategoryTheory CategoryTheory.Limits
/-- a continuous diagram with an initial segment ending at a limit stage -/
abbrev JBContinuousSegmentColimit : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ J : Type, Σ j : PartialOrder J, letI := j; Σ F : J ⥤ C, Σ _w : PLift F.IsWellOrderContinuous, Σ A : Type, Σ a : PartialOrder A, letI := a; {f : A <i J // Order.IsSuccLimit f.top}
noncomputable abbrev JBContinuousSegmentColimitProperty (x : JBContinuousSegmentColimit) : Prop := by
  rcases x with ⟨C,c,J,j,F,⟨w⟩,A,a,f,h⟩
  exact (F.isColimitOfIsWellOrderContinuous' f h).desc (f.cocone F) = 𝟙 _
end JBContinuousSegmentColimitsModels
section JBStructuredConeComparisonsModels
open CategoryTheory CategoryTheory.Limits
/-- a cone on a diagram -/
abbrev JBDiagramStructuredArrowIso : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ J : Type, Σ j : SmallCategory J, letI := j; Σ F : J ⥤ C, Cone F
noncomputable abbrev JBDiagramStructuredArrowIsoProperty (x : JBDiagramStructuredArrowIso) : Prop := by
  rcases x with ⟨C,c,J,j,F,a⟩
  exact let e := a.toStructuredArrowIsoToStructuredArrow; e.hom ≫ e.inv = 𝟙 _
/-- a cocone on a diagram -/
abbrev JBDiagramCostructuredArrowIso : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ J : Type, Σ j : SmallCategory J, letI := j; Σ F : J ⥤ C, Cocone F
noncomputable abbrev JBDiagramCostructuredArrowIsoProperty (x : JBDiagramCostructuredArrowIso) : Prop := by
  rcases x with ⟨C,c,J,j,F,a⟩
  exact let e := a.toCostructuredArrowIsoToCostructuredArrow; e.inv ≫ e.hom = 𝟙 _
end JBStructuredConeComparisonsModels
section JBConeUniversalEquivalencesModels
open CategoryTheory CategoryTheory.Limits
/-- a limit cone -/
abbrev JBDiagramConeUniversal : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ J : Type, Σ j : SmallCategory J, letI := j; Σ F : J ⥤ C, Σ a : Cone F, IsLimit a
noncomputable abbrev JBDiagramConeUniversalProperty (x : JBDiagramConeUniversal) : Prop := by
  rcases x with ⟨C,c,J,j,F,a,x⟩
  exact let e := a.isLimitEquivIsTerminal; e.symm (e x) = x
/-- a colimit cocone -/
abbrev JBDiagramCoconeUniversal : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ J : Type, Σ j : SmallCategory J, letI := j; Σ F : J ⥤ C, Σ a : Cocone F, IsColimit a
noncomputable abbrev JBDiagramCoconeUniversalProperty (x : JBDiagramCoconeUniversal) : Prop := by
  rcases x with ⟨C,c,J,j,F,a,x⟩
  exact let e := a.isColimitEquivIsInitial; e.symm (e x) = x
end JBConeUniversalEquivalencesModels
section JBStructuredArrowConeLiftsModels
open CategoryTheory CategoryTheory.Limits
/-- a cone and an index -/
abbrev JBStructuredLiftCone : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ J : Type, Σ j : SmallCategory J, letI := j; Σ F : J ⥤ C, Cone F × J
noncomputable abbrev JBStructuredLiftConeProperty (x : JBStructuredLiftCone) : Prop := by
  rcases x with ⟨C,c,J,j,F,a,k⟩
  exact let t := a.toStructuredArrowCone (𝟭 C) (𝟙 a.pt); 𝟙 _ ≫ t.π.app k = t.π.app k
/-- a cocone and an index -/
abbrev JBStructuredLiftCocone : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ J : Type, Σ j : SmallCategory J, letI := j; Σ F : J ⥤ C, Cocone F × J
noncomputable abbrev JBStructuredLiftCoconeProperty (x : JBStructuredLiftCocone) : Prop := by
  rcases x with ⟨C,c,J,j,F,a,k⟩
  exact let t := a.toCostructuredArrowCocone (𝟭 C) (𝟙 a.pt); t.ι.app k ≫ 𝟙 _ = t.ι.app k
end JBStructuredArrowConeLiftsModels
section JBArrowsToConesModels
open CategoryTheory CategoryTheory.Limits
/-- a diagram of arrows with a chosen index -/
abbrev JBFromStructuredArrow : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ J : Type, Σ j : SmallCategory J, letI := j; Σ F : J ⥤ C, Σ X : C, (J ⥤ StructuredArrow X F) × J
noncomputable abbrev JBFromStructuredArrowProperty (x : JBFromStructuredArrow) : Prop := by
  rcases x with ⟨C,c,J,j,F,X,G,k⟩
  exact let t := Cone.fromStructuredArrow F G; 𝟙 _ ≫ t.π.app k = t.π.app k
/-- a diagram of arrows with a chosen index -/
abbrev JBFromCostructuredArrow : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ J : Type, Σ j : SmallCategory J, letI := j; Σ F : J ⥤ C, Σ X : C, (J ⥤ CostructuredArrow F X) × J
noncomputable abbrev JBFromCostructuredArrowProperty (x : JBFromCostructuredArrow) : Prop := by
  rcases x with ⟨C,c,J,j,F,X,G,k⟩
  exact let t := Cocone.fromCostructuredArrow F G; t.ι.app k ≫ 𝟙 _ = t.ι.app k
end JBArrowsToConesModels
section JBArrowDiagramComparisonsModels
open CategoryTheory CategoryTheory.Limits
/-- a cone or cocone over a composite diagram -/
abbrev JBStructuredFunctorCone : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ J : Type, Σ j : SmallCategory J, letI := j; Σ F : J ⥤ C, Σ G : J ⥤ J, Cone (G ⋙ F)
noncomputable abbrev JBStructuredFunctorConeProperty (x : JBStructuredFunctorCone) : Prop := by
  rcases x with ⟨C,c,J,j,F,G,a⟩
  exact let e := G.toStructuredArrowIsoToStructuredArrow a.pt F a.π.app (fun g => a.w g); e.hom ≫ e.inv = 𝟙 _
/-- a cone or cocone over a composite diagram -/
abbrev JBStructuredFunctorCocone : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ J : Type, Σ j : SmallCategory J, letI := j; Σ F : J ⥤ C, Σ G : J ⥤ J, Cocone (G ⋙ F)
noncomputable abbrev JBStructuredFunctorCoconeProperty (x : JBStructuredFunctorCocone) : Prop := by
  rcases x with ⟨C,c,J,j,F,G,a⟩
  exact let e := G.toCostructuredArrowIsoToCostructuredArrow F a.pt a.ι.app (fun g => a.w g); e.inv ≫ e.hom = 𝟙 _
end JBArrowDiagramComparisonsModels
section JBSingletonPresentationsModels
open CategoryTheory CategoryTheory.Limits
/-- the limit presentation of an object by itself -/
abbrev JBSingletonPresentationsLimit : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; C
noncomputable abbrev JBSingletonPresentationsLimitProperty (x : JBSingletonPresentationsLimit) : Prop := by
  rcases x with ⟨C,c,X⟩
  exact let p := LimitPresentation.self.{0} X; p.isLimit.lift p.cone = 𝟙 _
/-- the colimit presentation of an object by itself -/
abbrev JBSingletonPresentationsColimit : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; C
noncomputable abbrev JBSingletonPresentationsColimitProperty (x : JBSingletonPresentationsColimit) : Prop := by
  rcases x with ⟨C,c,X⟩
  exact let p := ColimitPresentation.self.{0} X; p.isColimit.desc p.cocone = 𝟙 _
end JBSingletonPresentationsModels
section JBCanonicalDiagramPresentationsModels
open CategoryTheory CategoryTheory.Limits
/-- a diagram admitting a limit -/
abbrev JBCanonicalDiagramPresentationsLimit : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ J : Type, Σ j : SmallCategory J, letI := j; Σ F : J ⥤ C, PLift (HasLimit F)
noncomputable abbrev JBCanonicalDiagramPresentationsLimitProperty (x : JBCanonicalDiagramPresentationsLimit) : Prop := by
  rcases x with ⟨C,c,J,j,F,⟨h⟩⟩
  exact let p := LimitPresentation.limit F; p.isLimit.lift p.cone = 𝟙 _
/-- a diagram admitting a colimit -/
abbrev JBCanonicalDiagramPresentationsColimit : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ J : Type, Σ j : SmallCategory J, letI := j; Σ F : J ⥤ C, PLift (HasColimit F)
noncomputable abbrev JBCanonicalDiagramPresentationsColimitProperty (x : JBCanonicalDiagramPresentationsColimit) : Prop := by
  rcases x with ⟨C,c,J,j,F,⟨h⟩⟩
  exact let p := ColimitPresentation.colimit F; p.isColimit.desc p.cocone = 𝟙 _
end JBCanonicalDiagramPresentationsModels
section JBChangedDiagramPresentationsModels
open CategoryTheory CategoryTheory.Limits
/-- an isomorphism to a presenting diagram -/
abbrev JBChangedDiagramPresentationsLimit : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ J : Type, Σ j : SmallCategory J, letI := j; Σ X : C, Σ r : LimitPresentation J X, Σ F : J ⥤ C, F ≅ r.diag
noncomputable abbrev JBChangedDiagramPresentationsLimitProperty (x : JBChangedDiagramPresentationsLimit) : Prop := by
  rcases x with ⟨C,c,J,j,X,r,F,e⟩
  exact let p := r.changeDiag e; p.isLimit.lift p.cone = 𝟙 _
/-- an isomorphism to a presenting diagram -/
abbrev JBChangedDiagramPresentationsColimit : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ J : Type, Σ j : SmallCategory J, letI := j; Σ X : C, Σ r : ColimitPresentation J X, Σ F : J ⥤ C, F ≅ r.diag
noncomputable abbrev JBChangedDiagramPresentationsColimitProperty (x : JBChangedDiagramPresentationsColimit) : Prop := by
  rcases x with ⟨C,c,J,j,X,r,F,e⟩
  exact let p := r.changeDiag e; p.isColimit.desc p.cocone = 𝟙 _
end JBChangedDiagramPresentationsModels
section JBPreservedPresentationsModels
open CategoryTheory CategoryTheory.Limits
/-- a presentation and a limit preserving endofunctor -/
abbrev JBPreservedPresentationsLimit : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ J : Type, Σ j : SmallCategory J, letI := j; Σ X : C, Σ G : C ⥤ C, LimitPresentation J X × PLift (PreservesLimitsOfShape J G)
noncomputable abbrev JBPreservedPresentationsLimitProperty (x : JBPreservedPresentationsLimit) : Prop := by
  rcases x with ⟨C,c,J,j,X,G,r,⟨h⟩⟩
  exact let p := r.map G; p.isLimit.lift p.cone = 𝟙 _
/-- a presentation and a colimit preserving endofunctor -/
abbrev JBPreservedPresentationsColimit : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ J : Type, Σ j : SmallCategory J, letI := j; Σ X : C, Σ G : C ⥤ C, ColimitPresentation J X × PLift (PreservesColimitsOfShape J G)
noncomputable abbrev JBPreservedPresentationsColimitProperty (x : JBPreservedPresentationsColimit) : Prop := by
  rcases x with ⟨C,c,J,j,X,G,r,⟨h⟩⟩
  exact let p := r.map G; p.isColimit.desc p.cocone = 𝟙 _
end JBPreservedPresentationsModels
section JBEmptyConeMapComparisonsModels
open CategoryTheory CategoryTheory.Limits
/-- an object with terminal image -/
abbrev JBMappedEmptyCone : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ G : C ⥤ C, Σ X : C, IsTerminal (G.obj X)
noncomputable abbrev JBMappedEmptyConeProperty (x : JBMappedEmptyCone) : Prop := by
  rcases x with ⟨C,c,G,X,x⟩
  exact let e := isLimitMapConeEmptyConeEquiv G X; e (e.symm x) = x
/-- an object with initial image -/
abbrev JBMappedEmptyCocone : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ G : C ⥤ C, Σ X : C, IsInitial (G.obj X)
noncomputable abbrev JBMappedEmptyCoconeProperty (x : JBMappedEmptyCocone) : Prop := by
  rcases x with ⟨C,c,G,X,x⟩
  exact let e := isColimitMapCoconeEmptyCoconeEquiv G X; e (e.symm x) = x
end JBEmptyConeMapComparisonsModels
section JBEmptyDiagramPreservationModels
open CategoryTheory CategoryTheory.Limits
/-- an endofunctor preserving terminal objects -/
abbrev JBPreservedEmptyCone : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ G : C ⥤ C, PLift (HasTerminal C) × PLift (PreservesLimit (CategoryTheory.Functor.empty.{0} C) G)
noncomputable abbrev JBPreservedEmptyConeProperty (x : JBPreservedEmptyCone) : Prop := by
  rcases x with ⟨C,c,G,⟨h⟩,⟨k⟩⟩
  exact let p := isLimitOfHasTerminalOfPreservesLimit G; p.from (G.obj (⊤_ C)) = 𝟙 _
/-- an endofunctor preserving initial objects -/
abbrev JBPreservedEmptyCocone : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ G : C ⥤ C, PLift (HasInitial C) × PLift (PreservesColimit (CategoryTheory.Functor.empty.{0} C) G)
noncomputable abbrev JBPreservedEmptyCoconeProperty (x : JBPreservedEmptyCocone) : Prop := by
  rcases x with ⟨C,c,G,⟨h⟩,⟨k⟩⟩
  exact let p := isColimitOfHasInitialOfPreservesColimit G; p.to (G.obj (⊥_ C)) = 𝟙 _
end JBEmptyDiagramPreservationModels
section JBMappedSquareComparisonsModels
open CategoryTheory CategoryTheory.Limits
/-- a universal square with a chosen comparison -/
abbrev JBFunctorialPullbackCone : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ X : C, Σ Y : C, Σ Z : C, Σ f : X ⟶ Z, Σ g : Y ⟶ Z, Σ a : PullbackCone f g, Σ G : C ⥤ C, IsLimit (a.map G)
noncomputable abbrev JBFunctorialPullbackConeProperty (x : JBFunctorialPullbackCone) : Prop := by
  rcases x with ⟨C,c,X,Y,Z,f,g,a,G,x⟩
  exact let e := PullbackCone.isLimitMapConeEquiv a G; e (e.symm x) = x
/-- a universal square with a chosen comparison -/
abbrev JBFunctorialPushoutCocone : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ X : C, Σ Y : C, Σ Z : C, Σ f : X ⟶ Y, Σ g : X ⟶ Z, Σ a : PushoutCocone f g, Σ G : C ⥤ C, IsColimit (a.map G)
noncomputable abbrev JBFunctorialPushoutCoconeProperty (x : JBFunctorialPushoutCocone) : Prop := by
  rcases x with ⟨C,c,X,Y,Z,f,g,a,G,x⟩
  exact let e := PushoutCocone.isColimitMapCoconeEquiv a G; e (e.symm x) = x
end JBMappedSquareComparisonsModels
section JBRepresentableSquareComparisonsModels
open CategoryTheory CategoryTheory.Limits
/-- a universal square with a chosen comparison -/
abbrev JBRepresentablePullbackCone : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ X : C, Σ Y : C, Σ Z : C, Σ f : X ⟶ Z, Σ g : Y ⟶ Z, Σ a : PullbackCone f g, IsLimit a
noncomputable abbrev JBRepresentablePullbackConeProperty (x : JBRepresentablePullbackCone) : Prop := by
  rcases x with ⟨C,c,X,Y,Z,f,g,a,x⟩
  exact let e := a.isLimitCoyonedaEquiv; e.symm (e x) = x
/-- a universal square with a chosen comparison -/
abbrev JBRepresentablePushoutCocone : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ X : C, Σ Y : C, Σ Z : C, Σ f : X ⟶ Y, Σ g : X ⟶ Z, Σ a : PushoutCocone f g, IsColimit a
noncomputable abbrev JBRepresentablePushoutCoconeProperty (x : JBRepresentablePushoutCocone) : Prop := by
  rcases x with ⟨C,c,X,Y,Z,f,g,a,x⟩
  exact let e := PushoutCocone.isColimitYonedaEquiv a; e.symm (e x) = x
end JBRepresentableSquareComparisonsModels
section JBMappedMultiforkComparisonsModels
open CategoryTheory CategoryTheory.Limits
/-- a diagram whose mapped multifork is universal -/
abbrev JBEndoMultifork : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ J : MulticospanShape.{0,0}, Σ D : MulticospanIndex J C, Σ a : Multifork D, Σ F : C ⥤ C, IsLimit (a.map F)
noncomputable abbrev JBEndoMultiforkProperty (x : JBEndoMultifork) : Prop := by
  rcases x with ⟨C,c,J,D,a,F,x⟩
  exact let e := Multifork.isLimitMapEquiv a F; e (e.symm x) = x
/-- a diagram whose mapped multicofork is universal -/
abbrev JBEndoMulticofork : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ J : MultispanShape.{0,0}, Σ D : MultispanIndex J C, Σ a : Multicofork D, Σ F : C ⥤ C, IsColimit (a.map F)
noncomputable abbrev JBEndoMulticoforkProperty (x : JBEndoMulticofork) : Prop := by
  rcases x with ⟨C,c,J,D,a,F,x⟩
  exact let e := Multicofork.isColimitMapEquiv a F; e (e.symm x) = x
end JBMappedMultiforkComparisonsModels
section JBPreservedMultiforksModels
open CategoryTheory CategoryTheory.Limits
/-- a universal multifork and a preserving endofunctor -/
abbrev JBEndoPreservesMultifork : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ J : MulticospanShape.{0,0}, Σ D : MulticospanIndex J C, Σ a : Multifork D, Σ F : C ⥤ C, IsLimit a × PLift (PreservesLimit D.multicospan F)
noncomputable abbrev JBEndoPreservesMultiforkProperty (x : JBEndoPreservesMultifork) : Prop := by
  rcases x with ⟨C,c,J,D,a,F,h,⟨k⟩⟩
  exact (Multifork.isLimitMapOfPreserves a F h).lift (a.map F) = 𝟙 _
/-- a universal multicofork and a preserving endofunctor -/
abbrev JBEndoPreservesMulticofork : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ J : MultispanShape.{0,0}, Σ D : MultispanIndex J C, Σ a : Multicofork D, Σ F : C ⥤ C, IsColimit a × PLift (PreservesColimit D.multispan F)
noncomputable abbrev JBEndoPreservesMulticoforkProperty (x : JBEndoPreservesMulticofork) : Prop := by
  rcases x with ⟨C,c,J,D,a,F,h,⟨k⟩⟩
  exact (Multicofork.isColimitMapOfPreserves a F h).desc (a.map F) = 𝟙 _
end JBPreservedMultiforksModels
section JBFormalCoproductArrowsModels
open CategoryTheory CategoryTheory.Limits
/-- an arrow viewed between singleton families -/
abbrev JBFormalInclArrow : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ X : C, Σ Y : C, (X ⟶ Y)
noncomputable abbrev JBFormalInclArrowProperty (x : JBFormalInclArrow) : Prop := by
  rcases x with ⟨C,c,X,Y,f⟩
  exact FormalCoproduct.fullyFaithfulIncl.{0}.preimage ((FormalCoproduct.incl.{0} C).map f) = f
/-- a family of arrows into a common target and an index -/
abbrev JBFormalFamilyArrow : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ I : Type, Σ F : I → C, Σ X : C, ((i : I) → F i ⟶ X) × I
noncomputable abbrev JBFormalFamilyArrowProperty (x : JBFormalFamilyArrow) : Prop := by
  rcases x with ⟨C,c,I,F,X,g,i⟩
  exact (FormalCoproduct.homOfPiHom X F g).φ i = g i
end JBFormalCoproductArrowsModels
section JBFormalCoproductCofansModels
open CategoryTheory CategoryTheory.Limits
/-- a family of formal coproducts -/
abbrev JBFormalCofan : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ J : Type, J → FormalCoproduct.{0} C
noncomputable abbrev JBFormalCofanProperty (x : JBFormalCofan) : Prop := by
  rcases x with ⟨C,c,J,f⟩
  exact (FormalCoproduct.isColimitCofan J f).desc (FormalCoproduct.cofan J f) = 𝟙 _
end JBFormalCoproductCofansModels
section JBFormalCoproductEvaluationsModels
open CategoryTheory CategoryTheory.Limits
/-- a family of formal coproducts and an evaluation functor -/
abbrev JBFormalEvalMap : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ J : Type, Σ _f : J → FormalCoproduct.{0} C, (C ⥤ C) × PLift (HasCoproducts.{0} C)
noncomputable abbrev JBFormalEvalMapProperty (x : JBFormalEvalMap) : Prop := by
  rcases x with ⟨C,c,J,f,F,⟨h⟩⟩
  exact (FormalCoproduct.isColimitEvalMapCoconeCofan J f F).desc (((FormalCoproduct.eval C C).obj F).mapCocone (FormalCoproduct.cofan J f)) = 𝟙 _
/-- a family of formal coproducts and an evaluation functor -/
abbrev JBFormalEvalOp : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ J : Type, Σ _f : J → FormalCoproduct.{0} C, (Cᵒᵖ ⥤ C) × PLift (HasProducts.{0} C)
noncomputable abbrev JBFormalEvalOpProperty (x : JBFormalEvalOp) : Prop := by
  rcases x with ⟨C,c,J,f,F,⟨h⟩⟩
  exact (FormalCoproduct.isLimitEvalMapConeCofanOp J f F).lift (((FormalCoproduct.evalOp C C).obj F).mapCone (FormalCoproduct.cofan J f).op) = 𝟙 _
end JBFormalCoproductEvaluationsModels
section JBFormalYonedaActionsModels
open CategoryTheory CategoryTheory.Limits
/-- a formal coproduct -/
abbrev JBFormalyonedaIdentity : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; FormalCoproduct.{0} C
noncomputable abbrev JBFormalyonedaIdentityProperty (x : JBFormalyonedaIdentity) : Prop := by
  rcases x with ⟨C,c,U⟩
  exact (FormalCoproduct.yoneda (C := C)).map (𝟙 U) = 𝟙 _
/-- a formal coproduct -/
abbrev JBFormaluliftYonedaIdentity : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; FormalCoproduct.{0} C
noncomputable abbrev JBFormaluliftYonedaIdentityProperty (x : JBFormaluliftYonedaIdentity) : Prop := by
  rcases x with ⟨C,c,U⟩
  exact (FormalCoproduct.uliftYoneda (C := C)).map (𝟙 U) = 𝟙 _
/-- a formal coproduct -/
abbrev JBFormalshrinkYonedaIdentity : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; FormalCoproduct.{0} C
noncomputable abbrev JBFormalshrinkYonedaIdentityProperty (x : JBFormalshrinkYonedaIdentity) : Prop := by
  rcases x with ⟨C,c,U⟩
  exact (FormalCoproduct.shrinkYoneda (C := C)).map (𝟙 U) = 𝟙 _
end JBFormalYonedaActionsModels
section JBFormalCechActionsModels
open CategoryTheory CategoryTheory.Limits
/-- a formal coproduct over a category with finite products -/
abbrev JBFormalCechAction : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; FormalCoproduct.{0} C × PLift (HasFiniteProducts C)
noncomputable abbrev JBFormalCechActionProperty (x : JBFormalCechAction) : Prop := by
  rcases x with ⟨C,c,U,⟨h⟩⟩
  exact (FormalCoproduct.cechFunctor (C := C)).map (𝟙 U) = 𝟙 _
/-- an exponent and a formal coproduct -/
abbrev JBFormalPowerAction : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Type × FormalCoproduct.{0} C × PLift (HasProducts.{0} C)
noncomputable abbrev JBFormalPowerActionProperty (x : JBFormalPowerAction) : Prop := by
  rcases x with ⟨C,c,I,U,⟨h⟩⟩
  exact ((FormalCoproduct.powerBifunctor (C := C)).obj (Opposite.op I)).map (𝟙 U) = 𝟙 _
/-- a formal coproduct admitting the indicated power -/
abbrev JBFormalPowerFan : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ _U : FormalCoproduct.{0} C, Σ I : Type, PLift (HasProductsOfShape I C)
noncomputable abbrev JBFormalPowerFanProperty (x : JBFormalPowerFan) : Prop := by
  rcases x with ⟨C,c,U,I,⟨h⟩⟩
  exact (U.isLimitPowerFan I).lift (U.powerFan I) = 𝟙 _
end JBFormalCechActionsModels
section JBFormalCechSplittingsModels
open CategoryTheory CategoryTheory.Limits
/-- a family with a section from the terminal object and a chosen degree -/
abbrev JBFormalDegeneracy : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ U : FormalCoproduct.{0} C, Σ T : C, Σ i : U.I, PLift (HasFiniteProducts C) × IsTerminal T × (T ⟶ U.obj i) × ℕ
noncomputable abbrev JBFormalDegeneracyProperty (x : JBFormalDegeneracy) : Prop := by
  rcases x with ⟨C,c,U,T,i,⟨h⟩,k,d,n⟩
  exact (U.extraDegeneracyCech k d).s n ≫ U.cech.δ 0 = 𝟙 _
end JBFormalCechSplittingsModels
section JBBinaryUniversalConstructionsModels
open CategoryTheory CategoryTheory.Limits
/-- a binary diagram with the requisite universal objects -/
abbrev JBConstructedBinaryProduct : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; (Discrete WalkingPair ⥤ C) × PLift (HasTerminal C) × PLift (HasPullbacks C)
noncomputable abbrev JBConstructedBinaryProductProperty (x : JBConstructedBinaryProduct) : Prop := by
  rcases x with ⟨C,c,F,⟨h⟩,⟨k⟩⟩
  exact let p := limitConeOfTerminalAndPullbacks F; p.isLimit.lift p.cone = 𝟙 _
/-- a binary diagram with the requisite universal objects -/
abbrev JBConstructedBinarySum : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; (Discrete WalkingPair ⥤ C) × PLift (HasInitial C) × PLift (HasPushouts C)
noncomputable abbrev JBConstructedBinarySumProperty (x : JBConstructedBinarySum) : Prop := by
  rcases x with ⟨C,c,F,⟨h⟩,⟨k⟩⟩
  exact let p := colimitCoconeOfInitialAndPushouts F; p.isColimit.desc p.cocone = 𝟙 _
end JBBinaryUniversalConstructionsModels
section JBBinaryFanRestorationsModels
open CategoryTheory CategoryTheory.Limits
/-- a product over a terminal object -/
abbrev JBBinaryFanProduct : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ W : C, Σ X : C, Σ Y : C, Σ Z : C, Σ _f : X ⟶ Z, Σ _g : Y ⟶ Z, Σ h : W ⟶ X, Σ k : W ⟶ Y, IsTerminal Z × IsLimit (BinaryFan.mk h k)
noncomputable abbrev JBBinaryFanProductProperty (x : JBBinaryFanProduct) : Prop := by
  rcases x with ⟨C,c,W,X,Y,Z,f,g,h,k,t,x⟩
  exact isProductOfIsTerminalIsPullback f g h k t (isPullbackOfIsTerminalIsProduct f g h k t x) = x
/-- a coproduct above an initial object -/
abbrev JBBinaryFanSum : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ W : C, Σ X : C, Σ Y : C, Σ Z : C, Σ f : X ⟶ Z, Σ g : Y ⟶ Z, Σ _h : W ⟶ X, Σ _k : W ⟶ Y, IsInitial W × IsColimit (BinaryCofan.mk f g)
noncomputable abbrev JBBinaryFanSumProperty (x : JBBinaryFanSum) : Prop := by
  rcases x with ⟨C,c,W,X,Y,Z,f,g,h,k,t,x⟩
  exact isCoproductOfIsInitialIsPushout f g h k t (isPushoutOfIsInitialIsCoproduct f g h k t x) = x
end JBBinaryFanRestorationsModels
section JBBinaryDiagramRestorationsModels
open CategoryTheory CategoryTheory.Limits
/-- a product over a terminal object -/
abbrev JBBinaryDiagramProduct : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ W : C, Σ X : C, Σ Y : C, Σ Z : C, Σ _f : X ⟶ Z, Σ _g : Y ⟶ Z, Σ h : W ⟶ X, Σ k : W ⟶ Y, IsTerminal Z × IsLimit (BinaryFan.mk h k)
noncomputable abbrev JBBinaryDiagramProductProperty (x : JBBinaryDiagramProduct) : Prop := by
  rcases x with ⟨C,c,W,X,Y,Z,f,g,h,k,t,x⟩
  exact isBinaryProductOfIsTerminalIsPullback _ (BinaryFan.mk h k) t f g (isPullbackOfIsTerminalIsProduct f g h k t x) = x
/-- a coproduct above an initial object -/
abbrev JBBinaryDiagramSum : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ W : C, Σ X : C, Σ Y : C, Σ Z : C, Σ f : X ⟶ Z, Σ g : Y ⟶ Z, Σ _h : W ⟶ X, Σ _k : W ⟶ Y, IsInitial W × IsColimit (BinaryCofan.mk f g)
noncomputable abbrev JBBinaryDiagramSumProperty (x : JBBinaryDiagramSum) : Prop := by
  rcases x with ⟨C,c,W,X,Y,Z,f,g,h,k,t,x⟩
  exact isBinaryCoproductOfIsInitialIsPushout _ (BinaryCofan.mk f g) t h k (isPushoutOfIsInitialIsCoproduct f g h k t x) = x
end JBBinaryDiagramRestorationsModels
section JBReversedYonedaColimitsModels
open CategoryTheory CategoryTheory.Limits
/-- a diagram and a type-valued functor -/
abbrev JBReversedCoyonedaLimit : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ J : Type, Σ j : SmallCategory J, letI := j; (Jᵒᵖ ⥤ C) × (C ⥤ Type)
noncomputable abbrev JBReversedCoyonedaLimitProperty (x : JBReversedCoyonedaLimit) : Prop := by
  rcases x with ⟨C,c,J,j,D,F⟩
  exact let e := colimitCoyonedaHomIsoLimit D F; e.hom ≫ e.inv = 𝟙 _
/-- a diagram and a type-valued functor -/
abbrev JBReversedYonedaLimit : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ J : Type, Σ j : SmallCategory J, letI := j; (Jᵒᵖ ⥤ C) × (Cᵒᵖ ⥤ Type)
noncomputable abbrev JBReversedYonedaLimitProperty (x : JBReversedYonedaLimit) : Prop := by
  rcases x with ⟨C,c,J,j,D,F⟩
  exact let e := colimitYonedaHomIsoLimitRightOp D F; e.inv ≫ e.hom = 𝟙 _
end JBReversedYonedaColimitsModels
section JBLeftOppositeYonedaColimitsModels
open CategoryTheory CategoryTheory.Limits
/-- a diagram and a type-valued functor -/
abbrev JBLeftOppositeCoyonedaLimit : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ J : Type, Σ j : SmallCategory J, letI := j; (J ⥤ Cᵒᵖ) × (C ⥤ Type)
noncomputable abbrev JBLeftOppositeCoyonedaLimitProperty (x : JBLeftOppositeCoyonedaLimit) : Prop := by
  rcases x with ⟨C,c,J,j,D,F⟩
  exact let e := colimitCoyonedaHomIsoLimitLeftOp D F; e.hom ≫ e.inv = 𝟙 _
/-- a diagram and a type-valued functor -/
abbrev JBLeftOppositeYonedaLimit : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ J : Type, Σ j : SmallCategory J, letI := j; (J ⥤ Cᵒᵖ) × (Cᵒᵖ ⥤ Type)
noncomputable abbrev JBLeftOppositeYonedaLimitProperty (x : JBLeftOppositeYonedaLimit) : Prop := by
  rcases x with ⟨C,c,J,j,D,F⟩
  exact let e := colimitYonedaHomIsoLimit' D F; e.inv ≫ e.hom = 𝟙 _
end JBLeftOppositeYonedaColimitsModels
section JBBothOppositeYonedaColimitsModels
open CategoryTheory CategoryTheory.Limits
/-- a diagram and a type-valued functor -/
abbrev JBBothOppositeCoyonedaLimit : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ J : Type, Σ j : SmallCategory J, letI := j; (Jᵒᵖ ⥤ Cᵒᵖ) × (C ⥤ Type)
noncomputable abbrev JBBothOppositeCoyonedaLimitProperty (x : JBBothOppositeCoyonedaLimit) : Prop := by
  rcases x with ⟨C,c,J,j,D,F⟩
  exact let e := colimitCoyonedaHomIsoLimitUnop D F; e.hom ≫ e.inv = 𝟙 _
/-- a diagram and a type-valued functor -/
abbrev JBBothOppositeYonedaLimit : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ J : Type, Σ j : SmallCategory J, letI := j; (Jᵒᵖ ⥤ Cᵒᵖ) × (Cᵒᵖ ⥤ Type)
noncomputable abbrev JBBothOppositeYonedaLimitProperty (x : JBBothOppositeYonedaLimit) : Prop := by
  rcases x with ⟨C,c,J,j,D,F⟩
  exact let e := colimitYonedaHomIsoLimit D F; e.inv ≫ e.hom = 𝟙 _
end JBBothOppositeYonedaColimitsModels
section JBDirectYonedaColimitsModels
open CategoryTheory CategoryTheory.Limits
/-- a diagram and a type-valued functor -/
abbrev JBDirectCoyonedaLimit : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ J : Type, Σ j : SmallCategory J, letI := j; (J ⥤ C) × (C ⥤ Type)
noncomputable abbrev JBDirectCoyonedaLimitProperty (x : JBDirectCoyonedaLimit) : Prop := by
  rcases x with ⟨C,c,J,j,D,F⟩
  exact let e := colimitCoyonedaHomIsoLimit' D F; e.hom ≫ e.inv = 𝟙 _
/-- a diagram and a type-valued functor -/
abbrev JBDirectYonedaLimit : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ J : Type, Σ j : SmallCategory J, letI := j; (J ⥤ C) × (Cᵒᵖ ⥤ Type)
noncomputable abbrev JBDirectYonedaLimitProperty (x : JBDirectYonedaLimit) : Prop := by
  rcases x with ⟨C,c,J,j,D,F⟩
  exact let e := colimitYonedaHomIsoLimitOp D F; e.inv ≫ e.hom = 𝟙 _
end JBDirectYonedaColimitsModels
section JBIdentityConeLiftsModels
open CategoryTheory CategoryTheory.Limits
/-- a cone over the composite with the identity -/
abbrev JBIdConeLift : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ J : Type, Σ j : SmallCategory J, letI := j; Σ F : J ⥤ C, Cone (F ⋙ 𝟭 C)
noncomputable abbrev JBIdConeLiftProperty (x : JBIdConeLift) : Prop := by
  rcases x with ⟨C,c,J,j,F,a⟩
  exact let e := (idLiftsCone a).validLift; e.hom ≫ e.inv = 𝟙 _
/-- a cocone over the composite with the identity -/
abbrev JBIdCoconeLift : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ J : Type, Σ j : SmallCategory J, letI := j; Σ F : J ⥤ C, Cocone (F ⋙ 𝟭 C)
noncomputable abbrev JBIdCoconeLiftProperty (x : JBIdCoconeLift) : Prop := by
  rcases x with ⟨C,c,J,j,F,a⟩
  exact let e := (idLiftsCocone a).validLift; e.inv ≫ e.hom = 𝟙 _
end JBIdentityConeLiftsModels
section JBCreatingConeLiftsModels
open CategoryTheory CategoryTheory.Limits
/-- a universal cone and a functor creating its limit -/
abbrev JBCreatesConeLift : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ J : Type, Σ j : SmallCategory J, letI := j; Σ F : J ⥤ C, Σ G : C ⥤ C, Σ a : Cone (F ⋙ G), IsLimit a × CreatesLimit F G
noncomputable abbrev JBCreatesConeLiftProperty (x : JBCreatesConeLift) : Prop := by
  rcases x with ⟨C,c,J,j,F,G,a,h,k⟩
  exact let e := (CreatesLimit.lifts a h).validLift; e.hom ≫ e.inv = 𝟙 _
/-- a universal cocone and a functor creating its colimit -/
abbrev JBCreatesCoconeLift : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ J : Type, Σ j : SmallCategory J, letI := j; Σ F : J ⥤ C, Σ G : C ⥤ C, Σ a : Cocone (F ⋙ G), IsColimit a × CreatesColimit F G
noncomputable abbrev JBCreatesCoconeLiftProperty (x : JBCreatesCoconeLift) : Prop := by
  rcases x with ⟨C,c,J,j,F,G,a,h,k⟩
  exact let e := (CreatesColimit.lifts a h).validLift; e.inv ≫ e.hom = 𝟙 _
end JBCreatingConeLiftsModels
section JBUniversalConeLiftsModels
open CategoryTheory CategoryTheory.Limits
/-- a universal cone and a functor creating its limit -/
abbrev JBLiftedConeLift : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ J : Type, Σ j : SmallCategory J, letI := j; Σ F : J ⥤ C, Σ G : C ⥤ C, Σ a : Cone (F ⋙ G), IsLimit a × CreatesLimit F G
noncomputable abbrev JBLiftedConeLiftProperty (x : JBLiftedConeLift) : Prop := by
  rcases x with ⟨C,c,J,j,F,G,a,h,k⟩
  exact let e := (liftsToLimitOfCreates F G a h).validLift; e.hom ≫ e.inv = 𝟙 _
/-- a universal cocone and a functor creating its colimit -/
abbrev JBLiftedCoconeLift : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ J : Type, Σ j : SmallCategory J, letI := j; Σ F : J ⥤ C, Σ G : C ⥤ C, Σ a : Cocone (F ⋙ G), IsColimit a × CreatesColimit F G
noncomputable abbrev JBLiftedCoconeLiftProperty (x : JBLiftedCoconeLift) : Prop := by
  rcases x with ⟨C,c,J,j,F,G,a,h,k⟩
  exact let e := (liftsToColimitOfCreates F G a h).validLift; e.inv ≫ e.hom = 𝟙 _
end JBUniversalConeLiftsModels
section JBCoconeTypeActionsModels
open CategoryTheory CategoryTheory.Limits
/-- a cocone of types with an endomorphism and an index -/
abbrev JBTypeCoconePost : Type _ := Σ J : Type, Σ j : SmallCategory J, letI := j; Σ F : J ⥤ Type, Σ a : F.CoconeTypes.{0}, (a.pt → a.pt) × J
noncomputable abbrev JBTypeCoconePostProperty (x : JBTypeCoconePost) : Prop := by
  rcases x with ⟨J,j,F,a,f,k⟩
  exact (a.postcomp f).ι k = f ∘ a.ι k
/-- a cocone of types with a change of index -/
abbrev JBTypeCoconePre : Type _ := Σ J : Type, Σ j : SmallCategory J, letI := j; Σ F : J ⥤ Type, Σ _a : F.CoconeTypes.{0}, (J ⥤ J) × J
noncomputable abbrev JBTypeCoconePreProperty (x : JBTypeCoconePre) : Prop := by
  rcases x with ⟨J,j,F,a,G,k⟩
  exact (a.precomp G).ι k = a.ι (G.obj k)
end JBCoconeTypeActionsModels
section JBCoconeTypeFactorizationsModels
open CategoryTheory CategoryTheory.Limits
/-- a universal cocone, a second cocone and an index -/
abbrev JBUniversalTypeCocone0 : Type _ := Σ J : Type, Σ j : SmallCategory J, letI := j; Σ F : J ⥤ Type, Σ a : F.CoconeTypes.{0}, PLift a.IsColimit × F.CoconeTypes.{0} × J
noncomputable abbrev JBUniversalTypeCocone0Property (x : JBUniversalTypeCocone0) : Prop := by
  rcases x with ⟨J,j,F,a,⟨h⟩,d,k⟩
  exact let e := h.isColimitCore; (e.desc d).comp (a.ι k) = d.ι k
/-- a universal cocone, a second cocone and an index -/
abbrev JBUniversalTypeCocone1 : Type _ := Σ J : Type, Σ j : SmallCategory J, letI := j; Σ F : J ⥤ Type, Σ a : F.CoconeTypes.{0}, a.IsColimitCore.{0} × F.CoconeTypes.{0} × J
noncomputable abbrev JBUniversalTypeCocone1Property (x : JBUniversalTypeCocone1) : Prop := by
  rcases x with ⟨J,j,F,a,h,d,k⟩
  exact let e := h.down; (e.desc d).comp (a.ι k) = d.ι k
/-- a universal cocone, a second cocone and an index -/
abbrev JBUniversalTypeCocone2 : Type _ := Σ J : Type, Σ j : SmallCategory J, letI := j; Σ F : J ⥤ Type, Σ a : F.CoconeTypes.{0}, a.IsColimitCore.{0} × F.CoconeTypes.{0} × J
noncomputable abbrev JBUniversalTypeCocone2Property (x : JBUniversalTypeCocone2) : Prop := by
  rcases x with ⟨J,j,F,a,h,d,k⟩
  exact let e := h.precompose (G := F) (fun _ => Equiv.refl _) (fun _ => rfl); (e.desc d).comp (a.ι k) = d.ι k
end JBCoconeTypeFactorizationsModels
section JBFinalTypeComparisonsModels
open CategoryTheory CategoryTheory.Limits
/-- two sections and an initial endofunctor -/
abbrev JBInitialSectionsTest : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ F : C ⥤ C, Σ P : C ⥤ Type, PLift F.Initial × P.sections × P.sections
noncomputable abbrev JBInitialSectionsTestProperty (x : JBInitialSectionsTest) : Prop := by
  rcases x with ⟨C,c,F,P,⟨h⟩,x,y⟩
  exact F.sectionsPrecomp x = F.sectionsPrecomp y → x = y
/-- two colimit elements and a final endofunctor -/
abbrev JBFinalColimitTest : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ F : C ⥤ C, Σ P : C ⥤ Type, PLift F.Final × (F ⋙ P).ColimitType × (F ⋙ P).ColimitType
noncomputable abbrev JBFinalColimitTestProperty (x : JBFinalColimitTest) : Prop := by
  rcases x with ⟨C,c,F,P,⟨h⟩,x,y⟩
  exact F.colimitTypePrecomp P x = F.colimitTypePrecomp P y → x = y
end JBFinalTypeComparisonsModels
section JBFinalColimitIsomorphismsModels
open CategoryTheory CategoryTheory.Limits
/-- a final endofunctor with a chosen object -/
abbrev JBFinalColimitCoyoneda : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ F : C ⥤ C, PLift F.Final × C
noncomputable abbrev JBFinalColimitCoyonedaProperty (x : JBFinalColimitCoyoneda) : Prop := by
  rcases x with ⟨C,c,F,⟨h⟩,X⟩
  exact let e := CategoryTheory.Functor.Final.colimitCompCoyonedaIso F X; e.hom ≫ e.inv = 𝟙 _
/-- a pointwise final transformation and a diagram of types -/
abbrev JBFinalFiberwiseColimit : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ F : C ⥤ Cat.{0,0}, Σ G : C ⥤ Cat.{0,0}, Σ a : F ⟶ G, PLift (∀ X, (a.app X).toFunctor.Final) × (Grothendieck G ⥤ Type)
noncomputable abbrev JBFinalFiberwiseColimitProperty (x : JBFinalFiberwiseColimit) : Prop := by
  rcases x with ⟨C,c,F,G,a,⟨h⟩,H⟩
  exact let e := Grothendieck.fiberwiseColimitMapCompEquivalence a H; e.hom ≫ e.inv = 𝟙 _
end JBFinalColimitIsomorphismsModels
section JBWeakLimitRetractsModels
open CategoryTheory CategoryTheory.Limits
/-- a limit cone and a weak limit cone -/
abbrev JBWeakLimitRetract : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ J : Type, Σ j : SmallCategory J, letI := j; Σ F : J ⥤ C, Σ a : Cone F, Σ d : Cone F, IsLimit a × IsWeakLimit d
noncomputable abbrev JBWeakLimitRetractProperty (x : JBWeakLimitRetract) : Prop := by
  rcases x with ⟨C,c,J,j,F,a,d,h,k⟩
  exact let e := IsWeakLimit.retractOfIsLimit h k; e.i ≫ e.r = 𝟙 a.pt
end JBWeakLimitRetractsModels
section JBWeakLimitLegsModels
open CategoryTheory CategoryTheory.Limits
/-- a weak limit construction with a test cone and an index -/
abbrev JBWeakLimitLeg0 : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ J : Type, Σ j : SmallCategory J, letI := j; Σ F : J ⥤ C, Σ a : Cone F, IsLimit a × Cone F × J
noncomputable abbrev JBWeakLimitLeg0Property (x : JBWeakLimitLeg0) : Prop := by
  rcases x with ⟨C,c,J,j,F,a,h,d,k⟩
  exact let w := h.isWeakLimit; w.lift d ≫ a.π.app k = d.π.app k
/-- a weak limit construction with a test cone and an index -/
abbrev JBWeakLimitLeg1 : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ J : Type, Σ j : SmallCategory J, letI := j; Σ F : J ⥤ C, LimitCone F × Cone F × J
noncomputable abbrev JBWeakLimitLeg1Property (x : JBWeakLimitLeg1) : Prop := by
  rcases x with ⟨C,c,J,j,F,a,d,k⟩
  exact let w := (WeakLimitCone.ofLimitCone a).isWeakLimit; w.lift d ≫ a.cone.π.app k = d.π.app k
/-- a weak limit construction with a test cone and an index -/
abbrev JBWeakLimitLeg2 : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ J : Type, Σ j : SmallCategory J, letI := j; Σ F : J ⥤ C, PLift (HasWeakLimit F) × Cone F × J
noncomputable abbrev JBWeakLimitLeg2Property (x : JBWeakLimitLeg2) : Prop := by
  rcases x with ⟨C,c,J,j,F,⟨h⟩,d,k⟩
  exact let w := weakLimit.isWeakLimit F; w.lift d ≫ (weakLimit.cone F).π.app k = d.π.app k
/-- a weak limit construction with a test cone and an index -/
abbrev JBWeakLimitLeg3 : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ J : Type, Σ j : SmallCategory J, letI := j; Σ F : J ⥤ C, Σ a : Cone F, Σ L : Cone F ⥤ Cone F, Σ R : Cone F ⥤ Cone F, (L ⊣ R) × IsWeakLimit a × Cone F × J
noncomputable abbrev JBWeakLimitLeg3Property (x : JBWeakLimitLeg3) : Prop := by
  rcases x with ⟨C,c,J,j,F,a,L,R,e,h,d,k⟩
  exact let w := IsWeakLimit.ofRightAdjoint e h; w.lift d ≫ (R.obj a).π.app k = d.π.app k
end JBWeakLimitLegsModels
section JBWeakPullbackLegsModels
open CategoryTheory CategoryTheory.Limits
/-- a weak pullback and a comparison cone -/
abbrev JBWeakSquareLeg0 : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ X : C, Σ Y : C, Σ Z : C, Σ f : X ⟶ Z, Σ g : Y ⟶ Z, PLift (HasWeakPullback f g) × PullbackCone f g
noncomputable abbrev JBWeakSquareLeg0Property (x : JBWeakSquareLeg0) : Prop := by
  rcases x with ⟨C,c,X,Y,Z,f,g,⟨h⟩,d⟩
  exact let w := weakPullback.isWeakLimit f g; w.lift d ≫ (weakPullback.cone f g).fst = d.fst
/-- a weak pullback and a comparison cone -/
abbrev JBWeakSquareLeg1 : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ X : C, Σ Y : C, Σ Z : C, Σ f : X ⟶ Z, Σ g : Y ⟶ Z, PLift (HasWeakPullback f g) × PullbackCone f g
noncomputable abbrev JBWeakSquareLeg1Property (x : JBWeakSquareLeg1) : Prop := by
  rcases x with ⟨C,c,X,Y,Z,f,g,⟨h⟩,d⟩
  exact let w := weakPullbackIsWeakPullback f g; w.lift d ≫ (weakPullback.cone f g).fst = d.fst
/-- a weak pullback and a comparison cone -/
abbrev JBWeakSquareLeg2 : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ X : C, Σ Y : C, Σ Z : C, Σ f : X ⟶ Z, Σ g : Y ⟶ Z, Σ a : PullbackCone f g, IsWeakLimit a × PullbackCone f g
noncomputable abbrev JBWeakSquareLeg2Property (x : JBWeakSquareLeg2) : Prop := by
  rcases x with ⟨C,c,X,Y,Z,f,g,a,h,d⟩
  exact let w := PullbackCone.mkSelfIsWeakLimit h; w.lift d ≫ a.fst = d.fst
end JBWeakPullbackLegsModels
section JBWeakPullbackConstructionsModels
open CategoryTheory CategoryTheory.Limits
/-- a weak pullback and a comparison cone -/
abbrev JBWeakSquareConstruction0 : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ X : C, Σ Y : C, Σ Z : C, Σ f : X ⟶ Z, Σ g : Y ⟶ Z, Σ a : PullbackCone f g, IsWeakLimit a × PullbackCone f g
noncomputable abbrev JBWeakSquareConstruction0Property (x : JBWeakSquareConstruction0) : Prop := by
  rcases x with ⟨C,c,X,Y,Z,f,g,a,h,d⟩
  exact let w := PullbackCone.isWeakLimitAux a h.lift (fun u => h.fac u WalkingCospan.left) (fun u => h.fac u WalkingCospan.right); w.lift d ≫ a.snd = d.snd
/-- a weak pullback and a comparison cone -/
abbrev JBWeakSquareConstruction1 : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ X : C, Σ Y : C, Σ Z : C, Σ f : X ⟶ Z, Σ g : Y ⟶ Z, Σ a : PullbackCone f g, IsWeakLimit a × PullbackCone f g
noncomputable abbrev JBWeakSquareConstruction1Property (x : JBWeakSquareConstruction1) : Prop := by
  rcases x with ⟨C,c,X,Y,Z,f,g,a,h,d⟩
  exact let w := PullbackCone.isWeakLimitAux' a (fun u => PullbackCone.IsWeakLimit.lift' h u.fst u.snd u.condition); w.lift d ≫ a.snd = d.snd
/-- a weak pullback and a comparison cone -/
abbrev JBWeakSquareConstruction2 : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ X : C, Σ Y : C, Σ Z : C, Σ f : X ⟶ Z, Σ g : Y ⟶ Z, Σ a : PullbackCone f g, IsWeakLimit a × PullbackCone f g
noncomputable abbrev JBWeakSquareConstruction2Property (x : JBWeakSquareConstruction2) : Prop := by
  rcases x with ⟨C,c,X,Y,Z,f,g,a,h,d⟩
  exact let w := PullbackCone.IsWeakLimit.mk a.condition h.lift (fun u => h.fac u WalkingCospan.left) (fun u => h.fac u WalkingCospan.right); w.lift d ≫ a.snd = d.snd
end JBWeakPullbackConstructionsModels
section JBTypeFunctorPointwiseComparisonsModels
open CategoryTheory CategoryTheory.Limits
/-- two functors and a pointwise product element -/
abbrev JBPointwiseBinaryProduct : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ F : C ⥤ Type, Σ G : C ⥤ Type, Σ a : C, F.obj a × G.obj a
noncomputable abbrev JBPointwiseBinaryProductProperty (x : JBPointwiseBinaryProduct) : Prop := by
  rcases x with ⟨C,c,F,G,a,x⟩
  exact let e := FunctorToTypes.binaryProductEquiv F G a; e (e.symm x) = x
/-- two functors and a pointwise coproduct element -/
abbrev JBPointwiseBinaryCoproduct : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ F : C ⥤ Type, Σ G : C ⥤ Type, Σ a : C, F.obj a ⊕ G.obj a
noncomputable abbrev JBPointwiseBinaryCoproductProperty (x : JBPointwiseBinaryCoproduct) : Prop := by
  rcases x with ⟨C,c,F,G,a,x⟩
  exact let e := FunctorToTypes.binaryCoproductEquiv F G a; e (e.symm x) = x
end JBTypeFunctorPointwiseComparisonsModels
section JBTypeFunctorCoproductLegsModels
open CategoryTheory CategoryTheory.Limits
/-- a point in the chosen summand -/
abbrev JBPointwiseCoprodInl : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ F : C ⥤ Type, Σ _G : C ⥤ Type, Σ a : C, F.obj a
noncomputable abbrev JBPointwiseCoprodInlProperty (x : JBPointwiseCoprodInl) : Prop := by
  rcases x with ⟨C,c,F,G,a,x⟩
  exact FunctorToTypes.binaryCoproductEquiv F G a (FunctorToTypes.coprodInl (a := a) x) = Sum.inl x
/-- a point in the chosen summand -/
abbrev JBPointwiseCoprodInr : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ _F : C ⥤ Type, Σ G : C ⥤ Type, Σ a : C, G.obj a
noncomputable abbrev JBPointwiseCoprodInrProperty (x : JBPointwiseCoprodInr) : Prop := by
  rcases x with ⟨C,c,F,G,a,x⟩
  exact FunctorToTypes.binaryCoproductEquiv F G a (FunctorToTypes.coprodInr (a := a) x) = Sum.inr x
end JBTypeFunctorCoproductLegsModels
section JBWeakForkLegsModels
open CategoryTheory CategoryTheory.Limits
/-- a weak equalizer with a test fork -/
abbrev JBWeakForkLeg0 : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ X : C, Σ Y : C, Σ f : X ⟶ Y, Σ g : X ⟶ Y, Σ a : Fork f g, IsWeakLimit a × Fork f g
noncomputable abbrev JBWeakForkLeg0Property (x : JBWeakForkLeg0) : Prop := by
  rcases x with ⟨C,c,X,Y,f,g,a,h,d⟩
  exact let w := Fork.IsWeakLimit.mk a h.lift (fun u => h.fac u WalkingParallelPair.zero); w.lift d ≫ a.ι = d.ι
/-- a weak equalizer with a test fork -/
abbrev JBWeakForkLeg1 : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ X : C, Σ Y : C, Σ f : X ⟶ Y, Σ g : X ⟶ Y, Σ a : Fork f g, IsWeakLimit a × Fork f g
noncomputable abbrev JBWeakForkLeg1Property (x : JBWeakForkLeg1) : Prop := by
  rcases x with ⟨C,c,X,Y,f,g,a,h,d⟩
  exact let w := Fork.IsWeakLimit.mk' a (fun u => ⟨h.lift u, h.fac u WalkingParallelPair.zero⟩); w.lift d ≫ a.ι = d.ι
/-- a weak equalizer with a test fork -/
abbrev JBWeakForkLeg2 : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ X : C, Σ Y : C, Σ f : X ⟶ Y, Σ g : X ⟶ Y, PLift (HasWeakEqualizer f g) × Fork f g
noncomputable abbrev JBWeakForkLeg2Property (x : JBWeakForkLeg2) : Prop := by
  rcases x with ⟨C,c,X,Y,f,g,⟨h⟩,d⟩
  exact let w := weakEqualizerIsWeakEqualizer f g; w.lift d ≫ weakEqualizer.ι f g = d.ι
end JBWeakForkLegsModels
section JBWeakKernelLegsModels
open CategoryTheory CategoryTheory.Limits
/-- a weak kernel and a test fork -/
abbrev JBWeakKernelLeg : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ z : HasZeroMorphisms C, letI := z; Σ X : C, Σ Y : C, Σ f : X ⟶ Y, PLift (HasWeakKernel f) × KernelFork f
noncomputable abbrev JBWeakKernelLegProperty (x : JBWeakKernelLeg) : Prop := by
  rcases x with ⟨C,c,z,X,Y,f,⟨h⟩,d⟩
  exact (weakKernelIsWeakKernel f).lift d ≫ weakKernel.ι f = d.ι
/-- a parallel pair in a preadditive category and a weak universal fork -/
abbrev JBWeakKernelTransport0 : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ z : Preadditive C, letI := z; Σ X : C, Σ Y : C, Σ f : X ⟶ Y, Σ g : X ⟶ Y, Σ a : KernelFork (f - g), IsWeakLimit a × Fork f g
noncomputable abbrev JBWeakKernelTransport0Property (x : JBWeakKernelTransport0) : Prop := by
  rcases x with ⟨C,c,z,X,Y,f,g,a,h,d⟩
  exact (Preadditive.isWeakLimitForkOfKernelFork (f := f) (g := g) h).lift d ≫ a.ι = d.ι
/-- a parallel pair in a preadditive category and a weak universal fork -/
abbrev JBWeakKernelTransport1 : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ z : Preadditive C, letI := z; Σ X : C, Σ Y : C, Σ f : X ⟶ Y, Σ g : X ⟶ Y, Σ a : Fork f g, IsWeakLimit a × KernelFork (f - g)
noncomputable abbrev JBWeakKernelTransport1Property (x : JBWeakKernelTransport1) : Prop := by
  rcases x with ⟨C,c,z,X,Y,f,g,a,h,d⟩
  exact (Preadditive.isWeakLimitKernelForkOfFork (f := f) (g := g) h).lift d ≫ a.ι = d.ι
end JBWeakKernelLegsModels
section JBTerminalTypeEquivalencesModels
open CategoryTheory CategoryTheory.Limits
/-- a terminal type -/
abbrev JBTerminalTypeUnique : Type _ := Σ X : Type, IsTerminal X
noncomputable abbrev JBTerminalTypeUniqueProperty (x : JBTerminalTypeUnique) : Prop := by
  rcases x with ⟨X,x⟩
  exact let e := Types.isTerminalEquivUnique X; e.symm (e x) = x
/-- a terminal type -/
abbrev JBTerminalTypeIsoPUnit : Type _ := Σ X : Type, IsTerminal X
noncomputable abbrev JBTerminalTypeIsoPUnitProperty (x : JBTerminalTypeIsoPUnit) : Prop := by
  rcases x with ⟨X,x⟩
  exact let e := Types.isTerminalEquivIsoPUnit X; e.symm (e x) = x
end JBTerminalTypeEquivalencesModels
section JBTypeExtremalArrowsModels
open CategoryTheory CategoryTheory.Limits
/-- a map to the singleton type -/
abbrev JBTypeTerminalMaps : Type _ := Σ X : Type, (X ⟶ (PUnit : Type))
noncomputable abbrev JBTypeTerminalMapsProperty (x : JBTypeTerminalMaps) : Prop := by
  rcases x with ⟨X,f⟩
  exact Types.terminalLimitCone.{0}.isLimit.lift (asEmptyCone X) = f
/-- a map from the empty type -/
abbrev JBTypeInitialMaps : Type _ := Σ X : Type, ((PEmpty : Type) ⟶ X)
noncomputable abbrev JBTypeInitialMapsProperty (x : JBTypeInitialMaps) : Prop := by
  rcases x with ⟨X,f⟩
  exact Types.initialColimitCocone.{0,0}.isColimit.desc (asEmptyCocone X) = f
end JBTypeExtremalArrowsModels
section JBTypePairDiagramsModels
open CategoryTheory CategoryTheory.Limits
/-- two types -/
abbrev JBTypeUniversal00 : Type _ := Type × Type
noncomputable abbrev JBTypeUniversal00Property (x : JBTypeUniversal00) : Prop := by
  rcases x with ⟨X,Y⟩
  exact let a := Types.binaryProductLimitCone X Y; a.isLimit.lift a.cone = 𝟙 _
/-- two types -/
abbrev JBTypeUniversal01 : Type _ := Type × Type
noncomputable abbrev JBTypeUniversal01Property (x : JBTypeUniversal01) : Prop := by
  rcases x with ⟨X,Y⟩
  exact let a := Types.binaryCoproductColimitCocone X Y; a.isColimit.desc a.cocone = 𝟙 _
end JBTypePairDiagramsModels
section JBTypeParallelDiagramsModels
open CategoryTheory CategoryTheory.Limits
/-- two parallel maps -/
abbrev JBTypeUniversal10 : Type _ := Σ X : Type, Σ Y : Type, (X ⟶ Y) × (X ⟶ Y)
noncomputable abbrev JBTypeUniversal10Property (x : JBTypeUniversal10) : Prop := by
  rcases x with ⟨X,Y,f,g⟩
  exact let a := Types.equalizerLimit (g := f) (h := g); a.isLimit.lift a.cone = 𝟙 _
/-- two parallel maps -/
abbrev JBTypeUniversal11 : Type _ := Σ X : Type, Σ Y : Type, (X ⟶ Y) × (X ⟶ Y)
noncomputable abbrev JBTypeUniversal11Property (x : JBTypeUniversal11) : Prop := by
  rcases x with ⟨X,Y,f,g⟩
  exact let a := Types.coequalizerColimit f g; a.isColimit.desc a.cocone = 𝟙 _
end JBTypeParallelDiagramsModels
section JBTypePullbackConesModels
open CategoryTheory CategoryTheory.Limits
/-- two maps with the same target -/
abbrev JBTypePullbackLegs : Type _ := Σ X : Type, Σ Y : Type, Σ Z : Type, (X ⟶ Z) × (Y ⟶ Z)
noncomputable abbrev JBTypePullbackLegsProperty (x : JBTypePullbackLegs) : Prop := by
  rcases x with ⟨X,Y,Z,f,g⟩
  exact (Types.pullbackLimitCone f g).isLimit.lift (Types.pullbackCone f g) = 𝟙 _
end JBTypePullbackConesModels
section JBYonedaSectionComparisonsModels
open CategoryTheory CategoryTheory.Limits
/-- a section of a representable composite -/
abbrev JBYonedaSections0 : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ J : Type, Σ j : SmallCategory J, letI := j; Σ F : J ⥤ C, Σ X : C, (F ⋙ coyoneda.obj (Opposite.op X)).sections
noncomputable abbrev JBYonedaSections0Property (x : JBYonedaSections0) : Prop := by
  rcases x with ⟨C,c,J,j,F,X,x⟩
  exact let e := compCoyonedaSectionsEquiv F X; e.symm (e x) = x
/-- a section of a representable composite -/
abbrev JBYonedaSections1 : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ J : Type, Σ j : SmallCategory J, letI := j; Σ F : J ⥤ Cᵒᵖ, Σ X : C, (F ⋙ yoneda.obj X).sections
noncomputable abbrev JBYonedaSections1Property (x : JBYonedaSections1) : Prop := by
  rcases x with ⟨C,c,J,j,F,X,x⟩
  exact let e := compYonedaSectionsEquiv F X; e.symm (e x) = x
/-- a section of a representable composite -/
abbrev JBYonedaSections2 : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ J : Type, Σ j : SmallCategory J, letI := j; Σ F : J ⥤ C, Σ X : C, (F.op ⋙ yoneda.obj X).sections
noncomputable abbrev JBYonedaSections2Property (x : JBYonedaSections2) : Prop := by
  rcases x with ⟨C,c,J,j,F,X,x⟩
  exact let e := opCompYonedaSectionsEquiv F X; e.symm (e x) = x
end JBYonedaSectionComparisonsModels
section JBRepresentableSectionLegsModels
open CategoryTheory CategoryTheory.Limits
/-- a section of a representable composite and a chosen index -/
abbrev JBRepresentableLeg0 : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ J : Type, Σ j : SmallCategory J, letI := j; Σ F : J ⥤ C, Σ X : C, (F ⋙ coyoneda.obj (Opposite.op X)).sections × J
noncomputable abbrev JBRepresentableLeg0Property (x : JBRepresentableLeg0) : Prop := by
  rcases x with ⟨C,c,J,j,F,X,a,k⟩
  exact (coneOfSectionCompCoyoneda F (Opposite.op X) a).π.app k = (a.val k)
/-- a section of a representable composite and a chosen index -/
abbrev JBRepresentableLeg1 : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ J : Type, Σ j : SmallCategory J, letI := j; Σ F : J ⥤ Cᵒᵖ, Σ X : C, (F ⋙ yoneda.obj X).sections × J
noncomputable abbrev JBRepresentableLeg1Property (x : JBRepresentableLeg1) : Prop := by
  rcases x with ⟨C,c,J,j,F,X,a,k⟩
  exact (coneOfSectionCompYoneda F X a).π.app k = (a.val k).op
end JBRepresentableSectionLegsModels
section JBCorepresentableColimitsModels
open CategoryTheory CategoryTheory.Limits
/-- an object representing a covariant functor -/
abbrev JBCoyonedaColimitComparison : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Cᵒᵖ
noncomputable abbrev JBCoyonedaColimitComparisonProperty (x : JBCoyonedaColimitComparison) : Prop := by
  rcases x with ⟨C,c,X⟩
  exact let e := Coyoneda.colimitCoyonedaIso X; e.hom ≫ e.inv = 𝟙 _
end JBCorepresentableColimitsModels
section JBChosenExtremalObjectsModels
open CategoryTheory CategoryTheory.Limits
/-- an object with the initial property -/
abbrev JBChosenExtremalInitial : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ X : C, PLift (HasInitial C) × IsInitial X
noncomputable abbrev JBChosenExtremalInitialProperty (x : JBChosenExtremalInitial) : Prop := by
  rcases x with ⟨C,c,X,⟨h⟩,k⟩
  exact let e := initialIsoIsInitial k; e.hom ≫ e.inv = 𝟙 _
/-- an object with the terminal property -/
abbrev JBChosenExtremalTerminal : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ X : C, PLift (HasTerminal C) × IsTerminal X
noncomputable abbrev JBChosenExtremalTerminalProperty (x : JBChosenExtremalTerminal) : Prop := by
  rcases x with ⟨C,c,X,⟨h⟩,k⟩
  exact let e := terminalIsoIsTerminal k; e.inv ≫ e.hom = 𝟙 _
end JBChosenExtremalObjectsModels
section JBStrictExtremalArrowsModels
open CategoryTheory CategoryTheory.Limits
/-- an arrow incident to a strict initial object -/
abbrev JBStrictArrowInitial : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ X : C, Σ Y : C, PLift (HasStrictInitialObjects C) × (X ⟶ Y) × IsInitial Y
noncomputable abbrev JBStrictArrowInitialProperty (x : JBStrictArrowInitial) : Prop := by
  rcases x with ⟨C,c,X,Y,⟨h⟩,f,k⟩
  exact (IsInitial.ofStrict f k).to X = 𝟙 _
/-- an arrow incident to a strict terminal object -/
abbrev JBStrictArrowTerminal : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ X : C, Σ Y : C, PLift (HasStrictTerminalObjects C) × (X ⟶ Y) × IsTerminal X
noncomputable abbrev JBStrictArrowTerminalProperty (x : JBStrictArrowTerminal) : Prop := by
  rcases x with ⟨C,c,X,Y,⟨h⟩,f,k⟩
  exact (IsTerminal.ofStrict f k).from Y = 𝟙 _
end JBStrictExtremalArrowsModels
section JBStrictInitialProductsModels
open CategoryTheory CategoryTheory.Limits
/-- a product with a strict initial object -/
abbrev JBAbsorbingInitial0 : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ X : C, Σ Y : C, PLift (HasStrictInitialObjects C) × PLift (HasBinaryProduct X Y) × IsInitial Y
noncomputable abbrev JBAbsorbingInitial0Property (x : JBAbsorbingInitial0) : Prop := by
  rcases x with ⟨C,c,X,Y,⟨h⟩,⟨k⟩,a⟩
  exact let e := mulIsInitial X a; e.hom ≫ e.inv = 𝟙 _
/-- a product with a strict initial object -/
abbrev JBAbsorbingInitial1 : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ X : C, Σ Y : C, PLift (HasStrictInitialObjects C) × PLift (HasBinaryProduct Y X) × IsInitial Y
noncomputable abbrev JBAbsorbingInitial1Property (x : JBAbsorbingInitial1) : Prop := by
  rcases x with ⟨C,c,X,Y,⟨h⟩,⟨k⟩,a⟩
  exact let e := isInitialMul X a; e.inv ≫ e.hom = 𝟙 _
end JBStrictInitialProductsModels
section JBZeroBinaryConstructionsModels
open CategoryTheory CategoryTheory.Limits
/-- an object in a category with a zero object and zero morphisms -/
abbrev JBZeroBinaryFanZeroLeft : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ z : HasZeroMorphisms C, letI := z; PLift (HasZeroObject C) × C
noncomputable abbrev JBZeroBinaryFanZeroLeftProperty (x : JBZeroBinaryFanZeroLeft) : Prop := by
  rcases x with ⟨C,c,z,⟨h⟩,X⟩
  exact (binaryFanZeroLeftIsLimit X).lift (binaryFanZeroLeft X) = 𝟙 _
/-- an object in a category with a zero object and zero morphisms -/
abbrev JBZeroBinaryFanZeroRight : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ z : HasZeroMorphisms C, letI := z; PLift (HasZeroObject C) × C
noncomputable abbrev JBZeroBinaryFanZeroRightProperty (x : JBZeroBinaryFanZeroRight) : Prop := by
  rcases x with ⟨C,c,z,⟨h⟩,X⟩
  exact (binaryFanZeroRightIsLimit X).lift (binaryFanZeroRight X) = 𝟙 _
/-- an object in a category with a zero object and zero morphisms -/
abbrev JBZeroBinaryCofanZeroLeft : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ z : HasZeroMorphisms C, letI := z; PLift (HasZeroObject C) × C
noncomputable abbrev JBZeroBinaryCofanZeroLeftProperty (x : JBZeroBinaryCofanZeroLeft) : Prop := by
  rcases x with ⟨C,c,z,⟨h⟩,X⟩
  exact (binaryCofanZeroLeftIsColimit X).desc (binaryCofanZeroLeft X) = 𝟙 _
/-- an object in a category with a zero object and zero morphisms -/
abbrev JBZeroBinaryCofanZeroRight : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ z : HasZeroMorphisms C, letI := z; PLift (HasZeroObject C) × C
noncomputable abbrev JBZeroBinaryCofanZeroRightProperty (x : JBZeroBinaryCofanZeroRight) : Prop := by
  rcases x with ⟨C,c,z,⟨h⟩,X⟩
  exact (binaryCofanZeroRightIsColimit X).desc (binaryCofanZeroRight X) = 𝟙 _
end JBZeroBinaryConstructionsModels
section JBChosenSplitPairsModels
open CategoryTheory CategoryTheory.Limits
/-- a parallel pair with a split equalizer -/
abbrev JBChosenSplitEqualizer0 : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ X : C, Σ Y : C, Σ f : X ⟶ Y, Σ g : X ⟶ Y, PLift (HasSplitEqualizer f g)
noncomputable abbrev JBChosenSplitEqualizer0Property (x : JBChosenSplitEqualizer0) : Prop := by
  rcases x with ⟨C,c,X,Y,f,g,⟨h⟩⟩
  exact let q := (HasSplitEqualizer.isSplitEqualizer f g); q.isEqualizer.lift q.asFork = 𝟙 _
/-- a parallel pair with a split coequalizer -/
abbrev JBChosenSplitCoequalizer0 : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ X : C, Σ Y : C, Σ f : X ⟶ Y, Σ g : X ⟶ Y, PLift (HasSplitCoequalizer f g)
noncomputable abbrev JBChosenSplitCoequalizer0Property (x : JBChosenSplitCoequalizer0) : Prop := by
  rcases x with ⟨C,c,X,Y,f,g,⟨h⟩⟩
  exact let q := (HasSplitCoequalizer.isSplitCoequalizer f g); q.isCoequalizer.desc q.asCofork = 𝟙 _
end JBChosenSplitPairsModels
section JBMappedSplitPairsModels
open CategoryTheory CategoryTheory.Limits
/-- a parallel pair with a split equalizer and an endofunctor -/
abbrev JBChosenSplitEqualizer1 : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ X : C, Σ Y : C, Σ f : X ⟶ Y, Σ g : X ⟶ Y, PLift (HasSplitEqualizer f g) × (C ⥤ C)
noncomputable abbrev JBChosenSplitEqualizer1Property (x : JBChosenSplitEqualizer1) : Prop := by
  rcases x with ⟨C,c,X,Y,f,g,⟨h⟩,G⟩
  exact let q := (HasSplitEqualizer.isSplitEqualizer f g).map G; q.isEqualizer.lift q.asFork = 𝟙 _
/-- a parallel pair with a split coequalizer and an endofunctor -/
abbrev JBChosenSplitCoequalizer1 : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ X : C, Σ Y : C, Σ f : X ⟶ Y, Σ g : X ⟶ Y, PLift (HasSplitCoequalizer f g) × (C ⥤ C)
noncomputable abbrev JBChosenSplitCoequalizer1Property (x : JBChosenSplitCoequalizer1) : Prop := by
  rcases x with ⟨C,c,X,Y,f,g,⟨h⟩,G⟩
  exact let q := (HasSplitCoequalizer.isSplitCoequalizer f g).map G; q.isCoequalizer.desc q.asCofork = 𝟙 _
end JBMappedSplitPairsModels
section JBTypeImageFactorizationsModels
open CategoryTheory CategoryTheory.Limits
/-- a function and a factorization through a monomorphism -/
abbrev JBTypeImageComparison : Type _ := Σ X : Type, Σ Y : Type, Σ f : X ⟶ Y, MonoFactorisation f
noncomputable abbrev JBTypeImageComparisonProperty (x : JBTypeImageComparison) : Prop := by
  rcases x with ⟨X,Y,f,a⟩
  exact Types.Image.lift a ≫ a.m = (Types.monoFactorisation f).m
/-- a function and its canonical image factorization -/
abbrev JBTypeImageId : Type _ := Σ X : Type, Σ Y : Type, (X ⟶ Y)
noncomputable abbrev JBTypeImageIdProperty (x : JBTypeImageId) : Prop := by
  rcases x with ⟨X,Y,f⟩
  exact (Types.isImage f).lift (Types.monoFactorisation f) = 𝟙 _
end JBTypeImageFactorizationsModels
section JBReflexiveCoforkComparisonsModels
open CategoryTheory CategoryTheory.Limits
/-- a cofork on a reflexive diagram -/
abbrev JBReflexiveCoforkIso : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ F : WalkingReflexivePair ⥤ C, ReflexiveCofork F
noncomputable abbrev JBReflexiveCoforkIsoProperty (x : JBReflexiveCoforkIso) : Prop := by
  rcases x with ⟨C,c,F,a⟩
  exact let e := reflexiveCoforkEquivCoforkObjIso F a; e.hom ≫ e.inv = 𝟙 _
/-- a colimiting reflexive cofork -/
abbrev JBReflexiveCoforkEquiv : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ F : WalkingReflexivePair ⥤ C, Σ a : ReflexiveCofork F, IsColimit a
noncomputable abbrev JBReflexiveCoforkEquivProperty (x : JBReflexiveCoforkEquiv) : Prop := by
  rcases x with ⟨C,c,F,a,x⟩
  exact let e := ReflexiveCofork.isColimitEquiv F a; e (e.symm x) = x
/-- a cofork on a reflexive diagram -/
abbrev JBReflexiveCoforkTail : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ F : WalkingReflexivePair ⥤ C, ReflexiveCofork F
noncomputable abbrev JBReflexiveCoforkTailProperty (x : JBReflexiveCoforkTail) : Prop := by
  rcases x with ⟨C,c,F,a⟩
  exact (ReflexiveCofork.mk (F := F) a.π a.condition).toCofork.π = a.π
end JBReflexiveCoforkComparisonsModels
section JBConcreteEndConstructionsModels
open CategoryTheory CategoryTheory.Limits
/-- a compatible family and an index -/
abbrev JBTypeEndProjection : Type _ := Σ J : Type, Σ j : SmallCategory J, letI := j; Σ F : Jᵒᵖ ⥤ J ⥤ Type, Types.end_ F × J
noncomputable abbrev JBTypeEndProjectionProperty (x : JBTypeEndProjection) : Prop := by
  rcases x with ⟨J,j,F,x,k⟩
  exact Types.end_.π F k x = x.val k
/-- a bifunctor into types -/
abbrev JBUniversalTypewedge : Type _ := Σ J : Type, Σ j : SmallCategory J, letI := j; Jᵒᵖ ⥤ J ⥤ Type
noncomputable abbrev JBUniversalTypewedgeProperty (x : JBUniversalTypewedge) : Prop := by
  rcases x with ⟨J,j,F⟩
  exact (Types.wedgeIsLimit F).lift (Types.wedge F) = 𝟙 _
/-- a bifunctor into types -/
abbrev JBUniversalTypecowedge : Type _ := Σ J : Type, Σ j : SmallCategory J, letI := j; Jᵒᵖ ⥤ J ⥤ Type
noncomputable abbrev JBUniversalTypecowedgeProperty (x : JBUniversalTypecowedge) : Prop := by
  rcases x with ⟨J,j,F⟩
  exact (Types.cowedgeIsColimit F).desc (Types.cowedge F) = 𝟙 _
end JBConcreteEndConstructionsModels
section JBWedgeVertexComparisonsModels
open CategoryTheory CategoryTheory.Limits
/-- a compatible vertex isomorphism -/
abbrev JBWedgeVertexTransport : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ J : Type, Σ j : SmallCategory J, letI := j; Σ F : Jᵒᵖ ⥤ J ⥤ C, Σ a : Wedge F, Σ d : Wedge F, {e : a.pt ≅ d.pt // ∀ k : J, a.ι k = e.hom ≫ d.ι k}
noncomputable abbrev JBWedgeVertexTransportProperty (x : JBWedgeVertexTransport) : Prop := by
  rcases x with ⟨C,c,J,j,F,a,d,e,h⟩
  exact let e := Wedge.ext e h; e.hom ≫ e.inv = 𝟙 _
/-- a compatible vertex isomorphism -/
abbrev JBCowedgeVertexTransport : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ J : Type, Σ j : SmallCategory J, letI := j; Σ F : Jᵒᵖ ⥤ J ⥤ C, Σ a : Cowedge F, Σ d : Cowedge F, {e : a.pt ≅ d.pt // ∀ k : J, a.π k ≫ e.hom = d.π k}
noncomputable abbrev JBCowedgeVertexTransportProperty (x : JBCowedgeVertexTransport) : Prop := by
  rcases x with ⟨C,c,J,j,F,a,d,e,h⟩
  exact let e := Cowedge.ext e h; e.inv ≫ e.hom = 𝟙 _
end JBWedgeVertexComparisonsModels
section JBCowedgeReconstructionModels
open CategoryTheory CategoryTheory.Limits
/-- a cowedge and a chosen component -/
abbrev JBCowedgeReconstruction : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ J : Type, Σ j : SmallCategory J, letI := j; Σ F : Jᵒᵖ ⥤ J ⥤ C, Cowedge F × J
noncomputable abbrev JBCowedgeReconstructionProperty (x : JBCowedgeReconstruction) : Prop := by
  rcases x with ⟨C,c,J,j,F,a,k⟩
  exact (Cowedge.mk (F := F) a.pt a.π (fun {_ _} f => a.condition f)).π k = a.π k
end JBCowedgeReconstructionModels
section JBFiberwiseCoconeTransfersModels
open CategoryTheory CategoryTheory.Limits
/-- a universal cocone in a fiberwise colimit calculation -/
abbrev JBTransferFiberwise0 : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ F : C ⥤ Cat.{0,0}, Σ G : Grothendieck F ⥤ Type, Σ a : Cocone G, IsColimit a
noncomputable abbrev JBTransferFiberwise0Property (x : JBTransferFiberwise0) : Prop := by
  rcases x with ⟨C,c,F,G,a,h⟩
  exact (isColimitCoconeFiberwiseColimitOfCocone h).desc (coconeFiberwiseColimitOfCocone a) = 𝟙 _
/-- a universal cocone in a fiberwise colimit calculation -/
abbrev JBTransferFiberwise1 : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ F : C ⥤ Cat.{0,0}, Σ G : Grothendieck F ⥤ Type, Σ a : Cocone (fiberwiseColimit G), IsColimit a
noncomputable abbrev JBTransferFiberwise1Property (x : JBTransferFiberwise1) : Prop := by
  rcases x with ⟨C,c,F,G,a,h⟩
  exact (isColimitCoconeOfFiberwiseCocone h).desc (coconeOfCoconeFiberwiseColimit a) = 𝟙 _
end JBFiberwiseCoconeTransfersModels
section JBFiberwiseColimitComparisonsModels
open CategoryTheory CategoryTheory.Limits
/-- a category valued functor -/
abbrev JBGrothendieckColimitIso : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; (C ⥤ Cat.{0,0})
noncomputable abbrev JBGrothendieckColimitIsoProperty (x : JBGrothendieckColimitIso) : Prop := by
  rcases x with ⟨C,c,F⟩
  exact let e := fiberwiseColimCompColimIso (F := F) (H := Type); e.hom ≫ e.inv = 𝟙 _
/-- an arrow in the total category -/
abbrev JBFiberwiseComparison : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ F : C ⥤ Cat.{0,0}, Σ _G : Grothendieck F ⥤ Type, Σ X : Grothendieck F, Σ Y : Grothendieck F, (X ⟶ Y)
noncomputable abbrev JBFiberwiseComparisonProperty (x : JBFiberwiseComparison) : Prop := by
  rcases x with ⟨C,c,F,G,X,Y,f⟩
  exact let a := natTransIntoForgetCompFiberwiseColimit G; G.map f ≫ a.app Y = a.app X ≫ (Grothendieck.forget F ⋙ fiberwiseColimit G).map f
end JBFiberwiseColimitComparisonsModels
section JBUniversalHomComparisonsModels
open CategoryTheory CategoryTheory.Limits
/-- a diagram admitting a limit and a test object -/
abbrev JBChosenHomIsolimit : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ J : Type, Σ j : SmallCategory J, letI := j; Σ F : J ⥤ C, PLift (HasLimit F) × C
noncomputable abbrev JBChosenHomIsolimitProperty (x : JBChosenHomIsolimit) : Prop := by
  rcases x with ⟨C,c,J,j,F,⟨h⟩,X⟩
  exact let e := limit.homIso F X; e.hom ≫ e.inv = 𝟙 _
/-- a diagram admitting a colimit and a test object -/
abbrev JBChosenHomIsocolimit : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ J : Type, Σ j : SmallCategory J, letI := j; Σ F : J ⥤ C, PLift (HasColimit F) × C
noncomputable abbrev JBChosenHomIsocolimitProperty (x : JBChosenHomIsocolimit) : Prop := by
  rcases x with ⟨C,c,J,j,F,⟨h⟩,X⟩
  exact let e := colimit.homIso F X; e.inv ≫ e.hom = 𝟙 _
end JBUniversalHomComparisonsModels
section JBPreorderExtremalObjectsModels
open CategoryTheory CategoryTheory.Limits
/-- a preorder with a chosen extremal arrow -/
abbrev JBExtremeBotArrow : Type _ := Σ X : Type, Σ o : Preorder X, letI := o; Σ b : OrderBot X, letI := b; Σ y : X, ((⊥ : X) ⟶ y)
noncomputable abbrev JBExtremeBotArrowProperty (x : JBExtremeBotArrow) : Prop := by
  rcases x with ⟨X,o,b,y,f⟩
  exact (Preorder.isInitialBot X).to y = f
/-- a preorder with a chosen extremal arrow -/
abbrev JBExtremeTopArrow : Type _ := Σ X : Type, Σ o : Preorder X, letI := o; Σ b : OrderTop X, letI := b; Σ y : X, (y ⟶ (⊤ : X))
noncomputable abbrev JBExtremeTopArrowProperty (x : JBExtremeTopArrow) : Prop := by
  rcases x with ⟨X,o,b,y,f⟩
  exact (Preorder.isTerminalTop X).from y = f
end JBPreorderExtremalObjectsModels
section JBFiniteCategoryProductsModels
open CategoryTheory CategoryTheory.Limits
/-- an element of a finite product of finite types -/
abbrev JBFintypeCatProductComparison : Type _ := Σ I : Type, Σ F : I → FintypeCat.{0}, PLift (Finite I) × ((i : I) → F i)
noncomputable abbrev JBFintypeCatProductComparisonProperty (x : JBFintypeCatProductComparison) : Prop := by
  rcases x with ⟨I,F,⟨h⟩,x⟩
  exact let e := CategoryTheory.Limits.FintypeCat.productEquiv F; e (e.symm x) = x
end JBFiniteCategoryProductsModels
section JBProductWidePullbackFansModels
open CategoryTheory CategoryTheory.Limits
/-- a fan and a family of arrows into a terminal object -/
abbrev JBWideProductFan : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ I : Type, Σ F : I → C, Σ B : C, Σ _a : Fan F, ((i : I) → F i ⟶ B) × IsTerminal B × I
noncomputable abbrev JBWideProductFanProperty (x : JBWideProductFan) : Prop := by
  rcases x with ⟨C,c,I,F,B,a,g,h,i⟩
  exact (WidePullbackCone.ofFan g a h).toFan.proj i = a.proj i
/-- a product fan over a terminal object -/
abbrev JBWideProductLimit : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ I : Type, Σ F : I → C, Σ B : C, Σ a : Fan F, ((i : I) → F i ⟶ B) × IsTerminal B × IsLimit a
noncomputable abbrev JBWideProductLimitProperty (x : JBWideProductLimit) : Prop := by
  rcases x with ⟨C,c,I,F,B,a,g,h,k⟩
  exact (WidePullbackCone.isLimitOfFan g k h).lift (WidePullbackCone.ofFan g a h) = 𝟙 _
end JBProductWidePullbackFansModels
section JBExtendedFiniteFansModels
open CategoryTheory CategoryTheory.Limits
/-- a fan on the tail and a binary fan attaching the first object -/
abbrev JBFiniteFanExtension : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ n : ℕ, Σ F : Fin (n+1) → C, Σ a : Fan (fun i : Fin n => F i.succ), BinaryFan (F 0) a.pt
noncomputable abbrev JBFiniteFanExtensionProperty (x : JBFiniteFanExtension) : Prop := by
  rcases x with ⟨C,c,n,F,a,d⟩
  exact (CategoryTheory.extendFan (f := F) a d).proj 0 = d.fst
end JBExtendedFiniteFansModels
section JBPredicateProductFansModels
open CategoryTheory CategoryTheory.Limits
/-- an indexed family and a predicate on the index type -/
abbrev JBPredicateFan : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ I : Type, Σ _F : I → C, (I → Prop) × PLift (HasProducts.{0} C)
noncomputable abbrev JBPredicateFanProperty (x : JBPredicateFan) : Prop := by
  rcases x with ⟨C,c,I,F,P,⟨h⟩⟩
  exact by classical exact (Pi.binaryFanOfPropIsLimit F P).lift (Pi.binaryFanOfProp F P) = 𝟙 _
end JBPredicateProductFansModels
section JBSingleObjectLimitComparisonsModels
open CategoryTheory CategoryTheory.Limits
/-- a group action with a chosen universal element -/
abbrev JBSingleObjAction0 : Type _ := Σ G : Type, Σ g : Group G, letI := g; Σ F : CategoryTheory.SingleObj G ⥤ Type, limit F
noncomputable abbrev JBSingleObjAction0Property (x : JBSingleObjAction0) : Prop := by
  rcases x with ⟨G,g,F,x⟩
  exact let e := CategoryTheory.Limits.SingleObj.Types.limitEquivFixedPoints F; e.symm (e x) = x
/-- a group action with a chosen universal element -/
abbrev JBSingleObjAction1 : Type _ := Σ G : Type, Σ g : Group G, letI := g; Σ F : CategoryTheory.SingleObj G ⥤ Type, colimit F
noncomputable abbrev JBSingleObjAction1Property (x : JBSingleObjAction1) : Prop := by
  rcases x with ⟨G,g,F,x⟩
  exact let e := CategoryTheory.Limits.SingleObj.Types.colimitEquivQuotient F; e.symm (e x) = x
/-- a group action with a chosen universal element -/
abbrev JBSingleObjAction2 : Type _ := Σ G : Type, Σ g : Group G, letI := g; Σ F : CategoryTheory.SingleObj G ⥤ Type, F.ColimitType
noncomputable abbrev JBSingleObjAction2Property (x : JBSingleObjAction2) : Prop := by
  rcases x with ⟨G,g,F,x⟩
  exact let e := CategoryTheory.Limits.SingleObj.colimitTypeRelEquivOrbitRelQuotient F; e.symm (e x) = x
end JBSingleObjectLimitComparisonsModels
section JBSectionLimitComparisonsModels
open CategoryTheory CategoryTheory.Limits
/-- a limiting cone and a compatible family -/
abbrev JBLimitTypeSections : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ F : C ⥤ Type, Σ a : Cone F, IsLimit a × F.sections
noncomputable abbrev JBLimitTypeSectionsProperty (x : JBLimitTypeSections) : Prop := by
  rcases x with ⟨C,c,F,a,h,x⟩
  exact let e := Types.isLimitEquivSections h; e (e.symm x) = x
/-- a section of a type-valued diagram -/
abbrev JBLiftedTypeSections : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ F : C ⥤ Type, F.sections
noncomputable abbrev JBLiftedTypeSectionsProperty (x : JBLiftedTypeSections) : Prop := by
  rcases x with ⟨C,c,F,x⟩
  exact let e := Types.sectionsEquiv.{0} F; e.symm (e x) = x
end JBSectionLimitComparisonsModels
section JBConnectedSingletonColimitsModels
open CategoryTheory CategoryTheory.Limits
/-- a connected small category -/
abbrev JBConnectedSingletonColimit : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; PLift (IsConnected C)
noncomputable abbrev JBConnectedSingletonColimitProperty (x : JBConnectedSingletonColimit) : Prop := by
  rcases x with ⟨C,c,⟨h⟩⟩
  exact let e := Types.colimitConstPUnitIsoPUnit.{0,0,0} C; e.hom ≫ e.inv = 𝟙 _
end JBConnectedSingletonColimitsModels
section JBExactFunctorRecoveriesModels
open CategoryTheory CategoryTheory.Limits
/-- a natural transformation between left exact endofunctors -/
abbrev JBExactLeftUnderlying : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ F : LeftExactFunctor C C, Σ G : LeftExactFunctor C C, (F ⟶ G)
noncomputable abbrev JBExactLeftUnderlyingProperty (x : JBExactLeftUnderlying) : Prop := by
  rcases x with ⟨C,c,F,G,a⟩
  exact (LeftExactFunctor.fullyFaithful C C).preimage ((LeftExactFunctor.forget C C).map a) = a
/-- a natural transformation between right exact endofunctors -/
abbrev JBExactRightUnderlying : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ F : RightExactFunctor C C, Σ G : RightExactFunctor C C, (F ⟶ G)
noncomputable abbrev JBExactRightUnderlyingProperty (x : JBExactRightUnderlying) : Prop := by
  rcases x with ⟨C,c,F,G,a⟩
  exact (RightExactFunctor.fullyFaithful C C).preimage ((RightExactFunctor.forget C C).map a) = a
end JBExactFunctorRecoveriesModels
section JBPointwiseUniversalObjectsModels
open CategoryTheory CategoryTheory.Limits
/-- a diagram of initial objects -/
abbrev JBPointwiseExtremeInitial : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ J : Type, Σ j : SmallCategory J, letI := j; Σ F : J ⥤ C, ((X : J) → IsInitial (F.obj X))
noncomputable abbrev JBPointwiseExtremeInitialProperty (x : JBPointwiseExtremeInitial) : Prop := by
  rcases x with ⟨C,c,J,j,F,h⟩
  exact (CategoryTheory.Functor.isInitial (F := F) h).to F = 𝟙 F
/-- a diagram of terminal objects -/
abbrev JBPointwiseExtremeTerminal : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ J : Type, Σ j : SmallCategory J, letI := j; Σ F : J ⥤ C, ((X : J) → IsTerminal (F.obj X))
noncomputable abbrev JBPointwiseExtremeTerminalProperty (x : JBPointwiseExtremeTerminal) : Prop := by
  rcases x with ⟨C,c,J,j,F,h⟩
  exact (CategoryTheory.Functor.isTerminal (F := F) h).from F = 𝟙 F
end JBPointwiseUniversalObjectsModels
section JBRelativeSliceIdentitiesModels
open CategoryTheory CategoryTheory.Limits
/-- a morphism property containing identities and a chosen object -/
abbrev JBRelativeIdUnder : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ P : MorphismProperty C, PLift P.ContainsIdentities × C
noncomputable abbrev JBRelativeIdUnderProperty (x : JBRelativeIdUnder) : Prop := by
  rcases x with ⟨C,c,P,⟨h⟩,X⟩
  exact (MorphismProperty.Under.mkIdInitial P X).to (MorphismProperty.Under.mk ⊤ (𝟙 X) (P.id_mem X)) = 𝟙 _
/-- a morphism property containing identities and a chosen object -/
abbrev JBRelativeIdOver : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ P : MorphismProperty C, PLift P.ContainsIdentities × C
noncomputable abbrev JBRelativeIdOverProperty (x : JBRelativeIdOver) : Prop := by
  rcases x with ⟨C,c,P,⟨h⟩,X⟩
  exact (MorphismProperty.Over.mkIdTerminal P X).from (MorphismProperty.Over.mk ⊤ (𝟙 X) (P.id_mem X)) = 𝟙 _
end JBRelativeSliceIdentitiesModels
section JBBinaryBiconeVertexComparisonsModels
open CategoryTheory CategoryTheory.Limits
/-- a vertex isomorphism compatible with both inclusions and projections -/
abbrev JBBinaryBiconeIsoTransport : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ z : HasZeroMorphisms C, letI := z; Σ X : C, Σ Y : C, Σ a : BinaryBicone X Y, Σ d : BinaryBicone X Y, {e : a.pt ≅ d.pt // a.inl ≫ e.hom = d.inl ∧ a.inr ≫ e.hom = d.inr ∧ e.hom ≫ d.fst = a.fst ∧ e.hom ≫ d.snd = a.snd}
noncomputable abbrev JBBinaryBiconeIsoTransportProperty (x : JBBinaryBiconeIsoTransport) : Prop := by
  rcases x with ⟨C,c,z,X,Y,a,d,e,h,k,l,m⟩
  exact let e := BinaryBicones.ext e h k l m; e.hom ≫ e.inv = 𝟙 _
end JBBinaryBiconeVertexComparisonsModels
section JBPairedConeDiagramsModels
open CategoryTheory CategoryTheory.Limits
/-- two cones with the same base diagram and an index -/
abbrev JBPairedConeDiagram : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ J : Type, Σ j : SmallCategory J, letI := j; Σ F : J ⥤ C, Cone F × Cone F × CategoryTheory.Bicone J
noncomputable abbrev JBPairedConeDiagramProperty (x : JBPairedConeDiagram) : Prop := by
  rcases x with ⟨C,c,J,j,F,a,d,k⟩
  exact (CategoryTheory.biconeMk J a d).map (𝟙 k) = 𝟙 _
end JBPairedConeDiagramsModels
section JBDisjointIndexFansModels
open CategoryTheory CategoryTheory.Limits
/-- two indexed families and a binary fan on their vertices -/
abbrev JBCombinedFanLeg : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ I : Type, Σ F : I → C, Σ K : Type, Σ G : K → C, Σ a : Fan F, Σ d : Fan G, BinaryFan a.pt d.pt × I
noncomputable abbrev JBCombinedFanLegProperty (x : JBCombinedFanLeg) : Prop := by
  rcases x with ⟨C,c,I,F,K,G,a,d,b,k⟩
  exact Fan.combPairHoms a d b (Sum.inl k) = b.fst ≫ a.proj k
/-- two indexed families and a binary cofan on their vertices -/
abbrev JBCombinedCofanLeg : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ I : Type, Σ F : I → C, Σ K : Type, Σ G : K → C, Σ a : Cofan F, Σ d : Cofan G, BinaryCofan a.pt d.pt × I
noncomputable abbrev JBCombinedCofanLegProperty (x : JBCombinedCofanLeg) : Prop := by
  rcases x with ⟨C,c,I,F,K,G,a,d,b,k⟩
  exact Cofan.combPairHoms a d b (Sum.inl k) = a.inj k ≫ b.inl
end JBDisjointIndexFansModels
section JBKernelPairCoequalizersModels
open CategoryTheory CategoryTheory.Limits
/-- a regular epimorphism with a kernel pair -/
abbrev JBKernelPairCoequalizer : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ R : C, Σ X : C, Σ Y : C, Σ f : X ⟶ Y, Σ a : R ⟶ X, Σ d : R ⟶ X, PLift (IsKernelPair f a d) × RegularEpi f
noncomputable abbrev JBKernelPairCoequalizerProperty (x : JBKernelPairCoequalizer) : Prop := by
  rcases x with ⟨C,c,R,X,Y,f,a,d,⟨k⟩,h⟩
  exact (k.toCoequalizer h).desc (Cofork.ofπ f k.w) = 𝟙 _
end JBKernelPairCoequalizersModels
section JBZeroMorphismImagesModels
open CategoryTheory CategoryTheory.Limits
/-- two objects in a category with zero object and zero morphisms -/
abbrev JBZeroImageComparison : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ z : HasZeroMorphisms C, letI := z; PLift (HasZeroObject C) × C × C
noncomputable abbrev JBZeroImageComparisonProperty (x : JBZeroImageComparison) : Prop := by
  rcases x with ⟨C,c,z,⟨h⟩,X,Y⟩
  exact let a := imageFactorisationZero X Y; a.isImage.lift a.F = 𝟙 _
end JBZeroMorphismImagesModels
section JBCoproductFamilySumsModels
open CategoryTheory CategoryTheory.Limits
/-- a coproduct and coproducts of its two subfamilies -/
abbrev JBSumCofanComparison : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ I : Type, Σ J : Type, Σ X : I ⊕ J → C, Σ a : Cofan X, Σ d : Cofan (X ∘ Sum.inl), Σ e : Cofan (X ∘ Sum.inr), IsColimit a × IsColimit d × IsColimit e
noncomputable abbrev JBSumCofanComparisonProperty (x : JBSumCofanComparison) : Prop := by
  rcases x with ⟨C,c,I,J,X,a,d,e,h,k,l⟩
  exact (MonoCoprod.isColimitBinaryCofanSum a d e h k l).desc (MonoCoprod.binaryCofanSum a d e k l) = 𝟙 _
end JBCoproductFamilySumsModels
section JBElementCategoryConesModels
open CategoryTheory CategoryTheory.Limits
/-- a diagram of elements and a chosen index -/
abbrev JBElementsConeProjection : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ J : Type, Σ j : SmallCategory J, letI := j; Σ A : C ⥤ Type, (J ⥤ A.Elements) × J
noncomputable abbrev JBElementsConeProjectionProperty (x : JBElementsConeProjection) : Prop := by
  rcases x with ⟨C,c,J,j,A,F,k⟩
  exact limit.π ((F ⋙ CategoryTheory.Functor.Elements.π A) ⋙ A) k (CategoryTheory.Functor.Elements.CreatesLimitsAux.liftedConeElement' F) = (F.obj k).2
/-- a diagram of elements whose projection admits a preserved limit -/
abbrev JBElementsLiftIso : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ J : Type, Σ j : SmallCategory J, letI := j; Σ A : C ⥤ Type, Σ _F : J ⥤ A.Elements, PLift (HasLimitsOfShape J C) × PLift (PreservesLimitsOfShape J A)
noncomputable abbrev JBElementsLiftIsoProperty (x : JBElementsLiftIso) : Prop := by
  rcases x with ⟨C,c,J,j,A,F,⟨h⟩,⟨k⟩⟩
  exact let e := CategoryTheory.Functor.Elements.CreatesLimitsAux.isValidLift F; e.hom ≫ e.inv = 𝟙 _
/-- a diagram of elements whose projection admits a preserved limit -/
abbrev JBElementsLiftUniversal : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ J : Type, Σ j : SmallCategory J, letI := j; Σ A : C ⥤ Type, Σ _F : J ⥤ A.Elements, PLift (HasLimitsOfShape J C) × PLift (PreservesLimitsOfShape J A)
noncomputable abbrev JBElementsLiftUniversalProperty (x : JBElementsLiftUniversal) : Prop := by
  rcases x with ⟨C,c,J,j,A,F,⟨h⟩,⟨k⟩⟩
  exact (CategoryTheory.Functor.Elements.CreatesLimitsAux.isLimit F).lift (CategoryTheory.Functor.Elements.CreatesLimitsAux.liftedCone F) = 𝟙 _
end JBElementCategoryConesModels
section JBUniversalElementRepresentationsModels
open CategoryTheory CategoryTheory.Limits
/-- an initial element and an element at a test object -/
abbrev JBUniversalElementcorepresentable : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ F : C ⥤ Type, Σ E : F.Elements, Σ X : C, IsInitial E × F.obj X
noncomputable abbrev JBUniversalElementcorepresentableProperty (x : JBUniversalElementcorepresentable) : Prop := by
  rcases x with ⟨C,c,F,E,X,h,x⟩
  exact let e := (CategoryTheory.Functor.Elements.corepresentableByOfIsInitial h).homEquiv; e (e.symm x) = x
/-- an initial element and an element at a test object -/
abbrev JBUniversalElementrepresentable : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ F : Cᵒᵖ ⥤ Type, Σ E : F.Elements, Σ X : C, IsInitial E × F.obj (Opposite.op X)
noncomputable abbrev JBUniversalElementrepresentableProperty (x : JBUniversalElementrepresentable) : Prop := by
  rcases x with ⟨C,c,F,E,X,h,x⟩
  exact let e := (CategoryTheory.Functor.Elements.representableByOfIsInitial h).homEquiv; e (e.symm x) = x
end JBUniversalElementRepresentationsModels
section JBWeightedConeIdentitiesModels
open CategoryTheory CategoryTheory.Limits
/-- a diagram and the object representing a weight -/
abbrev JBWeightedCoyonedaTest : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ J : Type, Σ j : SmallCategory J, letI := j; Σ _F : J ⥤ C, J
noncomputable abbrev JBWeightedCoyonedaTestProperty (x : JBWeightedCoyonedaTest) : Prop := by
  rcases x with ⟨C,c,J,j,F,k⟩
  exact IsLimit.lift (WeightedCone.isLimitCoyoneda F k) (WeightedCone.coyoneda F k) = 𝟙 _
/-- a diagram with all small weighted limits -/
abbrev JBWeightedFlipIso : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ J : Type, Σ j : SmallCategory J, letI := j; Σ F : J ⥤ C, PLift (CategoryTheory.Functor.HasWeightedLimFlipObj.{0} F)
noncomputable abbrev JBWeightedFlipIsoProperty (x : JBWeightedFlipIso) : Prop := by
  rcases x with ⟨C,c,J,j,F,⟨h⟩⟩
  exact let e := F.weightedLimFlipObjIso'; e.hom ≫ e.inv = 𝟙 _
end JBWeightedConeIdentitiesModels
section JBWeightedConePresentationsModels
open CategoryTheory CategoryTheory.Limits
/-- a compatible family of weighted legs and a selected index -/
abbrev JBWeightedManualCone : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ J : Type, Σ j : SmallCategory J, letI := j; Σ F : J ⥤ C, Σ W : J ⥤ Type, Σ X : C, Σ a : (∀ ⦃k : J⦄ (_ : W.obj k), X ⟶ F.obj k), PLift (∀ ⦃k l : J⦄ (x : W.obj k) (g : k ⟶ l), a x ≫ F.map g = a (W.map g x)) × (Σ k : J, W.obj k)
noncomputable abbrev JBWeightedManualConeProperty (x : JBWeightedManualCone) : Prop := by
  rcases x with ⟨C,c,J,j,F,W,X,a,⟨h⟩,k,x⟩
  exact (WeightedCone.mk (F := F) (W := W) X a h).π x = a x
/-- a limiting weighted cone -/
abbrev JBWeightedLimitConstructor : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ J : Type, Σ j : SmallCategory J, letI := j; Σ F : J ⥤ C, Σ W : J ⥤ Type, Σ a : WeightedCone W F, WeightedCone.IsLimit a
noncomputable abbrev JBWeightedLimitConstructorProperty (x : JBWeightedLimitConstructor) : Prop := by
  rcases x with ⟨C,c,J,j,F,W,a,h⟩
  exact let q := WeightedCone.IsLimit.mk (c := a) (IsLimit.lift h) (fun d {_} x => IsLimit.fac h d (CategoryTheory.Functor.elementsMk _ _ x)) (fun d m hm => IsLimit.uniq h d m (fun i => hm i.val)); IsLimit.lift q a = 𝟙 _
end JBWeightedConePresentationsModels
section JBFunctorToTypesImageMapsModels
open CategoryTheory CategoryTheory.Limits
/-- a natural transformation and a factorization through a monomorphism -/
abbrev JBTypeFunctorImageMap : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ F : C ⥤ Type, Σ G : C ⥤ Type, Σ a : F ⟶ G, MonoFactorisation a
noncomputable abbrev JBTypeFunctorImageMapProperty (x : JBTypeFunctorImageMap) : Prop := by
  rcases x with ⟨C,c,F,G,a,d⟩
  exact (FunctorToTypes.monoFactorisationIsImage a).lift d ≫ d.m = (FunctorToTypes.monoFactorisation a).m
end JBFunctorToTypesImageMapsModels
section JBCombinedPullbackDiagramsModels
open CategoryTheory CategoryTheory.Limits
/-- two natural transformations with pointwise pullback cones -/
abbrev JBPointwisePullbackDiagram : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ J : Type, Σ j : SmallCategory J, letI := j; Σ F : J ⥤ C, Σ G : J ⥤ C, Σ H : J ⥤ C, Σ f : F ⟶ H, Σ g : G ⟶ H, Σ a : ((X : J) → PullbackCone (f.app X) (g.app X)), ((X : J) → IsLimit (a X))
noncomputable abbrev JBPointwisePullbackDiagramProperty (x : JBPointwisePullbackDiagram) : Prop := by
  rcases x with ⟨C,c,J,j,F,G,H,f,g,a,h⟩
  exact (PullbackCone.combineIsLimit f g a h).lift (PullbackCone.combine f g a h) = 𝟙 _
end JBCombinedPullbackDiagramsModels
section JBFiberStructuredArrowsModels
open CategoryTheory CategoryTheory.Limits
/-- a structured arrow and an object of its source fiber -/
abbrev JBStructuredArrowBase : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ F : C ⥤ Cat.{0,0}, Σ G : C ⥤ C, Σ d : C, (F.obj d) × StructuredArrow d G
noncomputable abbrev JBStructuredArrowBaseProperty (x : JBStructuredArrowBase) : Prop := by
  rcases x with ⟨C,c,F,G,d,x,a⟩
  exact ((Grothendieck.structuredArrowToStructuredArrowPre F G d x).obj a).right.base = a.right
end JBFiberStructuredArrowsModels
section JBPresheafInterchangeDiagramsModels
open CategoryTheory CategoryTheory.Limits
/-- a presheaf with a diagram in the opposite category -/
abbrev JBPresheafInterchangefunctorToInterchangeIso : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ J : Type, Σ j : SmallCategory J, letI := j; Σ _A : Cᵒᵖ ⥤ Type, (J ⥤ Cᵒᵖ) × PLift (HasFiniteColimits C)
noncomputable abbrev JBPresheafInterchangefunctorToInterchangeIsoProperty (x : JBPresheafInterchangefunctorToInterchangeIso) : Prop := by
  rcases x with ⟨C,c,J,j,A,K,⟨h⟩⟩
  exact let e := PreservesFiniteLimitsOfIsFilteredCostructuredArrowYonedaAux.functorToInterchangeIso A K; e.hom ≫ e.inv = 𝟙 _
/-- a presheaf with a diagram in the opposite category -/
abbrev JBPresheafInterchangeflipFunctorToInterchange : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ J : Type, Σ j : SmallCategory J, letI := j; Σ _A : Cᵒᵖ ⥤ Type, (J ⥤ Cᵒᵖ) × PLift (HasFiniteColimits C)
noncomputable abbrev JBPresheafInterchangeflipFunctorToInterchangeProperty (x : JBPresheafInterchangeflipFunctorToInterchange) : Prop := by
  rcases x with ⟨C,c,J,j,A,K,⟨h⟩⟩
  exact let e := PreservesFiniteLimitsOfIsFilteredCostructuredArrowYonedaAux.flipFunctorToInterchange A K; e.inv ≫ e.hom = 𝟙 _
end JBPresheafInterchangeDiagramsModels
section JBPresheafInterchangeLimitsModels
open CategoryTheory CategoryTheory.Limits
/-- a presheaf with a diagram in the opposite category -/
abbrev JBPresheafInterchangeisoAux : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ J : Type, Σ j : SmallCategory J, letI := j; Σ _A : Cᵒᵖ ⥤ Type, (J ⥤ Cᵒᵖ) × PLift (HasFiniteColimits C) × PLift (FinCategory J)
noncomputable abbrev JBPresheafInterchangeisoAuxProperty (x : JBPresheafInterchangeisoAux) : Prop := by
  rcases x with ⟨C,c,J,j,A,K,⟨h⟩,⟨l⟩⟩
  exact let e := PreservesFiniteLimitsOfIsFilteredCostructuredArrowYonedaAux.isoAux A K; e.hom ≫ e.inv = 𝟙 _
/-- a presheaf with a diagram in the opposite category -/
abbrev JBPresheafInterchangeiso : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ J : Type, Σ j : SmallCategory J, letI := j; Σ A : Cᵒᵖ ⥤ Type, (J ⥤ Cᵒᵖ) × PLift (HasFiniteColimits C) × PLift (FinCategory J) × PLift (IsFiltered (CostructuredArrow yoneda A))
noncomputable abbrev JBPresheafInterchangeisoProperty (x : JBPresheafInterchangeiso) : Prop := by
  rcases x with ⟨C,c,J,j,A,K,⟨h⟩,⟨l⟩,⟨r⟩⟩
  exact let e := PreservesFiniteLimitsOfIsFilteredCostructuredArrowYonedaAux.iso A K; e.inv ≫ e.hom = 𝟙 _
end JBPresheafInterchangeLimitsModels
section JBConnectedCostructuredLimitsModels
open CategoryTheory CategoryTheory.Limits
/-- a diagram of costructured arrows and a chosen index -/
abbrev JBConnectedArrowComponent : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ J : Type, Σ j : SmallCategory J, letI := j; Σ K : C ⥤ C, Σ B : C, Σ _F : J ⥤ CostructuredArrow K B, J
noncomputable abbrev JBConnectedArrowComponentProperty (x : JBConnectedArrowComponent) : Prop := by
  rcases x with ⟨C,c,J,j,K,B,F,k⟩
  exact (CostructuredArrow.CreatesConnected.natTransInCostructuredArrow F).app k = (F.obj k).hom
/-- a limiting cone over the projection of a connected diagram -/
abbrev JBConnectedArrowLift : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ J : Type, Σ j : SmallCategory J, letI := j; Σ K : C ⥤ C, Σ B : C, Σ F : J ⥤ CostructuredArrow K B, Σ a : Cone (F ⋙ CostructuredArrow.proj K B), IsLimit a × PLift (IsConnected J)
noncomputable abbrev JBConnectedArrowLiftProperty (x : JBConnectedArrowLift) : Prop := by
  rcases x with ⟨C,c,J,j,K,B,F,a,h,⟨k⟩⟩
  exact (CostructuredArrow.CreatesConnected.isLimitRaiseCone h).lift (CostructuredArrow.CreatesConnected.raiseCone a) = 𝟙 _
end JBConnectedCostructuredLimitsModels
section JBRepresentablePresheafColimitsModels
open CategoryTheory CategoryTheory.Limits
/-- a presheaf of types -/
abbrev JBPresheafRepresentable0 : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; (Cᵒᵖ ⥤ Type)
noncomputable abbrev JBPresheafRepresentable0Property (x : JBPresheafRepresentable0) : Prop := by
  rcases x with ⟨C,c,P⟩
  exact (Presheaf.colimitOfRepresentable.{0} P).desc (Presheaf.coconeOfRepresentable.{0} P) = 𝟙 _
/-- a presheaf of types -/
abbrev JBPresheafRepresentable1 : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; (Cᵒᵖ ⥤ Type)
noncomputable abbrev JBPresheafRepresentable1Property (x : JBPresheafRepresentable1) : Prop := by
  rcases x with ⟨C,c,P⟩
  exact (Presheaf.isColimitTautologicalCocone'.{0} P).desc (Presheaf.tautologicalCocone'.{0} P) = 𝟙 _
/-- a presheaf of types -/
abbrev JBPresheafRepresentable2 : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; (Cᵒᵖ ⥤ Type)
noncomputable abbrev JBPresheafRepresentable2Property (x : JBPresheafRepresentable2) : Prop := by
  rcases x with ⟨C,c,P⟩
  exact (Presheaf.isColimitTautologicalCocone P).desc (Presheaf.tautologicalCocone P) = 𝟙 _
end JBRepresentablePresheafColimitsModels
section JBShrunkYonedaPresentationsModels
open CategoryTheory CategoryTheory.Limits
/-- a covariant functor to types -/
abbrev JBShrunkDiagramFlip : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; (C ⥤ Type)
noncomputable abbrev JBShrunkDiagramFlipProperty (x : JBShrunkDiagramFlip) : Prop := by
  rcases x with ⟨C,c,F⟩
  exact (CategoryTheory.Functor.Elements.isColimitCoconeπOpCompShrinkYonedaFlip F).desc (CategoryTheory.Functor.Elements.coconeπOpCompShrinkYonedaFlip F) = 𝟙 _
/-- a covariant functor to types and a chosen object -/
abbrev JBShrunkDiagramObj : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; (C ⥤ Type) × C
noncomputable abbrev JBShrunkDiagramObjProperty (x : JBShrunkDiagramObj) : Prop := by
  rcases x with ⟨C,c,F,X⟩
  exact (CategoryTheory.Functor.Elements.isColimitCoconeπOpCompShrinkYonedaObj F X).desc (CategoryTheory.Functor.Elements.coconeπOpCompShrinkYonedaObj F X) = 𝟙 _
end JBShrunkYonedaPresentationsModels
section JBShrunkYonedaInitialObjectsModels
open CategoryTheory CategoryTheory.Limits
/-- an object representing a covariant functor -/
abbrev JBShrunkYonedaIdentity : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; C
noncomputable abbrev JBShrunkYonedaIdentityProperty (x : JBShrunkYonedaIdentity) : Prop := by
  rcases x with ⟨C,c,X⟩
  exact (CategoryTheory.Functor.Elements.isInitialElementsMkShrinkYonedaObjObjEquivId.{0} X).to (CategoryTheory.Functor.elementsMk (shrinkYoneda.{0}.flip.obj (Opposite.op X)) X (shrinkYonedaObjObjEquiv.symm (𝟙 X))) = 𝟙 _
end JBShrunkYonedaInitialObjectsModels
section JBIndPresentationComparisonsModels
open CategoryTheory CategoryTheory.Limits
/-- a presheaf given as an ind-object -/
abbrev JBIndCocone : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ A : Cᵒᵖ ⥤ Type, PLift (IsIndObject A)
noncomputable abbrev JBIndCoconeProperty (x : JBIndCocone) : Prop := by
  rcases x with ⟨C,c,A,⟨h⟩⟩
  exact h.presentation.coconeIsColimit.desc h.presentation.cocone = 𝟙 _
/-- an ind-object -/
abbrev JBIndPresentationYoneda : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Ind C
noncomputable abbrev JBIndPresentationYonedaProperty (x : JBIndPresentationYoneda) : Prop := by
  rcases x with ⟨C,c,X⟩
  exact let e := Ind.colimitPresentationCompYoneda X; e.hom ≫ e.inv = 𝟙 _
end JBIndPresentationComparisonsModels
section JBIndCategoryComparisonsModels
open CategoryTheory CategoryTheory.Limits
/-- an ind-object -/
abbrev JBIndComparisonEquiv0 : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Ind C
noncomputable abbrev JBIndComparisonEquiv0Property (x : JBIndComparisonEquiv0) : Prop := by
  rcases x with ⟨C,c,X⟩
  exact let e := (Ind.equivalence C).unitIso.app X; e.hom ≫ e.inv = 𝟙 _
/-- an ind-object over a finitely cocomplete category -/
abbrev JBIndComparisonEquiv1 : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Ind C × PLift (HasFiniteColimits C)
noncomputable abbrev JBIndComparisonEquiv1Property (x : JBIndComparisonEquiv1) : Prop := by
  rcases x with ⟨C,c,X,⟨h⟩⟩
  exact let e := (Ind.leftExactFunctorEquivalence C).unitIso.app X; e.hom ≫ e.inv = 𝟙 _
end JBIndCategoryComparisonsModels
section JBIndFaithfulEmbeddingsModels
open CategoryTheory CategoryTheory.Limits
/-- an arrow in the source of the embedding -/
abbrev JBIndFullinclusion : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ X : Ind C, Σ Y : Ind C, (X ⟶ Y)
noncomputable abbrev JBIndFullinclusionProperty (x : JBIndFullinclusion) : Prop := by
  rcases x with ⟨C,c,X,Y,f⟩
  exact (Ind.inclusion.fullyFaithful (C := C)).preimage ((Ind.inclusion (C := C)).map f) = f
/-- an arrow in the source of the embedding -/
abbrev JBIndFullyoneda : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ X : C, Σ Y : C, (X ⟶ Y)
noncomputable abbrev JBIndFullyonedaProperty (x : JBIndFullyoneda) : Prop := by
  rcases x with ⟨C,c,X,Y,f⟩
  exact (Ind.yoneda.fullyFaithful (C := C)).preimage ((Ind.yoneda (C := C)).map f) = f
end JBIndFaithfulEmbeddingsModels
section JBIndParallelPairPresentationsModels
open CategoryTheory CategoryTheory.Limits
/-- a presentation of parallel arrows -/
abbrev JBIndParallelPair0 : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ A : Cᵒᵖ ⥤ Type, Σ B : Cᵒᵖ ⥤ Type, Σ f : A ⟶ B, Σ g : A ⟶ B, IndParallelPairPresentation f g
noncomputable abbrev JBIndParallelPair0Property (x : JBIndParallelPair0) : Prop := by
  rcases x with ⟨C,c,A,B,f,g,P⟩
  exact let e := P.parallelPairIsoParallelPairCompYoneda; e.hom ≫ e.inv = 𝟙 _
/-- a presentation of parallel arrows -/
abbrev JBIndParallelPair1 : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ A : Ind C, Σ B : Ind C, Σ f : A ⟶ B, Σ g : A ⟶ B, IndParallelPairPresentation ((Ind.inclusion C).map f) ((Ind.inclusion C).map g)
noncomputable abbrev JBIndParallelPair1Property (x : JBIndParallelPair1) : Prop := by
  rcases x with ⟨C,c,A,B,f,g,P⟩
  exact let e := P.parallelPairIsoParallelPairCompIndYoneda; e.inv ≫ e.hom = 𝟙 _
end JBIndParallelPairPresentationsModels
section JBYonedaColimitMapsModels
open CategoryTheory CategoryTheory.Limits
/-- a map from a colimit of representables to a presheaf -/
abbrev JBYonedaIndHom : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ J : Type, Σ j : SmallCategory J, letI := j; Σ F : J ⥤ C, Σ G : Cᵒᵖ ⥤ Type, (colimit (F ⋙ yoneda) ⟶ G)
noncomputable abbrev JBYonedaIndHomProperty (x : JBYonedaIndHom) : Prop := by
  rcases x with ⟨C,c,J,j,F,G,x⟩
  exact let e := CategoryTheory.colimitYonedaHomEquiv F G; e.symm (e x) = x
end JBYonedaColimitMapsModels
section JBOverYonedaColimitsModels
open CategoryTheory CategoryTheory.Limits
/-- two diagrams over a colimit of presheaves -/
abbrev JBYonedaOverColimit : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ J : Type, Σ j : SmallCategory J, letI := j; Σ F : J ⥤ Cᵒᵖ ⥤ Type, (J ⥤ CostructuredArrow yoneda (colimit F)) × (J ⥤ Over (colimit F))
noncomputable abbrev JBYonedaOverColimitProperty (x : JBYonedaOverColimit) : Prop := by
  rcases x with ⟨C,c,J,j,F,G,H⟩
  exact let e := IndizationClosedUnderFilteredColimitsAux.compYonedaColimitIsoColimitCompYoneda F G H; e.hom ≫ e.inv = 𝟙 _
end JBOverYonedaColimitsModels
section JBPresheafExtensionComparisonsModels
open CategoryTheory CategoryTheory.Limits
/-- an endofunctor and a left extension along Yoneda -/
abbrev JBPresheafExtensionComparison : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ F : C ⥤ C, uliftYoneda.{0}.LeftExtension (F ⋙ uliftYoneda.{0})
noncomputable abbrev JBPresheafExtensionComparisonProperty (x : JBPresheafExtensionComparison) : Prop := by
  rcases x with ⟨C,c,F,P⟩
  exact let a := Presheaf.compULiftYonedaIsoULiftYonedaCompLan.extensionHom (F := F) P; a ≫ 𝟙 _ = a
end JBPresheafExtensionComparisonsModels
section JBFinalLiftTransportModels
open CategoryTheory CategoryTheory.Limits
/-- a constrained family with reversible transport and an admissible element at a lift -/
abbrev JBFinalLiftTransport : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ F : C ⥤ C, Σ A : C → Type, Σ P : (X : C) → A X → Prop, Σ d : C, Σ X : C, PLift F.Final × (d ⟶ F.obj X) × ((U V : C) → (U ⟶ V) → {a : A U // P U a} ≃ {a : A V // P V a}) × {a : A X // P X a}
noncomputable abbrev JBFinalLiftTransportProperty (x : JBFinalLiftTransport) : Prop := by
  rcases x with ⟨C,c,F,A,P,d,X,⟨h⟩,k,e,a⟩
  exact P (CategoryTheory.Functor.Final.lift F d) (CategoryTheory.Functor.Final.induction F (d := d) (fun X _ => {a : A X // P X a}) (fun X Y _ _ g _ => e X Y g) (fun X Y _ _ g _ => (e X Y g).symm) (X₀ := X) (k₀ := k) a).val
end JBFinalLiftTransportModels
section JBInitialLiftTransportModels
open CategoryTheory CategoryTheory.Limits
/-- a constrained family with reversible transport and an admissible element at a lift -/
abbrev JBInitialLiftTransport : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ F : C ⥤ C, Σ A : C → Type, Σ P : (X : C) → A X → Prop, Σ d : C, Σ X : C, PLift F.Initial × (F.obj X ⟶ d) × ((U V : C) → (U ⟶ V) → {a : A U // P U a} ≃ {a : A V // P V a}) × {a : A X // P X a}
noncomputable abbrev JBInitialLiftTransportProperty (x : JBInitialLiftTransport) : Prop := by
  rcases x with ⟨C,c,F,A,P,d,X,⟨h⟩,k,e,a⟩
  exact P (CategoryTheory.Functor.Initial.lift F d) (CategoryTheory.Functor.Initial.induction F (d := d) (fun X _ => {a : A X // P X a}) (fun X Y _ _ g _ => e X Y g) (fun X Y _ _ g _ => (e X Y g).symm) (X₀ := X) (k₀ := k) a).val
end JBInitialLiftTransportModels
section JBAbelianArrowOpUnopModels
open CategoryTheory CategoryTheory.Limits
/-- an arrow in an abelian category -/
abbrev JBAbeliankernelOpUnop : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Abelian C, letI := a; Σ X : C, Σ Y : C, (X ⟶ Y)
noncomputable abbrev JBAbeliankernelOpUnopProperty (x : JBAbeliankernelOpUnop) : Prop := by
  rcases x with ⟨C,c,a,X,Y,f⟩
  exact let e := kernelOpUnop f; e.hom ≫ e.inv = 𝟙 _
/-- an arrow in an abelian category -/
abbrev JBAbeliancokernelOpUnop : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Abelian C, letI := a; Σ X : C, Σ Y : C, (X ⟶ Y)
noncomputable abbrev JBAbeliancokernelOpUnopProperty (x : JBAbeliancokernelOpUnop) : Prop := by
  rcases x with ⟨C,c,a,X,Y,f⟩
  exact let e := cokernelOpUnop f; e.inv ≫ e.hom = 𝟙 _
/-- an arrow in an abelian category -/
abbrev JBAbelianimageOpUnop : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Abelian C, letI := a; Σ X : C, Σ Y : C, (X ⟶ Y)
noncomputable abbrev JBAbelianimageOpUnopProperty (x : JBAbelianimageOpUnop) : Prop := by
  rcases x with ⟨C,c,a,X,Y,f⟩
  exact let e := imageOpUnop f; e.hom ≫ e.inv = 𝟙 _
end JBAbelianArrowOpUnopModels
section JBAbelianArrowUnopOpModels
open CategoryTheory CategoryTheory.Limits
/-- an arrow in the opposite of an abelian category -/
abbrev JBAbeliankernelUnopOp : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Abelian C, letI := a; Σ X : Cᵒᵖ, Σ Y : Cᵒᵖ, (X ⟶ Y)
noncomputable abbrev JBAbeliankernelUnopOpProperty (x : JBAbeliankernelUnopOp) : Prop := by
  rcases x with ⟨C,c,a,X,Y,f⟩
  exact let e := kernelUnopOp f; e.hom ≫ e.inv = 𝟙 _
/-- an arrow in the opposite of an abelian category -/
abbrev JBAbeliancokernelUnopOp : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Abelian C, letI := a; Σ X : Cᵒᵖ, Σ Y : Cᵒᵖ, (X ⟶ Y)
noncomputable abbrev JBAbeliancokernelUnopOpProperty (x : JBAbeliancokernelUnopOp) : Prop := by
  rcases x with ⟨C,c,a,X,Y,f⟩
  exact let e := cokernelUnopOp f; e.inv ≫ e.hom = 𝟙 _
/-- an arrow in the opposite of an abelian category -/
abbrev JBAbelianimageUnopOp : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Abelian C, letI := a; Σ X : Cᵒᵖ, Σ Y : Cᵒᵖ, (X ⟶ Y)
noncomputable abbrev JBAbelianimageUnopOpProperty (x : JBAbelianimageUnopOp) : Prop := by
  rcases x with ⟨C,c,a,X,Y,f⟩
  exact let e := imageUnopOp f; e.hom ≫ e.inv = 𝟙 _
end JBAbelianArrowUnopOpModels
section JBAbelianArrowOpOpModels
open CategoryTheory CategoryTheory.Limits
/-- an arrow in an abelian category -/
abbrev JBAbeliankernelOpOp : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Abelian C, letI := a; Σ X : C, Σ Y : C, (X ⟶ Y)
noncomputable abbrev JBAbeliankernelOpOpProperty (x : JBAbeliankernelOpOp) : Prop := by
  rcases x with ⟨C,c,a,X,Y,f⟩
  exact let e := kernelOpOp f; e.hom ≫ e.inv = 𝟙 _
/-- an arrow in an abelian category -/
abbrev JBAbeliancokernelOpOp : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Abelian C, letI := a; Σ X : C, Σ Y : C, (X ⟶ Y)
noncomputable abbrev JBAbeliancokernelOpOpProperty (x : JBAbeliancokernelOpOp) : Prop := by
  rcases x with ⟨C,c,a,X,Y,f⟩
  exact let e := cokernelOpOp f; e.inv ≫ e.hom = 𝟙 _
/-- an arrow in an abelian category -/
abbrev JBAbelianimageOpOp : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Abelian C, letI := a; Σ X : C, Σ Y : C, (X ⟶ Y)
noncomputable abbrev JBAbelianimageOpOpProperty (x : JBAbelianimageOpOp) : Prop := by
  rcases x with ⟨C,c,a,X,Y,f⟩
  exact let e := imageOpOp f; e.hom ≫ e.inv = 𝟙 _
end JBAbelianArrowOpOpModels
section JBAbelianArrowUnopUnopModels
open CategoryTheory CategoryTheory.Limits
/-- an arrow in the opposite of an abelian category -/
abbrev JBAbeliankernelUnopUnop : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Abelian C, letI := a; Σ X : Cᵒᵖ, Σ Y : Cᵒᵖ, (X ⟶ Y)
noncomputable abbrev JBAbeliankernelUnopUnopProperty (x : JBAbeliankernelUnopUnop) : Prop := by
  rcases x with ⟨C,c,a,X,Y,f⟩
  exact let e := kernelUnopUnop f; e.hom ≫ e.inv = 𝟙 _
/-- an arrow in the opposite of an abelian category -/
abbrev JBAbeliancokernelUnopUnop : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Abelian C, letI := a; Σ X : Cᵒᵖ, Σ Y : Cᵒᵖ, (X ⟶ Y)
noncomputable abbrev JBAbeliancokernelUnopUnopProperty (x : JBAbeliancokernelUnopUnop) : Prop := by
  rcases x with ⟨C,c,a,X,Y,f⟩
  exact let e := cokernelUnopUnop f; e.inv ≫ e.hom = 𝟙 _
/-- an arrow in the opposite of an abelian category -/
abbrev JBAbelianimageUnopUnop : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Abelian C, letI := a; Σ X : Cᵒᵖ, Σ Y : Cᵒᵖ, (X ⟶ Y)
noncomputable abbrev JBAbelianimageUnopUnopProperty (x : JBAbelianimageUnopUnop) : Prop := by
  rcases x with ⟨C,c,a,X,Y,f⟩
  exact let e := imageUnopUnop f; e.hom ≫ e.inv = 𝟙 _
end JBAbelianArrowUnopUnopModels
section JBAbelianImageComparisonsModels
open CategoryTheory CategoryTheory.Limits
/-- a morphism of an abelian category -/
abbrev JBCanonicalAbelianImage0 : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Abelian C, letI := a; Σ X : C, Σ Y : C, (X ⟶ Y)
noncomputable abbrev JBCanonicalAbelianImage0Property (x : JBCanonicalAbelianImage0) : Prop := by
  rcases x with ⟨C,c,a,X,Y,f⟩
  exact let e := Abelian.coimageIsoImage' f; e.hom ≫ e.inv = 𝟙 _
/-- a morphism of an abelian category -/
abbrev JBCanonicalAbelianImage1 : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Abelian C, letI := a; Σ X : C, Σ Y : C, (X ⟶ Y)
noncomputable abbrev JBCanonicalAbelianImage1Property (x : JBCanonicalAbelianImage1) : Prop := by
  rcases x with ⟨C,c,a,X,Y,f⟩
  exact let e := Abelian.imageIsoImage f; e.inv ≫ e.hom = 𝟙 _
/-- a morphism in an abelian category -/
abbrev JBAbelianCoimageAgreement : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Abelian C, letI := a; Σ X : C, Σ Y : C, (X ⟶ Y)
noncomputable abbrev JBAbelianCoimageAgreementProperty (x : JBAbelianCoimageAgreement) : Prop := by
  rcases x with ⟨C,c,a,X,Y,f⟩
  exact Abelian.coimageImageComparison f = Abelian.coimageImageComparison' f
end JBAbelianImageComparisonsModels
section JBAbelianSubobjectDualitiesModels
open CategoryTheory CategoryTheory.Limits
/-- a subobject in an abelian category -/
abbrev JBAbelianSubobjectDual : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Abelian C, letI := a; Σ X : C, Subobject X
noncomputable abbrev JBAbelianSubobjectDualProperty (x : JBAbelianSubobjectDual) : Prop := by
  rcases x with ⟨C,c,a,X,x⟩
  exact let e := (Abelian.subobjectIsoSubobjectOp X).toEquiv; e.symm (e x) = x
end JBAbelianSubobjectDualitiesModels
section JBKernelCokernelConnectingMapsModels
open CategoryTheory CategoryTheory.Limits
/-- two composable arrows of an abelian category -/
abbrev JBKernelCokernelConnecting : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Abelian C, letI := a; Σ X : C, Σ Y : C, Σ Z : C, (X ⟶ Y) × (Y ⟶ Z)
noncomputable abbrev JBKernelCokernelConnectingProperty (x : JBKernelCokernelConnecting) : Prop := by
  rcases x with ⟨C,c,a,X,Y,Z,f,g⟩
  exact kernelCokernelCompSequence.δ f g = - kernel.ι g ≫ cokernel.π f
/-- two composable arrows of an abelian category -/
abbrev JBKernelCokernelSequence : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Abelian C, letI := a; Σ X : C, Σ Y : C, Σ Z : C, (X ⟶ Y) × (Y ⟶ Z)
noncomputable abbrev JBKernelCokernelSequenceProperty (x : JBKernelCokernelSequence) : Prop := by
  rcases x with ⟨C,c,a,X,Y,Z,f,g⟩
  exact Mono ((kernelCokernelCompSequence f g).map' 0 1)
end JBKernelCokernelConnectingMapsModels
section JBPreradicalUniversalForksModels
open CategoryTheory CategoryTheory.Limits
/-- a preradical -/
abbrev JBPreradicalFork00 : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Abelian C, letI := a; Abelian.Preradical C
noncomputable abbrev JBPreradicalFork00Property (x : JBPreradicalFork00) : Prop := by
  rcases x with ⟨C,c,a,P⟩
  exact (P.isLimitKernelFork).lift (KernelFork.ofι _ P.ι_π) = 𝟙 _
/-- a preradical -/
abbrev JBPreradicalFork01 : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Abelian C, letI := a; Abelian.Preradical C
noncomputable abbrev JBPreradicalFork01Property (x : JBPreradicalFork01) : Prop := by
  rcases x with ⟨C,c,a,P⟩
  exact (P.isColimitCokernelCofork).desc (CokernelCofork.ofπ _ P.ι_π) = 𝟙 _
end JBPreradicalUniversalForksModels
section JBPreradicalObjectForksModels
open CategoryTheory CategoryTheory.Limits
/-- a preradical with a chosen object -/
abbrev JBPreradicalFork10 : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Abelian C, letI := a; Abelian.Preradical C × C
noncomputable abbrev JBPreradicalFork10Property (x : JBPreradicalFork10) : Prop := by
  rcases x with ⟨C,c,a,P,X⟩
  exact (P.isLimitKernelForkObj X).lift (KernelFork.ofι _ (P.ι_π_app X)) = 𝟙 _
/-- a preradical with a chosen object -/
abbrev JBPreradicalFork11 : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Abelian C, letI := a; Abelian.Preradical C × C
noncomputable abbrev JBPreradicalFork11Property (x : JBPreradicalFork11) : Prop := by
  rcases x with ⟨C,c,a,P,X⟩
  exact (P.isColimitCokernelCoforkObj X).desc (CokernelCofork.ofπ _ (P.ι_π_app X)) = 𝟙 _
end JBPreradicalObjectForksModels
section JBZeroPseudoelementMapsModels
open CategoryTheory CategoryTheory.Limits
/-- a morphism in an abelian category -/
abbrev JBZeroPseudoelementComparison : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Abelian C, letI := a; Σ X : C, Σ Y : C, (X ⟶ Y)
noncomputable abbrev JBZeroPseudoelementComparisonProperty (x : JBZeroPseudoelementComparison) : Prop := by
  rcases x with ⟨C,c,a,X,Y,f⟩
  exact Abelian.Pseudoelement.pseudoApply f (Abelian.Pseudoelement.pseudoZero (P := X)) = Abelian.Pseudoelement.pseudoZero (P := Y)
end JBZeroPseudoelementMapsModels
section
open CategoryTheory CategoryTheory.Limits
/-- A quotient of a module sheaf with a marked generating section. -/
structure GeneratorEpiData (X : Type) [SmallCategory X] where
  J : GrothendieckTopology X
  R : Sheaf J RingCat.{0}
  [a : HasSheafify J AddCommGrpCat.{0}]
  [b : J.WEqualsLocallyBijective AddCommGrpCat.{0}]
  M : SheafOfModules.{0} R
  N : SheafOfModules.{0} R
  p : M ⟶ N
  [ep : Epi p]
  G : M.GeneratingSections
  i : G.I
/-- Marked sheaf generator quotient. -/
noncomputable abbrev GeneratorEpimorphism (X : Type) [SmallCategory X] : Type 1 :=
  GeneratorEpiData X
/-- Section of a marked generator quotient. -/
noncomputable abbrev EpiGeneratorImage (X : Type) [SmallCategory X] : Type 1 :=
  Σ d : GeneratorEpiData X, d.N.sections
noncomputable abbrev ImageGeneratorDirect {X : Type} [SmallCategory X] (x : GeneratorEpimorphism X) : EpiGeneratorImage X := letI := x.a; letI := x.b; letI := x.ep; ⟨x,(x.G.ofEpi x.p).s x.i⟩
noncomputable abbrev ImageGeneratorSection {X : Type} [SmallCategory X] (x : GeneratorEpimorphism X) : EpiGeneratorImage X := letI := x.a; letI := x.b; ⟨x,SheafOfModules.sectionsMap x.p (x.G.s x.i)⟩
end
section
open CategoryTheory CategoryTheory.Limits
/-- A colimit preserving functor on module sheaves and a marked generator. -/
structure GeneratorTransportData (X : Type) [SmallCategory X] where
  J : GrothendieckTopology X
  R : Sheaf J RingCat.{0}
  [a : HasSheafify J AddCommGrpCat.{0}]
  [b : J.WEqualsLocallyBijective AddCommGrpCat.{0}]
  M : SheafOfModules.{0} R
  S : Sheaf J RingCat.{0}
  F : SheafOfModules.{0} R ⥤ SheafOfModules.{0} S
  [p : PreservesColimitsOfSize.{0,0} F]
  u : SheafOfModules.unit S ≅ F.obj (SheafOfModules.unit R)
  G : M.GeneratingSections
  i : G.I
/-- Marked sheaf generator transport. -/
noncomputable abbrev GeneratorTransport (X : Type) [SmallCategory X] : Type 1 :=
  GeneratorTransportData X
/-- Section of a generator transport. -/
noncomputable abbrev TransportGeneratorImage (X : Type) [SmallCategory X] : Type 1 :=
  Σ d : GeneratorTransportData X, (d.F.obj d.M).sections
noncomputable abbrev MappedGeneratorValue {X : Type} [SmallCategory X] (x : GeneratorTransport X) : TransportGeneratorImage X := letI := x.a; letI := x.b; letI := x.p; ⟨x,(x.G.map x.F x.u).s x.i⟩
noncomputable abbrev MappedFreeHomValue {X : Type} [SmallCategory X] (x : GeneratorTransport X) : TransportGeneratorImage X := letI := x.a; letI := x.b; letI := x.p; ⟨x,(x.F.obj x.M).freeHomEquiv (x.G.mapFreeHom x.F x.u) x.i⟩
end
section
open CategoryTheory CategoryTheory.Limits
/-- A presentation transported along a colimit preserving functor. -/
structure SheafPresentationChange (X : Type) [SmallCategory X] where
  J : GrothendieckTopology X
  R : Sheaf J RingCat.{0}
  [a : HasSheafify J AddCommGrpCat.{0}]
  [b : J.WEqualsLocallyBijective AddCommGrpCat.{0}]
  M : SheafOfModules.{0} R
  S : Sheaf J RingCat.{0}
  F : SheafOfModules.{0} R ⥤ SheafOfModules.{0} S
  [p : PreservesColimitsOfSize.{0,0} F]
  u : SheafOfModules.unit S ≅ F.obj (SheafOfModules.unit R)
  H : M.Presentation
/-- Sheaf presentation transport. -/
noncomputable abbrev PresentationTransport (X : Type) [SmallCategory X] : Type 1 :=
  SheafPresentationChange X
/-- Relation evaluation in a transported presentation. -/
noncomputable abbrev TransportedRelationMap (X : Type) [SmallCategory X] : Type 1 :=
  Σ d : SheafPresentationChange X, (SheafOfModules.free (R := d.S) d.H.relations.I ⟶ d.F.obj d.M)
noncomputable abbrev TransportedRelationsComposite {X : Type} [SmallCategory X] (x : PresentationTransport X) : TransportedRelationMap X := letI := x.a; letI := x.b; letI := x.p; ⟨x,x.H.mapRelations x.F x.u ≫ x.H.mapGenerators x.F x.u⟩
noncomputable abbrev TransportedRelationsZero {X : Type} [SmallCategory X] (x : PresentationTransport X) : TransportedRelationMap X := ⟨x,0⟩
/-- Generator evaluation in a transported presentation. -/
noncomputable abbrev TransportedGeneratorMap (X : Type) [SmallCategory X] : Type 1 :=
  Σ d : SheafPresentationChange X, (SheafOfModules.free (R := d.S) d.H.generators.I ⟶ d.F.obj d.M)
noncomputable abbrev TransportedGeneratorPresentation {X : Type} [SmallCategory X] (x : PresentationTransport X) : TransportedGeneratorMap X := letI := x.a; letI := x.b; letI := x.p; ⟨x,(x.H.map x.F x.u).generators.π⟩
noncomputable abbrev TransportedGeneratorComparison {X : Type} [SmallCategory X] (x : PresentationTransport X) : TransportedGeneratorMap X := letI := x.a; letI := x.b; letI := x.p; ⟨x,x.H.mapGenerators x.F x.u⟩
end
section
open CategoryTheory CategoryTheory.Limits
/-- A sheaf isomorphism with a presentation and a chosen generator. -/
structure IsomorphicPresentationInput (X : Type) [SmallCategory X] where
  J : GrothendieckTopology X
  R : Sheaf J RingCat.{0}
  [a : HasSheafify J AddCommGrpCat.{0}]
  [b : J.WEqualsLocallyBijective AddCommGrpCat.{0}]
  M : SheafOfModules.{0} R
  N : SheafOfModules.{0} R
  e : M ≅ N
  H : M.Presentation
  i : H.generators.I
/-- Marked sheaf presentation isomorphism. -/
noncomputable abbrev IsomorphicGeneratorData (X : Type) [SmallCategory X] : Type 1 :=
  IsomorphicPresentationInput X
/-- Section of a marked presentation isomorphism. -/
noncomputable abbrev IsomorphicGeneratorResult (X : Type) [SmallCategory X] : Type 1 :=
  Σ d : IsomorphicPresentationInput X, d.N.sections
noncomputable abbrev IsomorphicGeneratorFromPresentation {X : Type} [SmallCategory X] (x : IsomorphicGeneratorData X) : IsomorphicGeneratorResult X := letI := x.a; letI := x.b; ⟨x,(x.H.ofIsIso x.e.hom).generators.s x.i⟩
noncomputable abbrev IsomorphicGeneratorByEquiv {X : Type} [SmallCategory X] (x : IsomorphicGeneratorData X) : IsomorphicGeneratorResult X := letI := x.a; letI := x.b; ⟨x,(SheafOfModules.GeneratingSections.equivOfIso x.e x.H.generators).s x.i⟩
end
section
open CategoryTheory CategoryTheory.Limits
/-- A natural transformation on a site and a section of a pushforward. -/
structure LocalPushforwardData (X : Type) [SmallCategory X] where
  J : GrothendieckTopology X
  R : Sheaf J RingCat.{0}
  M : SheafOfModules.{0} R
  K : GrothendieckTopology X
  S : Sheaf K RingCat.{0}
  G : X ⥤ X
  [d : G.IsContinuous K J]
  φ : S ⟶ (G.sheafPushforwardContinuous RingCat.{0} K J).obj R
  U : X
  v : M.val.obj (Opposite.op (G.obj U))
  F : X ⥤ X
  [e : F.IsContinuous K J]
  α : F ⟶ G
/-- Pushforward transformation datum. -/
noncomputable abbrev LocalPushforwardPoint (X : Type) [SmallCategory X] : Type 1 :=
  LocalPushforwardData X
/-- Section for a pushforward transformation. -/
noncomputable abbrev LocalPushforwardResult (X : Type) [SmallCategory X] : Type 1 :=
  Σ d : LocalPushforwardData X, d.M.val.obj (Opposite.op (d.F.obj d.U))
noncomputable abbrev PushforwardTransImage {X : Type} [SmallCategory X] (x : LocalPushforwardPoint X) : LocalPushforwardResult X := letI := x.d; letI := x.e; ⟨x,((SheafOfModules.pushforwardNatTrans x.φ x.α).app x.M).val.app (Opposite.op x.U) x.v⟩
noncomputable abbrev PushforwardRestrictionImage {X : Type} [SmallCategory X] (x : LocalPushforwardPoint X) : LocalPushforwardResult X := ⟨x,x.M.val.map (x.α.app x.U).op x.v⟩
end
section
open CategoryTheory CategoryTheory.Limits
/-- A local section of a double pushforward. -/
structure PushforwardTwiceData (X : Type) [SmallCategory X] where
  J : GrothendieckTopology X
  R : Sheaf J RingCat.{0}
  M : SheafOfModules.{0} R
  K : GrothendieckTopology X
  S : Sheaf K RingCat.{0}
  G : X ⥤ X
  [d : G.IsContinuous K J]
  φ : S ⟶ (G.sheafPushforwardContinuous RingCat.{0} K J).obj R
  L : GrothendieckTopology X
  T : Sheaf L RingCat.{0}
  F : X ⥤ X
  [e : F.IsContinuous L K]
  ψ : T ⟶ (F.sheafPushforwardContinuous RingCat.{0} L K).obj S
  U : X
  v : M.val.obj (Opposite.op (G.obj (F.obj U)))
/-- Double pushforward datum. -/
noncomputable abbrev PushforwardComposition (X : Type) [SmallCategory X] : Type 1 :=
  PushforwardTwiceData X
/-- Section of a double pushforward. -/
noncomputable abbrev PushforwardCompositionValue (X : Type) [SmallCategory X] : Type 1 :=
  Σ d : PushforwardTwiceData X, d.M.val.obj (Opposite.op (d.G.obj (d.F.obj d.U)))
noncomputable abbrev PushforwardComposeImage {X : Type} [SmallCategory X] (x : PushforwardComposition X) : PushforwardCompositionValue X := letI := x.d; letI := x.e; ⟨x,((SheafOfModules.pushforwardComp x.ψ x.φ).hom.app x.M).val.app (Opposite.op x.U) x.v⟩
noncomputable abbrev PushforwardComposeOriginal {X : Type} [SmallCategory X] (x : PushforwardComposition X) : PushforwardCompositionValue X := ⟨x,x.v⟩
end
section
open CategoryTheory CategoryTheory.Limits
/-- A section and a pair of equal structure morphisms over a continuous functor. -/
structure EqualPushforwardData (X : Type) [SmallCategory X] where
  J : GrothendieckTopology X
  R : Sheaf J RingCat.{0}
  M : SheafOfModules.{0} R
  K : GrothendieckTopology X
  S : Sheaf K RingCat.{0}
  G : X ⥤ X
  [d : G.IsContinuous K J]
  φ : S ⟶ (G.sheafPushforwardContinuous RingCat.{0} K J).obj R
  U : X
  v : M.val.obj (Opposite.op (G.obj U))
  ψ : S ⟶ (G.sheafPushforwardContinuous RingCat.{0} K J).obj R
  h : φ = ψ
/-- Pushforward equality datum. -/
noncomputable abbrev PushforwardEquality (X : Type) [SmallCategory X] : Type 1 :=
  EqualPushforwardData X
/-- Section for a pushforward equality. -/
noncomputable abbrev PushforwardEqualityValue (X : Type) [SmallCategory X] : Type 1 :=
  Σ d : EqualPushforwardData X, d.M.val.obj (Opposite.op (d.G.obj d.U))
noncomputable abbrev PushforwardCongruenceImage {X : Type} [SmallCategory X] (x : PushforwardEquality X) : PushforwardEqualityValue X := letI := x.d; ⟨x,((SheafOfModules.pushforwardCongr x.h).hom.app x.M).val.app (Opposite.op x.U) x.v⟩
noncomputable abbrev PushforwardCongruenceOriginal {X : Type} [SmallCategory X] (x : PushforwardEquality X) : PushforwardEqualityValue X := ⟨x,x.v⟩
end
section
open CategoryTheory CategoryTheory.Limits
/-- A generator of a module sheaf and an object of the site. -/
structure SliceGeneratorData (X : Type) [SmallCategory X] where
  J : GrothendieckTopology X
  R : Sheaf J RingCat.{0}
  [a : HasSheafify J AddCommGrpCat.{0}]
  [b : J.WEqualsLocallyBijective AddCommGrpCat.{0}]
  M : SheafOfModules.{0} R
  [d : ∀ U, HasSheafify (J.over U) AddCommGrpCat.{0}]
  [e : ∀ U, (J.over U).WEqualsLocallyBijective AddCommGrpCat.{0}]
  [p : HasBinaryProducts X]
  G : M.GeneratingSections
  U : X
  i : G.I
/-- Marked generator restriction. -/
noncomputable abbrev MarkedLocalGenerator (X : Type) [SmallCategory X] : Type 1 :=
  SliceGeneratorData X
/-- Section of a marked generator restriction. -/
noncomputable abbrev MarkedLocalGeneratorSection (X : Type) [SmallCategory X] : Type 1 :=
  Σ d : SliceGeneratorData X, (d.M.over d.U).sections
noncomputable abbrev LocalGeneratorValue {X : Type} [SmallCategory X] (x : MarkedLocalGenerator X) : MarkedLocalGeneratorSection X := letI := x.a; letI := x.b; letI := x.d; letI := x.e; letI := x.p; ⟨x,(x.G.localGeneratorsData.generators x.U).s x.i⟩
noncomputable abbrev LocalGeneratorMapped {X : Type} [SmallCategory X] (x : MarkedLocalGenerator X) : MarkedLocalGeneratorSection X := letI := x.a; letI := x.b; letI := x.d; letI := x.e; letI := x.p; ⟨x,(x.G.map (SheafOfModules.pushforward (𝟙 (x.R.over x.U))) (Iso.refl _)).s x.i⟩
end
section
open CategoryTheory CategoryTheory.Limits
/-- A finite family of local generators on each member of a cover, with one member distinguished. -/
structure SliceGeneratorCountData (X : Type) [SmallCategory X] where
  J : GrothendieckTopology X
  R : Sheaf J RingCat.{0}
  [a : HasSheafify J AddCommGrpCat.{0}]
  [b : J.WEqualsLocallyBijective AddCommGrpCat.{0}]
  M : SheafOfModules.{0} R
  [d : ∀ U, HasSheafify (J.over U) AddCommGrpCat.{0}]
  [e : ∀ U, (J.over U).WEqualsLocallyBijective AddCommGrpCat.{0}]
  H : SheafOfModules.LocalGeneratorsData.{0} M
  [p : H.IsFiniteType]
  i : H.I
/-- Finite local generator datum. -/
noncomputable abbrev FiniteLocalGenerators (X : Type) [SmallCategory X] : Type 1 :=
  SliceGeneratorCountData X
noncomputable abbrev FiniteLocalGeneratorCount {X : Type} [SmallCategory X] (x : FiniteLocalGenerators X) : ℝ := letI := x.a; letI := x.b; letI := x.d; letI := x.e; let _ := x.p; let _ := x.p.isFiniteType x.i; let _ := (x.p.isFiniteType x.i).finite; Nat.card (x.H.generators x.i).I
noncomputable abbrev FiniteLocalGeneratorEnumeration {X : Type} [SmallCategory X] (x : FiniteLocalGenerators X) : ℝ := letI := x.a; letI := x.b; letI := x.d; letI := x.e; let _ := x.p; let _ := x.p.isFiniteType x.i; let _ := (x.p.isFiniteType x.i).finite; let _ := Fintype.ofFinite (x.H.generators x.i).I; Fintype.card (x.H.generators x.i).I
end
section
open CategoryTheory CategoryTheory.Limits
/-- A chosen free sheaf generator. -/
structure MarkedSheafBasisData (X : Type) [SmallCategory X] where
  J : GrothendieckTopology X
  R : Sheaf J RingCat.{0}
  [a : HasSheafify J AddCommGrpCat.{0}]
  [b : J.WEqualsLocallyBijective AddCommGrpCat.{0}]
  I : Type
  i : I
/-- Marked free sheaf basis. -/
noncomputable abbrev MarkedSheafBasis (X : Type) [SmallCategory X] : Type 1 :=
  MarkedSheafBasisData X
/-- Section of a marked free sheaf. -/
noncomputable abbrev FreeBasisSection (X : Type) [SmallCategory X] : Type 1 :=
  Σ d : MarkedSheafBasisData X, letI := d.a; letI := d.b; (SheafOfModules.free (R := d.R) d.I).sections
noncomputable abbrev FreeSheafCanonicalSection {X : Type} [SmallCategory X] (x : MarkedSheafBasis X) : FreeBasisSection X := letI := x.a; letI := x.b; ⟨x,(SheafOfModules.free.generatingSections (R := x.R) x.I).s x.i⟩
noncomputable abbrev FreeSheafBasisSection {X : Type} [SmallCategory X] (x : MarkedSheafBasis X) : FreeBasisSection X := letI := x.a; letI := x.b; ⟨x,SheafOfModules.freeSection x.i⟩
end
section
open CategoryTheory CategoryTheory.Limits
/-- A marked generator in a chosen local presentation and a sheaf isomorphism. -/
structure QuasicoherentTransferData (X : Type) [SmallCategory X] where
  J : GrothendieckTopology X
  R : Sheaf J RingCat.{0}
  [a : HasSheafify J AddCommGrpCat.{0}]
  [b : J.WEqualsLocallyBijective AddCommGrpCat.{0}]
  M : SheafOfModules.{0} R
  [d : ∀ U, HasSheafify (J.over U) AddCommGrpCat.{0}]
  [e : ∀ U, (J.over U).WEqualsLocallyBijective AddCommGrpCat.{0}]
  [q : HasBinaryProducts X]
  N : SheafOfModules.{0} R
  f : M ≅ N
  H : SheafOfModules.QuasicoherentData.{0} M
  i : H.I
  j : (H.presentation i).generators.I
/-- Marked local presentation isomorphism. -/
noncomputable abbrev QuasicoherentMarkedIso (X : Type) [SmallCategory X] : Type 1 :=
  QuasicoherentTransferData X
/-- Section of a local presentation isomorphism. -/
noncomputable abbrev QuasicoherentImageGenerator (X : Type) [SmallCategory X] : Type 1 :=
  Σ d : QuasicoherentTransferData X, (d.N.over (d.H.X d.i)).sections
noncomputable abbrev QuasicoherentTransportValue {X : Type} [SmallCategory X] (x : QuasicoherentMarkedIso X) : QuasicoherentImageGenerator X := letI := x.a; letI := x.b; letI := x.d; letI := x.e; letI := x.q; ⟨x,((x.H.ofIsIso x.f.hom).localGeneratorsData.generators x.i).s x.j⟩
noncomputable abbrev QuasicoherentSliceValue {X : Type} [SmallCategory X] (x : QuasicoherentMarkedIso X) : QuasicoherentImageGenerator X := letI := x.a; letI := x.b; letI := x.d; letI := x.e; letI := x.q; ⟨x,((x.H.presentation x.i).ofIsIso (x.f.hom.over (x.H.X x.i))).generators.s x.j⟩
end
section
open CategoryTheory CategoryTheory.Limits
/-- Two index types for free sheaves on the same ringed site. -/
structure FreeSheafSummandData (X : Type) [SmallCategory X] where
  J : GrothendieckTopology X
  R : Sheaf J RingCat.{0}
  [a : HasSheafify J AddCommGrpCat.{0}]
  [b : J.WEqualsLocallyBijective AddCommGrpCat.{0}]
  I : Type
  L : Type
/-- Free sheaf summand pair. -/
noncomputable abbrev FreeSheafSummands (X : Type) [SmallCategory X] : Type 1 :=
  FreeSheafSummandData X
/-- Left free summand map. -/
noncomputable abbrev LeftSheafSummandMap (X : Type) [SmallCategory X] : Type 1 :=
  Σ d : FreeSheafSummandData X, letI := d.a; letI := d.b; (SheafOfModules.free (R := d.R) d.I ⟶ SheafOfModules.free (d.I ⊕ d.L))
noncomputable abbrev LeftFreeCoproductLeg {X : Type} [SmallCategory X] (x : FreeSheafSummands X) : LeftSheafSummandMap X := letI := x.a; letI := x.b; ⟨x,coprod.inl ≫ (SheafOfModules.freeSumIso (R := x.R) x.I x.L).hom⟩
noncomputable abbrev LeftFreeSummandIndexMap {X : Type} [SmallCategory X] (x : FreeSheafSummands X) : LeftSheafSummandMap X := letI := x.a; letI := x.b; ⟨x,SheafOfModules.freeMap Sum.inl⟩
/-- Right free summand map. -/
noncomputable abbrev RightSheafSummandMap (X : Type) [SmallCategory X] : Type 1 :=
  Σ d : FreeSheafSummandData X, letI := d.a; letI := d.b; (SheafOfModules.free (R := d.R) d.L ⟶ SheafOfModules.free (d.I ⊕ d.L))
noncomputable abbrev RightFreeCoproductLeg {X : Type} [SmallCategory X] (x : FreeSheafSummands X) : RightSheafSummandMap X := letI := x.a; letI := x.b; ⟨x,coprod.inr ≫ (SheafOfModules.freeSumIso (R := x.R) x.I x.L).hom⟩
noncomputable abbrev RightFreeSummandIndexMap {X : Type} [SmallCategory X] (x : FreeSheafSummands X) : RightSheafSummandMap X := letI := x.a; letI := x.b; ⟨x,SheafOfModules.freeMap Sum.inr⟩
end
section
open CategoryTheory CategoryTheory.Limits
/-- A continuous functor with ring map and right adjoint pushforward. -/
structure UnitSheafAdjunction (X : Type) [SmallCategory X] where
  J : GrothendieckTopology X
  R : Sheaf J RingCat.{0}
  K : GrothendieckTopology X
  S : Sheaf K RingCat.{0}
  G : X ⥤ X
  [d : G.IsContinuous K J]
  φ : S ⟶ (G.sheafPushforwardContinuous RingCat.{0} K J).obj R
  [p : (SheafOfModules.pushforward.{0} φ).IsRightAdjoint]
/-- Ringed site adjunction datum. -/
noncomputable abbrev UnitAdjunctionInput (X : Type) [SmallCategory X] : Type 1 :=
  UnitSheafAdjunction X
/-- Unit comparison under pullback. -/
noncomputable abbrev UnitAdjunctionArrow (X : Type) [SmallCategory X] : Type 1 :=
  Σ d : UnitSheafAdjunction X, letI := d.d; letI := d.p; ((SheafOfModules.pullback.{0} d.φ).obj (SheafOfModules.unit d.S) ⟶ SheafOfModules.unit d.R)
noncomputable abbrev AdjunctionUnitMap {X : Type} [SmallCategory X] (x : UnitAdjunctionInput X) : UnitAdjunctionArrow X := letI := x.d; letI := x.p; ⟨x,SheafOfModules.pullbackObjUnitToUnit x.φ⟩
noncomputable abbrev AdjunctionUnitMate {X : Type} [SmallCategory X] (x : UnitAdjunctionInput X) : UnitAdjunctionArrow X := letI := x.d; letI := x.p; ⟨x,((SheafOfModules.pullbackPushforwardAdjunction.{0} x.φ).homEquiv _ _).symm (SheafOfModules.unitToPushforwardObjUnit x.φ)⟩
end
section
open CategoryTheory CategoryTheory.Limits
/-- A marked free generator for a final functor of ringed sites. -/
structure FreeSheafPullbackData (X : Type) [SmallCategory X] where
  J : GrothendieckTopology X
  R : Sheaf J RingCat.{0}
  K : GrothendieckTopology X
  S : Sheaf K RingCat.{0}
  G : X ⥤ X
  [d : G.IsContinuous K J]
  φ : S ⟶ (G.sheafPushforwardContinuous RingCat.{0} K J).obj R
  [p : (SheafOfModules.pushforward.{0} φ).IsRightAdjoint]
  [a : HasSheafify J AddCommGrpCat.{0}]
  [b : HasSheafify K AddCommGrpCat.{0}]
  [l : J.WEqualsLocallyBijective AddCommGrpCat.{0}]
  [m : K.WEqualsLocallyBijective AddCommGrpCat.{0}]
  [h : G.Final]
  I : Type
  i : I
/-- Marked free sheaf pullback. -/
noncomputable abbrev FreePullbackInput (X : Type) [SmallCategory X] : Type 1 :=
  FreeSheafPullbackData X
/-- Generator map under pullback. -/
noncomputable abbrev FreePullbackMap (X : Type) [SmallCategory X] : Type 1 :=
  Σ d : FreeSheafPullbackData X, letI := d.d; letI := d.p; letI := d.a; letI := d.b; letI := d.l; letI := d.m; letI := d.h; ((SheafOfModules.pullback.{0} d.φ).obj (SheafOfModules.unit d.S) ⟶ SheafOfModules.free (R := d.R) d.I)
noncomputable abbrev FreePullbackComparison {X : Type} [SmallCategory X] (x : FreePullbackInput X) : FreePullbackMap X := letI := x.d; letI := x.p; letI := x.a; letI := x.b; letI := x.l; letI := x.m; letI := x.h; ⟨x,(SheafOfModules.pullback x.φ).map (SheafOfModules.ιFree x.i) ≫ (SheafOfModules.pullbackObjFreeIso x.φ x.I).hom⟩
noncomputable abbrev FreePullbackUnit {X : Type} [SmallCategory X] (x : FreePullbackInput X) : FreePullbackMap X := letI := x.d; letI := x.p; letI := x.a; letI := x.b; letI := x.l; letI := x.m; letI := x.h; ⟨x,SheafOfModules.pullbackObjUnitToUnit x.φ ≫ SheafOfModules.ιFree x.i⟩
end
section
open CategoryTheory CategoryTheory.Limits
/-- A module presheaf with a global ring, a restriction and a marked section. -/
structure GlobalRingRestrictionData (X : Type) [SmallCategory X] where
  R : Xᵒᵖ ⥤ RingCat.{0}
  M : PresheafOfModules.{0} R
  T : Xᵒᵖ
  h : IsInitial T
  U : Xᵒᵖ
  V : Xᵒᵖ
  f : U ⟶ V
  v : M.obj U
/-- Global scalar restriction datum. -/
noncomputable abbrev GlobalRingRestriction (X : Type) [SmallCategory X] : Type 1 :=
  GlobalRingRestrictionData X
/-- Section after global scalar restriction. -/
noncomputable abbrev GlobalRingRestrictionValue (X : Type) [SmallCategory X] : Type 1 :=
  Σ d : GlobalRingRestrictionData X, PresheafOfModules.forgetToPresheafModuleCatObjObj d.T d.h d.M d.V
noncomputable abbrev GlobalRingArrow {X : Type} [SmallCategory X] (x : GlobalRingRestriction X) : GlobalRingRestrictionValue X := ⟨x,(PresheafOfModules.forgetToPresheafModuleCatObjMap x.T x.h x.M x.f) x.v⟩
noncomputable abbrev GlobalRingObject {X : Type} [SmallCategory X] (x : GlobalRingRestriction X) : GlobalRingRestrictionValue X := ⟨x,((PresheafOfModules.forgetToPresheafModuleCatObj x.T x.h x.M).map x.f) x.v⟩
noncomputable abbrev GlobalRingFunctor {X : Type} [SmallCategory X] (x : GlobalRingRestriction X) : GlobalRingRestrictionValue X := ⟨x,(((PresheafOfModules.forgetToPresheafModuleCat x.T x.h).obj x.M).map x.f) x.v⟩
end
section
open CategoryTheory CategoryTheory.Limits
/-- A presheaf of modules over commutative rings and a change of scalars. -/
structure CommutativeRestrictionData (X : Type) [SmallCategory X] where
  R : Xᵒᵖ ⥤ CommRingCat.{0}
  S : Xᵒᵖ ⥤ CommRingCat.{0}
  f : R ⟶ S
  M : PresheafOfModulesOfCommRing.{0} S
  U : Xᵒᵖ
  V : Xᵒᵖ
  g : U ⟶ V
  v : M.obj U
/-- Commutative presheaf scalar change. -/
noncomputable abbrev CommutativeSectionBase (X : Type) [SmallCategory X] : Type 1 :=
  CommutativeRestrictionData X
/-- Section after a presheaf scalar change. -/
noncomputable abbrev CommutativeTargetSection (X : Type) [SmallCategory X] : Type 1 :=
  Σ d : CommutativeRestrictionData X, PresheafOfModulesOfCommRing.obj d.M d.V
noncomputable abbrev CommutativeSectionImage {X : Type} [SmallCategory X] (x : CommutativeSectionBase X) : CommutativeTargetSection X := ⟨x,(PresheafOfModulesOfCommRing.map x.M x.g) x.v⟩
noncomputable abbrev CommutativeSectionFunctor {X : Type} [SmallCategory X] (x : CommutativeSectionBase X) : CommutativeTargetSection X := ⟨x,(PresheafOfModulesOfCommRing.map ((PresheafOfModulesOfCommRing.restrictScalars x.f).obj x.M) x.g) x.v⟩
noncomputable abbrev CommutativeSectionDirect {X : Type} [SmallCategory X] (x : CommutativeSectionBase X) : CommutativeTargetSection X := ⟨x,((PresheafOfModules.restrictScalarsObj x.M (Functor.whiskerRight x.f (forget₂ CommRingCat RingCat))).map x.g) x.v⟩
end
section
open CategoryTheory CategoryTheory.Limits
/-- A sheaf morphism and a section at a chosen object. -/
structure SheafGlobalScalarData (X : Type) [SmallCategory X] where
  J : GrothendieckTopology X
  R : Sheaf J RingCat.{0}
  M : SheafOfModules.{0} R
  N : SheafOfModules.{0} R
  f : M ⟶ N
  T : Xᵒᵖ
  h : IsInitial T
  U : Xᵒᵖ
  v : M.val.obj U
/-- Global scalar sheaf datum. -/
noncomputable abbrev SheafGlobalScalarInput (X : Type) [SmallCategory X] : Type 1 :=
  SheafGlobalScalarData X
/-- Section of a global scalar sheaf target. -/
noncomputable abbrev GlobalScalarSheafTarget (X : Type) [SmallCategory X] : Type 1 :=
  Σ d : SheafGlobalScalarData X, d.N.val.obj d.U
noncomputable abbrev GlobalScalarSheafImage {X : Type} [SmallCategory X] (x : SheafGlobalScalarInput X) : GlobalScalarSheafTarget X := ⟨x,(((SheafOfModules.forgetToSheafModuleCat x.R x.T x.h).map x.f).hom.app x.U) x.v⟩
noncomputable abbrev GlobalScalarSheafUnderlying {X : Type} [SmallCategory X] (x : SheafGlobalScalarInput X) : GlobalScalarSheafTarget X := ⟨x,((PresheafOfModules.forgetToPresheafModuleCatMap x.T x.h x.f.val).app x.U) x.v⟩
end
section
open CategoryTheory CategoryTheory.Limits
open PresheafOfModulesOfCommRing.Monoidal
/-- Two local sections of presheaves over the same presheaf of commutative rings. -/
structure PresheafTensorData (X : Type) [SmallCategory X] where
  R : Xᵒᵖ ⥤ CommRingCat.{0}
  M : PresheafOfModulesOfCommRing.{0} R
  N : PresheafOfModulesOfCommRing.{0} R
  U : Xᵒᵖ
  V : Xᵒᵖ
  f : U ⟶ V
  m : M.obj U
  n : N.obj U
/-- Presheaf tensor restriction datum. -/
noncomputable abbrev PresheafPureTensorInput (X : Type) [SmallCategory X] : Type 1 :=
  PresheafTensorData X
/-- Section after tensor restriction. -/
noncomputable abbrev PresheafTensorSection (X : Type) [SmallCategory X] : Type 1 :=
  Σ d : PresheafTensorData X, (tensorObj d.M d.N).obj d.V
noncomputable abbrev PresheafTensorRestriction {X : Type} [SmallCategory X] (x : PresheafPureTensorInput X) : PresheafTensorSection X := ⟨x,(tensorObj x.M x.N).map x.f (TensorProduct.tmul (x.R.obj x.U) x.m x.n)⟩
noncomputable abbrev PresheafTensorOfRestrictions {X : Type} [SmallCategory X] (x : PresheafPureTensorInput X) : PresheafTensorSection X := ⟨x,TensorProduct.tmul (x.R.obj x.V) (x.M.map x.f x.m) (x.N.map x.f x.n)⟩
end
section
open CategoryTheory CategoryTheory.Limits
/-- Topological kernel datum. -/
noncomputable abbrev TopologicalKernelPoint (X : Type) [Ring X] [TopologicalSpace X] : Type 1 :=
  Σ K L : JFTopModuleCatOf X, Σ _f : K ⟶ L, TopModuleCat.ker _f
/-- Value of a topological kernel inclusion. -/
noncomputable abbrev TopologicalKernelValue (X : Type) [Ring X] [TopologicalSpace X] : Type 1 :=
  Σ d : TopologicalKernelPoint X, d.1
noncomputable abbrev TopologicalKernelInclusion {X : Type} [Ring X] [TopologicalSpace X] (x : TopologicalKernelPoint X) : TopologicalKernelValue X := ⟨x,(TopModuleCat.kerι x.2.2.1).hom x.2.2.2⟩
noncomputable abbrev TopologicalKernelSource {X : Type} [Ring X] [TopologicalSpace X] (x : TopologicalKernelPoint X) : TopologicalKernelValue X := ⟨x,x.2.2.2.val⟩
/-- Topological quotient datum. -/
noncomputable abbrev TopologicalCokernelPoint (X : Type) [Ring X] [TopologicalSpace X] : Type 1 :=
  Σ K L : JFTopModuleCatOf X, Σ _f : K ⟶ L, L
/-- Value of a topological cokernel projection. -/
noncomputable abbrev TopologicalCokernelValue (X : Type) [Ring X] [TopologicalSpace X] : Type 1 :=
  Σ d : TopologicalCokernelPoint X, TopModuleCat.coker d.2.2.1
noncomputable abbrev TopologicalCokernelProjection {X : Type} [Ring X] [TopologicalSpace X] (x : TopologicalCokernelPoint X) : TopologicalCokernelValue X := ⟨x,(TopModuleCat.cokerπ x.2.2.1).hom x.2.2.2⟩
noncomputable abbrev TopologicalCokernelQuotient {X : Type} [Ring X] [TopologicalSpace X] (x : TopologicalCokernelPoint X) : TopologicalCokernelValue X := ⟨x,Submodule.mkQ x.2.2.1.hom.range x.2.2.2⟩
end
section
open CategoryTheory CategoryTheory.Limits
/-- Free topological module datum. -/
noncomputable abbrev FreeTopologicalInput (X : Type) [Ring X] [TopologicalSpace X] : Type 1 :=
  Σ P Q : TopCat.{0}, (P ⟶ Q) × (TopModuleCat.freeObj X P)
/-- Vector in a free topological target. -/
noncomputable abbrev FreeTopologicalTarget (X : Type) [Ring X] [TopologicalSpace X] : Type 1 :=
  Σ d : FreeTopologicalInput X, TopModuleCat.freeObj X d.2.1
noncomputable abbrev FreeTopologicalMorphism {X : Type} [Ring X] [TopologicalSpace X] (x : FreeTopologicalInput X) : FreeTopologicalTarget X := ⟨x,(TopModuleCat.freeMap X x.2.2.1).hom x.2.2.2⟩
noncomputable abbrev FreeTopologicalFunctor {X : Type} [Ring X] [TopologicalSpace X] (x : FreeTopologicalInput X) : FreeTopologicalTarget X := ⟨x,((TopModuleCat.free X).map x.2.2.1).hom x.2.2.2⟩
noncomputable abbrev FreeTopologicalFinsupp {X : Type} [Ring X] [TopologicalSpace X] (x : FreeTopologicalInput X) : FreeTopologicalTarget X := ⟨x,Finsupp.mapDomain x.2.2.1.hom x.2.2.2⟩
end
section
open CategoryTheory CategoryTheory.Limits
/-- Topological module equivalence datum. -/
noncomputable abbrev TopologicalMapDatum (X : Type) [Ring X] [TopologicalSpace X] : Type 1 :=
  Σ P Q : JFTopModuleCatOf X, P ≃L[X] Q
noncomputable abbrev TopologicalBundledSource {X : Type} [Ring X] [TopologicalSpace X] (x : TopologicalMapDatum X) : JFTopModuleCatOf X := TopModuleCat.of X x.1
noncomputable abbrev TopologicalEquivSource {X : Type} [Ring X] [TopologicalSpace X] (x : TopologicalMapDatum X) : JFTopModuleCatOf X := x.1
noncomputable abbrev TopologicalEquivForward {X : Type} [Ring X] [TopologicalSpace X] (x : TopologicalMapDatum X) : CategoricalTopModule X := ⟨x.1,x.2.1,(TopModuleCat.ofIso (X := x.1) (Y := x.2.1) x.2.2).hom⟩
noncomputable abbrev TopologicalEquivBundled {X : Type} [Ring X] [TopologicalSpace X] (x : TopologicalMapDatum X) : CategoricalTopModule X := ⟨_,_,TopModuleCat.ofHom x.2.2.toContinuousLinearMap⟩
end
section
open CategoryTheory CategoryTheory.Limits
/-- Free topological generator datum. -/
noncomputable abbrev PointedFreeTopology (X : Type) [Ring X] [TopologicalSpace X] : Type 1 :=
  Σ P : TopCat.{0}, P
/-- Vector on a marked topological space. -/
noncomputable abbrev PointedFreeVector (X : Type) [Ring X] [TopologicalSpace X] : Type 1 :=
  Σ d : PointedFreeTopology X, TopModuleCat.freeObj X d.1
noncomputable abbrev TopologicalAdjunctionGenerator {X : Type} [Ring X] [TopologicalSpace X] (x : PointedFreeTopology X) : PointedFreeVector X := ⟨x,(TopModuleCat.freeAdj.{0,0} X).unit.app x.1 x.2⟩
noncomputable abbrev TopologicalSingletonGenerator {X : Type} [Ring X] [TopologicalSpace X] (x : PointedFreeTopology X) : PointedFreeVector X := ⟨x,Finsupp.single x.2 1⟩
/-- Topological endomorphism datum. -/
noncomputable abbrev TopologicalModuleEnd (X : Type) [Ring X] [TopologicalSpace X] : Type 1 :=
  Σ P : JFTopModuleCatOf X, CategoryTheory.End P
noncomputable abbrev TopologicalEndBundled {X : Type} [Ring X] [TopologicalSpace X] (x : TopologicalModuleEnd X) : CategoricalTopModule X := ⟨_,_,TopModuleCat.ofHom (TopModuleCat.endRingEquiv x.1 x.2)⟩
noncomputable abbrev TopologicalEndOriginal {X : Type} [Ring X] [TopologicalSpace X] (x : TopologicalModuleEnd X) : CategoricalTopModule X := ⟨x.1,x.1,x.2⟩
end
section
open CategoryTheory CategoryTheory.Limits
/-- Topological zero composite datum. -/
noncomputable abbrev TopologicalVanishingPair (X : Type) [Ring X] [TopologicalSpace X] : Type 1 :=
  Σ P Q S : JFTopModuleCatOf X, Σ f : P ⟶ Q, {g : Q ⟶ S // f ≫ g = 0}
noncomputable abbrev TopologicalKernelLiftComposite {X : Type} [Ring X] [TopologicalSpace X] (x : TopologicalVanishingPair X) : CategoricalTopModule X := let f := x.2.2.2.1; let g := x.2.2.2.2.1; let h := x.2.2.2.2.2; ⟨_,_,(TopModuleCat.isLimitKer g).lift (KernelFork.ofι f h) ≫ TopModuleCat.kerι g⟩
noncomputable abbrev TopologicalIncomingArrow {X : Type} [Ring X] [TopologicalSpace X] (x : TopologicalVanishingPair X) : CategoricalTopModule X := ⟨x.1,x.2.1,x.2.2.2.1⟩
noncomputable abbrev TopologicalCokernelDescentComposite {X : Type} [Ring X] [TopologicalSpace X] (x : TopologicalVanishingPair X) : CategoricalTopModule X := let f := x.2.2.2.1; let g := x.2.2.2.2.1; let h := x.2.2.2.2.2; ⟨_,_,TopModuleCat.cokerπ f ≫ (TopModuleCat.isColimitCoker f).desc (CokernelCofork.ofπ g h)⟩
noncomputable abbrev TopologicalOutgoingArrow {X : Type} [Ring X] [TopologicalSpace X] (x : TopologicalVanishingPair X) : CategoricalTopModule X := ⟨x.2.1,x.2.2.1,x.2.2.2.2.1⟩
end
section
open CategoryTheory CategoryTheory.Limits CategoryTheory.ShortComplex
/-- Integral linear lift datum. -/
noncomputable abbrev LinearLiftArrow (X : Type) [SmallCategory X] [Preadditive X] : Type :=
  (X ⥤ X) × ArrowsOf X
noncomputable abbrev IntegralLiftEvaluation {X : Type} [SmallCategory X] [Preadditive X] (x : LinearLiftArrow X) : ArrowsOf X := ⟨_,_,(CategoryTheory.Free.lift ℤ x.1).map ((CategoryTheory.Free.embedding ℤ X).map x.2.2.2)⟩
noncomputable abbrev IntegralDirectEvaluation {X : Type} [SmallCategory X] [Preadditive X] (x : LinearLiftArrow X) : ArrowsOf X := ⟨_,_,x.1.map x.2.2.2⟩
end
section
open CategoryTheory
/-- Commutative monoid composition datum. -/
noncomputable abbrev CommutativeCoyonedaData : Type 1 :=
  Σ P Q S : CommMonCat.{0}, (P ⟶ Q) × (Q ⟶ S) × P
/-- Commutative monoid composition value. -/
noncomputable abbrev CommutativeCoyonedaValue : Type 1 :=
  Σ d : CommutativeCoyonedaData, d.2.2.1
noncomputable abbrev CommutativeCoyonedaHom (x : CommutativeCoyonedaData) : CommutativeCoyonedaValue := let f := x.2.2.2.1; let g := x.2.2.2.2.1; let y := x.2.2.2.2.2; ⟨x,(show x.1 →* x.2.2.1 from ((CommMonCat.coyoneda.obj (Opposite.op x.1)).map g f.hom)) y⟩
noncomputable abbrev CommutativeCoyonedaFunctions (x : CommutativeCoyonedaData) : CommutativeCoyonedaValue := let f := x.2.2.2.1; let g := x.2.2.2.2.1; let y := x.2.2.2.2.2; ⟨x,((CommMonCat.coyonedaType.obj (Opposite.op (x.1 : Type))).map g (fun z => f z)) y⟩
noncomputable abbrev CommutativeCoyonedaForget (x : CommutativeCoyonedaData) : CommutativeCoyonedaValue := let f := x.2.2.2.1; let g := x.2.2.2.2.1; let y := x.2.2.2.2.2; ⟨x,(show x.1 ⟶ x.2.2.1 from ((CommMonCat.coyonedaForget.hom.app (Opposite.op x.1)).app x.2.2.1 (f ≫ g).hom)) y⟩
/-- Commutative additive monoid composition datum. -/
noncomputable abbrev AdditiveCommutativeCoyonedaData : Type 1 :=
  Σ P Q S : AddCommMonCat.{0}, (P ⟶ Q) × (Q ⟶ S) × P
/-- Commutative additive monoid composition value. -/
noncomputable abbrev AdditiveCommutativeCoyonedaValue : Type 1 :=
  Σ d : AdditiveCommutativeCoyonedaData, d.2.2.1
noncomputable abbrev AdditiveCommutativeCoyonedaHom (x : AdditiveCommutativeCoyonedaData) : AdditiveCommutativeCoyonedaValue := let f := x.2.2.2.1; let g := x.2.2.2.2.1; let y := x.2.2.2.2.2; ⟨x,(show x.1 →+ x.2.2.1 from ((AddCommMonCat.coyoneda.obj (Opposite.op x.1)).map g f.hom)) y⟩
noncomputable abbrev AdditiveCommutativeCoyonedaFunctions (x : AdditiveCommutativeCoyonedaData) : AdditiveCommutativeCoyonedaValue := let f := x.2.2.2.1; let g := x.2.2.2.2.1; let y := x.2.2.2.2.2; ⟨x,((AddCommMonCat.coyonedaType.obj (Opposite.op (x.1 : Type))).map g (fun z => f z)) y⟩
noncomputable abbrev AdditiveCommutativeCoyonedaForget (x : AdditiveCommutativeCoyonedaData) : AdditiveCommutativeCoyonedaValue := let f := x.2.2.2.1; let g := x.2.2.2.2.1; let y := x.2.2.2.2.2; ⟨x,(show x.1 ⟶ x.2.2.1 from ((AddCommMonCat.coyonedaForget.hom.app (Opposite.op x.1)).app x.2.2.1 (f ≫ g).hom)) y⟩
end
section
open CategoryTheory
/-- Monoid notation datum. -/
noncomputable abbrev MonoidNotationData : Type 1 :=
  Σ P Q : AddMonCat.{0}, (P ⟶ Q) × P
/-- Monoid notation value. -/
noncomputable abbrev MonoidNotationValue : Type 1 :=
  Σ d : MonoidNotationData, Multiplicative d.2.1
noncomputable abbrev MonoidNotationFunctor (x : MonoidNotationData) : MonoidNotationValue := ⟨x,(AddMonCat.equivalence.functor.map x.2.2.1) (Multiplicative.ofAdd x.2.2.2)⟩
noncomputable abbrev MonoidNotationResult (x : MonoidNotationData) : MonoidNotationValue := ⟨x,Multiplicative.ofAdd (x.2.2.1 x.2.2.2)⟩
/-- Commutative monoid notation datum. -/
noncomputable abbrev CommMonoidNotationData : Type 1 :=
  Σ P Q : AddCommMonCat.{0}, (P ⟶ Q) × P
/-- Commutative monoid notation value. -/
noncomputable abbrev CommMonoidNotationValue : Type 1 :=
  Σ d : CommMonoidNotationData, Multiplicative d.2.1
noncomputable abbrev CommMonoidNotationFunctor (x : CommMonoidNotationData) : CommMonoidNotationValue := ⟨x,(AddCommMonCat.equivalence.functor.map x.2.2.1) (Multiplicative.ofAdd x.2.2.2)⟩
noncomputable abbrev CommMonoidNotationResult (x : CommMonoidNotationData) : CommMonoidNotationValue := ⟨x,Multiplicative.ofAdd (x.2.2.1 x.2.2.2)⟩
end
section
open CategoryTheory CategoryTheory.Limits
/-- Module wedge datum. -/
noncomputable abbrev CategoricalWedgeInput (X : Type) [CommRing X] : Type 1 :=
  Σ P Q : ModuleCat.{0} X, Σ n : ℕ, (P ⟶ Q) × (Fin n → P)
/-- Target wedge value. -/
noncomputable abbrev CategoricalWedgeResult (X : Type) [CommRing X] : Type 1 :=
  Σ d : CategoricalWedgeInput X, d.2.1.exteriorPower d.2.2.1
noncomputable abbrev ExteriorPowerMapValue {X : Type} [CommRing X] (x : CategoricalWedgeInput X) : CategoricalWedgeResult X := let f := x.2.2.2.1; let y := x.2.2.2.2; ⟨x,(ModuleCat.exteriorPower.map f x.2.2.1) (ModuleCat.exteriorPower.mk y)⟩
noncomputable abbrev ExteriorPowerFunctorValue {X : Type} [CommRing X] (x : CategoricalWedgeInput X) : CategoricalWedgeResult X := let f := x.2.2.2.1; let y := x.2.2.2.2; ⟨x,((ModuleCat.exteriorPower.functor X x.2.2.1).map f) (ModuleCat.exteriorPower.mk y)⟩
noncomputable abbrev ExteriorPowerTupleValue {X : Type} [CommRing X] (x : CategoricalWedgeInput X) : CategoricalWedgeResult X := let f := x.2.2.2.1; let y := x.2.2.2.2; ⟨x,ModuleCat.exteriorPower.mk (f ∘ y)⟩
end
section
open CategoryTheory CategoryTheory.Limits
/-- Postcomposed alternating datum. -/
noncomputable abbrev ModuleAlternatingInput (X : Type) [CommRing X] : Type 1 :=
  Σ P Q S : ModuleCat.{0} X, Σ n : ℕ, P.AlternatingMap Q n × (Q ⟶ S) × (Fin n → P)
/-- Alternating target element. -/
noncomputable abbrev ModuleAlternatingResult (X : Type) [CommRing X] : Type 1 :=
  Σ d : ModuleAlternatingInput X, d.2.2.1
noncomputable abbrev ModuleAlternatingDesc {X : Type} [CommRing X] (x : ModuleAlternatingInput X) : ModuleAlternatingResult X := let f := x.2.2.2.2.1; let g := x.2.2.2.2.2.1; let y := x.2.2.2.2.2.2; ⟨x,ModuleCat.exteriorPower.desc (f.postcomp g) (ModuleCat.exteriorPower.mk y)⟩
noncomputable abbrev ModuleAlternatingComposite {X : Type} [CommRing X] (x : ModuleAlternatingInput X) : ModuleAlternatingResult X := let f := x.2.2.2.2.1; let g := x.2.2.2.2.2.1; let y := x.2.2.2.2.2.2; ⟨x,(f.postcomp g) y⟩
noncomputable abbrev ModuleAlternatingDirect {X : Type} [CommRing X] (x : ModuleAlternatingInput X) : ModuleAlternatingResult X := let f := x.2.2.2.2.1; let g := x.2.2.2.2.2.1; let y := x.2.2.2.2.2.2; ⟨x,g (f y)⟩
end
section
open CategoryTheory CategoryTheory.Limits
/-- Commutative algebra equivalence datum. -/
noncomputable abbrev CommAlgebraEquivalenceAt (X : Type) [CommRing X] : Type 1 :=
  Σ P Q : CommAlgCat.{0} X, (P ≃ₐ[X] Q) × P
/-- Commutative algebra equivalence value. -/
noncomputable abbrev CommAlgebraEquivalenceResult (X : Type) [CommRing X] : Type 1 :=
  Σ d : CommAlgebraEquivalenceAt X, d.2.1
noncomputable abbrev CommAlgebraIsoForward {X : Type} [CommRing X] (x : CommAlgebraEquivalenceAt X) : CommAlgebraEquivalenceResult X := let e := CommAlgCat.isoMk x.2.2.1; let y := x.2.2.2; ⟨x,e.hom y⟩
noncomputable abbrev CommAlgebraIsoReturn {X : Type} [CommRing X] (x : CommAlgebraEquivalenceAt X) : CommAlgebraEquivalenceResult X := let e := CommAlgCat.isoMk x.2.2.1; let y := x.2.2.2; ⟨x,(CommAlgCat.algEquivOfIso e) y⟩
noncomputable abbrev CommAlgebraIsoCorrespondence {X : Type} [CommRing X] (x : CommAlgebraEquivalenceAt X) : CommAlgebraEquivalenceResult X := let e := CommAlgCat.isoMk x.2.2.1; let y := x.2.2.2; ⟨x,(CommAlgCat.isoEquivAlgEquiv (R := X) (X := x.1) (Y := x.2.1) e) y⟩
noncomputable abbrev CommAlgebraIsoRing {X : Type} [CommRing X] (x : CommAlgebraEquivalenceAt X) : CommAlgebraEquivalenceResult X := let e := CommAlgCat.isoMk x.2.2.1; let y := x.2.2.2; ⟨x,(CommAlgCat.homEquivCommRingCat x.1 x.2.1 e.hom).1 y⟩
end
section
open CategoryTheory CategoryTheory.Limits
/-- Commutative algebra cocone. -/
noncomputable abbrev AlgebraTensorCocone (X : Type) [CommRing X] : Type 1 :=
  Σ P Q S : CommAlgCat.{0} X, (P ⟶ S) × (Q ⟶ S)
/-- Commutative algebra cocone arrow. -/
noncomputable abbrev AlgebraCoconeArrow (X : Type) [CommRing X] : Type 1 :=
  Arrow (CommAlgCat.{0} X)
noncomputable abbrev AlgebraTensorLeftComposite {X : Type} [CommRing X] (x : AlgebraTensorCocone X) : AlgebraCoconeArrow X := let f := x.2.2.2.1; let g := x.2.2.2.2; let c := BinaryCofan.mk f g; Arrow.mk ((CommAlgCat.binaryCofan x.1 x.2.1).inl ≫ (CommAlgCat.binaryCofanIsColimit x.1 x.2.1).desc c)
noncomputable abbrev AlgebraTensorLeftLeg {X : Type} [CommRing X] (x : AlgebraTensorCocone X) : AlgebraCoconeArrow X := Arrow.mk x.2.2.2.1
noncomputable abbrev AlgebraTensorRightComposite {X : Type} [CommRing X] (x : AlgebraTensorCocone X) : AlgebraCoconeArrow X := let f := x.2.2.2.1; let g := x.2.2.2.2; let c := BinaryCofan.mk f g; Arrow.mk ((CommAlgCat.binaryCofan x.1 x.2.1).inr ≫ (CommAlgCat.binaryCofanIsColimit x.1 x.2.1).desc c)
noncomputable abbrev AlgebraTensorRightLeg {X : Type} [CommRing X] (x : AlgebraTensorCocone X) : AlgebraCoconeArrow X := Arrow.mk x.2.2.2.2
end
section
open CategoryTheory CategoryTheory.Limits
/-- Marked module span. -/
noncomputable abbrev MarkedModuleSpan (X : Type) [Ring X] : Type 1 :=
  Σ P Q S : ModuleCat.{0} X, (P ⟶ Q) × (P ⟶ S) × P
/-- Module span evaluation. -/
noncomputable abbrev ModulePairValue (X : Type) [Ring X] : Type 1 :=
  Σ d : MarkedModuleSpan X, d.2.1 × d.2.2.1
noncomputable abbrev ModuleCategoricalPair {X : Type} [Ring X] (x : MarkedModuleSpan X) : ModulePairValue X := let f := x.2.2.2.1; let g := x.2.2.2.2.1; let y := x.2.2.2.2.2; ⟨x,((ModuleCat.binaryProductLimitCone x.2.1 x.2.2.1).isLimit.lift (BinaryFan.mk f g)) y⟩
noncomputable abbrev ModuleDirectPair {X : Type} [Ring X] (x : MarkedModuleSpan X) : ModulePairValue X := let f := x.2.2.2.1; let g := x.2.2.2.2.1; let y := x.2.2.2.2.2; ⟨x,f y,g y⟩
end
section
open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct
/-- Semimodule tensor triple. -/
noncomputable abbrev SemimoduleTripleInput (X : Type) [CommSemiring X] : Type 1 :=
  Σ P Q S : SemimoduleCat.{0} X, P × Q × S
/-- Reassociated semimodule tensor. -/
noncomputable abbrev SemimoduleTripleValue (X : Type) [CommSemiring X] : Type 1 :=
  Σ d : SemimoduleTripleInput X, d.1 ⊗[X] (d.2.1 ⊗[X] d.2.2.1)
noncomputable abbrev SemimoduleTensorAssociator {X : Type} [CommSemiring X] (x : SemimoduleTripleInput X) : SemimoduleTripleValue X := let u := x.2.2.2.1; let v := x.2.2.2.2.1; let w := x.2.2.2.2.2; ⟨x,(SemimoduleCat.MonoidalCategory.associator x.1 x.2.1 x.2.2.1).hom ((u ⊗ₜ[X] v) ⊗ₜ[X] w)⟩
noncomputable abbrev SemimoduleRightTensor {X : Type} [CommSemiring X] (x : SemimoduleTripleInput X) : SemimoduleTripleValue X := let u := x.2.2.2.1; let v := x.2.2.2.2.1; let w := x.2.2.2.2.2; ⟨x,u ⊗ₜ[X] (v ⊗ₜ[X] w)⟩
/-- Semimodule bilinear datum. -/
noncomputable abbrev SemimoduleBilinearInput (X : Type) [CommSemiring X] : Type 1 :=
  Σ P Q S : SemimoduleCat.{0} X, (P →ₗ[X] Q →ₗ[X] S) × P × Q
/-- Semimodule bilinear value. -/
noncomputable abbrev SemimoduleBilinearResult (X : Type) [CommSemiring X] : Type 1 :=
  Σ d : SemimoduleBilinearInput X, d.2.2.1
noncomputable abbrev SemimoduleTensorLift {X : Type} [CommSemiring X] (x : SemimoduleBilinearInput X) : SemimoduleBilinearResult X := let f := x.2.2.2.1; let u := x.2.2.2.2.1; let v := x.2.2.2.2.2; ⟨x,SemimoduleCat.MonoidalCategory.tensorLift (M₁ := x.1) (M₂ := x.2.1) (M₃ := x.2.2.1) (fun a b => f a b) (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp) (u ⊗ₜ[X] v)⟩
noncomputable abbrev SemimoduleDirectEvaluation {X : Type} [CommSemiring X] (x : SemimoduleBilinearInput X) : SemimoduleBilinearResult X := let f := x.2.2.2.1; let u := x.2.2.2.2.1; let v := x.2.2.2.2.2; ⟨x,f u v⟩
end
section
open CategoryTheory CategoryTheory.Limits
open PresheafOfModulesOfCommRing.DifferentialsConstruction
/-- A relative derivation and a section at a marked object. -/
structure RelativePresheafSection (X : Type) [SmallCategory X] where
  S : Xᵒᵖ ⥤ CommRingCat.{0}
  R : Xᵒᵖ ⥤ CommRingCat.{0}
  φ : S ⟶ R
  M : PresheafOfModulesOfCommRing.{0} R
  D : PresheafOfModulesOfCommRing.Derivation' M φ
  U : Xᵒᵖ
  v : R.obj U
/-- Relative presheaf derivation datum. -/
noncomputable abbrev PresheafDifferentialAt (X : Type) [SmallCategory X] : Type 1 :=
  RelativePresheafSection X
/-- Relative presheaf derivation value. -/
noncomputable abbrev PresheafDifferentialValue (X : Type) [SmallCategory X] : Type 1 :=
  Σ d : RelativePresheafSection X, d.M.obj d.U
noncomputable abbrev PresheafRelativeDifferential {X : Type} [SmallCategory X] (x : PresheafDifferentialAt X) : PresheafDifferentialValue X := ⟨x,(x.D.app x.U).d x.v⟩
noncomputable abbrev PresheafRelativeFactored {X : Type} [SmallCategory X] (x : PresheafDifferentialAt X) : PresheafDifferentialValue X := ⟨x,((isUniversal' x.φ).desc x.D).app x.U ((derivation' x.φ).d (X := x.U) x.v)⟩
end
section
open CategoryTheory CategoryTheory.Limits
open PresheafOfModulesOfCommRing.DifferentialsConstruction
/-- A chosen section and an arrow at which to restrict a relative differential. -/
structure DifferentialRestrictionPoint (X : Type) [SmallCategory X] where
  S : Xᵒᵖ ⥤ CommRingCat.{0}
  R : Xᵒᵖ ⥤ CommRingCat.{0}
  φ : S ⟶ R
  U : Xᵒᵖ
  V : Xᵒᵖ
  g : U ⟶ V
  v : R.obj U
/-- Relative differential restriction datum. -/
noncomputable abbrev DifferentialArrowInput (X : Type) [SmallCategory X] : Type 1 :=
  DifferentialRestrictionPoint X
/-- Restricted differential section. -/
noncomputable abbrev DifferentialSectionResult (X : Type) [SmallCategory X] : Type 1 :=
  Σ d : DifferentialRestrictionPoint X, (relativeDifferentials' d.φ).obj d.V
noncomputable abbrev RestrictedDifferentialValue {X : Type} [SmallCategory X] (x : DifferentialArrowInput X) : DifferentialSectionResult X := ⟨x,(relativeDifferentials' x.φ).map x.g ((derivation' x.φ).d (X := x.U) x.v)⟩
noncomputable abbrev RestrictedSectionDifferential {X : Type} [SmallCategory X] (x : DifferentialArrowInput X) : DifferentialSectionResult X := ⟨x,(derivation' x.φ).d (X := x.V) (x.R.map x.g x.v)⟩
end
/-- Finitely supported integer function. -/
noncomputable abbrev FiniteIntegralFamily (X : Type) : Type :=
  X →₀ ℤ
noncomputable abbrev IntegralFamilySum {X : Type} (x : FiniteIntegralFamily X) : FreeAbelianGroup X := Finsupp.toFreeAbelianGroup x
noncomputable abbrev IntegralFamilyCoefficients {X : Type} (x : FreeAbelianGroup X) : FiniteIntegralFamily X := FreeAbelianGroup.toFinsupp x
section
open CategoryTheory CategoryTheory.Limits
/-- Linear extension datum. -/
noncomputable abbrev MaximalExtensionPoint (X : Type) [Ring X] : Type 1 :=
  Σ P Q S : ModuleCat.{0} X, {i : P →ₗ[X] Q // Function.Injective i} × (P →ₗ[X] S) × P
/-- Linear extension value. -/
noncomputable abbrev MaximalExtensionResult (X : Type) [Ring X] : Type 1 :=
  Σ d : MaximalExtensionPoint X, d.2.2.1
noncomputable abbrev MaximalExtensionValue {X : Type} [Ring X] (x : MaximalExtensionPoint X) : MaximalExtensionResult X := let y := x.2.2.2; let i := y.1.val; letI : Fact (Function.Injective i) := ⟨y.1.property⟩; let e := Module.Baer.extensionOfMax i y.2.1; ⟨x,e.toLinearPMap ⟨i y.2.2, e.le ⟨y.2.2,rfl⟩⟩⟩
noncomputable abbrev InitialExtensionValue {X : Type} [Ring X] (x : MaximalExtensionPoint X) : MaximalExtensionResult X := ⟨x,x.2.2.2.2.1 x.2.2.2.2.2⟩
end
/-- Marked monoid presentation. -/
noncomputable abbrev MarkedMonoidRelations (X : Type) : Type :=
  PresentedMonoidRelations X × X
noncomputable abbrev MonoidGeneratorClass {X : Type} (x : MarkedMonoidRelations X) : PresentedMonoidPoint X := ⟨x.1,PresentedMonoid.of x.1 x.2⟩
noncomputable abbrev MonoidGeneratorWord {X : Type} (x : MarkedMonoidRelations X) : PresentedMonoidPoint X := ⟨x.1,PresentedMonoid.mk x.1 (FreeMonoid.of x.2)⟩
/-- Marked additive monoid presentation. -/
noncomputable abbrev MarkedAddMonoidRelations (X : Type) : Type :=
  PresentedAddMonoidRelations X × X
noncomputable abbrev AddMonoidGeneratorClass {X : Type} (x : MarkedAddMonoidRelations X) : PresentedAddMonoidPoint X := ⟨x.1,PresentedAddMonoid.of x.1 x.2⟩
noncomputable abbrev AddMonoidGeneratorWord {X : Type} (x : MarkedAddMonoidRelations X) : PresentedAddMonoidPoint X := ⟨x.1,PresentedAddMonoid.mk x.1 (FreeAddMonoid.of x.2)⟩
/-- an invariant submodule of a representation -/
abbrev JBInvariantGroupRing : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ M : Type, Σ m : AddCommGroup M, letI := m; Σ a : Module R M, letI := a; Σ G : Type, Σ g : Group G, letI := g; Σ ρ : Representation R G M, ρ.invtSubmodule
noncomputable abbrev JBInvariantGroupRingProperty (x : JBInvariantGroupRing) : Prop := by
  rcases x with ⟨R,r,M,m,a,G,g,ρ,x⟩
  exact let e := Representation.mapSubmodule ρ; e.symm (e x) = x
section JBExtremalObjectComparisonsModels
open CategoryTheory CategoryTheory.Limits
/-- two initial objects in a small category -/
abbrev JBExtremalInitialIso : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ X : C, Σ Y : C, IsInitial X × IsInitial Y
noncomputable abbrev JBExtremalInitialIsoProperty (x : JBExtremalInitialIso) : Prop := by
  rcases x with ⟨C,c,X,Y,x,y⟩
  exact let e := IsInitial.uniqueUpToIso x y; e.hom ≫ e.inv = 𝟙 _
/-- an isomorphism from an initial object -/
abbrev JBExtremalInitialTransport : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ X : C, Σ Y : C, (X ≅ Y) × IsInitial X
noncomputable abbrev JBExtremalInitialTransportProperty (x : JBExtremalInitialTransport) : Prop := by
  rcases x with ⟨C,c,X,Y,f,x⟩
  exact let e := IsInitial.equivOfIso f; e.symm (e x) = x
/-- two terminal objects in a small category -/
abbrev JBExtremalTerminalIso : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ X : C, Σ Y : C, IsTerminal X × IsTerminal Y
noncomputable abbrev JBExtremalTerminalIsoProperty (x : JBExtremalTerminalIso) : Prop := by
  rcases x with ⟨C,c,X,Y,x,y⟩
  exact let e := IsTerminal.uniqueUpToIso x y; e.hom ≫ e.inv = 𝟙 _
/-- an isomorphism from a terminal object -/
abbrev JBExtremalTerminalTransport : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ X : C, Σ Y : C, (X ≅ Y) × IsTerminal X
noncomputable abbrev JBExtremalTerminalTransportProperty (x : JBExtremalTerminalTransport) : Prop := by
  rcases x with ⟨C,c,X,Y,f,x⟩
  exact let e := IsTerminal.equivOfIso f; e.symm (e x) = x
end JBExtremalObjectComparisonsModels
section JBTerminalObjectDualityModels
open CategoryTheory CategoryTheory.Limits
/-- a terminal object in a small category -/
abbrev JBTerminalDoubleOp : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ X : C, IsTerminal X
noncomputable abbrev JBTerminalDoubleOpProperty (x : JBTerminalDoubleOp) : Prop := by
  rcases x with ⟨C,c,X,x⟩
  exact IsInitial.unop C (IsTerminal.op C x) = x
/-- a terminal object in a small category -/
abbrev JBTerminalOpposite : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ X : C, IsTerminal X
noncomputable abbrev JBTerminalOppositeProperty (x : JBTerminalOpposite) : Prop := by
  rcases x with ⟨C,c,X,x⟩
  exact terminalUnopOfInitial (initialOpOfTerminal x) = x
/-- an object with unique incoming arrows and a comparison object -/
abbrev JBTerminalHom : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ X : C, Σ u : (∀ Y : C, Unique (Y ⟶ X)), letI := u; C
noncomputable abbrev JBTerminalHomProperty (x : JBTerminalHom) : Prop := by
  rcases x with ⟨C,c,X,u,Y⟩
  exact (IsTerminal.ofUnique X).from Y = (u Y).default
/-- a universal family of unique arrows and an object -/
abbrev JBTerminalExplicit : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ X : C, Σ f : (∀ Y : C, Y ⟶ X), PLift (∀ (Y : C) (m : Y ⟶ X), m = f Y) × C
noncomputable abbrev JBTerminalExplicitProperty (x : JBTerminalExplicit) : Prop := by
  rcases x with ⟨C,c,X,f,⟨h⟩,Y⟩
  exact (IsTerminal.ofUniqueHom f h).from Y = f Y
end JBTerminalObjectDualityModels
section JBInitialObjectDualityModels
open CategoryTheory CategoryTheory.Limits
/-- an initial object in a small category -/
abbrev JBInitialDoubleOp : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ X : C, IsInitial X
noncomputable abbrev JBInitialDoubleOpProperty (x : JBInitialDoubleOp) : Prop := by
  rcases x with ⟨C,c,X,x⟩
  exact IsTerminal.unop C (IsInitial.op C x) = x
/-- an initial object in a small category -/
abbrev JBInitialOpposite : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ X : C, IsInitial X
noncomputable abbrev JBInitialOppositeProperty (x : JBInitialOpposite) : Prop := by
  rcases x with ⟨C,c,X,x⟩
  exact initialUnopOfTerminal (terminalOpOfInitial x) = x
/-- an object with unique outgoing arrows and a comparison object -/
abbrev JBInitialHom : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ X : C, Σ u : (∀ Y : C, Unique (X ⟶ Y)), letI := u; C
noncomputable abbrev JBInitialHomProperty (x : JBInitialHom) : Prop := by
  rcases x with ⟨C,c,X,u,Y⟩
  exact (IsInitial.ofUnique X).to Y = (u Y).default
/-- a universal family of unique arrows and an object -/
abbrev JBInitialExplicit : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ X : C, Σ f : (∀ Y : C, X ⟶ Y), PLift (∀ (Y : C) (m : X ⟶ Y), m = f Y) × C
noncomputable abbrev JBInitialExplicitProperty (x : JBInitialExplicit) : Prop := by
  rcases x with ⟨C,c,X,f,⟨h⟩,Y⟩
  exact (IsInitial.ofUniqueHom f h).to Y = f Y
end JBInitialObjectDualityModels
section JBEmptyDiagramComparisonsModels
open CategoryTheory CategoryTheory.Limits
/-- a limit of an empty diagram -/
abbrev JBEmptyTerminalPoint : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ F : Discrete PEmpty.{1} ⥤ C, Σ s : Cone F, IsLimit s
noncomputable abbrev JBEmptyTerminalPointProperty (x : JBEmptyTerminalPoint) : Prop := by
  rcases x with ⟨C,c,F,s,x⟩
  exact let e := isLimitEquivIsTerminalOfIsEmpty C s; e.symm (e x) = x
/-- an empty diagram and a family of unique arrows -/
abbrev JBEmptyTerminalArrows : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ _F : Discrete PEmpty.{1} ⥤ C, Σ X : C, ∀ Y : C, Unique (Y ⟶ X)
noncomputable abbrev JBEmptyTerminalArrowsProperty (x : JBEmptyTerminalArrows) : Prop := by
  rcases x with ⟨C,c,F,X,x⟩
  exact let e := isTerminalEquivUnique F X; e (e.symm x) = x
/-- a colimit of an empty diagram -/
abbrev JBEmptyInitialPoint : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ F : Discrete PEmpty.{1} ⥤ C, Σ s : Cocone F, IsColimit s
noncomputable abbrev JBEmptyInitialPointProperty (x : JBEmptyInitialPoint) : Prop := by
  rcases x with ⟨C,c,F,s,x⟩
  exact let e := isColimitEquivIsInitialOfIsEmpty C s; e.symm (e x) = x
/-- an empty diagram and a family of unique arrows -/
abbrev JBEmptyInitialArrows : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ _F : Discrete PEmpty.{1} ⥤ C, Σ X : C, ∀ Y : C, Unique (X ⟶ Y)
noncomputable abbrev JBEmptyInitialArrowsProperty (x : JBEmptyInitialArrows) : Prop := by
  rcases x with ⟨C,c,F,X,x⟩
  exact let e := isInitialEquivUnique F X; e (e.symm x) = x
end JBEmptyDiagramComparisonsModels
section JBExtremalPreorderArrowsModels
open CategoryTheory CategoryTheory.Limits
/-- a comparison arrow in a bounded preorder -/
abbrev JBExtremalPreorderTop : Type _ := Σ X : Type, Σ p : Preorder X, letI := p; Σ o : OrderTop X, letI := o; Σ Y : X, Y ⟶ (⊤ : X)
noncomputable abbrev JBExtremalPreorderTopProperty (x : JBExtremalPreorderTop) : Prop := by
  rcases x with ⟨X,p,o,Y,x⟩
  exact x = isTerminalTop.from Y
/-- a comparison arrow in a bounded preorder -/
abbrev JBExtremalPreorderBot : Type _ := Σ X : Type, Σ p : Preorder X, letI := p; Σ o : OrderBot X, letI := o; Σ Y : X, (⊥ : X) ⟶ Y
noncomputable abbrev JBExtremalPreorderBotProperty (x : JBExtremalPreorderBot) : Prop := by
  rcases x with ⟨X,p,o,Y,x⟩
  exact x = isInitialBot.to Y
end JBExtremalPreorderArrowsModels
section JBInitialConstantFunctorArrowsModels
open CategoryTheory CategoryTheory.Limits
/-- a natural transformation from a constant functor at an initial object -/
abbrev JBInitialConstFunctor : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ X : C, Σ _u : IsInitial X, Σ F : C ⥤ C, ((Functor.const C).obj X ⟶ F)
noncomputable abbrev JBInitialConstFunctorProperty (x : JBInitialConstFunctor) : Prop := by
  rcases x with ⟨C,c,X,u,F,x⟩
  exact x = (Functor.isInitialConst C u).to F
end JBInitialConstantFunctorArrowsModels
section JBPullbackConeInversionsModels
open CategoryTheory CategoryTheory.Limits
/-- a pullback diagram with a cone -/
abbrev JBPullbackConeFlip : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ X : C, Σ Y : C, Σ Z : C, Σ f : X ⟶ Z, Σ g : Y ⟶ Z, PullbackCone f g
noncomputable abbrev JBPullbackConeFlipProperty (x : JBPullbackConeFlip) : Prop := by
  rcases x with ⟨C,c,X,Y,Z,f,g,x⟩
  exact let e := PullbackCone.flipFlipIso x; e.hom ≫ e.inv = 𝟙 _
/-- two cones with an isomorphism respecting the legs -/
abbrev JBPullbackConeExt : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ X : C, Σ Y : C, Σ Z : C, Σ f : X ⟶ Z, Σ g : Y ⟶ Z, Σ s : PullbackCone f g, Σ t : PullbackCone f g, Σ e : s.pt ≅ t.pt, PLift (s.fst = e.hom ≫ t.fst ∧ s.snd = e.hom ≫ t.snd)
noncomputable abbrev JBPullbackConeExtProperty (x : JBPullbackConeExt) : Prop := by
  rcases x with ⟨C,c,X,Y,Z,f,g,s,t,e,⟨h⟩⟩
  exact let e := PullbackCone.ext (s := s) (t := t) e h.1 h.2; e.hom ≫ e.inv = 𝟙 _
/-- a cone over a cospan -/
abbrev JBPullbackConeReturn : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ F : WalkingCospan ⥤ C, Cone F
noncomputable abbrev JBPullbackConeReturnProperty (x : JBPullbackConeReturn) : Prop := by
  rcases x with ⟨C,c,F,x⟩
  exact (Cone.ofPullbackCone (F := F) (PullbackCone.ofCone x)).pt = x.pt
end JBPullbackConeInversionsModels
section JBPushoutCoconeInversionsModels
open CategoryTheory CategoryTheory.Limits
/-- a pushout diagram with a cocone -/
abbrev JBPushoutCoconeFlip : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ X : C, Σ Y : C, Σ Z : C, Σ f : X ⟶ Y, Σ g : X ⟶ Z, PushoutCocone f g
noncomputable abbrev JBPushoutCoconeFlipProperty (x : JBPushoutCoconeFlip) : Prop := by
  rcases x with ⟨C,c,X,Y,Z,f,g,x⟩
  exact let e := PushoutCocone.flipFlipIso x; e.hom ≫ e.inv = 𝟙 _
/-- two cocones with an isomorphism respecting the legs -/
abbrev JBPushoutCoconeExt : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ X : C, Σ Y : C, Σ Z : C, Σ f : X ⟶ Y, Σ g : X ⟶ Z, Σ s : PushoutCocone f g, Σ t : PushoutCocone f g, Σ e : s.pt ≅ t.pt, PLift (s.inl ≫ e.hom = t.inl ∧ s.inr ≫ e.hom = t.inr)
noncomputable abbrev JBPushoutCoconeExtProperty (x : JBPushoutCoconeExt) : Prop := by
  rcases x with ⟨C,c,X,Y,Z,f,g,s,t,e,⟨h⟩⟩
  exact let e := PushoutCocone.ext (s := s) (t := t) e h.1 h.2; e.hom ≫ e.inv = 𝟙 _
/-- a cocone over a span -/
abbrev JBPushoutCoconeReturn : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ F : WalkingSpan ⥤ C, Cocone F
noncomputable abbrev JBPushoutCoconeReturnProperty (x : JBPushoutCoconeReturn) : Prop := by
  rcases x with ⟨C,c,F,x⟩
  exact (Cocone.ofPushoutCocone (F := F) (PushoutCocone.ofCocone x)).pt = x.pt
end JBPushoutCoconeInversionsModels
section JBPullbackConeReconstructionsModels
open CategoryTheory CategoryTheory.Limits
/-- a universal cone and a comparison cone -/
abbrev JBPullbackConeBuild0 : Type _ :=  Σ C : Type, Σ c : SmallCategory C, letI := c; Σ X : C, Σ Y : C, Σ Z : C, Σ f : X ⟶ Z, Σ g : Y ⟶ Z, Σ t : PullbackCone f g, IsLimit t × PullbackCone f g
noncomputable abbrev JBPullbackConeBuild0Property (x : JBPullbackConeBuild0) : Prop := by
  rcases x with ⟨C,c,X,Y,Z,f,g,t,h,s⟩
  exact (PullbackCone.isLimitAux t h.lift (fun u => h.fac u WalkingCospan.left) (fun u => h.fac u WalkingCospan.right) h.uniq).lift s = h.lift s
/-- a universal cone and a comparison cone -/
abbrev JBPullbackConeBuild1 : Type _ :=  Σ C : Type, Σ c : SmallCategory C, letI := c; Σ X : C, Σ Y : C, Σ Z : C, Σ f : X ⟶ Z, Σ g : Y ⟶ Z, Σ t : PullbackCone f g, IsLimit t × PullbackCone f g
noncomputable abbrev JBPullbackConeBuild1Property (x : JBPullbackConeBuild1) : Prop := by
  rcases x with ⟨C,c,X,Y,Z,f,g,t,h,s⟩
  exact (PullbackCone.isLimitAux' t (fun u => ⟨h.lift u, h.fac u WalkingCospan.left, h.fac u WalkingCospan.right, fun {m} p q => PullbackCone.IsLimit.hom_ext h (p.trans (h.fac u WalkingCospan.left).symm) (q.trans (h.fac u WalkingCospan.right).symm)⟩)).lift s = h.lift s
/-- a universal cone and a comparison cone -/
abbrev JBPullbackConeBuild2 : Type _ :=  Σ C : Type, Σ c : SmallCategory C, letI := c; Σ X : C, Σ Y : C, Σ Z : C, Σ f : X ⟶ Z, Σ g : Y ⟶ Z, Σ t : PullbackCone f g, IsLimit t × PullbackCone f g
noncomputable abbrev JBPullbackConeBuild2Property (x : JBPullbackConeBuild2) : Prop := by
  rcases x with ⟨C,c,X,Y,Z,f,g,t,h,s⟩
  exact (PullbackCone.IsLimit.mk t.condition h.lift (fun u => h.fac u WalkingCospan.left) (fun u => h.fac u WalkingCospan.right) (fun u _ p q => PullbackCone.IsLimit.hom_ext h (p.trans (h.fac u WalkingCospan.left).symm) (q.trans (h.fac u WalkingCospan.right).symm))).lift s = h.lift s
end JBPullbackConeReconstructionsModels
section JBPushoutCoconeReconstructionsModels
open CategoryTheory CategoryTheory.Limits
/-- a universal cocone and a comparison cocone -/
abbrev JBPushoutCoconeBuild0 : Type _ :=  Σ C : Type, Σ c : SmallCategory C, letI := c; Σ X : C, Σ Y : C, Σ Z : C, Σ f : X ⟶ Y, Σ g : X ⟶ Z, Σ t : PushoutCocone f g, IsColimit t × PushoutCocone f g
noncomputable abbrev JBPushoutCoconeBuild0Property (x : JBPushoutCoconeBuild0) : Prop := by
  rcases x with ⟨C,c,X,Y,Z,f,g,t,h,s⟩
  exact (PushoutCocone.isColimitAux t h.desc (fun u => h.fac u WalkingSpan.left) (fun u => h.fac u WalkingSpan.right) h.uniq).desc s = h.desc s
/-- a universal cocone and a comparison cocone -/
abbrev JBPushoutCoconeBuild1 : Type _ :=  Σ C : Type, Σ c : SmallCategory C, letI := c; Σ X : C, Σ Y : C, Σ Z : C, Σ f : X ⟶ Y, Σ g : X ⟶ Z, Σ t : PushoutCocone f g, IsColimit t × PushoutCocone f g
noncomputable abbrev JBPushoutCoconeBuild1Property (x : JBPushoutCoconeBuild1) : Prop := by
  rcases x with ⟨C,c,X,Y,Z,f,g,t,h,s⟩
  exact (PushoutCocone.isColimitAux' t (fun u => ⟨h.desc u, h.fac u WalkingSpan.left, h.fac u WalkingSpan.right, fun {m} p q => PushoutCocone.IsColimit.hom_ext h (p.trans (h.fac u WalkingSpan.left).symm) (q.trans (h.fac u WalkingSpan.right).symm)⟩)).desc s = h.desc s
/-- a universal cocone and a comparison cocone -/
abbrev JBPushoutCoconeBuild2 : Type _ :=  Σ C : Type, Σ c : SmallCategory C, letI := c; Σ X : C, Σ Y : C, Σ Z : C, Σ f : X ⟶ Y, Σ g : X ⟶ Z, Σ t : PushoutCocone f g, IsColimit t × PushoutCocone f g
noncomputable abbrev JBPushoutCoconeBuild2Property (x : JBPushoutCoconeBuild2) : Prop := by
  rcases x with ⟨C,c,X,Y,Z,f,g,t,h,s⟩
  exact (PushoutCocone.IsColimit.mk t.condition h.desc (fun u => h.fac u WalkingSpan.left) (fun u => h.fac u WalkingSpan.right) (fun u _ p q => PushoutCocone.IsColimit.hom_ext h (p.trans (h.fac u WalkingSpan.left).symm) (q.trans (h.fac u WalkingSpan.right).symm))).desc s = h.desc s
end JBPushoutCoconeReconstructionsModels
section JBSquareConeLegsModels
open CategoryTheory CategoryTheory.Limits
/-- a commutative square -/
abbrev JBSquareLeg0 : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Square C
noncomputable abbrev JBSquareLeg0Property (x : JBSquareLeg0) : Prop := by
  rcases x with ⟨C,c,x⟩
  exact x.pullbackCone.fst = x.f₁₂
/-- a pair of arrows admitting a pullback -/
abbrev JBChosenLeg0 : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ X : C, Σ Y : C, Σ Z : C, Σ f : X ⟶ Z, Σ g : Y ⟶ Z, PLift (HasPullback f g)
noncomputable abbrev JBChosenLeg0Property (x : JBChosenLeg0) : Prop := by
  rcases x with ⟨C,c,X,Y,Z,f,g,⟨h⟩⟩
  exact (pullback.cone f g).fst = pullback.fst f g
/-- a commutative square -/
abbrev JBSquareLeg1 : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Square C
noncomputable abbrev JBSquareLeg1Property (x : JBSquareLeg1) : Prop := by
  rcases x with ⟨C,c,x⟩
  exact x.pushoutCocone.inl = x.f₂₄
/-- a pair of arrows admitting a pushout -/
abbrev JBChosenLeg1 : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ X : C, Σ Y : C, Σ Z : C, Σ f : X ⟶ Y, Σ g : X ⟶ Z, PLift (HasPushout f g)
noncomputable abbrev JBChosenLeg1Property (x : JBChosenLeg1) : Prop := by
  rcases x with ⟨C,c,X,Y,Z,f,g,⟨h⟩⟩
  exact (pushout.cocone f g).inl = pushout.inl f g
end JBSquareConeLegsModels
section JBPullbackConeCancellationsModels
open CategoryTheory CategoryTheory.Limits
/-- a universal diagram, a cancellable arrow and a comparison diagram -/
abbrev JBPullbackConeCancellation0 : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ X : C, Σ Y : C, Σ Z : C, Σ f : X ⟶ Z, Σ g : Y ⟶ Z, Σ W : C, Σ i : Z ⟶ W, PLift (Mono i) × (Σ s : PullbackCone f g, IsLimit s) × PullbackCone (f ≫ i) (g ≫ i)
noncomputable abbrev JBPullbackConeCancellation0Property (x : JBPullbackConeCancellation0) : Prop := by
  rcases x with ⟨C,c,X,Y,Z,f,g,W,i,⟨a⟩,⟨s,h⟩,t⟩
  exact (PullbackCone.isLimitOfCompMono f g i s h).lift t ≫ s.fst = t.fst
/-- a universal diagram, a cancellable arrow and a comparison diagram -/
abbrev JBPullbackConeCancellation1 : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ X : C, Σ Y : C, Σ Z : C, Σ f : X ⟶ Z, Σ g : Y ⟶ Z, Σ W : C, Σ i : Z ⟶ W, PLift (Mono i) × (Σ s : PullbackCone (f ≫ i) (g ≫ i), IsLimit s) × PullbackCone f g
noncomputable abbrev JBPullbackConeCancellation1Property (x : JBPullbackConeCancellation1) : Prop := by
  rcases x with ⟨C,c,X,Y,Z,f,g,W,i,⟨a⟩,⟨s,h⟩,t⟩
  exact (PullbackCone.isLimitOfFactors (f ≫ i) (g ≫ i) i f g rfl rfl s h).lift t ≫ s.fst = t.fst
end JBPullbackConeCancellationsModels
section JBPushoutCoconeCancellationsModels
open CategoryTheory CategoryTheory.Limits
/-- a universal diagram, a cancellable arrow and a comparison diagram -/
abbrev JBPushoutCoconeCancellation0 : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ X : C, Σ Y : C, Σ Z : C, Σ f : X ⟶ Y, Σ g : X ⟶ Z, Σ W : C, Σ i : W ⟶ X, PLift (Epi i) × (Σ s : PushoutCocone f g, IsColimit s) × PushoutCocone (i ≫ f) (i ≫ g)
noncomputable abbrev JBPushoutCoconeCancellation0Property (x : JBPushoutCoconeCancellation0) : Prop := by
  rcases x with ⟨C,c,X,Y,Z,f,g,W,i,⟨a⟩,⟨s,h⟩,t⟩
  exact s.inl ≫ (PushoutCocone.isColimitOfEpiComp f g i s h).desc t = t.inl
/-- a universal diagram, a cancellable arrow and a comparison diagram -/
abbrev JBPushoutCoconeCancellation1 : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ X : C, Σ Y : C, Σ Z : C, Σ f : X ⟶ Y, Σ g : X ⟶ Z, Σ W : C, Σ i : W ⟶ X, PLift (Epi i) × (Σ s : PushoutCocone (i ≫ f) (i ≫ g), IsColimit s) × PushoutCocone f g
noncomputable abbrev JBPushoutCoconeCancellation1Property (x : JBPushoutCoconeCancellation1) : Prop := by
  rcases x with ⟨C,c,X,Y,Z,f,g,W,i,⟨a⟩,⟨s,h⟩,t⟩
  exact s.inl ≫ (PushoutCocone.isColimitOfFactors (i ≫ f) (i ≫ g) i f g rfl rfl s h).desc t = t.inl
end JBPushoutCoconeCancellationsModels
section JBPullbackConePastingLawsModels
open CategoryTheory CategoryTheory.Limits
/-- a pair of adjacent squares with a universal rectangle -/
abbrev JBPullbackConeHorizPasting : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ X : C, Σ Y : C, Σ Z : C, Σ f : X ⟶ Z, Σ g : Y ⟶ Z, Σ t : PullbackCone f g, Σ W : C, Σ u : W ⟶ X, Σ s : PullbackCone u t.fst, IsLimit t × IsLimit (t.pasteHoriz s rfl)
noncomputable abbrev JBPullbackConeHorizPastingProperty (x : JBPullbackConeHorizPasting) : Prop := by
  rcases x with ⟨C,c,X,Y,Z,f,g,t,W,u,s,h,x⟩
  exact (pasteHorizIsPullbackEquiv s rfl h) x = leftSquareIsPullback s rfl h x
/-- a pair of adjacent squares with a universal rectangle -/
abbrev JBPullbackConeVertPasting : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ X : C, Σ Y : C, Σ Z : C, Σ f : X ⟶ Z, Σ g : Y ⟶ Z, Σ t : PullbackCone f g, Σ W : C, Σ u : W ⟶ Y, Σ s : PullbackCone t.snd u, IsLimit t × IsLimit (t.pasteVert s rfl)
noncomputable abbrev JBPullbackConeVertPastingProperty (x : JBPullbackConeVertPasting) : Prop := by
  rcases x with ⟨C,c,X,Y,Z,f,g,t,W,u,s,h,x⟩
  exact (pasteVertIsPullbackEquiv s rfl h) x = topSquareIsPullback s rfl h x
/-- two vertically composable squares -/
abbrev JBPullbackConeFlipPaste : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ X : C, Σ Y : C, Σ Z : C, Σ f : X ⟶ Z, Σ g : Y ⟶ Z, Σ t : PullbackCone f g, Σ W : C, Σ u : W ⟶ Y, PullbackCone t.snd u
noncomputable abbrev JBPullbackConeFlipPasteProperty (x : JBPullbackConeFlipPaste) : Prop := by
  rcases x with ⟨C,c,X,Y,Z,f,g,t,W,u,s⟩
  exact let e := t.pasteVertFlip s rfl; e.hom ≫ e.inv = 𝟙 _
end JBPullbackConePastingLawsModels
section JBPushoutCoconePastingLawsModels
open CategoryTheory CategoryTheory.Limits
/-- a pair of adjacent squares with a universal rectangle -/
abbrev JBPushoutCoconeHorizPasting : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ X : C, Σ Y : C, Σ Z : C, Σ f : X ⟶ Y, Σ g : X ⟶ Z, Σ t : PushoutCocone f g, Σ W : C, Σ u : Z ⟶ W, Σ s : PushoutCocone t.inr u, IsColimit t × IsColimit (t.pasteHoriz s rfl)
noncomputable abbrev JBPushoutCoconeHorizPastingProperty (x : JBPushoutCoconeHorizPasting) : Prop := by
  rcases x with ⟨C,c,X,Y,Z,f,g,t,W,u,s,h,x⟩
  exact (pasteHorizIsPushoutEquiv s rfl h) x = rightSquareIsPushout s rfl h x
/-- a pair of adjacent squares with a universal rectangle -/
abbrev JBPushoutCoconeVertPasting : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ X : C, Σ Y : C, Σ Z : C, Σ f : X ⟶ Y, Σ g : X ⟶ Z, Σ t : PushoutCocone f g, Σ W : C, Σ u : Y ⟶ W, Σ s : PushoutCocone u t.inl, IsColimit t × IsColimit (t.pasteVert s rfl)
noncomputable abbrev JBPushoutCoconeVertPastingProperty (x : JBPushoutCoconeVertPasting) : Prop := by
  rcases x with ⟨C,c,X,Y,Z,f,g,t,W,u,s,h,x⟩
  exact (pasteVertIsPushoutEquiv s rfl h) x = botSquareIsPushout s rfl h x
/-- two vertically composable squares -/
abbrev JBPushoutCoconeFlipPaste : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ X : C, Σ Y : C, Σ Z : C, Σ f : X ⟶ Y, Σ g : X ⟶ Z, Σ t : PushoutCocone f g, Σ W : C, Σ u : Y ⟶ W, PushoutCocone u t.inl
noncomputable abbrev JBPushoutCoconeFlipPasteProperty (x : JBPushoutCoconeFlipPaste) : Prop := by
  rcases x with ⟨C,c,X,Y,Z,f,g,t,W,u,s⟩
  exact let e := t.pasteVertFlip s rfl; e.hom ≫ e.inv = 𝟙 _
end JBPushoutCoconePastingLawsModels
section JBCategoricalCospanIsomorphismsModels
open CategoryTheory CategoryTheory.Limits
/-- an isomorphism of transformations between cospans of endofunctors -/
abbrev JBCategoricalCospanleft : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ F : C ⥤ C, Σ G : C ⥤ C, Σ H : C ⥤ C, Σ K : C ⥤ C, Σ s : CatCospanTransform F G H K, Σ t : CatCospanTransform F G H K, s ≅ t
noncomputable abbrev JBCategoricalCospanleftProperty (x : JBCategoricalCospanleft) : Prop := by
  rcases x with ⟨C,c,F,G,H,K,s,t,x⟩
  exact let e := CatCospanTransform.leftIso x; e.hom ≫ e.inv = 𝟙 _
/-- an isomorphism of transformations between cospans of endofunctors -/
abbrev JBCategoricalCospanright : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ F : C ⥤ C, Σ G : C ⥤ C, Σ H : C ⥤ C, Σ K : C ⥤ C, Σ s : CatCospanTransform F G H K, Σ t : CatCospanTransform F G H K, s ≅ t
noncomputable abbrev JBCategoricalCospanrightProperty (x : JBCategoricalCospanright) : Prop := by
  rcases x with ⟨C,c,F,G,H,K,s,t,x⟩
  exact let e := CatCospanTransform.rightIso x; e.hom ≫ e.inv = 𝟙 _
/-- an isomorphism of transformations between cospans of endofunctors -/
abbrev JBCategoricalCospanbase : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ F : C ⥤ C, Σ G : C ⥤ C, Σ H : C ⥤ C, Σ K : C ⥤ C, Σ s : CatCospanTransform F G H K, Σ t : CatCospanTransform F G H K, s ≅ t
noncomputable abbrev JBCategoricalCospanbaseProperty (x : JBCategoricalCospanbase) : Prop := by
  rcases x with ⟨C,c,F,G,H,K,s,t,x⟩
  exact let e := CatCospanTransform.baseIso x; e.hom ≫ e.inv = 𝟙 _
/-- two endofunctors -/
abbrev JBCategoricalCospanSquare : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; (C ⥤ C) × (C ⥤ C)
noncomputable abbrev JBCategoricalCospanSquareProperty (x : JBCategoricalCospanSquare) : Prop := by
  rcases x with ⟨C,c,F,G⟩
  exact let e := CategoricalPullback.CatCommSqOver.e F G C; e.hom ≫ e.inv = 𝟙 _
end JBCategoricalCospanIsomorphismsModels
section JBPullbackArrowTransportModels
open CategoryTheory CategoryTheory.Limits Opposite
/-- an arrow isomorphism and two compatible pullback diagrams -/
abbrev JBPullbackArrowTransport0 : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ F : Cᵒᵖ ⥤ C ⥤ C, Σ a : Arrow C, Σ b : Arrow C, Σ d : Arrow C, (a ≅ b) × F.PullbackObjObj a.hom d.hom × F.PullbackObjObj b.hom d.hom
noncomputable abbrev JBPullbackArrowTransport0Property (x : JBPullbackArrowTransport0) : Prop := by
  rcases x with ⟨C,c,F,a,b,d,e,x,y⟩
  exact let e := Functor.PullbackObjObj.π_iso_of_iso_left x y e; e.hom ≫ e.inv = 𝟙 _
/-- an arrow isomorphism and two compatible pullback diagrams -/
abbrev JBPullbackArrowTransport1 : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ F : Cᵒᵖ ⥤ C ⥤ C, Σ a : Arrow C, Σ b : Arrow C, Σ d : Arrow C, (a ≅ b) × F.PullbackObjObj d.hom a.hom × F.PullbackObjObj d.hom b.hom
noncomputable abbrev JBPullbackArrowTransport1Property (x : JBPullbackArrowTransport1) : Prop := by
  rcases x with ⟨C,c,F,a,b,d,e,x,y⟩
  exact let e := Functor.PullbackObjObj.π_iso_of_iso_right x y e; e.hom ≫ e.inv = 𝟙 _
end JBPullbackArrowTransportModels
section JBPushoutArrowTransportModels
open CategoryTheory CategoryTheory.Limits Opposite
/-- an arrow isomorphism and two compatible pushout diagrams -/
abbrev JBPushoutArrowTransport0 : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ F : C ⥤ C ⥤ C, Σ a : Arrow C, Σ b : Arrow C, Σ d : Arrow C, (a ≅ b) × F.PushoutObjObj a.hom d.hom × F.PushoutObjObj b.hom d.hom
noncomputable abbrev JBPushoutArrowTransport0Property (x : JBPushoutArrowTransport0) : Prop := by
  rcases x with ⟨C,c,F,a,b,d,e,x,y⟩
  exact let e := Functor.PushoutObjObj.ι_iso_of_iso_left x y e; e.hom ≫ e.inv = 𝟙 _
/-- an arrow isomorphism and two compatible pushout diagrams -/
abbrev JBPushoutArrowTransport1 : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ F : C ⥤ C ⥤ C, Σ a : Arrow C, Σ b : Arrow C, Σ d : Arrow C, (a ≅ b) × F.PushoutObjObj d.hom a.hom × F.PushoutObjObj d.hom b.hom
noncomputable abbrev JBPushoutArrowTransport1Property (x : JBPushoutArrowTransport1) : Prop := by
  rcases x with ⟨C,c,F,a,b,d,e,x,y⟩
  exact let e := Functor.PushoutObjObj.ι_iso_of_iso_right x y e; e.hom ≫ e.inv = 𝟙 _
end JBPushoutArrowTransportModels
section JBLeibnizAdjunctionTransfersModels
open CategoryTheory CategoryTheory.Limits Opposite
/-- a parametrized adjunction with a morphism from a Leibniz pushout -/
abbrev JBLeibnizAdjunction : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ h : PLift (HasPullbacks C), letI := h.down; Σ k : PLift (HasPushouts C), letI := k.down; Σ F : C ⥤ C ⥤ C, Σ G : Cᵒᵖ ⥤ C ⥤ C, Σ _a : ParametrizedAdjunction F G, Σ X : Arrow C, Σ Y : Arrow C, Σ Z : Arrow C, ((F.leibnizPushout.obj X).obj Y ⟶ Z)
noncomputable abbrev JBLeibnizAdjunctionProperty (x : JBLeibnizAdjunction) : Prop := by
  rcases x with ⟨C,c,⟨h⟩,⟨k⟩,F,G,a,X,Y,Z,x⟩
  exact let e := ((Functor.leibnizAdjunction F G a).adj X).homEquiv Y Z; e.symm (e x) = x
end JBLeibnizAdjunctionTransfersModels
section JBBinaryFanFrameChangesModels
open CategoryTheory CategoryTheory.Limits
/-- a binary fan -/
abbrev JBBinaryFanRebuild : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ X : C, Σ Y : C, BinaryFan X Y
noncomputable abbrev JBBinaryFanRebuildProperty (x : JBBinaryFanRebuild) : Prop := by
  rcases x with ⟨C,c,X,Y,x⟩
  exact let e := isoBinaryFanMk x; e.hom ≫ e.inv = 𝟙 _
/-- a binary fan -/
abbrev JBBinaryFanReturn : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ X : C, Σ Y : C, BinaryFan X Y
noncomputable abbrev JBBinaryFanReturnProperty (x : JBBinaryFanReturn) : Prop := by
  rcases x with ⟨C,c,X,Y,x⟩
  exact (BinaryCofan.unop (BinaryFan.op x)).fst = x.fst
/-- a universal binary fan, a comparison diagram and an automorphism -/
abbrev JBBinaryFanChangeLeft : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ X : C, Σ Y : C, Σ t : BinaryFan X Y, IsLimit t × BinaryFan X Y × (X ≅ X)
noncomputable abbrev JBBinaryFanChangeLeftProperty (x : JBBinaryFanChangeLeft) : Prop := by
  rcases x with ⟨C,c,X,Y,t,h,s,e⟩
  exact (BinaryFan.isLimitCompLeftIso t e.hom h).lift s ≫ t.snd = s.snd
/-- a universal binary fan, a comparison diagram and an automorphism -/
abbrev JBBinaryFanChangeRight : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ X : C, Σ Y : C, Σ t : BinaryFan X Y, IsLimit t × BinaryFan X Y × (Y ≅ Y)
noncomputable abbrev JBBinaryFanChangeRightProperty (x : JBBinaryFanChangeRight) : Prop := by
  rcases x with ⟨C,c,X,Y,t,h,s,e⟩
  exact (BinaryFan.isLimitCompRightIso t e.hom h).lift s ≫ t.fst = s.fst
end JBBinaryFanFrameChangesModels
section JBBinaryCofanFrameChangesModels
open CategoryTheory CategoryTheory.Limits
/-- a binary cofan -/
abbrev JBBinaryCofanRebuild : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ X : C, Σ Y : C, BinaryCofan X Y
noncomputable abbrev JBBinaryCofanRebuildProperty (x : JBBinaryCofanRebuild) : Prop := by
  rcases x with ⟨C,c,X,Y,x⟩
  exact let e := isoBinaryCofanMk x; e.hom ≫ e.inv = 𝟙 _
/-- a binary cofan -/
abbrev JBBinaryCofanReturn : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ X : C, Σ Y : C, BinaryCofan X Y
noncomputable abbrev JBBinaryCofanReturnProperty (x : JBBinaryCofanReturn) : Prop := by
  rcases x with ⟨C,c,X,Y,x⟩
  exact (BinaryFan.unop (BinaryCofan.op x)).inl = x.inl
/-- a universal binary cofan, a comparison diagram and an automorphism -/
abbrev JBBinaryCofanChangeLeft : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ X : C, Σ Y : C, Σ t : BinaryCofan X Y, IsColimit t × BinaryCofan X Y × (X ≅ X)
noncomputable abbrev JBBinaryCofanChangeLeftProperty (x : JBBinaryCofanChangeLeft) : Prop := by
  rcases x with ⟨C,c,X,Y,t,h,s,e⟩
  exact (t.inr) ≫ (BinaryCofan.isColimitCompLeftIso t e.hom h).desc s = s.inr
/-- a universal binary cofan, a comparison diagram and an automorphism -/
abbrev JBBinaryCofanChangeRight : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ X : C, Σ Y : C, Σ t : BinaryCofan X Y, IsColimit t × BinaryCofan X Y × (Y ≅ Y)
noncomputable abbrev JBBinaryCofanChangeRightProperty (x : JBBinaryCofanChangeRight) : Prop := by
  rcases x with ⟨C,c,X,Y,t,h,s,e⟩
  exact (t.inl) ≫ (BinaryCofan.isColimitCompRightIso t e.hom h).desc s = s.inl
end JBBinaryCofanFrameChangesModels
section JBBinaryFanUniversalArrowsModels
open CategoryTheory CategoryTheory.Limits
/-- a universal binary fan and a comparison diagram -/
abbrev JBBinaryFanUniversal0 : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ X : C, Σ Y : C, Σ t : BinaryFan X Y, IsLimit t × BinaryFan X Y
noncomputable abbrev JBBinaryFanUniversal0Property (x : JBBinaryFanUniversal0) : Prop := by
  rcases x with ⟨C,c,X,Y,t,h,s⟩
  exact (BinaryFan.IsLimit.mk t (BinaryFan.IsLimit.lift h) (BinaryFan.IsLimit.lift_fst h) (BinaryFan.IsLimit.lift_snd h) (fun f g _ p q => BinaryFan.IsLimit.hom_ext h (p.trans (BinaryFan.IsLimit.lift_fst h f g).symm) (q.trans (BinaryFan.IsLimit.lift_snd h f g).symm))).lift s = h.lift s
/-- a universal binary fan and a comparison diagram -/
abbrev JBBinaryFanUniversal1 : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ X : C, Σ Y : C, Σ t : BinaryFan X Y, IsLimit t × BinaryFan X Y
noncomputable abbrev JBBinaryFanUniversal1Property (x : JBBinaryFanUniversal1) : Prop := by
  rcases x with ⟨C,c,X,Y,t,h,s⟩
  exact (BinaryFan.isLimitMk (fst := t.fst) (snd := t.snd) h.lift (fun x => h.fac x ⟨WalkingPair.left⟩) (fun x => h.fac x ⟨WalkingPair.right⟩) (fun x _ p q => BinaryFan.IsLimit.hom_ext h (p.trans (h.fac x ⟨WalkingPair.left⟩).symm) (q.trans (h.fac x ⟨WalkingPair.right⟩).symm))).lift s = h.lift s
end JBBinaryFanUniversalArrowsModels
section JBBinaryCofanUniversalArrowsModels
open CategoryTheory CategoryTheory.Limits
/-- a universal binary cofan and a comparison diagram -/
abbrev JBBinaryCofanUniversal0 : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ X : C, Σ Y : C, Σ t : BinaryCofan X Y, IsColimit t × BinaryCofan X Y
noncomputable abbrev JBBinaryCofanUniversal0Property (x : JBBinaryCofanUniversal0) : Prop := by
  rcases x with ⟨C,c,X,Y,t,h,s⟩
  exact (BinaryCofan.IsColimit.mk t (BinaryCofan.IsColimit.desc h) (BinaryCofan.IsColimit.inl_desc h) (BinaryCofan.IsColimit.inr_desc h) (fun f g _ p q => BinaryCofan.IsColimit.hom_ext h (p.trans (BinaryCofan.IsColimit.inl_desc h f g).symm) (q.trans (BinaryCofan.IsColimit.inr_desc h f g).symm))).desc s = h.desc s
/-- a universal binary cofan and a comparison diagram -/
abbrev JBBinaryCofanUniversal1 : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ X : C, Σ Y : C, Σ t : BinaryCofan X Y, IsColimit t × BinaryCofan X Y
noncomputable abbrev JBBinaryCofanUniversal1Property (x : JBBinaryCofanUniversal1) : Prop := by
  rcases x with ⟨C,c,X,Y,t,h,s⟩
  exact (BinaryCofan.isColimitMk (inl := t.inl) (inr := t.inr) h.desc (fun x => h.fac x ⟨WalkingPair.left⟩) (fun x => h.fac x ⟨WalkingPair.right⟩) (fun x _ p q => BinaryCofan.IsColimit.hom_ext h (p.trans (h.fac x ⟨WalkingPair.left⟩).symm) (q.trans (h.fac x ⟨WalkingPair.right⟩).symm))).desc s = h.desc s
end JBBinaryCofanUniversalArrowsModels
section JBBinaryFanAssociatorInversesModels
open CategoryTheory CategoryTheory.Limits
/-- four product cones for three objects and their two parenthesizations -/
abbrev JBBinaryFanTriple : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ X : C, Σ Y : C, Σ Z : C, Σ a : BinaryFan X Y, Σ b : BinaryFan Y Z, Σ s : BinaryFan a.pt Z, Σ t : BinaryFan X b.pt, IsLimit a × IsLimit b × IsLimit s × IsLimit t
noncomputable abbrev JBBinaryFanTripleProperty (x : JBBinaryFanTriple) : Prop := by
  rcases x with ⟨C,c,X,Y,Z,a,b,s,t,p,q,r,u⟩
  exact let e := BinaryFan.associator p q r u; e.hom ≫ e.inv = 𝟙 _
/-- two binary fans with an isomorphism preserving both projections -/
abbrev JBBinaryFanApexIso : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ X : C, Σ Y : C, Σ s : BinaryFan X Y, Σ t : BinaryFan X Y, Σ e : s.pt ≅ t.pt, PLift (s.fst = e.hom ≫ t.fst ∧ s.snd = e.hom ≫ t.snd)
noncomputable abbrev JBBinaryFanApexIsoProperty (x : JBBinaryFanApexIso) : Prop := by
  rcases x with ⟨C,c,X,Y,s,t,e,⟨h⟩⟩
  exact let e := BinaryFan.ext (c := s) (c' := t) e h.1 h.2; e.hom ≫ e.inv = 𝟙 _
end JBBinaryFanAssociatorInversesModels
section JBFanIndexComparisonsModels
open CategoryTheory CategoryTheory.Limits
/-- a universal fan and a permutation of the index type -/
abbrev JBFanReindex : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ I : Type, Σ F : I → C, Σ t : Fan F, (I ≃ I) × IsLimit t
noncomputable abbrev JBFanReindexProperty (x : JBFanReindex) : Prop := by
  rcases x with ⟨C,c,I,F,t,e,x⟩
  exact let e := Fan.isLimitEquivOfEquiv e t; e.symm (e x) = x
/-- a fan whose image under a functor is universal -/
abbrev JBFanMapCone : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ I : Type, Σ F : I → C, Σ t : Fan F, Σ G : C ⥤ C, IsLimit (G.mapCone t)
noncomputable abbrev JBFanMapConeProperty (x : JBFanMapCone) : Prop := by
  rcases x with ⟨C,c,I,F,t,G,x⟩
  exact let e := Fan.isLimitMapConeEquiv G F t; e.symm (e x) = x
/-- a universal fan and a comparison diagram -/
abbrev JBFanBuild : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ I : Type, Σ F : I → C, Σ t : Fan F, IsLimit t × Fan F
noncomputable abbrev JBFanBuildProperty (x : JBFanBuild) : Prop := by
  rcases x with ⟨C,c,I,F,t,h,s⟩
  exact (Fan.IsLimit.mk t h.lift (fun u i => h.fac u ⟨i⟩) (fun u a ha => h.uniq u a (fun i => ha i.as))).lift s = h.lift s
end JBFanIndexComparisonsModels
section JBCofanIndexComparisonsModels
open CategoryTheory CategoryTheory.Limits
/-- a universal cofan and a permutation of the index type -/
abbrev JBCofanReindex : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ I : Type, Σ F : I → C, Σ t : Cofan F, (I ≃ I) × IsColimit t
noncomputable abbrev JBCofanReindexProperty (x : JBCofanReindex) : Prop := by
  rcases x with ⟨C,c,I,F,t,e,x⟩
  exact let e := Cofan.isColimitEquivOfEquiv e t; e.symm (e x) = x
/-- a cofan whose image under a functor is universal -/
abbrev JBCofanMapCone : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ I : Type, Σ F : I → C, Σ t : Cofan F, Σ G : C ⥤ C, IsColimit (G.mapCocone t)
noncomputable abbrev JBCofanMapConeProperty (x : JBCofanMapCone) : Prop := by
  rcases x with ⟨C,c,I,F,t,G,x⟩
  exact let e := Cofan.isColimitMapCoconeEquiv G F t; e.symm (e x) = x
/-- a universal cofan and a comparison diagram -/
abbrev JBCofanBuild : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ I : Type, Σ F : I → C, Σ t : Cofan F, IsColimit t × Cofan F
noncomputable abbrev JBCofanBuildProperty (x : JBCofanBuild) : Prop := by
  rcases x with ⟨C,c,I,F,t,h,s⟩
  exact (Cofan.IsColimit.mk t h.desc (fun u i => h.fac u ⟨i⟩) (fun u a ha => h.uniq u a (fun i => ha i.as))).desc s = h.desc s
end JBCofanIndexComparisonsModels
section JBFanApexComparisonsModels
open CategoryTheory CategoryTheory.Limits
/-- an isomorphism of apexes respecting every leg -/
abbrev JBFanApex0 : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ I : Type, Σ F : I → C, Σ s : Fan F, Σ t : Fan F, Σ e : s.pt ≅ t.pt, PLift (∀ i, s.proj i = e.hom ≫ t.proj i)
noncomputable abbrev JBFanApex0Property (x : JBFanApex0) : Prop := by
  rcases x with ⟨C,c,I,F,s,t,e,⟨h⟩⟩
  exact let e := Fan.ext (c₁ := s) (c₂ := t) e h; e.hom ≫ e.inv = 𝟙 _
/-- an isomorphism of apexes respecting every leg -/
abbrev JBFanApex1 : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ I : Type, Σ F : I → C, Σ s : Fan F, Σ t : Fan F, Σ e : s.pt ≅ t.pt, PLift (∀ i, e.inv ≫ s.proj i = t.proj i)
noncomputable abbrev JBFanApex1Property (x : JBFanApex1) : Prop := by
  rcases x with ⟨C,c,I,F,s,t,e,⟨h⟩⟩
  exact let e := Fan.extInv (c₁ := s) (c₂ := t) e h; e.hom ≫ e.inv = 𝟙 _
end JBFanApexComparisonsModels
section JBCofanApexComparisonsModels
open CategoryTheory CategoryTheory.Limits
/-- an isomorphism of apexes respecting every leg -/
abbrev JBCofanApex0 : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ I : Type, Σ F : I → C, Σ s : Cofan F, Σ t : Cofan F, Σ e : s.pt ≅ t.pt, PLift (∀ i, s.inj i ≫ e.hom = t.inj i)
noncomputable abbrev JBCofanApex0Property (x : JBCofanApex0) : Prop := by
  rcases x with ⟨C,c,I,F,s,t,e,⟨h⟩⟩
  exact let e := Cofan.ext (c₁ := s) (c₂ := t) e h; e.hom ≫ e.inv = 𝟙 _
/-- an isomorphism of apexes respecting every leg -/
abbrev JBCofanApex1 : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ I : Type, Σ F : I → C, Σ s : Cofan F, Σ t : Cofan F, Σ e : s.pt ≅ t.pt, PLift (∀ i, s.inj i = t.inj i ≫ e.inv)
noncomputable abbrev JBCofanApex1Property (x : JBCofanApex1) : Prop := by
  rcases x with ⟨C,c,I,F,s,t,e,⟨h⟩⟩
  exact let e := Cofan.extInv (c₁ := s) (c₂ := t) e h; e.hom ≫ e.inv = 𝟙 _
end JBCofanApexComparisonsModels
section JBFanProductFactorizationsModels
open CategoryTheory CategoryTheory.Limits
/-- a fan with invertible comparison, a second fan and an index -/
abbrev JBFanRecognition : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ I : Type, Σ F : I → C, Σ p : PLift (HasProduct F), letI := p.down; Σ s : Fan F, PLift (IsIso (Pi.lift s.proj)) × Fan F × I
noncomputable abbrev JBFanRecognitionProperty (x : JBFanRecognition) : Prop := by
  rcases x with ⟨C,c,I,F,⟨p⟩,s,⟨a⟩,t,i⟩
  exact (Fan.isLimitOfIsIsoPiLift s).lift t ≫ s.proj i = t.proj i
/-- a family of universal fans, a universal fan over their vertices and a comparison diagram -/
abbrev JBFanFubini : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ I : Type, Σ J : Type, Σ X : I → J → C, Σ s : (∀ i, Fan (X i)), Σ t : Fan (fun i => (s i).pt), (∀ i, IsLimit (s i)) × IsLimit t × Fan (fun p : I × J => X p.1 p.2) × I × J
noncomputable abbrev JBFanFubiniProperty (x : JBFanFubini) : Prop := by
  rcases x with ⟨C,c,I,J,X,s,t,h,k,u,i,j⟩
  exact (Fan.IsLimit.prod s h t k).lift u ≫ t.proj i ≫ (s i).proj j = u.proj (i,j)
end JBFanProductFactorizationsModels
section JBCofanProductFactorizationsModels
open CategoryTheory CategoryTheory.Limits
/-- a cofan with invertible comparison, a second cofan and an index -/
abbrev JBCofanRecognition : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ I : Type, Σ F : I → C, Σ p : PLift (HasCoproduct F), letI := p.down; Σ s : Cofan F, PLift (IsIso (Sigma.desc s.inj)) × Cofan F × I
noncomputable abbrev JBCofanRecognitionProperty (x : JBCofanRecognition) : Prop := by
  rcases x with ⟨C,c,I,F,⟨p⟩,s,⟨a⟩,t,i⟩
  exact s.inj i ≫ (Cofan.isColimitOfIsIsoSigmaDesc s).desc t = t.inj i
/-- a family of universal cofans, a universal cofan over their vertices and a comparison diagram -/
abbrev JBCofanFubini : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ I : Type, Σ J : Type, Σ X : I → J → C, Σ s : (∀ i, Cofan (X i)), Σ t : Cofan (fun i => (s i).pt), (∀ i, IsColimit (s i)) × IsColimit t × Cofan (fun p : I × J => X p.1 p.2) × I × J
noncomputable abbrev JBCofanFubiniProperty (x : JBCofanFubini) : Prop := by
  rcases x with ⟨C,c,I,J,X,s,t,h,k,u,i,j⟩
  exact ((s i).inj j ≫ t.inj i) ≫ (Cofan.IsColimit.prod s h t k).desc u = u.inj (i,j)
end JBCofanProductFactorizationsModels
section JBDependentCoproductFactorsModels
open CategoryTheory CategoryTheory.Limits
/-- a coproduct whose summands are coproducts, a comparison cofan and an index -/
abbrev JBDependentCofan : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ I : Type, Σ F : I → C, Σ t : Cofan F, Σ J : I → Type, Σ Y : (i : I) → J i → C, Σ q : (i : I) → (j : J i) → Y i j ⟶ F i, IsColimit t × (∀ i, IsColimit (Cofan.mk (F i) (q i))) × Cofan (fun p : Σ i, J i => Y p.1 p.2) × (Σ i, J i)
noncomputable abbrev JBDependentCofanProperty (x : JBDependentCofan) : Prop := by
  rcases x with ⟨C,c,I,F,t,J,Y,q,h,k,u,⟨i,j⟩⟩
  exact (q i j ≫ t.inj i) ≫ (Cofan.isColimitTrans t h q k).desc u = u.inj ⟨i,j⟩
end JBDependentCoproductFactorsModels
section JBTridentPresentationsModels
open CategoryTheory CategoryTheory.Limits
/-- a cone on a parallel family -/
abbrev JBTridentPoint : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ J : Type, Σ F : WalkingParallelFamily J ⥤ C, Cone F
noncomputable abbrev JBTridentPointProperty (x : JBTridentPoint) : Prop := by
  rcases x with ⟨C,c,J,F,x⟩
  exact (Cone.ofTrident (F := F) (Trident.ofCone x)).pt = x.pt
/-- a trident on a nonempty family -/
abbrev JBTridentArrow : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ X : C, Σ Y : C, Σ J : Type, Σ n : PLift (Nonempty J), letI := n.down; Σ f : J → (X ⟶ Y), Trident f
noncomputable abbrev JBTridentArrowProperty (x : JBTridentArrow) : Prop := by
  rcases x with ⟨C,c,X,Y,J,⟨n⟩,f,t⟩
  exact (Trident.ofι t.ι (fun x y => Trident.condition x y t)).ι = t.ι
/-- a nonempty parallel family admitting a wide equalizer -/
abbrev JBTridentChosen : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ X : C, Σ Y : C, Σ J : Type, Σ n : PLift (Nonempty J), letI := n.down; Σ f : J → (X ⟶ Y), PLift (HasWideEqualizer f)
noncomputable abbrev JBTridentChosenProperty (x : JBTridentChosen) : Prop := by
  rcases x with ⟨C,c,X,Y,J,⟨n⟩,f,⟨h⟩⟩
  exact (wideEqualizer.trident f).ι = wideEqualizer.ι f
end JBTridentPresentationsModels
section JBCotridentPresentationsModels
open CategoryTheory CategoryTheory.Limits
/-- a cocone on a parallel family -/
abbrev JBCotridentPoint : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ J : Type, Σ F : WalkingParallelFamily J ⥤ C, Cocone F
noncomputable abbrev JBCotridentPointProperty (x : JBCotridentPoint) : Prop := by
  rcases x with ⟨C,c,J,F,x⟩
  exact (Cocone.ofCotrident (F := F) (Cotrident.ofCocone x)).pt = x.pt
/-- a cotrident on a nonempty family -/
abbrev JBCotridentArrow : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ X : C, Σ Y : C, Σ J : Type, Σ n : PLift (Nonempty J), letI := n.down; Σ f : J → (X ⟶ Y), Cotrident f
noncomputable abbrev JBCotridentArrowProperty (x : JBCotridentArrow) : Prop := by
  rcases x with ⟨C,c,X,Y,J,⟨n⟩,f,t⟩
  exact (Cotrident.ofπ t.π (fun x y => Cotrident.condition x y t)).π = t.π
/-- a nonempty parallel family admitting a wide coequalizer -/
abbrev JBCotridentChosen : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ X : C, Σ Y : C, Σ J : Type, Σ n : PLift (Nonempty J), letI := n.down; Σ f : J → (X ⟶ Y), PLift (HasWideCoequalizer f)
noncomputable abbrev JBCotridentChosenProperty (x : JBCotridentChosen) : Prop := by
  rcases x with ⟨C,c,X,Y,J,⟨n⟩,f,⟨h⟩⟩
  exact (wideCoequalizer.cotrident f).π = wideCoequalizer.π f
end JBCotridentPresentationsModels
section JBTridentMapComparisonsModels
open CategoryTheory CategoryTheory.Limits
/-- an isomorphism respecting the distinguished arrow -/
abbrev JBTridentApexIso : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ X : C, Σ Y : C, Σ J : Type, Σ n : PLift (Nonempty J), letI := n.down; Σ f : J → (X ⟶ Y), Σ s : Trident f, Σ t : Trident f, Σ e : s.pt ≅ t.pt, PLift (e.hom ≫ t.ι = s.ι)
noncomputable abbrev JBTridentApexIsoProperty (x : JBTridentApexIso) : Prop := by
  rcases x with ⟨C,c,X,Y,J,⟨n⟩,f,s,t,e,⟨h⟩⟩
  exact let e := Trident.ext (s := s) (t := t) e h; e.hom ≫ e.inv = 𝟙 _
/-- a morphism respecting the distinguished arrow -/
abbrev JBTridentApexMap : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ X : C, Σ Y : C, Σ J : Type, Σ n : PLift (Nonempty J), letI := n.down; Σ f : J → (X ⟶ Y), Σ s : Trident f, Σ t : Trident f, Σ e : s.pt ⟶ t.pt, PLift (e ≫ t.ι = s.ι)
noncomputable abbrev JBTridentApexMapProperty (x : JBTridentApexMap) : Prop := by
  rcases x with ⟨C,c,X,Y,J,⟨n⟩,f,s,t,e,⟨h⟩⟩
  exact (Trident.mkHom (s := s) (t := t) e h).hom = e
/-- a comparison arrow at a wide equalizer -/
abbrev JBTridentUniversalHom : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ X : C, Σ Y : C, Σ J : Type, Σ n : PLift (Nonempty J), letI := n.down; Σ f : J → (X ⟶ Y), Σ t : Trident f, Σ Z : C, IsLimit t × (Z ⟶ t.pt)
noncomputable abbrev JBTridentUniversalHomProperty (x : JBTridentUniversalHom) : Prop := by
  rcases x with ⟨C,c,X,Y,J,⟨n⟩,f,t,Z,h,x⟩
  exact let e := Trident.IsLimit.homIso h Z; e.symm (e x) = x
end JBTridentMapComparisonsModels
section JBCotridentMapComparisonsModels
open CategoryTheory CategoryTheory.Limits
/-- an isomorphism respecting the distinguished arrow -/
abbrev JBCotridentApexIso : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ X : C, Σ Y : C, Σ J : Type, Σ n : PLift (Nonempty J), letI := n.down; Σ f : J → (X ⟶ Y), Σ s : Cotrident f, Σ t : Cotrident f, Σ e : s.pt ≅ t.pt, PLift (s.π ≫ e.hom = t.π)
noncomputable abbrev JBCotridentApexIsoProperty (x : JBCotridentApexIso) : Prop := by
  rcases x with ⟨C,c,X,Y,J,⟨n⟩,f,s,t,e,⟨h⟩⟩
  exact let e := Cotrident.ext (s := s) (t := t) e h; e.hom ≫ e.inv = 𝟙 _
/-- a morphism respecting the distinguished arrow -/
abbrev JBCotridentApexMap : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ X : C, Σ Y : C, Σ J : Type, Σ n : PLift (Nonempty J), letI := n.down; Σ f : J → (X ⟶ Y), Σ s : Cotrident f, Σ t : Cotrident f, Σ e : s.pt ⟶ t.pt, PLift (s.π ≫ e = t.π)
noncomputable abbrev JBCotridentApexMapProperty (x : JBCotridentApexMap) : Prop := by
  rcases x with ⟨C,c,X,Y,J,⟨n⟩,f,s,t,e,⟨h⟩⟩
  exact (Cotrident.mkHom (s := s) (t := t) e h).hom = e
/-- a comparison arrow at a wide coequalizer -/
abbrev JBCotridentUniversalHom : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ X : C, Σ Y : C, Σ J : Type, Σ n : PLift (Nonempty J), letI := n.down; Σ f : J → (X ⟶ Y), Σ t : Cotrident f, Σ Z : C, IsColimit t × (t.pt ⟶ Z)
noncomputable abbrev JBCotridentUniversalHomProperty (x : JBCotridentUniversalHom) : Prop := by
  rcases x with ⟨C,c,X,Y,J,⟨n⟩,f,t,Z,h,x⟩
  exact let e := Cotrident.IsColimit.homIso h Z; e.symm (e x) = x
end JBCotridentMapComparisonsModels
section JBParallelFamilyUniversalMapsModels
open CategoryTheory CategoryTheory.Limits
/-- a wide equalizer and a comparison diagram -/
abbrev JBTridentBuild0 : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ X : C, Σ Y : C, Σ J : Type, Σ n : PLift (Nonempty J), letI := n.down; Σ f : J → (X ⟶ Y), Σ t : Trident f, IsLimit t × Trident f
noncomputable abbrev JBTridentBuild0Property (x : JBTridentBuild0) : Prop := by
  rcases x with ⟨C,c,X,Y,J,⟨n⟩,f,t,h,s⟩
  exact (Trident.IsLimit.mk t h.lift (fun u => h.fac u WalkingParallelFamily.zero) h.uniq).lift s = h.lift s
/-- a wide equalizer and a comparison diagram -/
abbrev JBTridentBuild1 : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ X : C, Σ Y : C, Σ J : Type, Σ n : PLift (Nonempty J), letI := n.down; Σ f : J → (X ⟶ Y), Σ t : Trident f, IsLimit t × Trident f
noncomputable abbrev JBTridentBuild1Property (x : JBTridentBuild1) : Prop := by
  rcases x with ⟨C,c,X,Y,J,⟨n⟩,f,t,h,s⟩
  exact (Trident.IsLimit.mk' t (fun u => ⟨h.lift u, h.fac u WalkingParallelFamily.zero, fun {m} p => Trident.IsLimit.hom_ext h (p.trans (h.fac u WalkingParallelFamily.zero).symm)⟩)).lift s = h.lift s
/-- a wide coequalizer and a comparison diagram -/
abbrev JBCotridentBuild0 : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ X : C, Σ Y : C, Σ J : Type, Σ n : PLift (Nonempty J), letI := n.down; Σ f : J → (X ⟶ Y), Σ t : Cotrident f, IsColimit t × Cotrident f
noncomputable abbrev JBCotridentBuild0Property (x : JBCotridentBuild0) : Prop := by
  rcases x with ⟨C,c,X,Y,J,⟨n⟩,f,t,h,s⟩
  exact (Cotrident.IsColimit.mk t h.desc (fun u => h.fac u WalkingParallelFamily.one) h.uniq).desc s = h.desc s
/-- a wide coequalizer and a comparison diagram -/
abbrev JBCotridentBuild1 : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ X : C, Σ Y : C, Σ J : Type, Σ n : PLift (Nonempty J), letI := n.down; Σ f : J → (X ⟶ Y), Σ t : Cotrident f, IsColimit t × Cotrident f
noncomputable abbrev JBCotridentBuild1Property (x : JBCotridentBuild1) : Prop := by
  rcases x with ⟨C,c,X,Y,J,⟨n⟩,f,t,h,s⟩
  exact (Cotrident.IsColimit.mk' t (fun u => ⟨h.desc u, h.fac u WalkingParallelFamily.one, fun {m} p => Cotrident.IsColimit.hom_ext h (p.trans (h.fac u WalkingParallelFamily.one).symm)⟩)).desc s = h.desc s
end JBParallelFamilyUniversalMapsModels
section JBEqualizerSplitMapsModels
open CategoryTheory CategoryTheory.Limits
/-- an equalizer with a candidate retraction -/
abbrev JBEqualizerSplit : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ X : C, Σ Y : C, Σ f : X ⟶ Y, Σ r : Y ⟶ X, Σ h : PLift (f ≫ r ≫ f = f), IsLimit (Fork.ofι f (h.down.trans (Category.comp_id _).symm : f ≫ r ≫ f = f ≫ 𝟙 Y))
noncomputable abbrev JBEqualizerSplitProperty (x : JBEqualizerSplit) : Prop := by
  rcases x with ⟨C,c,X,Y,f,r,⟨h⟩,s⟩
  exact f ≫ (splitMonoOfEqualizer C h s).retraction = 𝟙 X
/-- a coequalizer with a candidate section -/
abbrev JBCoequalizerSplit : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ X : C, Σ Y : C, Σ f : X ⟶ Y, Σ r : Y ⟶ X, Σ h : PLift (f ≫ r ≫ f = f), IsColimit (Cofork.ofπ f ((Category.assoc _ _ _).trans (h.down.trans (Category.id_comp f).symm) : (f ≫ r) ≫ f = 𝟙 X ≫ f))
noncomputable abbrev JBCoequalizerSplitProperty (x : JBCoequalizerSplit) : Prop := by
  rcases x with ⟨C,c,X,Y,f,r,⟨h⟩,s⟩
  exact (splitEpiOfCoequalizer C h s).section_ ≫ f = 𝟙 Y
/-- an idempotent and an equalizer with the identity -/
abbrev JBIdempotentSplit : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ X : C, Σ f : X ⟶ X, Σ s : Fork (𝟙 X) f, PLift (f ≫ f = f) × IsLimit s
noncomputable abbrev JBIdempotentSplitProperty (x : JBIdempotentSplit) : Prop := by
  rcases x with ⟨C,c,X,f,s,⟨h⟩,t⟩
  exact s.ι ≫ (splitMonoOfIdempotentOfIsLimitFork C h t).retraction = 𝟙 s.pt
/-- a fork and a pullback cone for precomposition -/
abbrev JBPrecompFork : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ X : C, Σ Y : C, Σ Z : C, Σ f : X ⟶ Y, Σ g : X ⟶ Y, Σ h : Z ⟶ X, Σ s : Fork f g, PullbackCone s.ι h
noncomputable abbrev JBPrecompForkProperty (x : JBPrecompFork) : Prop := by
  rcases x with ⟨C,c,X,Y,Z,f,g,h,s,t⟩
  exact (precompFork h s t).ι = t.snd
end JBEqualizerSplitMapsModels
section JBPullbackConeOppositeEquivalencesModels
open CategoryTheory CategoryTheory.Limits Opposite
/-- a pullback diagram in a small category -/
abbrev JBPullbackConeDouble0 : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ X : C, Σ Y : C, Σ Z : C, Σ f : X ⟶ Z, Σ g : Y ⟶ Z, PullbackCone f g
noncomputable abbrev JBPullbackConeDouble0Property (x : JBPullbackConeDouble0) : Prop := by
  rcases x with ⟨C,c,X,Y,Z,f,g,x⟩
  exact let e := PullbackCone.opUnopIso x; e.hom ≫ e.inv = 𝟙 _
/-- a universal pullback diagram -/
abbrev JBPullbackConeOpposite0 : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ X : C, Σ Y : C, Σ Z : C, Σ f : X ⟶ Z, Σ g : Y ⟶ Z, Σ s : PullbackCone f g, IsLimit s
noncomputable abbrev JBPullbackConeOpposite0Property (x : JBPullbackConeOpposite0) : Prop := by
  rcases x with ⟨C,c,X,Y,Z,f,g,s,x⟩
  exact let e := PullbackCone.isLimitEquivIsColimitOp s; e.symm (e x) = x
/-- a pullback diagram in a small category -/
abbrev JBPullbackConeDouble1 : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ X : Cᵒᵖ, Σ Y : Cᵒᵖ, Σ Z : Cᵒᵖ, Σ f : X ⟶ Z, Σ g : Y ⟶ Z, PullbackCone f g
noncomputable abbrev JBPullbackConeDouble1Property (x : JBPullbackConeDouble1) : Prop := by
  rcases x with ⟨C,c,X,Y,Z,f,g,x⟩
  exact let e := PullbackCone.unopOpIso x; e.hom ≫ e.inv = 𝟙 _
/-- a universal pullback diagram -/
abbrev JBPullbackConeOpposite1 : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ X : Cᵒᵖ, Σ Y : Cᵒᵖ, Σ Z : Cᵒᵖ, Σ f : X ⟶ Z, Σ g : Y ⟶ Z, Σ s : PullbackCone f g, IsLimit s
noncomputable abbrev JBPullbackConeOpposite1Property (x : JBPullbackConeOpposite1) : Prop := by
  rcases x with ⟨C,c,X,Y,Z,f,g,s,x⟩
  exact let e := PullbackCone.isLimitEquivIsColimitUnop s; e.symm (e x) = x
end JBPullbackConeOppositeEquivalencesModels
section JBPushoutCoconeOppositeEquivalencesModels
open CategoryTheory CategoryTheory.Limits Opposite
/-- a pushout diagram in a small category -/
abbrev JBPushoutCoconeDouble0 : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ X : C, Σ Y : C, Σ Z : C, Σ f : X ⟶ Y, Σ g : X ⟶ Z, PushoutCocone f g
noncomputable abbrev JBPushoutCoconeDouble0Property (x : JBPushoutCoconeDouble0) : Prop := by
  rcases x with ⟨C,c,X,Y,Z,f,g,x⟩
  exact let e := PushoutCocone.opUnopIso x; e.hom ≫ e.inv = 𝟙 _
/-- a universal pushout diagram -/
abbrev JBPushoutCoconeOpposite0 : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ X : C, Σ Y : C, Σ Z : C, Σ f : X ⟶ Y, Σ g : X ⟶ Z, Σ s : PushoutCocone f g, IsColimit s
noncomputable abbrev JBPushoutCoconeOpposite0Property (x : JBPushoutCoconeOpposite0) : Prop := by
  rcases x with ⟨C,c,X,Y,Z,f,g,s,x⟩
  exact let e := PushoutCocone.isColimitEquivIsLimitOp s; e.symm (e x) = x
/-- a pushout diagram in a small category -/
abbrev JBPushoutCoconeDouble1 : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ X : Cᵒᵖ, Σ Y : Cᵒᵖ, Σ Z : Cᵒᵖ, Σ f : X ⟶ Y, Σ g : X ⟶ Z, PushoutCocone f g
noncomputable abbrev JBPushoutCoconeDouble1Property (x : JBPushoutCoconeDouble1) : Prop := by
  rcases x with ⟨C,c,X,Y,Z,f,g,x⟩
  exact let e := PushoutCocone.unopOpIso x; e.hom ≫ e.inv = 𝟙 _
/-- a universal pushout diagram -/
abbrev JBPushoutCoconeOpposite1 : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ X : Cᵒᵖ, Σ Y : Cᵒᵖ, Σ Z : Cᵒᵖ, Σ f : X ⟶ Y, Σ g : X ⟶ Z, Σ s : PushoutCocone f g, IsColimit s
noncomputable abbrev JBPushoutCoconeOpposite1Property (x : JBPushoutCoconeOpposite1) : Prop := by
  rcases x with ⟨C,c,X,Y,Z,f,g,s,x⟩
  exact let e := PushoutCocone.isColimitEquivIsLimitUnop s; e.symm (e x) = x
end JBPushoutCoconeOppositeEquivalencesModels
section JBSquareDualityComparisonsModels
open CategoryTheory CategoryTheory.Limits
/-- a commutative square -/
abbrev JBSquareDual0 : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ W : C, Σ X : C, Σ Y : C, Σ Z : C, Σ f : W ⟶ X, Σ g : W ⟶ Y, Σ h : X ⟶ Z, Σ k : Y ⟶ Z, PLift (CommSq f g h k)
noncomputable abbrev JBSquareDual0Property (x : JBSquareDual0) : Prop := by
  rcases x with ⟨C,c,W,X,Y,Z,f,g,h,k,⟨s⟩⟩
  exact let e := CommSq.coneOp s; e.hom ≫ e.inv = 𝟙 _
/-- a commutative square -/
abbrev JBSquareDual1 : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ W : C, Σ X : C, Σ Y : C, Σ Z : C, Σ f : W ⟶ X, Σ g : W ⟶ Y, Σ h : X ⟶ Z, Σ k : Y ⟶ Z, PLift (CommSq f g h k)
noncomputable abbrev JBSquareDual1Property (x : JBSquareDual1) : Prop := by
  rcases x with ⟨C,c,W,X,Y,Z,f,g,h,k,⟨s⟩⟩
  exact let e := CommSq.coconeOp s; e.hom ≫ e.inv = 𝟙 _
/-- a commutative square -/
abbrev JBSquareDual2 : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ W : C, Σ X : C, Σ Y : C, Σ Z : C, Σ f : W ⟶ X, Σ g : W ⟶ Y, Σ h : X ⟶ Z, Σ k : Y ⟶ Z, PLift (CommSq f g h k)
noncomputable abbrev JBSquareDual2Property (x : JBSquareDual2) : Prop := by
  rcases x with ⟨C,c,W,X,Y,Z,f,g,h,k,⟨s⟩⟩
  exact let e := CommSq.coneUnop s.op; e.hom ≫ e.inv = 𝟙 _
/-- a commutative square -/
abbrev JBSquareDual3 : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ W : C, Σ X : C, Σ Y : C, Σ Z : C, Σ f : W ⟶ X, Σ g : W ⟶ Y, Σ h : X ⟶ Z, Σ k : Y ⟶ Z, PLift (CommSq f g h k)
noncomputable abbrev JBSquareDual3Property (x : JBSquareDual3) : Prop := by
  rcases x with ⟨C,c,W,X,Y,Z,f,g,h,k,⟨s⟩⟩
  exact let e := CommSq.coconeUnop s.op; e.hom ≫ e.inv = 𝟙 _
end JBSquareDualityComparisonsModels
section JBImageUniversalArrowsModels
open CategoryTheory CategoryTheory.Limits
/-- two monomorphism factorizations of a morphism -/
abbrev JBImageComparison0 : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ X : C, Σ Y : C, Σ f : X ⟶ Y, StrongEpiMonoFactorisation f × MonoFactorisation f
noncomputable abbrev JBImageComparison0Property (x : JBImageComparison0) : Prop := by
  rcases x with ⟨C,c,X,Y,f,F,s⟩
  exact F.e ≫ (F.toMonoIsImage).lift s = s.e
/-- two monomorphism factorizations of a morphism -/
abbrev JBImageComparison1 : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ X : C, Σ Y : C, Σ f : X ⟶ Y, PLift (HasImage f) × MonoFactorisation f
noncomputable abbrev JBImageComparison1Property (x : JBImageComparison1) : Prop := by
  rcases x with ⟨C,c,X,Y,f,⟨h⟩,s⟩
  exact (Image.monoFactorisation f).e ≫ (Image.isImage f).lift s = s.e
/-- two monomorphism factorizations of a morphism -/
abbrev JBImageComparison2 : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ X : C, Σ Y : C, Σ f : X ⟶ Y, PLift (HasImage f) × MonoFactorisation f
noncomputable abbrev JBImageComparison2Property (x : JBImageComparison2) : Prop := by
  rcases x with ⟨C,c,X,Y,f,⟨h⟩,s⟩
  exact (Image.monoFactorisation f).e ≫ ((Image.imageFactorisation f).isImage).lift s = s.e
end JBImageUniversalArrowsModels
section JBImageFactorTransportModels
open CategoryTheory CategoryTheory.Limits
/-- an image factorization and an isomorphism of arrows -/
abbrev JBImageComparisonArrow : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ f : Arrow C, Σ g : Arrow C, ImageFactorisation f.hom × (f ≅ g)
noncomputable abbrev JBImageComparisonArrowProperty (x : JBImageComparisonArrow) : Prop := by
  rcases x with ⟨C,c,f,g,F,e⟩
  exact (F.ofArrowIso e.hom).isImage = IsImage.ofArrowIso F.isImage e.hom
/-- an image factorization and an isomorphism from its intermediate object -/
abbrev JBImageComparisonApex : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ X : C, Σ Y : C, Σ f : X ⟶ Y, Σ F : ImageFactorisation f, Σ T : C, F.F.I ≅ T
noncomputable abbrev JBImageComparisonApexProperty (x : JBImageComparisonApex) : Prop := by
  rcases x with ⟨C,c,X,Y,f,F,T,e⟩
  exact (F.ofIsoI e).isImage = IsImage.ofIsoI F.isImage e
/-- an image factorization with equal replacement arrows -/
abbrev JBImageComparisonCopy : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ X : C, Σ Y : C, Σ f : X ⟶ Y, Σ F : ImageFactorisation f, Σ m : F.F.I ⟶ Y, Σ e : X ⟶ F.F.I, PLift (m = F.F.m ∧ e = F.F.e)
noncomputable abbrev JBImageComparisonCopyProperty (x : JBImageComparisonCopy) : Prop := by
  rcases x with ⟨C,c,X,Y,f,F,m,e,⟨h⟩⟩
  exact (F.copy m e h.1 h.2).isImage = IsImage.copy F.isImage m e h.1 h.2
end JBImageFactorTransportModels
section JBImageSquareIdentityLawsModels
open CategoryTheory CategoryTheory.Limits
/-- an arrow in a category with strong epimorphism and monomorphism factorizations -/
abbrev JBImageSquareId : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ t : PLift (HasStrongEpiMonoFactorisations C), letI := t.down; Arrow C
noncomputable abbrev JBImageSquareIdProperty (x : JBImageSquareId) : Prop := by
  rcases x with ⟨C,c,⟨t⟩,f⟩
  exact (imageMapId f).map = 𝟙 (image f.hom)
/-- two composable squares of morphisms -/
abbrev JBImageSquareComp : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ t : PLift (HasStrongEpiMonoFactorisations C), letI := t.down; Σ f : Arrow C, Σ g : Arrow C, Σ h : Arrow C, (f ⟶ g) × (g ⟶ h)
noncomputable abbrev JBImageSquareCompProperty (x : JBImageSquareComp) : Prop := by
  rcases x with ⟨C,c,⟨t⟩,f,g,h,x,y⟩
  exact (imageMapComp x y).map = image.map x ≫ image.map y
/-- an arrow in a category with strong epimorphism and monomorphism factorizations -/
abbrev JBImageSquareFactor : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ t : PLift (HasStrongEpiMonoFactorisations C), letI := t.down; Arrow C
noncomputable abbrev JBImageSquareFactorProperty (x : JBImageSquareFactor) : Prop := by
  rcases x with ⟨C,c,⟨t⟩,f⟩
  exact let a := functorialEpiMonoFactorizationData C; a.i.app f ≫ a.p.app f = f.hom
end JBImageSquareIdentityLawsModels
section JBTransportedImageMapsModels
open CategoryTheory CategoryTheory.Limits
/-- a commutative square of arrows -/
abbrev JBImageSquareChosen : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ t : PLift (HasStrongEpiMonoFactorisations C), letI := t.down; Σ f : Arrow C, Σ g : Arrow C, f ⟶ g
noncomputable abbrev JBImageSquareChosenProperty (x : JBImageSquareChosen) : Prop := by
  rcases x with ⟨C,c,⟨t⟩,f,g,x⟩
  exact (HasImageMap.imageMap x).map ≫ image.ι g.hom = image.ι f.hom ≫ x.right
/-- a comparison from a monomorphism factorization to an image factorization -/
abbrev JBImageSquareTransport : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ t : PLift (HasStrongEpiMonoFactorisations C), letI := t.down; Σ f : Arrow C, Σ g : Arrow C, Σ x : f ⟶ g, Σ F : MonoFactorisation f.hom, Σ H : ImageFactorisation g.hom, Σ a : F.I ⟶ H.F.I, PLift (a ≫ H.F.m = F.m ≫ x.right)
noncomputable abbrev JBImageSquareTransportProperty (x : JBImageSquareTransport) : Prop := by
  rcases x with ⟨C,c,⟨t⟩,f,g,x,F,H,a,⟨h⟩⟩
  exact (ImageMap.transport x F H.isImage h).map ≫ image.ι g.hom = image.ι f.hom ≫ x.right
end JBTransportedImageMapsModels
section JBZeroTerminalComparisonsModels
open CategoryTheory CategoryTheory.Limits
/-- a zero object and a morphism to it -/
abbrev JBZeroTerminalArrow : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ X : C, Σ Y : C, PLift (IsZero X) × (Y ⟶ X)
noncomputable abbrev JBZeroTerminalArrowProperty (x : JBZeroTerminalArrow) : Prop := by
  rcases x with ⟨C,c,X,Y,⟨h⟩,x⟩
  exact x = h.isTerminal.from Y
/-- a zero object and a universal object -/
abbrev JBZeroTerminalIso : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ X : C, Σ Y : C, PLift (IsZero X) × IsTerminal Y
noncomputable abbrev JBZeroTerminalIsoProperty (x : JBZeroTerminalIso) : Prop := by
  rcases x with ⟨C,c,X,Y,⟨h⟩,x⟩
  exact let e := h.isoIsTerminal x; e.hom ≫ e.inv = 𝟙 _
/-- a universal object in a category with a zero object -/
abbrev JBChosenZeroTerminalIso : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : PLift (HasZeroObject C), letI := a.down; Σ X : C, IsTerminal X
noncomputable abbrev JBChosenZeroTerminalIsoProperty (x : JBChosenZeroTerminalIso) : Prop := by
  rcases x with ⟨C,c,⟨a⟩,X,x⟩
  exact let e := HasZeroObject.zeroIsoIsTerminal x; e.hom ≫ e.inv = 𝟙 _
/-- an arrow to the chosen zero object -/
abbrev JBChosenZeroTerminalArrow : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : PLift (HasZeroObject C), letI := a.down; Σ X : C, X ⟶ (HasZeroObject.zero (C := C)).choose
noncomputable abbrev JBChosenZeroTerminalArrowProperty (x : JBChosenZeroTerminalArrow) : Prop := by
  rcases x with ⟨C,c,⟨a⟩,X,x⟩
  exact x = (HasZeroObject.zeroIsTerminal (C := C)).from X
end JBZeroTerminalComparisonsModels
section JBZeroInitialComparisonsModels
open CategoryTheory CategoryTheory.Limits
/-- a zero object and a morphism from it -/
abbrev JBZeroInitialArrow : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ X : C, Σ Y : C, PLift (IsZero X) × (X ⟶ Y)
noncomputable abbrev JBZeroInitialArrowProperty (x : JBZeroInitialArrow) : Prop := by
  rcases x with ⟨C,c,X,Y,⟨h⟩,x⟩
  exact x = h.isInitial.to Y
/-- a zero object and a universal object -/
abbrev JBZeroInitialIso : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ X : C, Σ Y : C, PLift (IsZero X) × IsInitial Y
noncomputable abbrev JBZeroInitialIsoProperty (x : JBZeroInitialIso) : Prop := by
  rcases x with ⟨C,c,X,Y,⟨h⟩,x⟩
  exact let e := h.isoIsInitial x; e.hom ≫ e.inv = 𝟙 _
/-- a universal object in a category with a zero object -/
abbrev JBChosenZeroInitialIso : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : PLift (HasZeroObject C), letI := a.down; Σ X : C, IsInitial X
noncomputable abbrev JBChosenZeroInitialIsoProperty (x : JBChosenZeroInitialIso) : Prop := by
  rcases x with ⟨C,c,⟨a⟩,X,x⟩
  exact let e := HasZeroObject.zeroIsoIsInitial x; e.hom ≫ e.inv = 𝟙 _
/-- an arrow from the chosen zero object -/
abbrev JBChosenZeroInitialArrow : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : PLift (HasZeroObject C), letI := a.down; Σ X : C, (HasZeroObject.zero (C := C)).choose ⟶ X
noncomputable abbrev JBChosenZeroInitialArrowProperty (x : JBChosenZeroInitialArrow) : Prop := by
  rcases x with ⟨C,c,⟨a⟩,X,x⟩
  exact x = (HasZeroObject.zeroIsInitial (C := C)).to X
end JBZeroInitialComparisonsModels
section JBRegularMonoSquaresModels
open CategoryTheory CategoryTheory.Limits
/-- a universal fork -/
abbrev JBRegularMonoFork : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ X : C, Σ Y : C, Σ f : X ⟶ Y, Σ g : X ⟶ Y, Σ s : Fork f g, IsLimit s
noncomputable abbrev JBRegularMonoForkProperty (x : JBRegularMonoFork) : Prop := by
  rcases x with ⟨C,c,X,Y,f,g,s,h⟩
  exact let r := CategoryTheory.Fork.IsLimit.regularMono h; s.ι ≫ r.left = s.ι ≫ r.right
/-- a universal square with one regular arrow -/
abbrev JBRegularMonoBaseChange0 : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ P : C, Σ Q : C, Σ R : C, Σ S : C, Σ f : P ⟶ Q, Σ g : P ⟶ R, Σ h : Q ⟶ S, Σ k : R ⟶ S, Σ e : PLift (f ≫ h = g ≫ k), RegularMono k × IsLimit (PullbackCone.mk _ _ e.down)
noncomputable abbrev JBRegularMonoBaseChange0Property (x : JBRegularMonoBaseChange0) : Prop := by
  rcases x with ⟨C,c,P,Q,R,S,f,g,h,k,⟨e⟩,r,s⟩
  exact let w := regularOfIsPullbackFstOfRegular r e s; f ≫ w.left = f ≫ w.right
/-- a universal square with one regular arrow -/
abbrev JBRegularMonoBaseChange1 : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ P : C, Σ Q : C, Σ R : C, Σ S : C, Σ f : P ⟶ Q, Σ g : P ⟶ R, Σ h : Q ⟶ S, Σ k : R ⟶ S, Σ e : PLift (f ≫ h = g ≫ k), RegularMono h × IsLimit (PullbackCone.mk _ _ e.down)
noncomputable abbrev JBRegularMonoBaseChange1Property (x : JBRegularMonoBaseChange1) : Prop := by
  rcases x with ⟨C,c,P,Q,R,S,f,g,h,k,⟨e⟩,r,s⟩
  exact let w := regularOfIsPullbackSndOfRegular r e s; g ≫ w.left = g ≫ w.right
end JBRegularMonoSquaresModels
section JBRegularEpiSquaresModels
open CategoryTheory CategoryTheory.Limits
/-- a universal cofork -/
abbrev JBRegularEpiFork : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ X : C, Σ Y : C, Σ f : X ⟶ Y, Σ g : X ⟶ Y, Σ s : Cofork f g, IsColimit s
noncomputable abbrev JBRegularEpiForkProperty (x : JBRegularEpiFork) : Prop := by
  rcases x with ⟨C,c,X,Y,f,g,s,h⟩
  exact let r := CategoryTheory.Cofork.IsColimit.regularEpi h; r.left ≫ s.π = r.right ≫ s.π
/-- a universal square with one regular arrow -/
abbrev JBRegularEpiBaseChange0 : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ P : C, Σ Q : C, Σ R : C, Σ S : C, Σ f : P ⟶ Q, Σ g : P ⟶ R, Σ h : Q ⟶ S, Σ k : R ⟶ S, Σ e : PLift (f ≫ h = g ≫ k), RegularEpi f × IsColimit (PushoutCocone.mk _ _ e.down)
noncomputable abbrev JBRegularEpiBaseChange0Property (x : JBRegularEpiBaseChange0) : Prop := by
  rcases x with ⟨C,c,P,Q,R,S,f,g,h,k,⟨e⟩,r,s⟩
  exact let w := regularOfIsPushoutFstOfRegular r e s; w.left ≫ k = w.right ≫ k
/-- a universal square with one regular arrow -/
abbrev JBRegularEpiBaseChange1 : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ P : C, Σ Q : C, Σ R : C, Σ S : C, Σ f : P ⟶ Q, Σ g : P ⟶ R, Σ h : Q ⟶ S, Σ k : R ⟶ S, Σ e : PLift (f ≫ h = g ≫ k), RegularEpi g × IsColimit (PushoutCocone.mk _ _ e.down)
noncomputable abbrev JBRegularEpiBaseChange1Property (x : JBRegularEpiBaseChange1) : Prop := by
  rcases x with ⟨C,c,P,Q,R,S,f,g,h,k,⟨e⟩,r,s⟩
  exact let w := regularOfIsPushoutSndOfRegular r e s; w.left ≫ h = w.right ≫ h
end JBRegularEpiSquaresModels
section JBEffectiveEpimorphismCoforksModels
open CategoryTheory CategoryTheory.Limits
/-- a morphism that coequalizes its kernel pair universally -/
abbrev JBKernelPairRegular : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ X : C, Σ Y : C, Σ f : X ⟶ Y, Σ h : PLift (HasPullback f f), letI := h.down; IsColimit (Cofork.ofπ f pullback.condition)
noncomputable abbrev JBKernelPairRegularProperty (x : JBKernelPairRegular) : Prop := by
  rcases x with ⟨C,c,X,Y,f,⟨h⟩,s⟩
  exact let r := regularEpiOfKernelPair f s; r.left ≫ f = r.right ≫ f
/-- an effective epimorphism, its kernel pair and a comparison cofork -/
abbrev JBEffectiveKernel : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ X : C, Σ Y : C, Σ f : X ⟶ Y, Σ t : PullbackCone f f, PLift (EffectiveEpi f) × IsLimit t × Cofork t.fst t.snd
noncomputable abbrev JBEffectiveKernelProperty (x : JBEffectiveKernel) : Prop := by
  rcases x with ⟨C,c,X,Y,f,t,⟨a⟩,h,s⟩
  exact f ≫ (isColimitCoforkOfEffectiveEpi f t h).desc s = s.π
/-- an effective epimorphism structure, a kernel pair square and a comparison cofork -/
abbrev JBEffectiveKernelSquare : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ X : C, Σ Y : C, Σ f : X ⟶ Y, Σ Z : C, Σ u : Z ⟶ X, Σ v : Z ⟶ X, EffectiveEpiStruct f × PLift (IsPullback u v f f) × Cofork u v
noncomputable abbrev JBEffectiveKernelSquareProperty (x : JBEffectiveKernelSquare) : Prop := by
  rcases x with ⟨C,c,X,Y,f,Z,u,v,a,⟨h⟩,s⟩
  exact f ≫ (a.isColimitCoforkOfIsPullback h).desc s = s.π
end JBEffectiveEpimorphismCoforksModels
section JBMultiforkPresentationsModels
open CategoryTheory CategoryTheory.Limits
/-- a multifork -/
abbrev JBMultiforkReconstruction : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ J : MulticospanShape.{0,0}, Σ I : MulticospanIndex J C, Multifork I
noncomputable abbrev JBMultiforkReconstructionProperty (x : JBMultiforkReconstruction) : Prop := by
  rcases x with ⟨C,c,J,I,x⟩
  exact let e := Multifork.isoOfι x; e.hom ≫ e.inv = 𝟙 _
/-- an isomorphism respecting all distinguished legs -/
abbrev JBMultiforkApexIso : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ J : MulticospanShape.{0,0}, Σ I : MulticospanIndex J C, Σ t : Multifork I, Σ s : Multifork I, Σ e : t.pt ≅ s.pt, PLift (∀ i, e.hom ≫ s.ι i = t.ι i)
noncomputable abbrev JBMultiforkApexIsoProperty (x : JBMultiforkApexIso) : Prop := by
  rcases x with ⟨C,c,J,I,t,s,e,⟨h⟩⟩
  exact let e := Multifork.ext (t := t) (s := s) e h; e.hom ≫ e.inv = 𝟙 _
/-- a universal multifork and a comparison diagram -/
abbrev JBMultiforkBuild : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ J : MulticospanShape.{0,0}, Σ I : MulticospanIndex J C, Σ t : Multifork I, IsLimit t × Multifork I
noncomputable abbrev JBMultiforkBuildProperty (x : JBMultiforkBuild) : Prop := by
  rcases x with ⟨C,c,J,I,t,h,s⟩
  exact (Multifork.IsLimit.mk t h.lift (fun u i => h.fac u (WalkingMulticospan.left i)) (fun u _ p => Multifork.IsLimit.hom_ext h (fun i => (p i).trans (h.fac u (WalkingMulticospan.left i)).symm))).lift s = h.lift s
end JBMultiforkPresentationsModels
section JBMulticoforkPresentationsModels
open CategoryTheory CategoryTheory.Limits
/-- a multicofork -/
abbrev JBMulticoforkReconstruction : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ J : MultispanShape.{0,0}, Σ I : MultispanIndex J C, Multicofork I
noncomputable abbrev JBMulticoforkReconstructionProperty (x : JBMulticoforkReconstruction) : Prop := by
  rcases x with ⟨C,c,J,I,x⟩
  exact let e := Multicofork.isoOfπ x; e.hom ≫ e.inv = 𝟙 _
/-- an isomorphism respecting all distinguished legs -/
abbrev JBMulticoforkApexIso : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ J : MultispanShape.{0,0}, Σ I : MultispanIndex J C, Σ t : Multicofork I, Σ s : Multicofork I, Σ e : t.pt ≅ s.pt, PLift (∀ i, t.π i ≫ e.hom = s.π i)
noncomputable abbrev JBMulticoforkApexIsoProperty (x : JBMulticoforkApexIso) : Prop := by
  rcases x with ⟨C,c,J,I,t,s,e,⟨h⟩⟩
  exact let e := Multicofork.ext (K := t) (K' := s) e h; e.hom ≫ e.inv = 𝟙 _
/-- a universal multicofork and a comparison diagram -/
abbrev JBMulticoforkBuild : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ J : MultispanShape.{0,0}, Σ I : MultispanIndex J C, Σ t : Multicofork I, IsColimit t × Multicofork I
noncomputable abbrev JBMulticoforkBuildProperty (x : JBMulticoforkBuild) : Prop := by
  rcases x with ⟨C,c,J,I,t,h,s⟩
  exact (Multicofork.IsColimit.mk t h.desc (fun u i => h.fac u (WalkingMultispan.right i)) (fun u _ p => Multicofork.IsColimit.hom_ext h (fun i => (p i).trans (h.fac u (WalkingMultispan.right i)).symm))).desc s = h.desc s
end JBMulticoforkPresentationsModels
section JBMultiforkEquivalencesModels
open CategoryTheory CategoryTheory.Limits
/-- a fork and a multicospan shape with one index on each side -/
abbrev JBParallelMultifork : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ X : C, Σ Y : C, Σ J : MulticospanShape.{0,0}, Σ a : Unique J.L, letI := a; Σ b : Unique J.R, letI := b; Σ f : X ⟶ Y, Σ g : X ⟶ Y, Fork f g
noncomputable abbrev JBParallelMultiforkProperty (x : JBParallelMultifork) : Prop := by
  rcases x with ⟨C,c,X,Y,J,a,b,f,g,x⟩
  exact let e := (MulticospanIndex.multiforkOfParallelHomsEquivFork J f g).counitIso.app x; e.hom ≫ e.inv = 𝟙 _
/-- a limiting multifork and an isomorphic presentation -/
abbrev JBMultiforkVertex : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ J : MulticospanShape.{0,0}, Σ I : MulticospanIndex J C, Σ s : Multifork I, Σ t : Multifork I, Σ e : s.pt ≅ t.pt, PLift (∀ i, e.hom ≫ t.ι i = s.ι i) × IsLimit s
noncomputable abbrev JBMultiforkVertexProperty (x : JBMultiforkVertex) : Prop := by
  rcases x with ⟨C,c,J,I,s,t,e,⟨h⟩,x⟩
  exact let e := Multifork.isLimitEquivOfIsos s t e (fun _ => Iso.refl _) (fun _ => Iso.refl _) (by simp) (by simp) (by simpa using h); e.symm (e x) = x
end JBMultiforkEquivalencesModels
section JBMulticoforkPushoutLegsModels
open CategoryTheory CategoryTheory.Limits
/-- a two point multispan and a pushout cocone -/
abbrev JBMulticoforkPushoutLeg : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ J : MultispanShape.{0,0}, Σ a : Unique J.L, letI := a; Σ I : MultispanIndex J C, PLift (({J.fst default, J.snd default} : Set J.R) = Set.univ) × PLift (J.fst default ≠ J.snd default) × PushoutCocone (I.fst default) (I.snd default)
noncomputable abbrev JBMulticoforkPushoutLegProperty (x : JBMulticoforkPushoutLeg) : Prop := by
  rcases x with ⟨C,c,J,a,I,⟨h⟩,⟨k⟩,s⟩
  exact (Multicofork.IsColimit.isPushout.multicofork (I := I) h k s).π (J.fst default) = s.inl
end JBMulticoforkPushoutLegsModels
section JBOrderedMulticoforksModels
open CategoryTheory CategoryTheory.Limits
/-- a multicofork on ordered pairs of a symmetric diagram and an index -/
abbrev JBOrderedMulticofork : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ T : Type, Σ t : LinearOrder T, letI := t; Σ I : MultispanIndex (.prod T) C, I.SymmStruct × Multicofork I.toLinearOrder × T
noncomputable abbrev JBOrderedMulticoforkProperty (x : JBOrderedMulticofork) : Prop := by
  rcases x with ⟨C,c,T,t,I,h,s,i⟩
  exact (Multicofork.ofLinearOrder (I := I) s h).π i = s.π i
/-- a universal multicofork and a comparison over ordered pairs -/
abbrev JBOrderedMulticoforkLimit : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ T : Type, Σ t : LinearOrder T, letI := t; Σ I : MultispanIndex (.prod T) C, I.SymmStruct × (Σ s : Multicofork I, IsColimit s) × Multicofork I.toLinearOrder × T
noncomputable abbrev JBOrderedMulticoforkLimitProperty (x : JBOrderedMulticoforkLimit) : Prop := by
  rcases x with ⟨C,c,T,t,I,h,⟨s,u⟩,v,i⟩
  exact s.toLinearOrder.π i ≫ (Multicofork.isColimitToLinearOrder s u h).desc v = v.π i
end JBOrderedMulticoforksModels
section JBWidePullbackPresentationsModels
open CategoryTheory CategoryTheory.Limits
/-- an isomorphism preserving the base and the projections -/
abbrev JBWidePullbackIso : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ I : Type, Σ X : C, Σ Y : I → C, Σ f : ∀ i, Y i ⟶ X, Σ s : WidePullbackCone f, Σ t : WidePullbackCone f, Σ e : s.pt ≅ t.pt, PLift (e.hom ≫ t.base = s.base ∧ ∀ i, e.hom ≫ t.π i = s.π i)
noncomputable abbrev JBWidePullbackIsoProperty (x : JBWidePullbackIso) : Prop := by
  rcases x with ⟨C,c,I,X,Y,f,s,t,e,⟨h⟩⟩
  exact let e := WidePullbackCone.ext (s := s) (t := t) e h.1 h.2; e.hom ≫ e.inv = 𝟙 _
/-- a limiting cone and a permutation of the indices -/
abbrev JBWidePullbackIndex : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ I : Type, Σ X : C, Σ Y : I → C, Σ f : ∀ i, Y i ⟶ X, Σ s : WidePullbackCone f, (I ≃ I) × IsLimit s
noncomputable abbrev JBWidePullbackIndexProperty (x : JBWidePullbackIndex) : Prop := by
  rcases x with ⟨C,c,I,X,Y,f,s,e,x⟩
  exact let e := WidePullbackCone.reindexIsLimitEquiv s e; e (e.symm x) = x
/-- a limiting cone and another cone over the same diagram -/
abbrev JBWidePullbackMk : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ I : Type, Σ X : C, Σ Y : I → C, Σ f : ∀ i, Y i ⟶ X, Σ s : WidePullbackCone f, IsLimit s × WidePullbackCone f
noncomputable abbrev JBWidePullbackMkProperty (x : JBWidePullbackMk) : Prop := by
  rcases x with ⟨C,c,I,X,Y,f,s,h,t⟩
  exact (WidePullbackCone.IsLimit.mk s h.lift (fun u => h.fac u none) (fun u i => h.fac u (some i)) (fun u _ a b => WidePullbackCone.IsLimit.hom_ext h (a.trans (h.fac u none).symm) (fun i => (b i).trans (h.fac u (some i)).symm))).lift t = h.lift t
end JBWidePullbackPresentationsModels
section JBWideDiagramUniverseChangesModels
open CategoryTheory CategoryTheory.Limits
/-- an object of a lifted wide pullback shape -/
abbrev JBWidePullbackULift : Type _ := Σ J : Type, WidePullbackShape (ULift.{0} J)
noncomputable abbrev JBWidePullbackULiftProperty (x : JBWidePullbackULift) : Prop := by
  rcases x with ⟨J,x⟩
  exact let e := (WidePullbackShape.uliftEquivalence (J := J)).counitIso.app x; e.hom ≫ e.inv = 𝟙 _
/-- an object of a lifted wide pushout shape -/
abbrev JBWidePushoutULift : Type _ := Σ J : Type, WidePushoutShape (ULift.{0} J)
noncomputable abbrev JBWidePushoutULiftProperty (x : JBWidePushoutULift) : Prop := by
  rcases x with ⟨J,x⟩
  exact let e := (WidePushoutShape.uliftEquivalence (J := J)).counitIso.app x; e.hom ≫ e.inv = 𝟙 _
end JBWideDiagramUniverseChangesModels
section JBDisjointBinarySummandsModels
open CategoryTheory CategoryTheory.Limits
/-- a binary coproduct with disjoint summands and a pullback -/
abbrev JBDisjointBinary : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ X : C, Σ Y : C, Σ d : PLift (BinaryCoproductDisjoint X Y), letI := d.down; Σ k : PLift (HasBinaryCoproduct X Y), letI := k.down; PLift (HasPullback (coprod.inl : X ⟶ X ⨿ Y) coprod.inr)
noncomputable abbrev JBDisjointBinaryProperty (x : JBDisjointBinary) : Prop := by
  rcases x with ⟨C,c,X,Y,⟨d⟩,⟨k⟩,⟨l⟩⟩
  exact let h := IsInitial.ofBinaryCoproductDisjoint (X := X) (Y := Y); h.to _ = 𝟙 _
/-- a disjoint binary coproduct cocone with a pullback -/
abbrev JBDisjointBinaryColimit : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ X : C, Σ Y : C, Σ d : PLift (BinaryCoproductDisjoint X Y), letI := d.down; Σ Z : C, Σ f : X ⟶ Z, Σ g : Y ⟶ Z, PLift (HasPullback f g) × IsColimit (BinaryCofan.mk f g)
noncomputable abbrev JBDisjointBinaryColimitProperty (x : JBDisjointBinaryColimit) : Prop := by
  rcases x with ⟨C,c,X,Y,⟨d⟩,Z,f,g,⟨l⟩,h⟩
  exact let h := IsInitial.ofBinaryCoproductDisjointOfIsColimit h; h.to _ = 𝟙 _
/-- a pullback cone over the disjoint coproduct inclusions -/
abbrev JBDisjointBinaryLimit : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ X : C, Σ Y : C, Σ d : PLift (BinaryCoproductDisjoint X Y), letI := d.down; Σ k : PLift (HasBinaryCoproduct X Y), letI := k.down; Σ s : PullbackCone (coprod.inl : X ⟶ X ⨿ Y) coprod.inr, IsLimit s
noncomputable abbrev JBDisjointBinaryLimitProperty (x : JBDisjointBinaryLimit) : Prop := by
  rcases x with ⟨C,c,X,Y,⟨d⟩,⟨k⟩,s,h⟩
  exact let h := IsInitial.ofBinaryCoproductDisjointOfIsLimit s h; h.to _ = 𝟙 _
/-- a disjoint binary coproduct cocone and a limiting intersection cone -/
abbrev JBDisjointBinaryBoth : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ X : C, Σ Y : C, Σ d : PLift (BinaryCoproductDisjoint X Y), letI := d.down; Σ t : BinaryCofan X Y, Σ s : PullbackCone t.inl t.inr, IsColimit t × IsLimit s
noncomputable abbrev JBDisjointBinaryBothProperty (x : JBDisjointBinaryBoth) : Prop := by
  rcases x with ⟨C,c,X,Y,⟨d⟩,t,s,h,k⟩
  exact let h := IsInitial.ofBinaryCoproductDisjointOfIsColimitOfIsLimit h k; h.to _ = 𝟙 _
end JBDisjointBinarySummandsModels
section JBDisjointIndexedSummandsModels
open CategoryTheory CategoryTheory.Limits
/-- two distinct indices in a disjoint coproduct admitting the pullback -/
abbrev JBDisjointIndexed : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ I : Type, Σ F : I → C, Σ d : PLift (CoproductDisjoint F), letI := d.down; Σ i : I, Σ j : I, Σ _a : PLift (i ≠ j), Σ k : PLift (HasCoproduct F), letI := k.down; PLift (HasPullback (Sigma.ι F i) (Sigma.ι F j))
noncomputable abbrev JBDisjointIndexedProperty (x : JBDisjointIndexed) : Prop := by
  rcases x with ⟨C,c,I,F,⟨d⟩,i,j,⟨a⟩,⟨k⟩,⟨l⟩⟩
  exact let h := IsInitial.ofCoproductDisjoint (X := F) a; h.to _ = 𝟙 _
/-- a limiting intersection cone over distinct summands -/
abbrev JBDisjointIndexedLimit : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ I : Type, Σ F : I → C, Σ d : PLift (CoproductDisjoint F), letI := d.down; Σ i : I, Σ j : I, Σ _a : PLift (i ≠ j), Σ k : PLift (HasCoproduct F), letI := k.down; Σ s : PullbackCone (Sigma.ι F i) (Sigma.ι F j), IsLimit s
noncomputable abbrev JBDisjointIndexedLimitProperty (x : JBDisjointIndexedLimit) : Prop := by
  rcases x with ⟨C,c,I,F,⟨d⟩,i,j,⟨a⟩,⟨k⟩,s,h⟩
  exact let h := IsInitial.ofCoproductDisjointOfIsLimit (X := F) a h; h.to _ = 𝟙 _
/-- a disjoint coproduct cocone and two distinct indices -/
abbrev JBDisjointIndexedColimit : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ I : Type, Σ F : I → C, Σ d : PLift (CoproductDisjoint F), letI := d.down; Σ i : I, Σ j : I, Σ _a : PLift (i ≠ j), Σ Z : C, Σ q : (∀ x, F x ⟶ Z), PLift (HasPullback (q i) (q j)) × IsColimit (Cofan.mk Z q)
noncomputable abbrev JBDisjointIndexedColimitProperty (x : JBDisjointIndexedColimit) : Prop := by
  rcases x with ⟨C,c,I,F,⟨d⟩,i,j,⟨a⟩,Z,q,⟨l⟩,h⟩
  exact let h := IsInitial.ofCoproductDisjointOfIsColimit a h; h.to _ = 𝟙 _
end JBDisjointIndexedSummandsModels
section JBDisjointCoproductSquaresModels
open CategoryTheory CategoryTheory.Limits
/-- a disjoint coproduct cocone and a limiting intersection cone -/
abbrev JBDisjointIndexedBoth : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ I : Type, Σ F : I → C, Σ d : PLift (CoproductDisjoint F), letI := d.down; Σ i : I, Σ j : I, Σ _a : PLift (i ≠ j), Σ t : Cofan F, Σ s : PullbackCone (t.inj i) (t.inj j), IsColimit t × IsLimit s
noncomputable abbrev JBDisjointIndexedBothProperty (x : JBDisjointIndexedBoth) : Prop := by
  rcases x with ⟨C,c,I,F,⟨d⟩,i,j,⟨a⟩,t,s,h,k⟩
  exact let h := IsInitial.ofCoproductDisjointOfIsColimitOfIsLimit a h k; h.to _ = 𝟙 _
/-- a commutative square over distinct summands in a category with strict initial objects -/
abbrev JBDisjointIndexedSquare : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ I : Type, Σ F : I → C, Σ d : PLift (CoproductDisjoint F), letI := d.down; Σ i : I, Σ j : I, Σ _a : PLift (i ≠ j), Σ t : Cofan F, Σ Z : C, Σ x : Z ⟶ F i, Σ y : Z ⟶ F j, PLift (HasStrictInitialObjects C) × PLift (HasPullback (t.inj i) (t.inj j)) × IsColimit t × PLift (x ≫ t.inj i = y ≫ t.inj j)
noncomputable abbrev JBDisjointIndexedSquareProperty (x : JBDisjointIndexedSquare) : Prop := by
  rcases x with ⟨C,c,I,F,⟨d⟩,i,j,⟨a⟩,t,Z,x,y,⟨l⟩,⟨r⟩,h,⟨k⟩⟩
  exact let h := IsInitial.ofCoproductDisjointOfCommSq a h x y k; h.to _ = 𝟙 _
end JBDisjointCoproductSquaresModels
section
open CategoryTheory CategoryTheory.Limits CategoryTheory.ShortComplex
/-- Short complex symmetry. -/
noncomputable abbrev ShortIsoTransport (X : Type) [SmallCategory X] [Abelian X] : Type :=
  Σ S : ShortComplex X, S ≅ S
noncomputable abbrev ShortIsoTransportSource {X : Type} [SmallCategory X] [Abelian X] (x : ShortIsoTransport X) : X := x.1.homology
noncomputable abbrev ShortIsoTransportLeft {X : Type} [SmallCategory X] [Abelian X] (x : ShortIsoTransport X) : X := (LeftHomologyData.ofIso x.2 (LeftHomologyData.canonical x.1)).H
noncomputable abbrev ShortIsoTransportRight {X : Type} [SmallCategory X] [Abelian X] (x : ShortIsoTransport X) : X := (RightHomologyData.ofIso x.2 (RightHomologyData.canonical x.1)).H
noncomputable abbrev ShortIsoTransportPaired {X : Type} [SmallCategory X] [Abelian X] (x : ShortIsoTransport X) : X := (HomologyData.ofIso x.2 (HomologyData.canonical x.1)).left.H
end
section
open CategoryTheory CategoryTheory.Limits CategoryTheory.ShortComplex
/-- Split short complex. -/
noncomputable abbrev SplitShortComplexChoice (X : Type) [SmallCategory X] [Abelian X] : Type :=
  Σ S : ShortComplex X, S.Splitting
noncomputable abbrev SplitShortComplexLeft {X : Type} [SmallCategory X] [Abelian X] (x : SplitShortComplexChoice X) : X := (CategoryTheory.ShortComplex.Splitting.leftHomologyData x.2).H
noncomputable abbrev SplitShortComplexRight {X : Type} [SmallCategory X] [Abelian X] (x : SplitShortComplexChoice X) : X := (CategoryTheory.ShortComplex.Splitting.rightHomologyData x.2).H
noncomputable abbrev SplitShortComplexCycles {X : Type} [SmallCategory X] [Abelian X] (x : SplitShortComplexChoice X) : X := (CategoryTheory.ShortComplex.Splitting.leftHomologyData x.2).K
noncomputable abbrev SplitShortComplexFirst {X : Type} [SmallCategory X] [Abelian X] (x : SplitShortComplexChoice X) : X := x.1.X₁
noncomputable abbrev SplitShortComplexOpcycles {X : Type} [SmallCategory X] [Abelian X] (x : SplitShortComplexChoice X) : X := (CategoryTheory.ShortComplex.Splitting.rightHomologyData x.2).Q
noncomputable abbrev SplitShortComplexLast {X : Type} [SmallCategory X] [Abelian X] (x : SplitShortComplexChoice X) : X := x.1.X₃
end
section
open CategoryTheory CategoryTheory.Limits CategoryTheory.ShortComplex
/-- Two sided complex datum. -/
noncomputable abbrev TwoSidedComplexIndex (X : Type) [SmallCategory X] [Preadditive X] : Type :=
  CochainComplex X ℤ × ℕ
noncomputable abbrev TwoSidedPositiveDirect {X : Type} [SmallCategory X] [Preadditive X] (x : TwoSidedComplexIndex X) : X := x.1.X ((x.2 : ℤ))
noncomputable abbrev TwoSidedPositiveRestricted {X : Type} [SmallCategory X] [Preadditive X] (x : TwoSidedComplexIndex X) : X := ((ComplexShape.Embedding.restrictionFunctor ComplexShape.embeddingUpNat X).obj x.1).X x.2
noncomputable abbrev TwoSidedNegativeDirect {X : Type} [SmallCategory X] [Preadditive X] (x : TwoSidedComplexIndex X) : X := x.1.X (-(x.2 : ℤ))
noncomputable abbrev TwoSidedNegativeRestricted {X : Type} [SmallCategory X] [Preadditive X] (x : TwoSidedComplexIndex X) : X := ((ComplexShape.Embedding.restrictionFunctor ComplexShape.embeddingDownNat X).obj x.1).X x.2
end
section
open CategoryTheory CategoryTheory.Limits CategoryTheory.ShortComplex
/-- Homology restriction datum. -/
noncomputable abbrev HomologyRestrictionDatum (X : Type) [SmallCategory X] [Abelian X] : Type :=
  Σ e : {e : (ComplexShape.up ℕ).Embedding (ComplexShape.up ℤ) // e.IsRelIff}, CochainComplex X ℤ × {j : ℕ // (ComplexShape.up ℤ).prev (e.val.f j) = e.val.f ((ComplexShape.up ℕ).prev j) ∧ (ComplexShape.up ℤ).next (e.val.f j) = e.val.f ((ComplexShape.up ℕ).next j)}
noncomputable abbrev HomologyRestrictionSource {X : Type} [SmallCategory X] [Abelian X] (x : HomologyRestrictionDatum X) : ArrowsOf X := let e := x.1.val; let _ := x.1.property; let K := x.2.1; let j := x.2.2.val; ⟨_,_,(K.restriction e).homologyπ j ≫ (HomologicalComplex.restrictionHomologyIso K e _ j _ rfl rfl rfl rfl rfl x.2.2.property.1 x.2.2.property.2).hom⟩
noncomputable abbrev HomologyRestrictionTarget {X : Type} [SmallCategory X] [Abelian X] (x : HomologyRestrictionDatum X) : ArrowsOf X := let e := x.1.val; let _ := x.1.property; let K := x.2.1; let j := x.2.2.val; ⟨_,_,(HomologicalComplex.restrictionCyclesIso K e j _ rfl rfl rfl x.2.2.property.2).hom ≫ K.homologyπ (e.f j)⟩
noncomputable abbrev HomologyRestrictionInclusion {X : Type} [SmallCategory X] [Abelian X] (x : HomologyRestrictionDatum X) : ArrowsOf X := let e := x.1.val; let _ := x.1.property; let K := x.2.1; let j := x.2.2.val; ⟨_,_,(HomologicalComplex.restrictionHomologyIso K e _ j _ rfl rfl rfl rfl rfl x.2.2.property.1 x.2.2.property.2).hom ≫ K.homologyι (e.f j)⟩
noncomputable abbrev HomologyRestrictionOpcycles {X : Type} [SmallCategory X] [Abelian X] (x : HomologyRestrictionDatum X) : ArrowsOf X := let e := x.1.val; let _ := x.1.property; let K := x.2.1; let j := x.2.2.val; ⟨_,_,(K.restriction e).homologyι j ≫ (HomologicalComplex.restrictionOpcyclesIso K e _ j rfl rfl rfl x.2.2.property.1).hom⟩
end
section
open CategoryTheory CategoryTheory.Limits CategoryTheory.ShortComplex
/-- Homology extension datum. -/
noncomputable abbrev HomologyExtensionDatum (X : Type) [SmallCategory X] [Abelian X] : Type :=
  (ComplexShape.up ℕ).Embedding (ComplexShape.up ℤ) × CochainComplex X ℕ × ℕ
noncomputable abbrev HomologyExtensionSource {X : Type} [SmallCategory X] [Abelian X] (x : HomologyExtensionDatum X) : ArrowsOf X := let e := x.1; let K := x.2.1; let j := x.2.2; ⟨_,_,(K.extend e).homologyπ (e.f j) ≫ (HomologicalComplex.extendHomologyIso K e (j := j) rfl).hom⟩
noncomputable abbrev HomologyExtensionTarget {X : Type} [SmallCategory X] [Abelian X] (x : HomologyExtensionDatum X) : ArrowsOf X := let e := x.1; let K := x.2.1; let j := x.2.2; ⟨_,_,(HomologicalComplex.extendCyclesIso K e (j := j) rfl).hom ≫ K.homologyπ j⟩
noncomputable abbrev HomologyExtensionInclusion {X : Type} [SmallCategory X] [Abelian X] (x : HomologyExtensionDatum X) : ArrowsOf X := let e := x.1; let K := x.2.1; let j := x.2.2; ⟨_,_,(HomologicalComplex.extendHomologyIso K e (j := j) rfl).hom ≫ K.homologyι j⟩
noncomputable abbrev HomologyExtensionOpcycles {X : Type} [SmallCategory X] [Abelian X] (x : HomologyExtensionDatum X) : ArrowsOf X := let e := x.1; let K := x.2.1; let j := x.2.2; ⟨_,_,(K.extend e).homologyι (e.f j) ≫ (HomologicalComplex.extendOpcyclesIso K e (j := j) rfl).hom⟩
noncomputable abbrev HomologyExtensionRight {X : Type} [SmallCategory X] [Abelian X] (x : HomologyExtensionDatum X) : X := let e := x.1; let K := x.2.1; let j := x.2.2; (HomologicalComplex.extend.rightHomologyData K e (j := j) rfl rfl rfl rfl rfl (K.sc j).homologyData.right).H
noncomputable abbrev HomologyExtensionPaired {X : Type} [SmallCategory X] [Abelian X] (x : HomologyExtensionDatum X) : X := let e := x.1; let K := x.2.1; let j := x.2.2; (HomologicalComplex.extend.homologyData' K e (j := j) rfl rfl rfl (K.sc j).homologyData).right.H
end
section
open CategoryTheory CategoryTheory.Limits CategoryTheory.ShortComplex
/-- Cochain truncation datum. -/
noncomputable abbrev CochainTruncationInput (X : Type) [SmallCategory X] [Abelian X] : Type :=
  Σ K L : CochainComplex X ℤ, (K ⟶ L) × ℤ × ℕ
noncomputable abbrev CochainTruncationGEExtendedMap {X : Type} [SmallCategory X] [Abelian X] (x : CochainTruncationInput X) : ArrowsOf X := let f := x.2.2.1; let e := ComplexShape.embeddingUpIntGE x.2.2.2.1; let i := x.2.2.2.2; ⟨_,_,(HomologicalComplex.truncGEMap f e).f (e.f i)⟩
noncomputable abbrev CochainTruncationGEExtendedFunctor {X : Type} [SmallCategory X] [Abelian X] (x : CochainTruncationInput X) : ArrowsOf X := let f := x.2.2.1; let e := ComplexShape.embeddingUpIntGE x.2.2.2.1; let i := x.2.2.2.2; ⟨_,_,((ComplexShape.Embedding.truncGEFunctor e X).map f).f (e.f i)⟩
noncomputable abbrev CochainTruncationGERestrictedMap {X : Type} [SmallCategory X] [Abelian X] (x : CochainTruncationInput X) : ArrowsOf X := let f := x.2.2.1; let e := ComplexShape.embeddingUpIntGE x.2.2.2.1; let i := x.2.2.2.2; ⟨_,_,(HomologicalComplex.truncGE'Map f e).f i⟩
noncomputable abbrev CochainTruncationGERestrictedFunctor {X : Type} [SmallCategory X] [Abelian X] (x : CochainTruncationInput X) : ArrowsOf X := let f := x.2.2.1; let e := ComplexShape.embeddingUpIntGE x.2.2.2.1; let i := x.2.2.2.2; ⟨_,_,((ComplexShape.Embedding.truncGE'Functor e X).map f).f i⟩
noncomputable abbrev CochainTruncationLEExtendedMap {X : Type} [SmallCategory X] [Abelian X] (x : CochainTruncationInput X) : ArrowsOf X := let f := x.2.2.1; let e := ComplexShape.embeddingUpIntLE x.2.2.2.1; let i := x.2.2.2.2; ⟨_,_,(HomologicalComplex.truncLEMap f e).f (e.f i)⟩
noncomputable abbrev CochainTruncationLEExtendedFunctor {X : Type} [SmallCategory X] [Abelian X] (x : CochainTruncationInput X) : ArrowsOf X := let f := x.2.2.1; let e := ComplexShape.embeddingUpIntLE x.2.2.2.1; let i := x.2.2.2.2; ⟨_,_,((ComplexShape.Embedding.truncLEFunctor e X).map f).f (e.f i)⟩
noncomputable abbrev CochainTruncationLERestrictedMap {X : Type} [SmallCategory X] [Abelian X] (x : CochainTruncationInput X) : ArrowsOf X := let f := x.2.2.1; let e := ComplexShape.embeddingUpIntLE x.2.2.2.1; let i := x.2.2.2.2; ⟨_,_,(HomologicalComplex.truncLE'Map f e).f i⟩
noncomputable abbrev CochainTruncationLERestrictedFunctor {X : Type} [SmallCategory X] [Abelian X] (x : CochainTruncationInput X) : ArrowsOf X := let f := x.2.2.1; let e := ComplexShape.embeddingUpIntLE x.2.2.2.1; let i := x.2.2.2.2; ⟨_,_,((ComplexShape.Embedding.truncLE'Functor e X).map f).f i⟩
end
section
open CategoryTheory HomologicalComplex HomologicalComplex.homotopyCofiber
/-- Cofiber descent datum. -/
noncomputable abbrev CofiberCompositeNull (X : Type) [SmallCategory X] [Abelian X] : Type :=
  Σ K L M : CochainComplex X ℤ, Σ f : K ⟶ L, Σ g : L ⟶ M, Σ h : K ⟶ M, Homotopy (f ≫ g) h × Homotopy h 0 × ℤ
noncomputable abbrev CofiberCompositeDirect {X : Type} [SmallCategory X] [Abelian X] (x : CofiberCompositeNull X) : ArrowsOf X := let g := x.2.2.2.2.1; let y := x.2.2.2.2.2.2; ⟨_,_,g.f y.2.2⟩
noncomputable abbrev CofiberCompositeDesc {X : Type} [SmallCategory X] [Abelian X] (x : CofiberCompositeNull X) : ArrowsOf X := let g := x.2.2.2.2.1; let y := x.2.2.2.2.2.2; let f := x.2.2.2.1; ⟨_,_,(inr f ≫ HomologicalComplex.homotopyCofiber.desc f g (Homotopy.trans y.1 y.2.1)).f y.2.2⟩
/-- Marked cofiber morphism. -/
noncomputable abbrev CofiberMarkedArrow (X : Type) [SmallCategory X] [Abelian X] : Type :=
  Σ K L : CochainComplex X ℤ, (K ⟶ L) × ℤ
noncomputable abbrev CofiberMarkedNull {X : Type} [SmallCategory X] [Abelian X] (x : CofiberMarkedArrow X) : ArrowsOf X := let f := x.2.2.1; let p := x.2.2.2; ⟨_,_,(HomologicalComplex.homotopyCofiber.inrCompHomotopy f (fun j => ⟨j-1, sub_add_cancel j 1⟩)).hom (p+1) p⟩
noncomputable abbrev CofiberMarkedInclusion {X : Type} [SmallCategory X] [Abelian X] (x : CofiberMarkedArrow X) : ArrowsOf X := let f := x.2.2.1; let p := x.2.2.2; ⟨_,_,inlX f (p+1) p rfl⟩
end
section
open CategoryTheory CategoryTheory.Limits CategoryTheory.ShortComplex
/-- Four term comparison datum. -/
noncomputable abbrev FourTermComparisonInput (X : Type) [SmallCategory X] [Abelian X] : Type :=
  Σ S : {S : ComposableArrows X (0+3) // S.Exact}, Σ a : CokernelCofork (S.val.map' 0 1), Σ b : KernelFork (S.val.map' 2 3), IsColimit a × IsLimit b
noncomputable abbrev FourTermComparisonComplex {X : Type} [SmallCategory X] [Abelian X] (x : FourTermComparisonInput X) : ArrowsOf X := let h := x.1.property; let p := x.2.1; let q := x.2.2.1; ⟨_,_,(ComposableArrows.IsComplex.cokerToKer' (n := 0) h.toIsComplex 0 (le_refl 0) p q x.2.2.2.1 x.2.2.2.2)⟩
noncomputable abbrev FourTermComparisonExact {X : Type} [SmallCategory X] [Abelian X] (x : FourTermComparisonInput X) : ArrowsOf X := let h := x.1.property; let p := x.2.1; let q := x.2.2.1; ⟨_,_,(ComposableArrows.Exact.cokerToKer' (n := 0) h 0 (le_refl 0) p q x.2.2.2.1 x.2.2.2.2)⟩
noncomputable abbrev FourTermComparisonIso {X : Type} [SmallCategory X] [Abelian X] (x : FourTermComparisonInput X) : ArrowsOf X := let h := x.1.property; let p := x.2.1; let q := x.2.2.1; ⟨_,_,(ComposableArrows.Exact.cokerIsoKer' (n := 0) h 0 (le_refl 0) p q x.2.2.2.1 x.2.2.2.2).hom⟩
end
section
open CategoryTheory CategoryTheory.Limits CategoryTheory.ShortComplex
/-- Finite complex comparison datum. -/
noncomputable abbrev FiniteComplexComparisonInput (X : Type) [SmallCategory X] [Preadditive X] : Type :=
  Σ n : ℕ, Σ S T : {S : ComposableArrows X (n+2) // S.IsComplex}, (S.val ⟶ T.val) × Fin (n+1)
noncomputable abbrev FiniteComplexComparisonMap {X : Type} [SmallCategory X] [Preadditive X] (x : FiniteComplexComparisonInput X) : ArrowsOf X := let S := x.2.1; let T := x.2.2.1; let f := x.2.2.2.1; let i := x.2.2.2.2; ⟨_,_,(ComposableArrows.scMap f S.property T.property i.val (by omega)).τ₂⟩
noncomputable abbrev FiniteComplexComparisonTriple {X : Type} [SmallCategory X] [Preadditive X] (x : FiniteComplexComparisonInput X) : ArrowsOf X := let S := x.2.1; let T := x.2.2.1; let f := x.2.2.2.1; let i := x.2.2.2.2; ⟨_,_,(ComposableArrows.sc'Map f S.property T.property i.val (i.val+1) (i.val+2) rfl rfl (by omega)).τ₂⟩
noncomputable abbrev FiniteComplexSourceShort {X : Type} [SmallCategory X] [Preadditive X] (x : FiniteComplexComparisonInput X) : ArrowsOf X := let S := x.2.1; let i := x.2.2.2.2; ⟨_,_,(S.val.sc S.property i.val (by omega)).f⟩
noncomputable abbrev FiniteComplexSourceTriple {X : Type} [SmallCategory X] [Preadditive X] (x : FiniteComplexComparisonInput X) : ArrowsOf X := let S := x.2.1; let i := x.2.2.2.2; ⟨_,_,(ComposableArrows.sc' S.val S.property i.val (i.val+1) (i.val+2) rfl rfl (by omega)).f⟩
end
section
open CategoryTheory CategoryTheory.Limits CategoryTheory.ShortComplex
/-- Indexed differential graded object. -/
noncomputable abbrev GradedDifferentialIndex (X : Type) [SmallCategory X] [Preadditive X] : Type :=
  Σ b : ℤ, DifferentialObject ℤ (GradedObjectWithShift b X) × ℤ
noncomputable abbrev GradedDifferentialIndexDirect {X : Type} [SmallCategory X] [Preadditive X] (x : GradedDifferentialIndex X) : ArrowsOf X := let b := x.1; let D := x.2.1; let i := x.2.2; ⟨_,_,D.d i ≫ CategoryTheory.DifferentialObject.objEqToHom D (show i + (1 : ℤ) • b = i+b by simp)⟩
noncomputable abbrev GradedDifferentialIndexComplex {X : Type} [SmallCategory X] [Preadditive X] (x : GradedDifferentialIndex X) : ArrowsOf X := let b := x.1; let D := x.2.1; let i := x.2.2; ⟨_,_,((HomologicalComplex.dgoToHomologicalComplex b X).obj D).d i (i+b)⟩
end
section
open CategoryTheory CategoryTheory.Limits CategoryTheory.ShortComplex
/-- Brutal truncation datum. -/
noncomputable abbrev BrutalTruncationInput (X : Type) [SmallCategory X] [Abelian X] : Type :=
  Σ K L : CochainComplex X ℤ, (K ⟶ L) × ℤ × ℤ
noncomputable abbrev BrutalTruncationGEMap {X : Type} [SmallCategory X] [Abelian X] (x : BrutalTruncationInput X) : ArrowsOf X := let f := x.2.2.1; let e := ComplexShape.embeddingUpIntGE x.2.2.2.1; let i := x.2.2.2.2; ⟨_,_,(HomologicalComplex.stupidTruncMap f e).f i⟩
noncomputable abbrev BrutalTruncationGEGraded {X : Type} [SmallCategory X] [Abelian X] (x : BrutalTruncationInput X) : ArrowsOf X := let f := x.2.2.1; let e := ComplexShape.embeddingUpIntGE x.2.2.2.1; let i := x.2.2.2.2; ⟨_,_,(HomologicalComplex.forget X (ComplexShape.up ℤ)).map ((e.stupidTruncFunctor X).map f) i⟩
noncomputable abbrev BrutalTruncationLEMap {X : Type} [SmallCategory X] [Abelian X] (x : BrutalTruncationInput X) : ArrowsOf X := let f := x.2.2.1; let e := ComplexShape.embeddingUpIntLE x.2.2.2.1; let i := x.2.2.2.2; ⟨_,_,(HomologicalComplex.stupidTruncMap f e).f i⟩
noncomputable abbrev BrutalTruncationLEGraded {X : Type} [SmallCategory X] [Abelian X] (x : BrutalTruncationInput X) : ArrowsOf X := let f := x.2.2.1; let e := ComplexShape.embeddingUpIntLE x.2.2.2.1; let i := x.2.2.2.2; ⟨_,_,(HomologicalComplex.forget X (ComplexShape.up ℤ)).map ((e.stupidTruncFunctor X).map f) i⟩
end
section
open CategoryTheory CategoryTheory.Limits CategoryTheory.ShortComplex
/-- Homology descent datum. -/
noncomputable abbrev LeftUniversalHomology (X : Type) [SmallCategory X] [Abelian X] : Type :=
  Σ S : {S : ShortComplex X // S.g = 0}, let h := LeftHomologyData.ofHasCokernel S.val S.property; Σ Y : X, {f : h.K ⟶ Y // h.f' ≫ f = 0}
noncomputable abbrev LeftUniversalHomologyMap {X : Type} [SmallCategory X] [Abelian X] (x : LeftUniversalHomology X) : ArrowsOf X := ⟨_,_,x.2.2.val⟩
noncomputable abbrev LeftUniversalHomologyComposite {X : Type} [SmallCategory X] [Abelian X] (x : LeftUniversalHomology X) : ArrowsOf X := let S := x.1; let h := LeftHomologyData.ofHasCokernel S.val S.property; let f := x.2.2; ⟨_,_,h.π ≫ LeftHomologyData.descH h f.val f.property⟩
/-- Homology lifting datum. -/
noncomputable abbrev RightUniversalHomology (X : Type) [SmallCategory X] [Abelian X] : Type :=
  Σ S : {S : ShortComplex X // S.f = 0}, let h := RightHomologyData.ofHasKernel S.val S.property; Σ Y : X, {f : Y ⟶ h.Q // f ≫ h.g' = 0}
noncomputable abbrev RightUniversalHomologyMap {X : Type} [SmallCategory X] [Abelian X] (x : RightUniversalHomology X) : ArrowsOf X := ⟨_,_,x.2.2.val⟩
noncomputable abbrev RightUniversalHomologyComposite {X : Type} [SmallCategory X] [Abelian X] (x : RightUniversalHomology X) : ArrowsOf X := let S := x.1; let h := RightHomologyData.ofHasKernel S.val S.property; let f := x.2.2; ⟨_,_,RightHomologyData.liftH h f.val f.property ≫ h.ι⟩
end
section
open CategoryTheory CategoryTheory.Limits CategoryTheory.ShortComplex
/-- Splice comparison datum. -/
noncomputable abbrev SpliceComparisonInput (X : Type) [SmallCategory X] [Preadditive X] : Type :=
  Σ K M : ChainComplex X ℕ, Σ L N : CochainComplex X ℕ, Σ a : CochainComplex.ConnectData K L, Σ b : CochainComplex.ConnectData M N, {f : (K ⟶ M) × (L ⟶ N) // f.1.f 0 ≫ b.d₀ = a.d₀ ≫ f.2.f 0} × ℕ
noncomputable abbrev SpliceComparisonNegativeDirect {X : Type} [SmallCategory X] [Preadditive X] (x : SpliceComparisonInput X) : ArrowsOf X := let y := x.2.2.2.2; let f := y.2.2.1; let n := y.2.2.2; ⟨_,_,f.val.1.f n⟩
noncomputable abbrev SpliceComparisonNegativeFull {X : Type} [SmallCategory X] [Preadditive X] (x : SpliceComparisonInput X) : ArrowsOf X := let y := x.2.2.2.2; let f := y.2.2.1; let n := y.2.2.2; ⟨_,_,(CochainComplex.ConnectData.map y.1 y.2.1 f.val.1 f.val.2 f.property).f (Int.negSucc n)⟩
noncomputable abbrev SpliceComparisonNonnegativeDirect {X : Type} [SmallCategory X] [Preadditive X] (x : SpliceComparisonInput X) : ArrowsOf X := let y := x.2.2.2.2; let f := y.2.2.1; let n := y.2.2.2; ⟨_,_,f.val.2.f n⟩
noncomputable abbrev SpliceComparisonNonnegativeFull {X : Type} [SmallCategory X] [Preadditive X] (x : SpliceComparisonInput X) : ArrowsOf X := let y := x.2.2.2.2; let f := y.2.2.1; let n := y.2.2.2; ⟨_,_,(CochainComplex.ConnectData.map y.1 y.2.1 f.val.1 f.val.2 f.property).f (Int.ofNat n)⟩
end
section
open CategoryTheory CategoryTheory.Limits CategoryTheory.ShortComplex
/-- Cochain cutoff datum. -/
noncomputable abbrev CochainBoundaryInput (X : Type) [SmallCategory X] [Abelian X] : Type :=
  CochainComplex X ℤ × ℤ
noncomputable abbrev CochainBoundaryProjection {X : Type} [SmallCategory X] [Abelian X] (x : CochainBoundaryInput X) : ArrowsOf X := let K := x.1; let e := ComplexShape.embeddingUpIntGE x.2; ⟨_,_,(K.restrictionToTruncGE' e).f 0⟩
noncomputable abbrev CochainBoundaryProjectionComposite {X : Type} [SmallCategory X] [Abelian X] (x : CochainBoundaryInput X) : ArrowsOf X := let K := x.1; let e := ComplexShape.embeddingUpIntGE x.2; ⟨_,_,(K.restrictionXIso e (i := 0) rfl).hom ≫ K.pOpcycles (e.f 0) ≫ (K.truncGE'XIsoOpcycles e (i := 0) rfl (by rw [ComplexShape.boundaryGE_embeddingUpIntGE_iff])).inv⟩
noncomputable abbrev CochainInteriorProjection {X : Type} [SmallCategory X] [Abelian X] (x : CochainBoundaryInput X) : ArrowsOf X := let K := x.1; let e := ComplexShape.embeddingUpIntGE x.2; ⟨_,_,(K.restrictionToTruncGE' e).f 1⟩
noncomputable abbrev CochainInteriorProjectionComposite {X : Type} [SmallCategory X] [Abelian X] (x : CochainBoundaryInput X) : ArrowsOf X := let K := x.1; let e := ComplexShape.embeddingUpIntGE x.2; ⟨_,_,(K.restrictionXIso e (i := 1) rfl).hom ≫ (K.truncGE'XIso e (i := 1) rfl (by rw [ComplexShape.boundaryGE_embeddingUpIntGE_iff]; decide)).inv⟩
noncomputable abbrev CochainBoundaryUpperDirect {X : Type} [SmallCategory X] [Abelian X] (x : CochainBoundaryInput X) : ArrowsOf X := let e := ComplexShape.embeddingUpIntLE x.2; ⟨_,_,(x.1.truncLE'ToRestriction e).f 0⟩
noncomputable abbrev CochainBoundaryUpperNatural {X : Type} [SmallCategory X] [Abelian X] (x : CochainBoundaryInput X) : ArrowsOf X := let e := ComplexShape.embeddingUpIntLE x.2; ⟨_,_,((e.truncLE'ToRestrictionNatTrans X).app x.1).f 0⟩
end
section
open CategoryTheory CategoryTheory.Limits CategoryTheory.ShortComplex
/-- Cochain map degree datum. -/
noncomputable abbrev AdjacentCochainDegree (X : Type) [SmallCategory X] [Preadditive X] : Type :=
  Σ K L : CochainComplex X ℤ, (K ⟶ L) × ℤ
noncomputable abbrev AdjacentCochainNext {X : Type} [SmallCategory X] [Preadditive X] (x : AdjacentCochainDegree X) : ArrowsOf X := let f := x.2.2.1; let i := x.2.2.2; ⟨_,_,f.next i⟩
noncomputable abbrev AdjacentCochainSquareNext {X : Type} [SmallCategory X] [Preadditive X] (x : AdjacentCochainDegree X) : ArrowsOf X := let f := x.2.2.1; let i := x.2.2.2; ⟨_,_,(f.sqFrom i).right⟩
noncomputable abbrev AdjacentCochainPrev {X : Type} [SmallCategory X] [Preadditive X] (x : AdjacentCochainDegree X) : ArrowsOf X := let f := x.2.2.1; let i := x.2.2.2; ⟨_,_,f.prev i⟩
noncomputable abbrev AdjacentCochainSquarePrev {X : Type} [SmallCategory X] [Preadditive X] (x : AdjacentCochainDegree X) : ArrowsOf X := let f := x.2.2.1; let i := x.2.2.2; ⟨_,_,(f.sqTo i).left⟩
end
section
open CategoryTheory CategoryTheory.Limits CategoryTheory.ShortComplex
/-- Bounded below functor datum. -/
noncomputable abbrev PlusHomotopyQuotientDatum (X : Type) [SmallCategory X] [Preadditive X] : Type :=
  {F : X ⥤ X // F.Additive} × CochainComplex.Plus X
/-- Ambient cochain homotopy arrow. -/
noncomputable abbrev PlusAmbientHomotopyArrow (X : Type) [SmallCategory X] [Preadditive X] : Type :=
  Arrow (HomotopyCategory X (ComplexShape.up ℤ))
noncomputable abbrev PlusHomotopyMapInclusion {X : Type} [SmallCategory X] [Preadditive X] (x : PlusHomotopyQuotientDatum X) : PlusAmbientHomotopyArrow X := let F := x.1.1; letI : F.Additive := x.1.2; let K := x.2; Arrow.mk (F.mapHomotopyCategoryPlusCompι.hom.app ((HomotopyCategory.Plus.quotient X).obj K))
noncomputable abbrev PlusHomotopyMapQuotient {X : Type} [SmallCategory X] [Preadditive X] (x : PlusHomotopyQuotientDatum X) : PlusAmbientHomotopyArrow X := let F := x.1.1; letI : F.Additive := x.1.2; let K := x.2; Arrow.mk ((HomotopyCategory.Plus.ι X).map (F.quotientCompMapHomotopyCategoryPlusIso.hom.app K))
end
section
open CategoryTheory CategoryTheory.Limits CategoryTheory.ShortComplex
/-- Spectral sequence component datum. -/
noncomputable abbrev SpectralPageIndex (X : Type) [SmallCategory X] [Abelian X] : Type :=
  Σ c : ℤ → ComplexShape (ℤ × ℤ), Σ r : ℤ, Σ E E' : SpectralSequence X c r, (E ⟶ E') × {i : ℤ // r ≤ i} × (ℤ × ℤ)
noncomputable abbrev SpectralPageMap {X : Type} [SmallCategory X] [Abelian X] (x : SpectralPageIndex X) : ArrowsOf X := let f := x.2.2.2.2.1; let i := x.2.2.2.2.2.1; let pq := x.2.2.2.2.2.2; ⟨_,_,(f.hom i.1 i.2).f pq⟩
noncomputable abbrev SpectralPageFunctorMap {X : Type} [SmallCategory X] [Abelian X] (x : SpectralPageIndex X) : ArrowsOf X := let f := x.2.2.2.2.1; let i := x.2.2.2.2.2.1; let pq := x.2.2.2.2.2.2; ⟨_,_,((SpectralSequence.pageFunctor X x.1 x.2.1 i.1 i.2).map f).f pq⟩
end
section
open CategoryTheory CategoryTheory.Limits CategoryTheory.ShortComplex
/-- Cochain bifunctor datum. -/
noncomputable abbrev CochainBifunctorDegree (X : Type) [SmallCategory X] [Preadditive X] : Type :=
  { F : X ⥤ X ⥤ X // F.PreservesZeroMorphisms ∧ ∀ Y, (F.obj Y).PreservesZeroMorphisms } × CochainComplex X ℤ × CochainComplex X ℤ × ℤ × ℤ
noncomputable abbrev CochainBifunctorHorizontal {X : Type} [SmallCategory X] [Preadditive X] (x : CochainBifunctorDegree X) : ArrowsOf X := let F := x.1.1; letI : F.PreservesZeroMorphisms := x.1.2.1; letI : ∀ Y, (F.obj Y).PreservesZeroMorphisms := x.1.2.2; let K := x.2.1; let L := x.2.2.1; let i := x.2.2.2.1; let j := x.2.2.2.2; let D := (F.mapBifunctorHomologicalComplexObj (.up ℤ) K).obj L; ⟨_,_,(D.d i (i+1)).f j⟩
noncomputable abbrev CochainBifunctorHorizontalImage {X : Type} [SmallCategory X] [Preadditive X] (x : CochainBifunctorDegree X) : ArrowsOf X := let F := x.1.1; letI : F.PreservesZeroMorphisms := x.1.2.1; letI : ∀ Y, (F.obj Y).PreservesZeroMorphisms := x.1.2.2; let K := x.2.1; let L := x.2.2.1; let i := x.2.2.2.1; let j := x.2.2.2.2; ⟨_,_,(F.map (K.d i (i+1))).app (L.X j)⟩
noncomputable abbrev CochainBifunctorVertical {X : Type} [SmallCategory X] [Preadditive X] (x : CochainBifunctorDegree X) : ArrowsOf X := let F := x.1.1; letI : F.PreservesZeroMorphisms := x.1.2.1; letI : ∀ Y, (F.obj Y).PreservesZeroMorphisms := x.1.2.2; let K := x.2.1; let L := x.2.2.1; let i := x.2.2.2.1; let j := x.2.2.2.2; let D := (F.mapBifunctorHomologicalComplexObj (.up ℤ) K).obj L; ⟨_,_,(D.X i).d j (j+1)⟩
noncomputable abbrev CochainBifunctorVerticalImage {X : Type} [SmallCategory X] [Preadditive X] (x : CochainBifunctorDegree X) : ArrowsOf X := let F := x.1.1; letI : F.PreservesZeroMorphisms := x.1.2.1; letI : ∀ Y, (F.obj Y).PreservesZeroMorphisms := x.1.2.2; let K := x.2.1; let L := x.2.2.1; let i := x.2.2.2.1; let j := x.2.2.2.2; ⟨_,_,(F.obj (K.X i)).map (L.d j (j+1))⟩
end
section
open CategoryTheory CategoryTheory.Limits CategoryTheory.ShortComplex
/-- Stalk degree datum. -/
noncomputable abbrev StalkObjectDegree (X : Type) [SmallCategory X] [Abelian X] : Type :=
  X × ℤ
/-- Cochain homotopy category object. -/
noncomputable abbrev StalkTargetObject (X : Type) [SmallCategory X] [Abelian X] : Type :=
  HomotopyCategory X (ComplexShape.up ℤ)
noncomputable abbrev StalkObjectQuotient {X : Type} [SmallCategory X] [Abelian X] (x : StalkObjectDegree X) : StalkTargetObject X := (HomotopyCategory.quotient X (.up ℤ)).obj (((CochainComplex.singleFunctors X).functor x.2).obj x.1)
noncomputable abbrev StalkObjectImage {X : Type} [SmallCategory X] [Abelian X] (x : StalkObjectDegree X) : StalkTargetObject X := (HomotopyCategory.singleFunctor X x.2).obj x.1
end
section
open CategoryTheory CochainComplex CochainComplex.HomComplex
/-- Cochain homotopy square. -/
noncomputable abbrev ConeCommutingSquare (X : Type) [SmallCategory X] [Abelian X] : Type :=
  Σ K L M N : CochainComplex X ℤ, Σ f : K ⟶ L, Σ g : M ⟶ N, Σ a : K ⟶ M, Σ b : L ⟶ N, Homotopy (f ≫ b) (a ≫ g)
/-- Cochain comparison arrow. -/
noncomputable abbrev ConeComparisonArrow (X : Type) [SmallCategory X] [Abelian X] : Type :=
  Arrow (CochainComplex X ℤ)
noncomputable abbrev ConeInducedMapComposite {X : Type} [SmallCategory X] [Abelian X] (x : ConeCommutingSquare X) : ConeComparisonArrow X := let u := x.2.2.2.2; Arrow.mk (mappingCone.inr u.1 ≫ mappingCone.mapOfHomotopy u.2.2.2.2)
noncomputable abbrev ConeInclusionComposite {X : Type} [SmallCategory X] [Abelian X] (x : ConeCommutingSquare X) : ConeComparisonArrow X := let u := x.2.2.2.2; Arrow.mk (u.2.2.2.1 ≫ mappingCone.inr u.2.1)
/-- Composable cochain pair. -/
noncomputable abbrev ConeComposableMaps (X : Type) [SmallCategory X] [Abelian X] : Type :=
  Σ K L M : CochainComplex X ℤ, (K ⟶ L) × (L ⟶ M)
noncomputable abbrev ConePairRetraction {X : Type} [SmallCategory X] [Abelian X] (x : ConeComposableMaps X) : ConeComparisonArrow X := let e := mappingConeCompHomotopyEquiv x.2.2.2.1 x.2.2.2.2; Arrow.mk (e.hom ≫ e.inv)
noncomputable abbrev ConePairIdentity {X : Type} [SmallCategory X] [Abelian X] (x : ConeComposableMaps X) : ConeComparisonArrow X := Arrow.mk (𝟙 (mappingCone x.2.2.2.2))
end
section
open CategoryTheory CochainComplex CochainComplex.HomComplex
/-- Degreewise split cochain datum. -/
noncomputable abbrev DegreewiseSplitInput (X : Type) [SmallCategory X] [Abelian X] : Type :=
  Σ S : ShortComplex (CochainComplex X ℤ), (∀ n, (S.map (HomologicalComplex.eval X _ n)).Splitting) × ℤ
noncomputable abbrev SplitConeForward {X : Type} [SmallCategory X] [Abelian X] (x : DegreewiseSplitInput X) : ArrowsOf X := let S := x.1; let σ := x.2.1; let p := x.2.2; ⟨_,_,(mappingConeHomOfDegreewiseSplitIso S σ).hom.f p⟩
noncomputable abbrev SplitConeTerm {X : Type} [SmallCategory X] [Abelian X] (x : DegreewiseSplitInput X) : ArrowsOf X := let S := x.1; let σ := x.2.1; let p := x.2.2; ⟨_,_,(mappingConeHomOfDegreewiseSplitXIso S σ p _ rfl).hom⟩
noncomputable abbrev SplitConeConnecting {X : Type} [SmallCategory X] [Abelian X] (x : DegreewiseSplitInput X) : ArrowsOf X := let S := x.1; let σ := x.2.1; let p := x.2.2; ⟨_,_,(homOfDegreewiseSplit S σ).f p⟩
noncomputable abbrev SplitConeCocycle {X : Type} [SmallCategory X] [Abelian X] (x : DegreewiseSplitInput X) : ArrowsOf X := let S := x.1; let σ := x.2.1; let p := x.2.2; ⟨_,_,(cocycleOfDegreewiseSplit S σ).1.v p _ rfl⟩
end
section
open CategoryTheory CochainComplex CochainComplex.HomComplex
/-- Cone rotation datum. -/
noncomputable abbrev RotatedConeDegree (X : Type) [SmallCategory X] [Abelian X] : Type :=
  Σ K L : CochainComplex X ℤ, (K ⟶ L) × ℤ
noncomputable abbrev RotatedConeCocycle {X : Type} [SmallCategory X] [Abelian X] (x : RotatedConeDegree X) : ArrowsOf X := let f := x.2.2.1; let i := x.2.2.2; ⟨_,_,(cocycleOfDegreewiseSplit _ (mappingCone.triangleRotateShortComplexSplitting f)).1.v i _ rfl⟩
noncomputable abbrev RotatedConeNeg {X : Type} [SmallCategory X] [Abelian X] (x : RotatedConeDegree X) : ArrowsOf X := let f := x.2.2.1; let i := x.2.2.2; ⟨_,_,-f.f (i+1)⟩
noncomputable abbrev RotatedConeComposite {X : Type} [SmallCategory X] [Abelian X] (x : RotatedConeDegree X) : ArrowsOf X := let f := x.2.2.1; let i := x.2.2.2; ⟨_,_,((mappingCone.rotateHomotopyEquiv f).hom ≫ (mappingCone.triangle (mappingCone.inr f)).mor₃).f i⟩
noncomputable abbrev RotatedConeShift {X : Type} [SmallCategory X] [Abelian X] (x : RotatedConeDegree X) : ArrowsOf X := let f := x.2.2.1; let i := x.2.2.2; ⟨_,_,(-f⟦(1 : ℤ)⟧').f i⟩
end
section
open CategoryTheory CochainComplex CochainComplex.HomComplex
/-- Degreewise lifting datum. -/
noncomputable abbrev CochainSquareLifts (X : Type) [SmallCategory X] [Abelian X] : Type :=
  Σ P Q R S : CochainComplex X ℤ, Σ t : P ⟶ R, Σ i : P ⟶ Q, Σ p : R ⟶ S, Σ b : {b : Q ⟶ S // CommSq t i p b}, (∀ j, (b.2.map (HomologicalComplex.eval X _ j)).LiftStruct) × ℤ
noncomputable abbrev CochainSquareObstruction {X : Type} [SmallCategory X] [Abelian X] (x : CochainSquareLifts X) : ArrowsOf X := let v := x.2.2.2.2.2.2.2; let n := v.2.2; ⟨_,_,(Lifting.cocycle₁' v.1.2 v.2.1).1.v n _ rfl⟩
noncomputable abbrev CochainSquareCoboundary {X : Type} [SmallCategory X] [Abelian X] (x : CochainSquareLifts X) : ArrowsOf X := let v := x.2.2.2.2.2.2.2; let n := v.2.2; ⟨_,_,(δ 0 1 (Lifting.cochain₀ v.1.2 v.2.1)).v n _ rfl⟩
end
section
open CategoryTheory CategoryTheory.Limits CategoryTheory.ShortComplex
/-- Short exactness datum. -/
noncomputable abbrev ShortComplexComparison (X : Type) [SmallCategory X] [Abelian X] : Type :=
  {S : ShortComplex X // S.Exact}
noncomputable abbrev CycleCanonicalInclusion {X : Type} [SmallCategory X] [Abelian X] (x : JEShortComplexOf X) : ArrowsOf X := ⟨_,_,(LeftHomologyData.ofHasKernelOfHasCokernel x).i⟩
noncomputable abbrev CycleAbelianInclusion {X : Type} [SmallCategory X] [Abelian X] (x : JEShortComplexOf X) : ArrowsOf X := ⟨_,_,(LeftHomologyData.ofAbelian x).i⟩
noncomputable abbrev CycleExactPresentation {X : Type} [SmallCategory X] [Abelian X] (x : ShortComplexComparison X) : ArrowsOf X := ⟨_,_,(x.2.leftHomologyDataOfIsLimitKernelFork _ (kernelIsKernel x.1.g)).i⟩
noncomputable abbrev CycleLimitPresentation {X : Type} [SmallCategory X] [Abelian X] (x : ShortComplexComparison X) : ArrowsOf X := ⟨_,_,kernel.ι x.1.g⟩
noncomputable abbrev OpcycleCanonicalProjection {X : Type} [SmallCategory X] [Abelian X] (x : JEShortComplexOf X) : ArrowsOf X := ⟨_,_,(RightHomologyData.ofHasCokernelOfHasKernel x).p⟩
noncomputable abbrev OpcycleAbelianProjection {X : Type} [SmallCategory X] [Abelian X] (x : JEShortComplexOf X) : ArrowsOf X := ⟨_,_,(RightHomologyData.ofAbelian x).p⟩
noncomputable abbrev OpcycleExactPresentation {X : Type} [SmallCategory X] [Abelian X] (x : ShortComplexComparison X) : ArrowsOf X := ⟨_,_,(x.2.rightHomologyDataOfIsColimitCokernelCofork _ (cokernelIsCokernel x.1.f)).p⟩
noncomputable abbrev OpcycleLimitPresentation {X : Type} [SmallCategory X] [Abelian X] (x : ShortComplexComparison X) : ArrowsOf X := ⟨_,_,cokernel.π x.1.f⟩
end
section
open CategoryTheory CategoryTheory.Limits CategoryTheory.ShortComplex
/-- Left homology transport datum. -/
noncomputable abbrev LeftHomologyTransportInput (X : Type) [SmallCategory X] [Abelian X] : Type :=
  Σ S : ShortComplex X, Σ h : S.LeftHomologyData, Σ Y Z : X, (Y ≅ h.K) × (Z ≅ h.H)
noncomputable abbrev LeftTransportMap {X : Type} [SmallCategory X] [Abelian X] (x : LeftHomologyTransportInput X) : ArrowsOf X := let h := x.2.1; let i := x.2.2.2.2.1; let e := x.2.2.2.2.2; ⟨_,_,(h.copy i e).π⟩
noncomputable abbrev LeftTransportComposite {X : Type} [SmallCategory X] [Abelian X] (x : LeftHomologyTransportInput X) : ArrowsOf X := let h := x.2.1; let i := x.2.2.2.2.1; let e := x.2.2.2.2.2; ⟨_,_,i.hom ≫ h.π ≫ e.inv⟩
/-- Right homology transport datum. -/
noncomputable abbrev RightHomologyTransportInput (X : Type) [SmallCategory X] [Abelian X] : Type :=
  Σ S : ShortComplex X, Σ h : S.RightHomologyData, Σ Y Z : X, (Y ≅ h.Q) × (Z ≅ h.H)
noncomputable abbrev RightTransportMap {X : Type} [SmallCategory X] [Abelian X] (x : RightHomologyTransportInput X) : ArrowsOf X := let h := x.2.1; let i := x.2.2.2.2.1; let e := x.2.2.2.2.2; ⟨_,_,(h.copy i e).ι⟩
noncomputable abbrev RightTransportComposite {X : Type} [SmallCategory X] [Abelian X] (x : RightHomologyTransportInput X) : ArrowsOf X := let h := x.2.1; let i := x.2.2.2.2.1; let e := x.2.2.2.2.2; ⟨_,_,e.hom ≫ h.ι ≫ i.inv⟩
end
section
open CategoryTheory CategoryTheory.Limits CategoryTheory.ShortComplex
/-- Snake diagram chain. -/
noncomputable abbrev SnakeDiagramChain (X : Type) [SmallCategory X] [Abelian X] : Type :=
  Σ S T U : SnakeInput X, (S ⟶ T) × (T ⟶ U)
noncomputable abbrev SnakeDiagramFirstComposite {X : Type} [SmallCategory X] [Abelian X] (x : SnakeDiagramChain X) : ArrowsOf X := let f := x.2.2.2.1; let g := x.2.2.2.2; ⟨_,_,(SnakeInput.Hom.comp f g).f₀.τ₃⟩
noncomputable abbrev SnakeDiagramFirstFactors {X : Type} [SmallCategory X] [Abelian X] (x : SnakeDiagramChain X) : ArrowsOf X := let f := x.2.2.2.1; let g := x.2.2.2.2; ⟨_,_,f.f₀.τ₃ ≫ g.f₀.τ₃⟩
noncomputable abbrev SnakeDiagramLastComposite {X : Type} [SmallCategory X] [Abelian X] (x : SnakeDiagramChain X) : ArrowsOf X := let f := x.2.2.2.1; let g := x.2.2.2.2; ⟨_,_,(SnakeInput.Hom.comp f g).f₃.τ₁⟩
noncomputable abbrev SnakeDiagramLastFactors {X : Type} [SmallCategory X] [Abelian X] (x : SnakeDiagramChain X) : ArrowsOf X := let f := x.2.2.2.1; let g := x.2.2.2.2; ⟨_,_,f.f₃.τ₁ ≫ g.f₃.τ₁⟩
noncomputable abbrev SnakeDiagramIdentity {X : Type} [SmallCategory X] [Abelian X] (x : JESnakeInputOf X) : ArrowsOf X := ⟨_,_,(SnakeInput.Hom.id x).f₀.τ₃⟩
noncomputable abbrev SnakeDiagramSourceIdentity {X : Type} [SmallCategory X] [Abelian X] (x : JESnakeInputOf X) : ArrowsOf X := ⟨_,_,𝟙 x.L₀.X₃⟩
end
section
open CategoryTheory CategoryTheory.Limits CategoryTheory.ShortComplex
/-- Cylinder degree datum. -/
noncomputable abbrev CochainCylinderMark (X : Type) [SmallCategory X] [Abelian X] : Type :=
  CochainComplex X ℤ × ℤ
noncomputable abbrev CochainCylinderProjection {X : Type} [SmallCategory X] [Abelian X] (x : CochainCylinderMark X) : ArrowsOf X := let K := x.1; ⟨_,_,(K.precylinder.π).f x.2⟩
noncomputable abbrev CochainCylinderProjectionEquivalence {X : Type} [SmallCategory X] [Abelian X] (x : CochainCylinderMark X) : ArrowsOf X := let K := x.1; ⟨_,_,((HomologicalComplex.cylinder.homotopyEquiv K (fun i => ⟨i-1, by change i-1+1=i; omega⟩)).hom).f x.2⟩
noncomputable abbrev CochainPathInclusion {X : Type} [SmallCategory X] [Abelian X] (x : CochainCylinderMark X) : ArrowsOf X := let K := x.1; ⟨_,_,(K.prepathObject.ι).f x.2⟩
noncomputable abbrev CochainPathInclusionEquivalence {X : Type} [SmallCategory X] [Abelian X] (x : CochainCylinderMark X) : ArrowsOf X := let K := x.1; ⟨_,_,((HomologicalComplex.pathObject.homotopyEquiv K (fun i => ⟨i+1, rfl⟩)).hom).f x.2⟩
end
section
open CategoryTheory CategoryTheory.Limits CategoryTheory.ShortComplex
/-- Cochain homotopy degree datum. -/
noncomputable abbrev CochainEndpoints (X : Type) [SmallCategory X] [Abelian X] : Type :=
  Σ P Q : CochainComplex X ℤ, Σ f g : P ⟶ Q, Homotopy f g × ℤ
noncomputable abbrev CochainEndpointCylinderFirst {X : Type} [SmallCategory X] [Abelian X] (x : CochainEndpoints X) : ArrowsOf X := let f := x.2.2.1; let g := x.2.2.2.1; let h := x.2.2.2.2.1; let i := x.2.2.2.2.2; ⟨_,_,(HomologicalComplex.cylinder.ι₀ x.1 ≫ HomologicalComplex.cylinder.desc f g h).f i⟩
noncomputable abbrev CochainEndpointPathFirst {X : Type} [SmallCategory X] [Abelian X] (x : CochainEndpoints X) : ArrowsOf X := let f := x.2.2.1; let g := x.2.2.2.1; let h := x.2.2.2.2.1; let i := x.2.2.2.2.2; ⟨_,_,(HomologicalComplex.pathObject.lift f g h ≫ HomologicalComplex.pathObject.π₀ x.2.1).f i⟩
noncomputable abbrev CochainEndpointCylinderSecond {X : Type} [SmallCategory X] [Abelian X] (x : CochainEndpoints X) : ArrowsOf X := let f := x.2.2.1; let g := x.2.2.2.1; let h := x.2.2.2.2.1; let i := x.2.2.2.2.2; ⟨_,_,(HomologicalComplex.cylinder.ι₁ x.1 ≫ HomologicalComplex.cylinder.desc f g h).f i⟩
noncomputable abbrev CochainEndpointPathSecond {X : Type} [SmallCategory X] [Abelian X] (x : CochainEndpoints X) : ArrowsOf X := let f := x.2.2.1; let g := x.2.2.2.1; let h := x.2.2.2.2.1; let i := x.2.2.2.2.2; ⟨_,_,(HomologicalComplex.pathObject.lift f g h ≫ HomologicalComplex.pathObject.π₁ x.2.1).f i⟩
end
section
open CategoryTheory CategoryTheory.Limits CategoryTheory.ShortComplex
/-- Stalk extension datum. -/
noncomputable abbrev StalkExtensionIndex (X : Type) [SmallCategory X] [Abelian X] : Type :=
  X × ℤ × ℕ
noncomputable abbrev StalkExtensionForward {X : Type} [SmallCategory X] [Abelian X] (x : StalkExtensionIndex X) : ArrowsOf X := let e := ComplexShape.embeddingUpIntGE x.2.1; let i := x.2.2; ⟨_,_,(HomologicalComplex.extendSingleIso e x.1 i _ rfl).hom.f (e.f i)⟩
noncomputable abbrev StalkExtensionThroughObject {X : Type} [SmallCategory X] [Abelian X] (x : StalkExtensionIndex X) : ArrowsOf X := let e := ComplexShape.embeddingUpIntGE x.2.1; let i := x.2.2; ⟨_,_,(((HomologicalComplex.single X (.up ℕ) i).obj x.1).extendXIso e (i := i) rfl).hom ≫ (HomologicalComplex.singleObjXSelf (.up ℕ) i x.1).hom ≫ (HomologicalComplex.singleObjXSelf (.up ℤ) (e.f i) x.1).inv⟩
end
section
open CategoryTheory CategoryTheory.Limits CategoryTheory.ShortComplex
/-- Cochain restriction interval. -/
noncomputable abbrev RestrictionDegreeTriple (X : Type) [SmallCategory X] [Abelian X] : Type :=
  CochainComplex X ℤ × ℤ × ℕ
noncomputable abbrev RestrictionShortMiddle {X : Type} [SmallCategory X] [Abelian X] (x : RestrictionDegreeTriple X) : ArrowsOf X := let e := ComplexShape.embeddingUpIntGE x.2.1; let i := x.2.2; ⟨_,_,(HomologicalComplex.restriction.sc'Iso x.1 e i (i+1) (i+2) rfl rfl rfl ((ComplexShape.up ℤ).prev_eq' (e.rel (show (ComplexShape.up ℕ).Rel i (i+1) from rfl))) ((ComplexShape.up ℤ).next_eq' (e.rel (show (ComplexShape.up ℕ).Rel (i+1) (i+2) from rfl)))).hom.τ₂⟩
noncomputable abbrev RestrictionSingleMiddle {X : Type} [SmallCategory X] [Abelian X] (x : RestrictionDegreeTriple X) : ArrowsOf X := let e := ComplexShape.embeddingUpIntGE x.2.1; let i := x.2.2; ⟨_,_,(x.1.restrictionXIso e (i := i+1) rfl).hom⟩
end
section
open CategoryTheory CategoryTheory.Limits CategoryTheory.ShortComplex
/-- Cochain extension interval. -/
noncomputable abbrev ExtensionWindow (X : Type) [SmallCategory X] [Abelian X] : Type :=
  CochainComplex X ℕ × ℤ × ℕ
noncomputable abbrev WindowExtendedCycles {X : Type} [SmallCategory X] [Abelian X] (x : ExtensionWindow X) : ArrowsOf X := let e := ComplexShape.embeddingUpIntGE x.2.1; let i := x.2.2; let K := x.1; ⟨_,_,(HomologicalComplex.extend.leftHomologyData K e (j := i+1) rfl ((ComplexShape.up ℕ).prev_eq' (show (ComplexShape.up ℕ).Rel i (i+1) from rfl)) ((ComplexShape.up ℤ).prev_eq' (e.rel (show (ComplexShape.up ℕ).Rel i (i+1) from rfl))) ((ComplexShape.up ℕ).next_eq' (show (ComplexShape.up ℕ).Rel (i+1) (i+2) from rfl)) ((ComplexShape.up ℤ).next_eq' (e.rel (show (ComplexShape.up ℕ).Rel (i+1) (i+2) from rfl)))  (LeftHomologyData.ofHasKernelOfHasCokernel (K.sc' i (i+1) (i+2)))).i⟩
noncomputable abbrev WindowExtendedForkCycles {X : Type} [SmallCategory X] [Abelian X] (x : ExtensionWindow X) : ArrowsOf X := let e := ComplexShape.embeddingUpIntGE x.2.1; let i := x.2.2; let K := x.1; ⟨_,_,(HomologicalComplex.extend.leftHomologyData.kernelFork K e (j := i+1) rfl ((ComplexShape.up ℕ).next_eq' (show (ComplexShape.up ℕ).Rel (i+1) (i+2) from rfl)) ((ComplexShape.up ℤ).next_eq' (e.rel (show (ComplexShape.up ℕ).Rel (i+1) (i+2) from rfl))) (KernelFork.ofι (kernel.ι (K.d (i+1) (i+2))) (kernel.condition _))).ι⟩
noncomputable abbrev WindowExtendedOpcycles {X : Type} [SmallCategory X] [Abelian X] (x : ExtensionWindow X) : ArrowsOf X := let e := ComplexShape.embeddingUpIntGE x.2.1; let i := x.2.2; let K := x.1; ⟨_,_,(HomologicalComplex.extend.rightHomologyData K e (j := i+1) rfl ((ComplexShape.up ℕ).prev_eq' (show (ComplexShape.up ℕ).Rel i (i+1) from rfl)) ((ComplexShape.up ℤ).prev_eq' (e.rel (show (ComplexShape.up ℕ).Rel i (i+1) from rfl))) ((ComplexShape.up ℕ).next_eq' (show (ComplexShape.up ℕ).Rel (i+1) (i+2) from rfl)) ((ComplexShape.up ℤ).next_eq' (e.rel (show (ComplexShape.up ℕ).Rel (i+1) (i+2) from rfl)))  (RightHomologyData.ofHasCokernelOfHasKernel (K.sc' i (i+1) (i+2)))).p⟩
noncomputable abbrev WindowExtendedForkOpcycles {X : Type} [SmallCategory X] [Abelian X] (x : ExtensionWindow X) : ArrowsOf X := let e := ComplexShape.embeddingUpIntGE x.2.1; let i := x.2.2; let K := x.1; ⟨_,_,(HomologicalComplex.extend.rightHomologyData.cokernelCofork K e (j := i+1) rfl ((ComplexShape.up ℕ).prev_eq' (show (ComplexShape.up ℕ).Rel i (i+1) from rfl)) ((ComplexShape.up ℤ).prev_eq' (e.rel (show (ComplexShape.up ℕ).Rel i (i+1) from rfl))) (CokernelCofork.ofπ (cokernel.π (K.d i (i+1))) (cokernel.condition _))).π⟩
end
section
open CategoryTheory CategoryTheory.Limits CategoryTheory.ShortComplex
/-- Cochain homology sequence datum. -/
noncomputable abbrev HomologySequenceDegree (X : Type) [SmallCategory X] [Abelian X] : Type :=
  CochainComplex X ℤ × ℤ
noncomputable abbrev HomologySequenceFirst {X : Type} [SmallCategory X] [Abelian X] (x : HomologySequenceDegree X) : ArrowsOf X := let K := x.1; let i := x.2; ⟨_,_,(HomologicalComplex.HomologySequence.composableArrows₃ K i (i+1)).map' 0 1⟩
noncomputable abbrev HomologySequenceFirstTerm {X : Type} [SmallCategory X] [Abelian X] (x : HomologySequenceDegree X) : ArrowsOf X := let K := x.1; let i := x.2; ⟨_,_,K.homologyι i⟩
noncomputable abbrev HomologySequenceMiddle {X : Type} [SmallCategory X] [Abelian X] (x : HomologySequenceDegree X) : ArrowsOf X := let K := x.1; let i := x.2; ⟨_,_,(HomologicalComplex.HomologySequence.composableArrows₃ K i (i+1)).map' 1 2⟩
noncomputable abbrev HomologySequenceMiddleTerm {X : Type} [SmallCategory X] [Abelian X] (x : HomologySequenceDegree X) : ArrowsOf X := let K := x.1; let i := x.2; ⟨_,_,K.opcyclesToCycles i (i+1)⟩
noncomputable abbrev HomologySequenceLast {X : Type} [SmallCategory X] [Abelian X] (x : HomologySequenceDegree X) : ArrowsOf X := let K := x.1; let i := x.2; ⟨_,_,(HomologicalComplex.HomologySequence.composableArrows₃ K i (i+1)).map' 2 3⟩
noncomputable abbrev HomologySequenceLastTerm {X : Type} [SmallCategory X] [Abelian X] (x : HomologySequenceDegree X) : ArrowsOf X := let K := x.1; let i := x.2; ⟨_,_,K.homologyπ (i+1)⟩
end
section
open CategoryTheory CategoryTheory.Limits CategoryTheory.ShortComplex
/-- Covariant extension datum. -/
noncomputable abbrev ExtCovariantInput (X : Type) [SmallCategory X] [Abelian X] : Type :=
  let _ := HasExt.standard X; Σ U V W : X, Σ n : ℕ, Abelian.Ext.{0} U V n × (V ⟶ W)
noncomputable abbrev ExtObjectwiseImage {X : Type} [SmallCategory X] [Abelian X] (x : ExtCovariantInput X) : JEExtClassOf X := let _ := HasExt.standard X; let U := x.1; let n := x.2.2.2.1; let y := x.2.2.2.2; ⟨U,x.2.2.1,n,(Abelian.extFunctorObj.{0} U n).map y.2 y.1⟩
noncomputable abbrev ExtBifunctorImage {X : Type} [SmallCategory X] [Abelian X] (x : ExtCovariantInput X) : JEExtClassOf X := let _ := HasExt.standard X; let U := x.1; let n := x.2.2.2.1; let y := x.2.2.2.2; ⟨U,x.2.2.1,n,((Abelian.extFunctor.{0} (C := X) n).obj (Opposite.op U)).map y.2 y.1⟩
end
section
open CategoryTheory CategoryTheory.Limits CategoryTheory.ShortComplex
attribute [local instance] HasDerivedCategory.standard
/-- Derived stalk datum. -/
noncomputable abbrev DerivedStalkDatum (X : Type) [SmallCategory X] [Abelian X] : Type :=
  X × ℤ
/-- Derived comparison arrow. -/
noncomputable abbrev DerivedArrowComparison (X : Type) [SmallCategory X] [Abelian X] : Type :=
  Arrow (DerivedCategory X)
noncomputable abbrev DerivedStalkComparison {X : Type} [SmallCategory X] [Abelian X] (x : DerivedStalkDatum X) : DerivedArrowComparison X := Arrow.mk ((DerivedCategory.Plus.singleFunctorιIso X x.2).hom.app x.1)
noncomputable abbrev DerivedStalkIdentity {X : Type} [SmallCategory X] [Abelian X] (x : DerivedStalkDatum X) : DerivedArrowComparison X := Arrow.mk (𝟙 (((DerivedCategory.singleFunctors X).functor x.2).obj x.1))
/-- Bounded below homotopy object. -/
noncomputable abbrev BoundedBelowHomotopyObject (X : Type) [SmallCategory X] [Abelian X] : Type :=
  HomotopyCategory.Plus X
noncomputable abbrev DerivedPlusComparison {X : Type} [SmallCategory X] [Abelian X] (x : BoundedBelowHomotopyObject X) : DerivedArrowComparison X := Arrow.mk ((DerivedCategory.Plus.QhCompιIsoιCompQh X).hom.app x)
noncomputable abbrev DerivedPlusIdentity {X : Type} [SmallCategory X] [Abelian X] (x : BoundedBelowHomotopyObject X) : DerivedArrowComparison X := Arrow.mk (𝟙 (DerivedCategory.Qh.obj ((HomotopyCategory.Plus.ι X).obj x)))
end
section
open CategoryTheory CochainComplex CochainComplex.HomComplex
/-- Cochain cocycle datum. -/
noncomputable abbrev CocycleClassInput (X : Type) [SmallCategory X] [Abelian X] : Type :=
  Σ P Q : CochainComplex X ℤ, Σ n : ℤ, Cocycle P Q n
/-- Shifted homotopy morphism. -/
noncomputable abbrev CocycleClassMap (X : Type) [SmallCategory X] [Abelian X] : Type :=
  Σ P Q : CochainComplex X ℤ, Σ n : ℤ, ((HomotopyCategory.quotient X _).obj P ⟶ (HomotopyCategory.quotient X _).obj (Q⟦n⟧))
/-- Cochain cohomology class. -/
noncomputable abbrev CocycleClassValue (X : Type) [SmallCategory X] [Abelian X] : Type :=
  Σ P Q : CochainComplex X ℤ, Σ n : ℤ, CohomologyClass P Q n
noncomputable abbrev CocycleClassArrow {X : Type} [SmallCategory X] [Abelian X] (x : CocycleClassInput X) : CocycleClassMap X := let z := x.2.2.2; ⟨x.1,x.2.1,x.2.2.1,CohomologyClass.toHom (CohomologyClass.mk z)⟩
noncomputable abbrev CocycleClassQuotient {X : Type} [SmallCategory X] [Abelian X] (x : CocycleClassInput X) : CocycleClassMap X := let z := x.2.2.2; ⟨x.1,x.2.1,x.2.2.1,(HomotopyCategory.quotient X _).map (Cocycle.equivHomShift.symm z)⟩
noncomputable abbrev CocycleClassAdjacent {X : Type} [SmallCategory X] [Abelian X] (x : CocycleClassInput X) : CocycleClassValue X := let z := x.2.2.2; ⟨x.1,x.2.1,x.2.2.1,(leftHomologyData x.1 x.2.1 x.2.2.1).π z⟩
noncomputable abbrev CocycleClassTriple {X : Type} [SmallCategory X] [Abelian X] (x : CocycleClassInput X) : CocycleClassValue X := let z := x.2.2.2; ⟨x.1,x.2.1,x.2.2.1,(leftHomologyData' x.1 x.2.1 (x.2.2.1-1) x.2.2.1 (x.2.2.1+1) (by omega) rfl).π z⟩
end
/-- an intertwiner -/
abbrev JBIntertwinerModule : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ M : Type, Σ m : AddCommGroup M, letI := m; Σ a : Module R M, letI := a; Σ G : Type, Σ g : Group G, letI := g; Σ ρ : Representation R G M, Σ σ : Representation R G M, ρ.IntertwiningMap σ
noncomputable abbrev JBIntertwinerModuleProperty (x : JBIntertwinerModule) : Prop := by
  rcases x with ⟨R,r,M,m,a,G,g,ρ,σ,x⟩
  exact let e := Representation.IntertwiningMap.equivLinearMapAsModule ρ σ; e.symm (e x) = x
/-- an intertwining endomorphism -/
abbrev JBIntertwinerEnd : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ M : Type, Σ m : AddCommGroup M, letI := m; Σ a : Module R M, letI := a; Σ G : Type, Σ g : Group G, letI := g; Σ ρ : Representation R G M, ρ.IntertwiningMap ρ
noncomputable abbrev JBIntertwinerEndProperty (x : JBIntertwinerEnd) : Prop := by
  rcases x with ⟨R,r,M,m,a,G,g,ρ,x⟩
  exact let e := Representation.IntertwiningMap.equivAlgEnd ρ; e.symm (e x) = x
/-- two intertwiners between the same representations -/
abbrev JBIntertwinerAdd0 : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ M : Type, Σ m : AddCommGroup M, letI := m; Σ a : Module R M, letI := a; Σ G : Type, Σ g : Group G, letI := g; Σ ρ : Representation R G M, Σ σ : Representation R G M, ρ.IntertwiningMap σ × ρ.IntertwiningMap σ
noncomputable abbrev JBIntertwinerAdd0Property (x : JBIntertwinerAdd0) : Prop := by
  rcases x with ⟨R,r,M,m,a,G,g,ρ,σ,x,y⟩
  exact let f := Representation.IntertwiningMap.coeFnAddMonoidHom ρ σ; f (x+y) = f x + f y
/-- two intertwiners between the same representations -/
abbrev JBIntertwinerAdd1 : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ M : Type, Σ m : AddCommGroup M, letI := m; Σ a : Module R M, letI := a; Σ G : Type, Σ g : Group G, letI := g; Σ ρ : Representation R G M, Σ σ : Representation R G M, ρ.IntertwiningMap σ × ρ.IntertwiningMap σ
noncomputable abbrev JBIntertwinerAdd1Property (x : JBIntertwinerAdd1) : Prop := by
  rcases x with ⟨R,r,M,m,a,G,g,ρ,σ,x,y⟩
  exact let f := Representation.IntertwiningMap.toLinearMapl ρ σ; f (x+y) = f x + f y
/-- two intertwiners and an input vector -/
abbrev JBIntertwinerProd : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ M : Type, Σ m : AddCommGroup M, letI := m; Σ a : Module R M, letI := a; Σ G : Type, Σ g : Group G, letI := g; Σ ρ : Representation R G M, Σ σ : Representation R G M, ρ.IntertwiningMap σ × ρ.IntertwiningMap σ × M
noncomputable abbrev JBIntertwinerProdProperty (x : JBIntertwinerProd) : Prop := by
  rcases x with ⟨R,r,M,m,a,G,g,ρ,σ,f,h,x⟩
  exact (f.prod h) x = (f x,h x)
/-- two composable intertwiners and a vector -/
abbrev JBIntertwinerComp : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ M : Type, Σ m : AddCommGroup M, letI := m; Σ a : Module R M, letI := a; Σ G : Type, Σ g : Group G, letI := g; Σ ρ : Representation R G M, Σ σ : Representation R G M, ρ.IntertwiningMap σ × σ.IntertwiningMap ρ × M
noncomputable abbrev JBIntertwinerCompProperty (x : JBIntertwinerComp) : Prop := by
  rcases x with ⟨R,r,M,m,a,G,g,ρ,σ,f,h,x⟩
  exact Representation.IntertwiningMap.llcomp ρ σ ρ h f x = h (f x)
/-- a central group element and a vector -/
abbrev JBCentralGroupAction : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ M : Type, Σ m : AddCommGroup M, letI := m; Σ a : Module R M, letI := a; Σ G : Type, Σ g : Group G, letI := g; Σ _ρ : Representation R G M, ↥(Submonoid.center G) × M
noncomputable abbrev JBCentralGroupActionProperty (x : JBCentralGroupAction) : Prop := by
  rcases x with ⟨R,r,M,m,a,G,g,ρ,z,x⟩
  exact Representation.IntertwiningMap.centralMul ρ z.val z.property x = ρ z.val x
/-- two central elements of a group algebra -/
abbrev JBCentralAlgebraAction : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ M : Type, Σ m : AddCommGroup M, letI := m; Σ a : Module R M, letI := a; Σ G : Type, Σ g : Group G, letI := g; Σ _ρ : Representation R G M, ↥(Submonoid.center (MonoidAlgebra R G)) × ↥(Submonoid.center (MonoidAlgebra R G))
noncomputable abbrev JBCentralAlgebraActionProperty (x : JBCentralAlgebraAction) : Prop := by
  rcases x with ⟨R,r,M,m,a,G,g,ρ,x,y⟩
  exact let f := Representation.IntertwiningMap.centralAlgebraMulHom ρ; f (x*y) = f x * f y
/-- a bijective intertwiner and a vector -/
abbrev JBIntertwinerBijective : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ M : Type, Σ m : AddCommGroup M, letI := m; Σ a : Module R M, letI := a; Σ G : Type, Σ g : Group G, letI := g; Σ ρ : Representation R G M, Σ σ : Representation R G M, Σ f : ρ.IntertwiningMap σ, PLift (Function.Bijective f) × M
noncomputable abbrev JBIntertwinerBijectiveProperty (x : JBIntertwinerBijective) : Prop := by
  rcases x with ⟨R,r,M,m,a,G,g,ρ,σ,f,⟨h⟩,x⟩
  exact let e := (Representation.IntertwiningMap.ofBijective f h).toLinearEquiv; e.symm (e x) = x
/-- a linear map on a finite dimensional representation space -/
abbrev JBDualTensorComparison : Type _ := Σ R : Type, Σ r : Field R, letI := r; Σ M : Type, Σ m : AddCommGroup M, letI := m; Σ a : Module R M, letI := a; Σ G : Type, Σ g : Group G, letI := g; Σ _ρ : Representation R G M, Σ _σ : Representation R G M, PLift (FiniteDimensional R M) × (M →ₗ[R] M)
noncomputable abbrev JBDualTensorComparisonProperty (x : JBDualTensorComparison) : Prop := by
  rcases x with ⟨R,r,M,m,a,G,g,ρ,σ,⟨h⟩,x⟩
  exact let e := (Representation.Equiv.dualTensorHom ρ σ).toLinearEquiv; e (e.symm x) = x
/-- an equivariant linear map and a vector -/
abbrev JBEquivariantLinearAction : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ M : Type, Σ m : AddCommGroup M, letI := m; Σ a : Module R M, letI := a; Σ G : Type, Σ g : Group G, letI := g; Σ ρ : Representation R G M, Σ σ : Representation R G M, Σ f : M →ₗ[R] M, PLift (∀ z x, f (ρ z x) = σ z (f x)) × M
noncomputable abbrev JBEquivariantLinearActionProperty (x : JBEquivariantLinearAction) : Prop := by
  rcases x with ⟨R,r,M,m,a,G,g,ρ,σ,f,⟨h⟩,x⟩
  exact f.intertwiningMap_of_isIntertwiningMap ρ σ h x = f x
/-- an equivariant linear equivalence and a vector -/
abbrev JBEquivariantLinearIso : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ M : Type, Σ m : AddCommGroup M, letI := m; Σ a : Module R M, letI := a; Σ G : Type, Σ g : Group G, letI := g; Σ ρ : Representation R G M, Σ σ : Representation R G M, Σ e : M ≃ₗ[R] M, PLift (∀ z, e.toLinearMap.comp (ρ z) = (σ z).comp e.toLinearMap) × M
noncomputable abbrev JBEquivariantLinearIsoProperty (x : JBEquivariantLinearIso) : Prop := by
  rcases x with ⟨R,r,M,m,a,G,g,ρ,σ,e,⟨h⟩,x⟩
  exact Representation.Equiv.mk (ρ := ρ) (σ := σ) e h x = e x
/-- a central group algebra element and a vector -/
abbrev JBCentralAlgebraEvaluation : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ M : Type, Σ m : AddCommGroup M, letI := m; Σ a : Module R M, letI := a; Σ G : Type, Σ g : Group G, letI := g; Σ _ρ : Representation R G M, ↥(Submonoid.center (MonoidAlgebra R G)) × M
noncomputable abbrev JBCentralAlgebraEvaluationProperty (x : JBCentralAlgebraEvaluation) : Prop := by
  rcases x with ⟨R,r,M,m,a,G,g,ρ,z,x⟩
  exact Representation.IntertwiningMap.centralAlgebraMul ρ z.property x = ρ.asAlgebraHom z.val x
/-- a normal subgroup, a group element and a vector -/
abbrev JBCoinvariantProjection0 : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ M : Type, Σ m : AddCommGroup M, letI := m; Σ a : Module R M, letI := a; Σ G : Type, Σ g : Group G, letI := g; Σ _ρ : Representation R G M, Σ H : Subgroup G, PLift H.Normal × G × M
noncomputable abbrev JBCoinvariantProjection0Property (x : JBCoinvariantProjection0) : Prop := by
  rcases x with ⟨R,r,M,m,a,G,g,ρ,H,⟨h⟩,z,x⟩
  exact ρ.toCoinvariants H z (ρ.toCoinvariantsMkQ H x) = ρ.toCoinvariantsMkQ H (ρ z x)
/-- a normal subgroup, a group element and a vector -/
abbrev JBCoinvariantProjection1 : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ M : Type, Σ m : AddCommGroup M, letI := m; Σ a : Module R M, letI := a; Σ G : Type, Σ g : Group G, letI := g; Σ _ρ : Representation R G M, Σ H : Subgroup G, PLift H.Normal × G × M
noncomputable abbrev JBCoinvariantProjection1Property (x : JBCoinvariantProjection1) : Prop := by
  rcases x with ⟨R,r,M,m,a,G,g,ρ,H,⟨h⟩,z,x⟩
  exact ρ.quotientToCoinvariants H (z : G ⧸ H) (ρ.toCoinvariantsMkQ H x) = ρ.toCoinvariantsMkQ H (ρ z x)
/-- a finitely supported family of coinvariants -/
abbrev JBCoinvariantFamily : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ M : Type, Σ m : AddCommGroup M, letI := m; Σ a : Module R M, letI := a; Σ G : Type, Σ g : Group G, letI := g; Σ ρ : Representation R G M, Σ I : Type, Σ d : DecidableEq I, letI := d; I →₀ Representation.Coinvariants ρ
noncomputable abbrev JBCoinvariantFamilyProperty (x : JBCoinvariantFamily) : Prop := by
  rcases x with ⟨R,r,M,m,a,G,g,ρ,I,d,x⟩
  exact let e := Representation.coinvariantsFinsuppLEquiv ρ I; e (e.symm x) = x
/-- a coinvariant of a finitely supported family -/
abbrev JBFamilyCoinvariantMaps : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ M : Type, Σ m : AddCommGroup M, letI := m; Σ a : Module R M, letI := a; Σ G : Type, Σ g : Group G, letI := g; Σ ρ : Representation R G M, Σ I : Type, Σ d : DecidableEq I, letI := d; Representation.Coinvariants (ρ.finsupp I)
noncomputable abbrev JBFamilyCoinvariantMapsProperty (x : JBFamilyCoinvariantMaps) : Prop := by
  rcases x with ⟨R,r,M,m,a,G,g,ρ,I,d,x⟩
  exact Representation.finsuppToCoinvariants ρ I (Representation.coinvariantsToFinsupp ρ I x) = x
/-- a vector in a representation -/
abbrev JBRegularCoinvariant : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ M : Type, Σ m : AddCommGroup M, letI := m; Σ a : Module R M, letI := a; Σ G : Type, Σ g : Group G, letI := g; Σ _ρ : Representation R G M, M
noncomputable abbrev JBRegularCoinvariantProperty (x : JBRegularCoinvariant) : Prop := by
  rcases x with ⟨R,r,M,m,a,G,g,ρ,x⟩
  exact let e := Representation.coinvariantsTprodLeftRegularLEquiv ρ; e (e.symm x) = x
/-- a vector and a scaled basis element of the regular representation -/
abbrev JBRegularCoinvariantTensor : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ M : Type, Σ m : AddCommGroup M, letI := m; Σ a : Module R M, letI := a; Σ G : Type, Σ g : Group G, letI := g; Σ _ρ : Representation R G M, M × G × R
noncomputable abbrev JBRegularCoinvariantTensorProperty (x : JBRegularCoinvariantTensor) : Prop := by
  rcases x with ⟨R,r,M,m,a,G,g,ρ,x,z,c⟩
  exact Representation.ofCoinvariantsTprodLeftRegular ρ (Representation.Coinvariants.mk _ (TensorProduct.tmul R x (MonoidAlgebra.single z c))) = c • ρ z⁻¹ x
/-- an element and a vector fixed by a normal subgroup -/
abbrev JBNormalInvariantAction0 : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ M : Type, Σ m : AddCommGroup M, letI := m; Σ a : Module R M, letI := a; Σ G : Type, Σ g : Group G, letI := g; Σ ρ : Representation R G M, Σ H : Subgroup G, PLift H.Normal × G × ↥(Representation.invariants (ρ.comp H.subtype))
noncomputable abbrev JBNormalInvariantAction0Property (x : JBNormalInvariantAction0) : Prop := by
  rcases x with ⟨R,r,M,m,a,G,g,ρ,H,⟨h⟩,z,x⟩
  exact (ρ.toInvariants H z x).val = ρ z x.val
/-- an element and a vector fixed by a normal subgroup -/
abbrev JBNormalInvariantAction1 : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ M : Type, Σ m : AddCommGroup M, letI := m; Σ a : Module R M, letI := a; Σ G : Type, Σ g : Group G, letI := g; Σ ρ : Representation R G M, Σ H : Subgroup G, PLift H.Normal × G × ↥(Representation.invariants (ρ.comp H.subtype))
noncomputable abbrev JBNormalInvariantAction1Property (x : JBNormalInvariantAction1) : Prop := by
  rcases x with ⟨R,r,M,m,a,G,g,ρ,H,⟨h⟩,z,x⟩
  exact ρ.quotientToInvariants_lift H (ρ.quotientToInvariants H (z : G ⧸ H) x) = ρ z x.val
/-- an intertwiner between two representations -/
abbrev JBHomSpaceInvariant : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ M : Type, Σ m : AddCommGroup M, letI := m; Σ a : Module R M, letI := a; Σ G : Type, Σ g : Group G, letI := g; Σ ρ : Representation R G M, Σ σ : Representation R G M, ρ.IntertwiningMap σ
noncomputable abbrev JBHomSpaceInvariantProperty (x : JBHomSpaceInvariant) : Prop := by
  rcases x with ⟨R,r,M,m,a,G,g,ρ,σ,x⟩
  exact let e := Representation.invariantsEquivIntertwiningMap ρ σ; e (e.symm x) = x
/-- a finite group of invertible order and an element -/
abbrev JBGroupAverage : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ G : Type, Σ g : Group G, letI := g; Σ d : Fintype G, letI := d; Invertible (Fintype.card G : R) × G
noncomputable abbrev JBGroupAverageProperty (x : JBGroupAverage) : Prop := by
  rcases x with ⟨R,r,G,g,d,h,z⟩
  exact MonoidAlgebra.single z (1 : R) * GroupAlgebra.average R G = GroupAlgebra.average R G
/-- a morphism of representations -/
abbrev JBRepHomModel : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ G : Type, Σ g : Group G, letI := g; Σ A : Rep.{0} R G, Σ B : Rep.{0} R G, Quiver.Hom A B
noncomputable abbrev JBRepHomModelProperty (x : JBRepHomModel) : Prop := by
  rcases x with ⟨R,r,G,g,A,B,x⟩
  exact let e := Rep.homEquiv (A := A) (B := B); e.symm (e x) = x
/-- a linear intertwiner -/
abbrev JBRepLinearHomModel : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ G : Type, Σ g : Group G, letI := g; Σ A : Rep.{0} R G, Σ B : Rep.{0} R G, A.ρ.IntertwiningMap B.ρ
noncomputable abbrev JBRepLinearHomModelProperty (x : JBRepLinearHomModel) : Prop := by
  rcases x with ⟨R,r,G,g,A,B,x⟩
  exact let e := Rep.homLinearEquiv A B; e (e.symm x) = x
/-- a morphism of representations -/
abbrev JBRepHomProjection : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ G : Type, Σ g : Group G, letI := g; Σ A : Rep.{0} R G, Σ B : Rep.{0} R G, Quiver.Hom A B
noncomputable abbrev JBRepHomProjectionProperty (x : JBRepHomProjection) : Prop := by
  rcases x with ⟨R,r,G,g,A,B,f⟩
  exact Rep.Hom.Simps.hom (A := A) (B := B) f = Rep.homEquiv f
/-- a representation morphism -/
abbrev JBInvariantMapRep0 : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ G : Type, Σ g : Group G, letI := g; Σ A : Rep.{0} R G, Σ B : Rep.{0} R G, Quiver.Hom A B
noncomputable abbrev JBInvariantMapRep0Property (x : JBInvariantMapRep0) : Prop := by
  rcases x with ⟨R,r,G,g,A,B,x⟩
  exact let e := Representation.linHom.invariantsEquivRepHom A B; e (e.symm x) = x
/-- a representation morphism -/
abbrev JBInvariantMapRep1 : Type _ := Σ R : Type, Σ r : Field R, letI := r; Σ G : Type, Σ g : Group G, letI := g; Σ A : FDRep.{0} R G, Σ B : FDRep.{0} R G, Quiver.Hom A B
noncomputable abbrev JBInvariantMapRep1Property (x : JBInvariantMapRep1) : Prop := by
  rcases x with ⟨R,r,G,g,A,B,x⟩
  exact let e := Representation.linHom.invariantsEquivFDRepHom A B; e (e.symm x) = x
/-- one vector of the first representation and two of the second -/
abbrev JBRepTensorQuot : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ G : Type, Σ g : Group G, letI := g; Σ A : Rep.{0} R G, Σ B : Rep.{0} R G, A × B × B
noncomputable abbrev JBRepTensorQuotProperty (x : JBRepTensorQuot) : Prop := by
  rcases x with ⟨R,r,G,g,A,B,z,x,y⟩
  exact let f := Rep.coinvariantsTensorMk A B z; f (x+y) = f x + f y
/-- a finitely supported family of representation vectors -/
abbrev JBRepTensorFree : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ G : Type, Σ g : Group G, letI := g; Σ A : Rep.{0} R G, Σ I : Type, Σ d : DecidableEq I, letI := d; I →₀ A
noncomputable abbrev JBRepTensorFreeProperty (x : JBRepTensorFree) : Prop := by
  rcases x with ⟨R,r,G,g,A,I,d,x⟩
  exact Rep.coinvariantsTensorFreeToFinsupp A I (Rep.finsuppToCoinvariantsTensorFree A I x) = x
/-- a subgroup invariant vector and a group element -/
abbrev JBBundledInvariant0 : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ G : Type, Σ g : Group G, letI := g; Σ A : Rep.{0} R G, Σ H : Subgroup G, PLift H.Normal × G × ↥(Representation.invariants (A.ρ.comp H.subtype))
noncomputable abbrev JBBundledInvariant0Property (x : JBBundledInvariant0) : Prop := by
  rcases x with ⟨R,r,G,g,A,H,⟨h⟩,z,x⟩
  exact ((Rep.toInvariants A H).ρ z x).val = A.ρ z x.val
/-- a subgroup invariant vector and a group element -/
abbrev JBBundledInvariant1 : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ G : Type, Σ g : Group G, letI := g; Σ A : Rep.{0} R G, Σ H : Subgroup G, PLift H.Normal × G × ↥(Representation.invariants (A.ρ.comp H.subtype))
noncomputable abbrev JBBundledInvariant1Property (x : JBBundledInvariant1) : Prop := by
  rcases x with ⟨R,r,G,g,A,H,⟨h⟩,z,x⟩
  exact ((Rep.quotientToInvariants A H).ρ (z : G ⧸ H) x).val = A.ρ z x.val
/-- a normal subgroup, a group element and a vector -/
abbrev JBRepCoinvariantProjection : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ G : Type, Σ g : Group G, letI := g; Σ A : Rep.{0} R G, Σ H : Subgroup G, PLift H.Normal × G × A
noncomputable abbrev JBRepCoinvariantProjectionProperty (x : JBRepCoinvariantProjection) : Prop := by
  rcases x with ⟨R,r,G,g,A,H,⟨h⟩,z,x⟩
  exact (Rep.quotientToCoinvariants A H).ρ (z : G ⧸ H) (A.ρ.toCoinvariantsMkQ H x) = A.ρ.toCoinvariantsMkQ H (A.ρ z x)
/-- a kernel vector and a group element -/
abbrev JBRepCoinvariantKernel : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ G : Type, Σ g : Group G, letI := g; Σ A : Rep.{0} R G, Σ H : Subgroup G, Σ h : PLift H.Normal, letI := h.down; G × ↥(Rep.toCoinvariantsKer A H)
noncomputable abbrev JBRepCoinvariantKernelProperty (x : JBRepCoinvariantKernel) : Prop := by
  rcases x with ⟨R,r,G,g,A,H,⟨h⟩,z,x⟩
  exact ((Rep.toCoinvariantsKer A H).ρ z x).val = (A.ρ.toCoinvariantsKer H z x).val
/-- a stable submodule, a group element and a vector -/
abbrev JBRepRestricted0 : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ G : Type, Σ g : Group G, letI := g; Σ A : Rep.{0} R G, Σ W : Submodule R A, PLift (∀ z, W ≤ W.comap (A.ρ z)) × G × ↥W
noncomputable abbrev JBRepRestricted0Property (x : JBRepRestricted0) : Prop := by
  rcases x with ⟨R,r,G,g,A,W,⟨h⟩,z,x⟩
  exact (Rep.subtype A W h).hom ((Rep.subrepresentation A W h).ρ z x) = A.ρ z x.val
/-- a stable submodule, a group element and a vector -/
abbrev JBRepRestricted1 : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ G : Type, Σ g : Group G, letI := g; Σ A : Rep.{0} R G, Σ W : Submodule R A, PLift (∀ z, W ≤ W.comap (A.ρ z)) × G × A
noncomputable abbrev JBRepRestricted1Property (x : JBRepRestricted1) : Prop := by
  rcases x with ⟨R,r,G,g,A,W,⟨h⟩,z,x⟩
  exact (Rep.quotient A W h).ρ z ((Rep.mkQ A W h).hom x) = (Rep.mkQ A W h).hom (A.ρ z x)
/-- an algebra automorphism and an element -/
abbrev JBRepAlgebraAut0 : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ S : Type, Σ s : CommRing S, letI := s; Σ a : Algebra R S, letI := a; (S ≃ₐ[R] S) × S
noncomputable abbrev JBRepAlgebraAut0Property (x : JBRepAlgebraAut0) : Prop := by
  rcases x with ⟨R,r,S,s,a,f,x⟩
  exact (Rep.ofAlgebraAut R S).ρ f x = f x
/-- an algebra automorphism and a unit -/
abbrev JBRepAlgebraAut1 : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ S : Type, Σ s : CommRing S, letI := s; Σ a : Algebra R S, letI := a; (S ≃ₐ[R] S) × Sˣ
noncomputable abbrev JBRepAlgebraAut1Property (x : JBRepAlgebraAut1) : Prop := by
  rcases x with ⟨R,r,S,s,a,f,x⟩
  exact (Additive.toMul ((Rep.ofAlgebraAutOnUnits R S).ρ f (Additive.ofMul x))).val = f x.val
/-- a vector in a representation -/
abbrev JBRepRegularHom : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ G : Type, Σ g : Group G, letI := g; Σ A : Rep.{0} R G, A
noncomputable abbrev JBRepRegularHomProperty (x : JBRepRegularHom) : Prop := by
  rcases x with ⟨R,r,G,g,A,x⟩
  exact let e := Rep.leftRegularHomEquiv A; e (e.symm x) = x
/-- a vector and a scaled group basis element -/
abbrev JBRepRegularValue : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ G : Type, Σ g : Group G, letI := g; Σ A : Rep.{0} R G, A × G × R
noncomputable abbrev JBRepRegularValueProperty (x : JBRepRegularValue) : Prop := by
  rcases x with ⟨R,r,G,g,A,x,z,c⟩
  exact (Rep.leftRegularHom A x).hom (MonoidAlgebra.single z c) = c • A.ρ z x
/-- a family of vectors and a scaled group basis element -/
abbrev JBRepFreeValue : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ G : Type, Σ g : Group G, letI := g; Σ A : Rep.{0} R G, Σ I : Type, (I → A) × I × G × R
noncomputable abbrev JBRepFreeValueProperty (x : JBRepFreeValue) : Prop := by
  rcases x with ⟨R,r,G,g,A,I,f,i,z,c⟩
  exact (Rep.freeLift R G A f).hom (Finsupp.single i (MonoidAlgebra.single z c)) = c • A.ρ z (f i)
/-- a representation trivial on a normal subgroup, an element and a vector -/
abbrev JBRepNormalQuot : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ G : Type, Σ g : Group G, letI := g; Σ A : Rep.{0} R G, Σ H : Subgroup G, PLift H.Normal × PLift (Representation.IsTrivial (A.ρ.comp H.subtype)) × G × A
noncomputable abbrev JBRepNormalQuotProperty (x : JBRepNormalQuot) : Prop := by
  rcases x with ⟨R,r,G,g,A,H,⟨h⟩,⟨k⟩,z,x⟩
  exact (Rep.resOfQuotientIso A H).hom.hom ((Rep.ofQuotient A H).ρ (z : G ⧸ H) x) = A.ρ z x
/-- a surjective group map and an intertwiner of restricted representations -/
abbrev JBRepSurjLift : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ G : Type, Σ g : Group G, letI := g; Σ A : Rep.{0} R G, Σ B : Rep.{0} R G, Σ H : Type, Σ m : Group H, letI := m; Σ f : H →* G, PLift (Function.Surjective f) × Quiver.Hom (Rep.res f A) (Rep.res f B)
noncomputable abbrev JBRepSurjLiftProperty (x : JBRepSurjLift) : Prop := by
  rcases x with ⟨R,r,G,g,A,B,H,m,f,⟨h⟩,u⟩
  exact (Rep.liftHomOfSurj f h u).hom.toLinearMap = u.hom.toLinearMap
/-- a representation morphism to an internal hom -/
abbrev JBRepTensorAdjunction0 : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ G : Type, Σ g : Group G, letI := g; Σ A : Rep.{0} R G, Σ B : Rep.{0} R G, Σ C : Rep.{0} R G, Quiver.Hom B ((Rep.ihom A).obj C)
noncomputable abbrev JBRepTensorAdjunction0Property (x : JBRepTensorAdjunction0) : Prop := by
  rcases x with ⟨R,r,G,g,A,B,C,x⟩
  exact let e := Rep.tensorHomEquiv A B C; e (e.symm x) = x
/-- a representation morphism to an internal hom -/
abbrev JBRepTensorAdjunction1 : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ G : Type, Σ g : Group G, letI := g; Σ A : Rep.{0} R G, Σ B : Rep.{0} R G, Σ C : Rep.{0} R G, Quiver.Hom B ((Rep.ihom A).obj C)
noncomputable abbrev JBRepTensorAdjunction1Property (x : JBRepTensorAdjunction1) : Prop := by
  rcases x with ⟨R,r,G,g,A,B,C,x⟩
  exact let e := Rep.MonoidalClosed.linearHomEquiv A B C; e (e.symm x) = x
/-- a representation morphism to an internal hom -/
abbrev JBRepTensorAdjunction2 : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ G : Type, Σ g : Group G, letI := g; Σ A : Rep.{0} R G, Σ B : Rep.{0} R G, Σ C : Rep.{0} R G, Quiver.Hom A ((Rep.ihom B).obj C)
noncomputable abbrev JBRepTensorAdjunction2Property (x : JBRepTensorAdjunction2) : Prop := by
  rcases x with ⟨R,r,G,g,A,B,C,x⟩
  exact let e := Rep.MonoidalClosed.linearHomEquivComm A B C; e (e.symm x) = x
/-- a family of vectors indexed by tuples of group elements -/
abbrev JBDiagonalHom : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ G : Type, Σ g : Group G, letI := g; Σ A : Rep.{0} R G, Σ n : ℕ, (Fin n → G) → A
noncomputable abbrev JBDiagonalHomProperty (x : JBDiagonalHom) : Prop := by
  rcases x with ⟨R,r,G,g,A,n,x⟩
  exact let e := Rep.diagonalHomEquiv R G n A; e (e.symm x) = x
/-- a vector of the diagonal representation -/
abbrev JBRepDiagonal0 : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ G : Type, Σ g : Group G, letI := g; Σ n : ℕ, ↥(Rep.diagonal R G (n+1))
noncomputable abbrev JBRepDiagonal0Property (x : JBRepDiagonal0) : Prop := by
  rcases x with ⟨R,r,G,g,n,x⟩
  exact let e := Rep.diagonalSuccIsoTensorTrivial R G n; e.inv (e.hom x) = x
/-- a vector of the diagonal representation -/
abbrev JBRepDiagonal1 : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ G : Type, Σ g : Group G, letI := g; Σ n : ℕ, ↥(Rep.diagonal R G (n+1))
noncomputable abbrev JBRepDiagonal1Property (x : JBRepDiagonal1) : Prop := by
  rcases x with ⟨R,r,G,g,n,x⟩
  exact let e := Rep.diagonalSuccIsoFree R G n; e.inv (e.hom x) = x
/-- a representation vector -/
abbrev JBRepUnitAdditive : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ G : Type, Σ g : Group G, letI := g; Σ A : Rep.{0} R G, A
noncomputable abbrev JBRepUnitAdditiveProperty (x : JBRepUnitAdditive) : Prop := by
  rcases x with ⟨R,r,G,g,A,x⟩
  exact let e := Rep.unitIsoAddEquiv (V := A); e.symm (e x) = x
/-- a vector of a group algebra module -/
abbrev JBRepCounitAdditive : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ G : Type, Σ g : Group G, letI := g; Σ M : ModuleCat.{0} (MonoidAlgebra R G), ↥M
noncomputable abbrev JBRepCounitAdditiveProperty (x : JBRepCounitAdditive) : Prop := by
  rcases x with ⟨R,r,G,g,M,x⟩
  exact let e := Rep.counitIsoAddEquiv (M := M); e (e.symm x) = x
/-- a representation vector -/
abbrev JBRepUnitIso : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ G : Type, Σ g : Group G, letI := g; Σ A : Rep.{0} R G, A
noncomputable abbrev JBRepUnitIsoProperty (x : JBRepUnitIso) : Prop := by
  rcases x with ⟨R,r,G,g,A,x⟩
  exact let e := Rep.unitIso A; e.inv (e.hom x) = x
/-- a representation vector -/
abbrev JBRepActionIso : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ G : Type, Σ g : Group G, letI := g; Σ A : Rep.{0} R G, A
noncomputable abbrev JBRepActionIsoProperty (x : JBRepActionIso) : Prop := by
  rcases x with ⟨R,r,G,g,A,x⟩
  exact let e := Rep.ActionToRep_RepToAction R G A; e.hom (e.inv x) = x
/-- a finitely supported family of tensors -/
abbrev JBRepTensorFamily0 : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ G : Type, Σ g : Group G, letI := g; Σ A : Rep.{0} R G, Σ B : Rep.{0} R G, Σ I : Type, Σ d : DecidableEq I, letI := d; ↥(Rep.finsupp I (CategoryTheory.MonoidalCategory.tensorObj A B))
noncomputable abbrev JBRepTensorFamily0Property (x : JBRepTensorFamily0) : Prop := by
  rcases x with ⟨R,r,G,g,A,B,I,d,x⟩
  exact let e := Rep.finsuppTensorLeft R G A B I; e.hom (e.inv x) = x
/-- a finitely supported family of tensors -/
abbrev JBRepTensorFamily1 : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ G : Type, Σ g : Group G, letI := g; Σ A : Rep.{0} R G, Σ B : Rep.{0} R G, Σ I : Type, Σ d : DecidableEq I, letI := d; ↥(Rep.finsupp I (CategoryTheory.MonoidalCategory.tensorObj A B))
noncomputable abbrev JBRepTensorFamily1Property (x : JBRepTensorFamily1) : Prop := by
  rcases x with ⟨R,r,G,g,A,B,I,d,x⟩
  exact let e := Rep.finsuppTensorRight R G A B I; e.hom (e.inv x) = x
/-- a vector in a free representation -/
abbrev JBRepRegularFree : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ G : Type, Σ g : Group G, letI := g; Σ I : Type, Σ d : DecidableEq I, letI := d; ↥(Rep.free R G I)
noncomputable abbrev JBRepRegularFreeProperty (x : JBRepRegularFree) : Prop := by
  rcases x with ⟨R,r,G,g,I,d,x⟩
  exact let e := Rep.leftRegularTensorTrivialIsoFree R G I; e.hom (e.inv x) = x
/-- a vector in the trivial representation -/
abbrev JBRepSingleton : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ G : Type, Σ g : Group G, letI := g; R
noncomputable abbrev JBRepSingletonProperty (x : JBRepSingleton) : Prop := by
  rcases x with ⟨R,r,G,g,x⟩
  exact let e := Rep.ofMulActionSubsingletonIsoTrivial R G Unit; e.hom (e.inv x) = x
/-- a vector of a permutation representation -/
abbrev JBRepLinearization : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ G : Type, Σ g : Group G, letI := g; Σ H : Type, Σ a : MulAction G H, letI := a; ↥(Rep.ofMulAction R G H)
noncomputable abbrev JBRepLinearizationProperty (x : JBRepLinearization) : Prop := by
  rcases x with ⟨R,r,G,g,H,a,x⟩
  exact let e := Rep.linearizationOfMulActionIso R G H; e.hom (e.inv x) = x
/-- an element in additive notation for a multiplicative action -/
abbrev JBRepAdditiveAction : Type _ := Σ G : Type, Σ g : CommGroup G, letI := g; Σ M : Type, Σ m : Monoid M, letI := m; Σ a : MulDistribMulAction M G, letI := a; Additive G
noncomputable abbrev JBRepAdditiveActionProperty (x : JBRepAdditiveAction) : Prop := by
  rcases x with ⟨G,g,M,m,a,x⟩
  exact let e := Rep.toAdditive (M := M) (G := G); e (e.symm x) = x
/-- a finite group and a representation vector -/
abbrev JBRepGroupNorm : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ G : Type, Σ g : Group G, letI := g; Σ A : Rep.{0} R G, Fintype G × A
noncomputable abbrev JBRepGroupNormProperty (x : JBRepGroupNorm) : Prop := by
  rcases x with ⟨R,r,G,g,A,d,x⟩
  exact ((Rep.normNatTrans (k := R) (G := G)).app A).hom x = A.ρ.norm x
/-- a finite representation isomorphism and a vector -/
abbrev JBFDRepLinearIso : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ G : Type, Σ g : Group G, letI := g; Σ A : FDRep.{0} R G, Σ B : FDRep.{0} R G, CategoryTheory.Iso A B × A
noncomputable abbrev JBFDRepLinearIsoProperty (x : JBFDRepLinearIso) : Prop := by
  rcases x with ⟨R,r,G,g,A,B,f,x⟩
  exact let e := FDRep.isoToLinearEquiv f; e.symm (e x) = x
/-- a morphism of finite representations -/
abbrev JBFDRepForgetHom : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ G : Type, Σ g : Group G, letI := g; Σ A : FDRep.{0} R G, Σ B : FDRep.{0} R G, Quiver.Hom A B
noncomputable abbrev JBFDRepForgetHomProperty (x : JBFDRepForgetHom) : Prop := by
  rcases x with ⟨R,r,G,g,A,B,x⟩
  exact let e := FDRep.forget₂HomLinearEquiv A B; e (e.symm x) = x
/-- a linear map between finite dimensional representations -/
abbrev JBFiniteRepTensor : Type _ := Σ R : Type, Σ r : Field R, letI := r; Σ G : Type, Σ g : Group G, letI := g; Σ A : FDRep R G, Σ B : FDRep R G, A →ₗ[R] B
noncomputable abbrev JBFiniteRepTensorProperty (x : JBFiniteRepTensor) : Prop := by
  rcases x with ⟨R,r,G,g,A,B,x⟩
  exact let e := FDRep.dualTensorIsoLinHom A.ρ B; e.hom.hom (e.inv.hom x) = x
/-- a target group element and two representation vectors -/
abbrev JBInducedRepGenerator : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ G : Type, Σ g : Group G, letI := g; Σ H : Type, Σ h : Group H, letI := h; Σ _φ : G →* H, Σ A : Rep.{0} R G, H × A × A
noncomputable abbrev JBInducedRepGeneratorProperty (x : JBInducedRepGenerator) : Prop := by
  rcases x with ⟨R,r,G,g,H,h,φ,A,z,x,y⟩
  exact let f := Representation.IndV.mk φ A.ρ z; f (x+y) = f x + f y
/-- a representation morphism and two induced vectors -/
abbrev JBInducedRepMorphism : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ G : Type, Σ g : Group G, letI := g; Σ H : Type, Σ h : Group H, letI := h; Σ φ : G →* H, Σ A : Rep.{0} R G, Σ B : Rep.{0} R G, Quiver.Hom A B × (Rep.ind φ A) × (Rep.ind φ A)
noncomputable abbrev JBInducedRepMorphismProperty (x : JBInducedRepMorphism) : Prop := by
  rcases x with ⟨R,r,G,g,H,h,φ,A,B,f,x,y⟩
  exact let f := (Rep.indMap φ f).hom; f (x+y) = f x + f y
/-- a morphism from an induced representation -/
abbrev JBInducedRepAdjoint : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ G : Type, Σ g : Group G, letI := g; Σ H : Type, Σ h : Group H, letI := h; Σ φ : G →* H, Σ A : Rep.{0} R G, Σ B : Rep.{0} R H, Quiver.Hom (Rep.ind φ A) B
noncomputable abbrev JBInducedRepAdjointProperty (x : JBInducedRepAdjoint) : Prop := by
  rcases x with ⟨R,r,G,g,H,h,φ,A,B,x⟩
  exact let e := Rep.indResHomEquiv φ A B; e.symm (e x) = x
/-- an equivariant function on the target group -/
abbrev JBCoinducedRepFunction : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ G : Type, Σ g : Group G, letI := g; Σ H : Type, Σ h : Group H, letI := h; Σ φ : G →* H, Σ A : Rep.{0} R G, ↥(Representation.coindV φ A.ρ)
noncomputable abbrev JBCoinducedRepFunctionProperty (x : JBCoinducedRepFunction) : Prop := by
  rcases x with ⟨R,r,G,g,H,h,φ,A,x⟩
  exact let e := Rep.coindVEquiv φ A; e.symm (e x) = x
/-- a vector in the morphism model of coinduction -/
abbrev JBCoinducedRepIso : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ G : Type, Σ g : Group G, letI := g; Σ H : Type, Σ h : Group H, letI := h; Σ φ : G →* H, Σ A : Rep.{0} R G, ↥(Rep.coind' φ A)
noncomputable abbrev JBCoinducedRepIsoProperty (x : JBCoinducedRepIso) : Prop := by
  rcases x with ⟨R,r,G,g,H,h,φ,A,x⟩
  exact let e := Rep.coindIso φ A; e.hom (e.inv x) = x
/-- a vector in the coinduction functor defined by morphisms -/
abbrev JBCoinducedRepNatural : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ G : Type, Σ g : Group G, letI := g; Σ H : Type, Σ h : Group H, letI := h; Σ φ : G →* H, Σ A : Rep.{0} R G, ↥((Rep.coindFunctor' R φ).obj A)
noncomputable abbrev JBCoinducedRepNaturalProperty (x : JBCoinducedRepNatural) : Prop := by
  rcases x with ⟨R,r,G,g,H,h,φ,A,x⟩
  exact let e := (Rep.coindFunctorIso (k := R) φ).app A; e.hom (e.inv x) = x
/-- a representation morphism and two coinduced vectors -/
abbrev JBCoinducedRepMap0 : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ G : Type, Σ g : Group G, letI := g; Σ H : Type, Σ h : Group H, letI := h; Σ φ : G →* H, Σ A : Rep.{0} R G, Σ B : Rep.{0} R G, Quiver.Hom A B × (Rep.coind φ A) × (Rep.coind φ A)
noncomputable abbrev JBCoinducedRepMap0Property (x : JBCoinducedRepMap0) : Prop := by
  rcases x with ⟨R,r,G,g,H,h,φ,A,B,f,x,y⟩
  exact let f := (Rep.coindMap φ f).hom; f (x+y) = f x + f y
/-- a representation morphism and two coinduced vectors -/
abbrev JBCoinducedRepMap1 : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ G : Type, Σ g : Group G, letI := g; Σ H : Type, Σ h : Group H, letI := h; Σ φ : G →* H, Σ A : Rep.{0} R G, Σ B : Rep.{0} R G, Quiver.Hom A B × (Rep.coind φ A) × (Rep.coind φ A)
noncomputable abbrev JBCoinducedRepMap1Property (x : JBCoinducedRepMap1) : Prop := by
  rcases x with ⟨R,r,G,g,H,h,φ,A,B,f,x,y⟩
  exact let f := Representation.coindMap φ f.hom; f (x+y) = f x + f y
/-- a representation morphism and two coinduced vectors -/
abbrev JBCoinducedRepMap2 : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ G : Type, Σ g : Group G, letI := g; Σ H : Type, Σ h : Group H, letI := h; Σ φ : G →* H, Σ A : Rep.{0} R G, Σ B : Rep.{0} R G, Quiver.Hom A B × (Rep.coind' φ A) × (Rep.coind' φ A)
noncomputable abbrev JBCoinducedRepMap2Property (x : JBCoinducedRepMap2) : Prop := by
  rcases x with ⟨R,r,G,g,H,h,φ,A,B,f,x,y⟩
  exact let f := (Rep.coindMap' φ f).hom; f (x+y) = f x + f y
/-- a representation morphism from a restriction -/
abbrev JBRepCoindAdjunction : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ G : Type, Σ g : Group G, letI := g; Σ H : Type, Σ h : Group H, letI := h; Σ φ : G →* H, Σ A : Rep.{0} R G, Σ B : Rep.{0} R H, Quiver.Hom (Rep.res φ B) A
noncomputable abbrev JBRepCoindAdjunctionProperty (x : JBRepCoindAdjunction) : Prop := by
  rcases x with ⟨R,r,G,g,H,h,φ,A,B,x⟩
  exact let e := Rep.resCoindHomEquiv φ B A; e.symm (e x) = x
/-- a morphism from a restriction and two vectors -/
abbrev JBRepCoindTranspose : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ G : Type, Σ g : Group G, letI := g; Σ H : Type, Σ h : Group H, letI := h; Σ φ : G →* H, Σ A : Rep.{0} R G, Σ B : Rep.{0} R H, Quiver.Hom (Rep.res φ B) A × B × B
noncomputable abbrev JBRepCoindTransposeProperty (x : JBRepCoindTranspose) : Prop := by
  rcases x with ⟨R,r,G,g,H,h,φ,A,B,f,x,y⟩
  exact let f := (Rep.resCoindToHom φ B A f).hom; f (x+y) = f x + f y
/-- a target group element and two coinduced morphisms -/
abbrev JBRepCoindRegularAction : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ G : Type, Σ g : Group G, letI := g; Σ H : Type, Σ h : Group H, letI := h; Σ φ : G →* H, Σ A : Rep.{0} R G, H × (Rep.coind' φ A) × (Rep.coind' φ A)
noncomputable abbrev JBRepCoindRegularActionProperty (x : JBRepCoindRegularAction) : Prop := by
  rcases x with ⟨R,r,G,g,H,h,φ,A,z,x,y⟩
  exact let f := Representation.coind' φ A z; f (x+y) = f x + f y
/-- a group element and a subgroup representation vector -/
abbrev JBRepCosetValue : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ G : Type, Σ g : Group G, letI := g; Σ S : Subgroup G, Σ d : DecidableRel (QuotientGroup.rightRel S), letI := d; Σ A : Rep.{0} R S, G × A
noncomputable abbrev JBRepCosetValueProperty (x : JBRepCosetValue) : Prop := by
  rcases x with ⟨R,r,G,g,S,d,A,z,x⟩
  exact Rep.indToCoindAux A z x z = x
/-- a vector induced from a subgroup of finite index -/
abbrev JBRepCosetInverse : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ G : Type, Σ g : Group G, letI := g; Σ S : Subgroup G, Σ d : DecidableRel (QuotientGroup.rightRel S), letI := d; Σ A : Rep.{0} R S, Σ j : PLift S.FiniteIndex, letI := j.down; ↥(Rep.ind S.subtype A)
noncomputable abbrev JBRepCosetInverseProperty (x : JBRepCosetInverse) : Prop := by
  rcases x with ⟨R,r,G,g,S,d,A,⟨j⟩,x⟩
  exact Rep.coindToInd A (Rep.indToCoind A x) = x
/-- a vector coinduced from a subgroup of finite index -/
abbrev JBRepCosetNatural : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ G : Type, Σ g : Group G, letI := g; Σ S : Subgroup G, Σ d : DecidableRel (QuotientGroup.rightRel S), letI := d; Σ A : Rep.{0} R S, Σ j : PLift S.FiniteIndex, letI := j.down; ↥(Rep.coind S.subtype A)
noncomputable abbrev JBRepCosetNaturalProperty (x : JBRepCosetNatural) : Prop := by
  rcases x with ⟨R,r,G,g,S,d,A,⟨j⟩,x⟩
  exact let e := (Rep.indCoindNatIso R S).app A; e.hom (e.inv x) = x
/-- a morphism from a restriction to a subgroup of finite index -/
abbrev JBRepCosetRestriction : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ G : Type, Σ g : Group G, letI := g; Σ S : Subgroup G, Σ d : DecidableRel (QuotientGroup.rightRel S), letI := d; Σ A : Rep.{0} R S, Σ j : PLift S.FiniteIndex, letI := j.down; Σ B : Rep.{0} R G, Quiver.Hom (Rep.res S.subtype B) A
noncomputable abbrev JBRepCosetRestrictionProperty (x : JBRepCosetRestriction) : Prop := by
  rcases x with ⟨R,r,G,g,S,d,A,⟨j⟩,B,x⟩
  exact let e := (Rep.resIndAdjunction R S).homEquiv B A; e.symm (e x) = x
/-- a morphism from a representation coinduced from a subgroup of finite index -/
abbrev JBRepCosetCoind : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ G : Type, Σ g : Group G, letI := g; Σ S : Subgroup G, Σ d : DecidableRel (QuotientGroup.rightRel S), letI := d; Σ A : Rep.{0} R S, Σ j : PLift S.FiniteIndex, letI := j.down; Σ B : Rep.{0} R G, Quiver.Hom (Rep.coind S.subtype A) B
noncomputable abbrev JBRepCosetCoindProperty (x : JBRepCosetCoind) : Prop := by
  rcases x with ⟨R,r,G,g,S,d,A,⟨j⟩,B,x⟩
  exact let e := (Rep.coindResAdjunction R S).homEquiv A B; e.symm (e x) = x
/-- an element of a finite group over a field -/
abbrev JBTannakaGroup : Type _ := Σ R : Type, Σ r : Field R, letI := r; Σ G : Type, Σ g : Group G, letI := g; Σ t : Fintype G, letI := t; G
noncomputable abbrev JBTannakaGroupProperty (x : JBTannakaGroup) : Prop := by
  rcases x with ⟨R,r,G,g,t,x⟩
  exact let e := TannakaDuality.FiniteGroup.equiv R G; e.symm (e x) = x
/-- two finite group elements over a field -/
abbrev JBTannakaMultiplication : Type _ := Σ R : Type, Σ r : Field R, letI := r; Σ G : Type, Σ g : Group G, letI := g; Σ t : Fintype G, letI := t; G × G
noncomputable abbrev JBTannakaMultiplicationProperty (x : JBTannakaMultiplication) : Prop := by
  rcases x with ⟨R,r,G,g,t,x,y⟩
  exact let f := TannakaDuality.FiniteGroup.equivHom R G; f (x*y) = f x * f y
/-- a tensor automorphism and two functions on a finite group -/
abbrev JBTannakaAlgebra : Type _ := Σ R : Type, Σ r : Field R, letI := r; Σ G : Type, Σ g : Group G, letI := g; Σ t : Fintype G, letI := t; CategoryTheory.Aut (TannakaDuality.FiniteGroup.forget R G) × (G → R) × (G → R)
noncomputable abbrev JBTannakaAlgebraProperty (x : JBTannakaAlgebra) : Prop := by
  rcases x with ⟨R,r,G,g,t,f,x,y⟩
  exact let a := TannakaDuality.FiniteGroup.algHomOfRightFDRepComp f; a (x*y) = a x * a y
/-- two group elements and a function on a finite group -/
abbrev JBTannakaTranslation0 : Type _ := Σ R : Type, Σ r : Field R, letI := r; Σ G : Type, Σ g : Group G, letI := g; Σ t : Fintype G, letI := t; G × G × (G → R)
noncomputable abbrev JBTannakaTranslation0Property (x : JBTannakaTranslation0) : Prop := by
  rcases x with ⟨R,r,G,g,t,x,y,f⟩
  exact TannakaDuality.FiniteGroup.rightRegular x f y = f (y * x)
/-- two group elements and a function on a finite group -/
abbrev JBTannakaTranslation1 : Type _ := Σ R : Type, Σ r : Field R, letI := r; Σ G : Type, Σ g : Group G, letI := g; Σ t : Fintype G, letI := t; G × G × (G → R)
noncomputable abbrev JBTannakaTranslation1Property (x : JBTannakaTranslation1) : Prop := by
  rcases x with ⟨R,r,G,g,t,x,y,f⟩
  exact TannakaDuality.FiniteGroup.leftRegular x f y = f (x⁻¹ * y)
/-- a representation vector and a function on a finite group -/
abbrev JBTannakaSum : Type _ := Σ R : Type, Σ r : Field R, letI := r; Σ G : Type, Σ g : Group G, letI := g; Σ t : Fintype G, letI := t; Σ X : FDRep R G, X × (G → R)
noncomputable abbrev JBTannakaSumProperty (x : JBTannakaSum) : Prop := by
  rcases x with ⟨R,r,G,g,t,X,x,f⟩
  exact (TannakaDuality.FiniteGroup.ofRightFDRep X x).hom f = TannakaDuality.FiniteGroup.sumSMulInv (X := X) x f
/-- two functions on a finite group -/
abbrev JBTannakaProduct : Type _ := Σ R : Type, Σ r : Field R, letI := r; Σ G : Type, Σ g : Group G, letI := g; Σ t : Fintype G, letI := t; (G → R) × (G → R)
noncomputable abbrev JBTannakaProductProperty (x : JBTannakaProduct) : Prop := by
  rcases x with ⟨R,r,G,g,t,x,y⟩
  exact (TannakaDuality.FiniteGroup.mulRepHom (k := R) (G := G)).hom (TensorProduct.tmul R x y) = x * y
/-- an element and a vector in the right regular representation -/
abbrev JBTannakaLeft : Type _ := Σ R : Type, Σ r : Field R, letI := r; Σ G : Type, Σ g : Group G, letI := g; Σ t : Fintype G, letI := t; G × ↥(TannakaDuality.FiniteGroup.rightFDRep (k := R) (G := G))
noncomputable abbrev JBTannakaLeftProperty (x : JBTannakaLeft) : Prop := by
  rcases x with ⟨R,r,G,g,t,z,x⟩
  exact (TannakaDuality.FiniteGroup.leftRegularFDRepHom (k := R) z).hom x = TannakaDuality.FiniteGroup.leftRegular (k := R) z x
/-- a finitely supported function on a trivial action -/
abbrev JBLinearizedGroupAction0 : Type _ := Σ R : Type, Σ r : Field R, letI := r; Σ G : Type, Σ g : Group G, letI := g; Σ X : Type, MonoidAlgebra R X
noncomputable abbrev JBLinearizedGroupAction0Property (x : JBLinearizedGroupAction0) : Prop := by
  rcases x with ⟨R,r,G,g,X,x⟩
  exact let e := (Representation.linearizeTrivialIso R G X).toLinearEquiv; e (e.symm x) = x
/-- a finitely supported function on a group set -/
abbrev JBLinearizedGroupAction1 : Type _ := Σ R : Type, Σ r : Field R, letI := r; Σ G : Type, Σ g : Group G, letI := g; Σ X : Type, Σ a : MulAction G X, letI := a; MonoidAlgebra R X
noncomputable abbrev JBLinearizedGroupAction1Property (x : JBLinearizedGroupAction1) : Prop := by
  rcases x with ⟨R,r,G,g,X,a,x⟩
  exact let e := (Representation.linearizeOfMulActionIso R G X).toLinearEquiv; e (e.symm x) = x
/-- a finitely supported function on a power of a group -/
abbrev JBLinearizedGroupAction2 : Type _ := Σ R : Type, Σ r : Field R, letI := r; Σ G : Type, Σ g : Group G, letI := g; Σ n : ℕ, MonoidAlgebra R (Fin n → G)
noncomputable abbrev JBLinearizedGroupAction2Property (x : JBLinearizedGroupAction2) : Prop := by
  rcases x with ⟨R,r,G,g,n,x⟩
  exact let e := (Representation.linearizeDiagonalEquiv R G n).toLinearEquiv; e (e.symm x) = x
/-- a linear endomorphism of a finite group algebra and an element -/
abbrev JBRegularConjugate0 : Type _ := Σ R : Type, Σ r : Field R, letI := r; Σ c : PLift (CharZero R), letI := c.down; Σ G : Type, Σ g : Group G, letI := g; Σ t : Fintype G, letI := t; (MonoidAlgebra R G →ₗ[R] MonoidAlgebra R G) × MonoidAlgebra R G
noncomputable abbrev JBRegularConjugate0Property (x : JBRegularConjugate0) : Prop := by
  rcases x with ⟨R,r,⟨c⟩,G,g,t,f,x⟩
  exact f.sumOfConjugatesEquivariant G x = ∑ z : G, f.conjugate z x
/-- a linear endomorphism of a finite group algebra and an element -/
abbrev JBRegularConjugate1 : Type _ := Σ R : Type, Σ r : Field R, letI := r; Σ c : PLift (CharZero R), letI := c.down; Σ G : Type, Σ g : Group G, letI := g; Σ t : Fintype G, letI := t; (MonoidAlgebra R G →ₗ[R] MonoidAlgebra R G) × MonoidAlgebra R G
noncomputable abbrev JBRegularConjugate1Property (x : JBRegularConjugate1) : Prop := by
  rcases x with ⟨R,r,⟨c⟩,G,g,t,f,x⟩
  exact f.equivariantProjection G x = Ring.inverse (Nat.card G : R) • ∑ z : G, f.conjugate z x
/-- a group element and a vector in a continuous representation -/
abbrev JBContRepUnderlying : Type _ := Σ G : Type, Σ g : Group G, letI := g; Σ V : Type, Σ v : NormedAddCommGroup V, letI := v; Σ m : NormedSpace ℝ V, letI := m; Σ _ρ : ContRepresentation ℝ G V, G × V
noncomputable abbrev JBContRepUnderlyingProperty (x : JBContRepUnderlying) : Prop := by
  rcases x with ⟨G,g,V,v,m,ρ,z,x⟩
  exact ContRepresentation.toRepresentation ℝ G V ρ z x = ρ z x
/-- a group element and a vector in a normed real space -/
abbrev JBContRepTrivial : Type _ := Σ G : Type, Σ g : Group G, letI := g; Σ V : Type, Σ v : NormedAddCommGroup V, letI := v; Σ m : NormedSpace ℝ V, letI := m; G × V
noncomputable abbrev JBContRepTrivialProperty (x : JBContRepTrivial) : Prop := by
  rcases x with ⟨G,g,V,v,m,z,x⟩
  exact ContRepresentation.trivial ℝ G V z x = x
/-- a subgroup element and a continuous representation vector -/
abbrev JBContRepRestriction : Type _ := Σ G : Type, Σ g : Group G, letI := g; Σ V : Type, Σ v : NormedAddCommGroup V, letI := v; Σ m : NormedSpace ℝ V, letI := m; Σ _ρ : ContRepresentation ℝ G V, Σ H : Subgroup G, H × V
noncomputable abbrev JBContRepRestrictionProperty (x : JBContRepRestriction) : Prop := by
  rcases x with ⟨G,g,V,v,m,ρ,H,z,x⟩
  exact ρ.restrict H.subtype z x = ρ z.val x
/-- a vector in a continuous representation -/
abbrev JBContRepIdentity : Type _ := Σ G : Type, Σ g : Group G, letI := g; Σ V : Type, Σ v : NormedAddCommGroup V, letI := v; Σ m : NormedSpace ℝ V, letI := m; Σ _ρ : ContRepresentation ℝ G V, V
noncomputable abbrev JBContRepIdentityProperty (x : JBContRepIdentity) : Prop := by
  rcases x with ⟨G,g,V,v,m,ρ,x⟩
  exact (ContIntertwiningMap.id (π₁ := ρ)).toIntertwiningMap x = x
/-- a continuous intertwiner and an invariant vector -/
abbrev JBContRepInvariant : Type _ := Σ G : Type, Σ g : Group G, letI := g; Σ V : Type, Σ v : NormedAddCommGroup V, letI := v; Σ m : NormedSpace ℝ V, letI := m; Σ ρ : ContRepresentation ℝ G V, ContIntertwiningMap ρ ρ × ↥ρ.invariants
noncomputable abbrev JBContRepInvariantProperty (x : JBContRepInvariant) : Prop := by
  rcases x with ⟨G,g,V,v,m,ρ,f,x⟩
  exact (f.mapInvariants x).val = f x.val
/-- a subgroup, a continuous intertwiner and a vector -/
abbrev JBContRepRestricted : Type _ := Σ G : Type, Σ g : Group G, letI := g; Σ V : Type, Σ v : NormedAddCommGroup V, letI := v; Σ m : NormedSpace ℝ V, letI := m; Σ ρ : ContRepresentation ℝ G V, Σ _H : Subgroup G, ContIntertwiningMap ρ ρ × V
noncomputable abbrev JBContRepRestrictedProperty (x : JBContRepRestricted) : Prop := by
  rcases x with ⟨G,g,V,v,m,ρ,H,f,x⟩
  exact ContIntertwiningMap.restrict H.subtype f x = f x
/-- a continuous representation automorphism and a vector -/
abbrev JBContRepInverse : Type _ := Σ G : Type, Σ g : Group G, letI := g; Σ V : Type, Σ v : NormedAddCommGroup V, letI := v; Σ m : NormedSpace ℝ V, letI := m; Σ ρ : ContRepresentation ℝ G V, ρ.Equiv ρ × V
noncomputable abbrev JBContRepInverseProperty (x : JBContRepInverse) : Prop := by
  rcases x with ⟨G,g,V,v,m,ρ,f,x⟩
  exact (f.trans f.symm).toContIntertwiningMap x = x
/-- a vector in a continuous representation -/
abbrev JBContRepRefl : Type _ := Σ G : Type, Σ g : Group G, letI := g; Σ V : Type, Σ v : NormedAddCommGroup V, letI := v; Σ m : NormedSpace ℝ V, letI := m; Σ _ρ : ContRepresentation ℝ G V, V
noncomputable abbrev JBContRepReflProperty (x : JBContRepRefl) : Prop := by
  rcases x with ⟨G,g,V,v,m,ρ,x⟩
  exact (ContRepresentation.Equiv.refl ρ).toContinuousLinearEquiv x = x
/-- a continuous representation automorphism and a vector -/
abbrev JBContRepMk : Type _ := Σ G : Type, Σ g : Group G, letI := g; Σ V : Type, Σ v : NormedAddCommGroup V, letI := v; Σ m : NormedSpace ℝ V, letI := m; Σ ρ : ContRepresentation ℝ G V, ρ.Equiv ρ × V
noncomputable abbrev JBContRepMkProperty (x : JBContRepMk) : Prop := by
  rcases x with ⟨G,g,V,v,m,ρ,f,x⟩
  exact (ContRepresentation.Equiv.mk (ρ := ρ) (σ := ρ) f.toContinuousLinearEquiv f.isIntertwining).toContinuousLinearEquiv x = f.toContinuousLinearEquiv x
/-- a continuous function and two group elements acting on its values -/
abbrev JBContRepTranslate : Type _ := Σ G : Type, Σ g : Group G, letI := g; Σ t : TopologicalSpace G, letI := t; Σ a : PLift (IsTopologicalGroup G), letI := a.down; Σ V : Type, Σ v : NormedAddCommGroup V, letI := v; Σ m : NormedSpace ℝ V, letI := m; Σ _ρ : ContRepresentation ℝ G V, ContinuousMap G V × G × G
noncomputable abbrev JBContRepTranslateProperty (x : JBContRepTranslate) : Prop := by
  rcases x with ⟨G,g,t,⟨a⟩,V,v,m,ρ,f,z,x⟩
  exact ρ.coind₁ z f x = ρ z (f (z⁻¹ * x))
/-- a representation vector and a group element -/
abbrev JBContRepConstant : Type _ := Σ G : Type, Σ g : Group G, letI := g; Σ t : TopologicalSpace G, letI := t; Σ a : PLift (IsTopologicalGroup G), letI := a.down; Σ V : Type, Σ v : NormedAddCommGroup V, letI := v; Σ m : NormedSpace ℝ V, letI := m; Σ _ρ : ContRepresentation ℝ G V, V × G
noncomputable abbrev JBContRepConstantProperty (x : JBContRepConstant) : Prop := by
  rcases x with ⟨G,g,t,⟨a⟩,V,v,m,ρ,x,z⟩
  exact ρ.coind₁ι x z = x
/-- a continuous intertwiner, a continuous function and a group element -/
abbrev JBContRepPost : Type _ := Σ G : Type, Σ g : Group G, letI := g; Σ t : TopologicalSpace G, letI := t; Σ a : PLift (IsTopologicalGroup G), letI := a.down; Σ V : Type, Σ v : NormedAddCommGroup V, letI := v; Σ m : NormedSpace ℝ V, letI := m; Σ ρ : ContRepresentation ℝ G V, ContIntertwiningMap ρ ρ × ContinuousMap G V × G
noncomputable abbrev JBContRepPostProperty (x : JBContRepPost) : Prop := by
  rcases x with ⟨G,g,t,⟨a⟩,V,v,m,ρ,f,u,z⟩
  exact ContRepresentation.coind₁Map f u z = f (u z)
/-- a continuous group endomorphism, a continuous function and an argument -/
abbrev JBContRepPre : Type _ := Σ G : Type, Σ g : Group G, letI := g; Σ t : TopologicalSpace G, letI := t; Σ a : PLift (IsTopologicalGroup G), letI := a.down; Σ V : Type, Σ v : NormedAddCommGroup V, letI := v; Σ m : NormedSpace ℝ V, letI := m; Σ _ρ : ContRepresentation ℝ G V, ContinuousMonoidHom G G × ContinuousMap G V × G
noncomputable abbrev JBContRepPreProperty (x : JBContRepPre) : Prop := by
  rcases x with ⟨G,g,t,⟨a⟩,V,v,m,ρ,f,u,z⟩
  exact ContRepresentation.coind₁Res f ρ u z = u (f z)
/-- a continuous intertwiner from a restriction, a function and an argument -/
abbrev JBContRepComposite : Type _ := Σ G : Type, Σ g : Group G, letI := g; Σ t : TopologicalSpace G, letI := t; Σ a : PLift (IsTopologicalGroup G), letI := a.down; Σ V : Type, Σ v : NormedAddCommGroup V, letI := v; Σ m : NormedSpace ℝ V, letI := m; Σ ρ : ContRepresentation ℝ G V, Σ f : ContinuousMonoidHom G G, ContIntertwiningMap (ρ.restrict f.toMonoidHom) ρ × ContinuousMap G V × G
noncomputable abbrev JBContRepCompositeProperty (x : JBContRepComposite) : Prop := by
  rcases x with ⟨G,g,t,⟨a⟩,V,v,m,ρ,f,h,u,z⟩
  exact ContRepresentation.coind₁ResMap (π := ρ) f h u z = h (u (f z))
/-- an intertwiner from a restriction and an invariant vector -/
abbrev JBContRepInvRes : Type _ := Σ G : Type, Σ g : Group G, letI := g; Σ V : Type, Σ v : NormedAddCommGroup V, letI := v; Σ m : NormedSpace ℝ V, letI := m; Σ ρ : ContRepresentation ℝ G V, Σ f : G →* G, ContIntertwiningMap (ρ.restrict f) ρ × ↥ρ.invariants
noncomputable abbrev JBContRepInvResProperty (x : JBContRepInvRes) : Prop := by
  rcases x with ⟨G,g,V,v,m,ρ,f,h,x⟩
  exact (ContIntertwiningMap.mapInvariantsOfRes (π := ρ) f h x).val = h x.val
/-- a continuous function from the trivial subgroup to a normed real space -/
abbrev JBContRepCoindEquiv : Type _ := Σ G : Type, Σ g : Group G, letI := g; Σ t : TopologicalSpace G, letI := t; Σ a : PLift (IsTopologicalGroup G), letI := a.down; Σ V : Type, Σ v : NormedAddCommGroup V, letI := v; Σ m : NormedSpace ℝ V, letI := m; ContinuousMap (↥(⊥ : Subgroup G)) V
noncomputable abbrev JBContRepCoindEquivProperty (x : JBContRepCoindEquiv) : Prop := by
  rcases x with ⟨G,g,t,⟨a⟩,V,v,m,x⟩
  exact let e := (ContRepresentation.coind₁Equivcoind (R := ℝ) (G := G) (V := V)).toContinuousLinearEquiv; e.symm (e x) = x
/-- a continuous coinduced function and two group elements -/
abbrev JBContRepCoindValue : Type _ := Σ G : Type, Σ g : Group G, letI := g; Σ t : TopologicalSpace G, letI := t; Σ a : PLift (IsTopologicalGroup G), letI := a.down; Σ V : Type, Σ v : NormedAddCommGroup V, letI := v; Σ m : NormedSpace ℝ V, letI := m; Σ ρ : ContRepresentation ℝ G V, Σ f : ContinuousMonoidHom G G, ↥(ContRepresentation.coindV f ρ) × G × G
noncomputable abbrev JBContRepCoindValueProperty (x : JBContRepCoindValue) : Prop := by
  rcases x with ⟨G,g,t,⟨a⟩,V,v,m,ρ,f,u,x,y⟩
  exact u.val (f x * y) = ρ x (u.val y)
/-- a continuous representation, a group element and a vector -/
abbrev JBTopRepOf : Type _ := Σ G : Type, Σ g : Group G, letI := g; Σ V : Type, Σ v : NormedAddCommGroup V, letI := v; Σ m : NormedSpace ℝ V, letI := m; Σ _ρ : ContRepresentation ℝ G V, G × V
noncomputable abbrev JBTopRepOfProperty (x : JBTopRepOf) : Prop := by
  rcases x with ⟨G,g,V,v,m,ρ,z,x⟩
  exact (TopRep.of ρ).ρ z x = ρ z x
/-- an endomorphism, a group element and a vector -/
abbrev JBTopRepHom : Type _ := Σ G : Type, Σ g : Group G, letI := g; Σ A : TopRep.{0} ℝ G, Quiver.Hom A A × G × A
noncomputable abbrev JBTopRepHomProperty (x : JBTopRepHom) : Prop := by
  rcases x with ⟨G,g,A,f,z,x⟩
  exact f.hom (A.ρ z x) = A.ρ z (f.hom x)
/-- an endomorphism of a topological representation and a vector -/
abbrev JBTopRepForget : Type _ := Σ G : Type, Σ g : Group G, letI := g; Σ A : TopRep.{0} ℝ G, Quiver.Hom A A × A
noncomputable abbrev JBTopRepForgetProperty (x : JBTopRepForget) : Prop := by
  rcases x with ⟨G,g,A,f,x⟩
  exact f.toTopModuleCatHom x = f.hom x
/-- a vector in a topological representation -/
abbrev JBTopRepAction : Type _ := Σ G : Type, Σ g : Group G, letI := g; Σ A : TopRep.{0} ℝ G, ↥A
noncomputable abbrev JBTopRepActionProperty (x : JBTopRepAction) : Prop := by
  rcases x with ⟨G,g,A,x⟩
  exact let e := TopRep.toActionFromAction A; e.hom (e.inv x) = x
/-- a vector in a topological representation -/
abbrev JBTopRepCategory : Type _ := Σ G : Type, Σ g : Group G, letI := g; Σ A : TopRep.{0} ℝ G, ↥A
noncomputable abbrev JBTopRepCategoryProperty (x : JBTopRepCategory) : Prop := by
  rcases x with ⟨G,g,A,x⟩
  exact let e := (TopRep.TopRepEquivActionTop (k := ℝ) (G := G)).unitIso.app A; e.inv (e.hom x) = x
/-- a group element and a vector in a topological representation -/
abbrev JBTopRepActions : Type _ := Σ G : Type, Σ g : Group G, letI := g; Σ A : TopRep.{0} ℝ G, G × A
noncomputable abbrev JBTopRepActionsProperty (x : JBTopRepActions) : Prop := by
  rcases x with ⟨G,g,A,z,x⟩
  exact (TopRep.fromActionTopModFunc.obj (TopRep.toActionTopModFunc.obj A)).ρ z x = A.ρ z x
/-- a representation endomorphism and an invariant vector -/
abbrev JBTopRepInvariants : Type _ := Σ G : Type, Σ g : Group G, letI := g; Σ A : TopRep.{0} ℝ G, Quiver.Hom A A × ↥A.invariants
noncomputable abbrev JBTopRepInvariantsProperty (x : JBTopRepInvariants) : Prop := by
  rcases x with ⟨G,g,A,f,x⟩
  exact ((TopRep.invariantsFunctor ℝ G).map f x).val = f.hom x.val
/-- a group endomorphism, a representation map and a vector -/
abbrev JBTopRepRes : Type _ := Σ G : Type, Σ g : Group G, letI := g; Σ A : TopRep.{0} ℝ G, (G →* G) × Quiver.Hom A A × A
noncomputable abbrev JBTopRepResProperty (x : JBTopRepRes) : Prop := by
  rcases x with ⟨G,g,A,φ,f,x⟩
  exact ((TopRep.resFunctor φ).map f).hom x = f.hom x
/-- a morphism from a restriction and an invariant vector -/
abbrev JBTopRepResInv : Type _ := Σ G : Type, Σ g : Group G, letI := g; Σ A : TopRep.{0} ℝ G, Σ φ : G →* G, Quiver.Hom (TopRep.res φ A) A × ↥A.invariants
noncomputable abbrev JBTopRepResInvProperty (x : JBTopRepResInv) : Prop := by
  rcases x with ⟨G,g,A,φ,f,x⟩
  exact (TopRep.invariantsResMap φ f x).val = f.hom x.val
/-- a vector and a point of the acting group -/
abbrev JBTopRepConstant : Type _ := Σ G : Type, Σ g : Group G, letI := g; Σ t : TopologicalSpace G, letI := t; Σ a : PLift (IsTopologicalGroup G), letI := a.down; Σ A : TopRep.{0} ℝ G, A × G
noncomputable abbrev JBTopRepConstantProperty (x : JBTopRepConstant) : Prop := by
  rcases x with ⟨G,g,t,⟨a⟩,A,x,z⟩
  exact (TopRep.coind₁ι.app A).hom x z = x
/-- a morphism, a coinduced vector and an evaluation point -/
abbrev JBTopRepCoind : Type _ := Σ G : Type, Σ g : Group G, letI := g; Σ t : TopologicalSpace G, letI := t; Σ a : PLift (IsTopologicalGroup G), letI := a.down; Σ A : TopRep.{0} ℝ G, Quiver.Hom A A × ↥A.coind₁ × G
noncomputable abbrev JBTopRepCoindProperty (x : JBTopRepCoind) : Prop := by
  rcases x with ⟨G,g,t,⟨a⟩,A,f,u,z⟩
  exact ((TopRep.coind₁Functor ℝ G).map f).hom u z = f.hom (u z)
/-- a vector in a term of the continuous resolution -/
abbrev JBTopResolutionD0 : Type _ := Σ G : Type, Σ g : Group G, letI := g; Σ t : TopologicalSpace G, letI := t; Σ a : PLift (IsTopologicalGroup G), letI := a.down; Σ A : TopRep.{0} ℝ G, Σ n : ℕ, ↥((TopRep.resolution A).X n)
noncomputable abbrev JBTopResolutionD0Property (x : JBTopResolutionD0) : Prop := by
  rcases x with ⟨G,g,t,⟨a⟩,A,n,x⟩
  exact let C := TopRep.resolution A; (C.d (n+1) (n+2)).hom ((C.d n (n+1)).hom x) = 0
/-- a vector in a term of the continuous resolution -/
abbrev JBTopResolutionD1 : Type _ := Σ G : Type, Σ g : Group G, letI := g; Σ t : TopologicalSpace G, letI := t; Σ a : PLift (IsTopologicalGroup G), letI := a.down; Σ A : TopRep.{0} ℝ G, Σ n : ℕ, ↥((TopRep.resolution' A).X n)
noncomputable abbrev JBTopResolutionD1Property (x : JBTopResolutionD1) : Prop := by
  rcases x with ⟨G,g,t,⟨a⟩,A,n,x⟩
  exact let C := TopRep.resolution' A; (C.d (n+1) (n+2)).hom ((C.d n (n+1)).hom x) = 0
/-- two vectors in a shifted resolution term -/
abbrev JBTopResolutionShift : Type _ := Σ G : Type, Σ g : Group G, letI := g; Σ t : TopologicalSpace G, letI := t; Σ a : PLift (IsTopologicalGroup G), letI := a.down; Σ A : TopRep.{0} ℝ G, Σ n : ℕ, (TopRep.resolution'X A n) × (TopRep.resolution'X A n)
noncomputable abbrev JBTopResolutionShiftProperty (x : JBTopResolutionShift) : Prop := by
  rcases x with ⟨G,g,t,⟨a⟩,A,n,x,y⟩
  exact let f := (TopRep.resolution'd A n).hom; f (x+y) = f x + f y
/-- two continuous cocycles of the same degree -/
abbrev JBTopCocycleClass : Type _ := Σ G : Type, Σ g : Group G, letI := g; Σ t : TopologicalSpace G, letI := t; Σ a : PLift (IsTopologicalGroup G), letI := a.down; Σ A : TopRep.{0} ℝ G, Σ n : ℕ, (ContinuousCohomology.cocycles A n) × (ContinuousCohomology.cocycles A n)
noncomputable abbrev JBTopCocycleClassProperty (x : JBTopCocycleClass) : Prop := by
  rcases x with ⟨G,g,t,⟨a⟩,A,n,x,y⟩
  exact let f := ContinuousCohomology.π A n; (f (x+y) : continuousCohomology n A) = f x + f y
/-- an invariant vector in a topological representation -/
abbrev JBContCohomZero : Type _ := Σ G : Type, Σ g : Group G, letI := g; Σ t : TopologicalSpace G, letI := t; Σ a : PLift (IsTopologicalGroup G), letI := a.down; Σ A : TopRep.{0} ℝ G, ↥A.ρ.invariants
noncomputable abbrev JBContCohomZeroProperty (x : JBContCohomZero) : Prop := by
  rcases x with ⟨G,g,t,⟨a⟩,A,x⟩
  exact let e := ContinuousCohomology.zeroIso A; e.hom (e.inv x) = x
/-- a continuous cocycle of degree zero -/
abbrev JBContCocyclesZero : Type _ := Σ G : Type, Σ g : Group G, letI := g; Σ t : TopologicalSpace G, letI := t; Σ a : PLift (IsTopologicalGroup G), letI := a.down; Σ A : TopRep.{0} ℝ G, ↥(ContinuousCohomology.cocycles A 0)
noncomputable abbrev JBContCocyclesZeroProperty (x : JBContCocyclesZero) : Prop := by
  rcases x with ⟨G,g,t,⟨a⟩,A,x⟩
  exact let e := ContinuousCohomology.cocycles₀Iso A; e.inv (e.hom x) = x
/-- an invariant vector in a topological representation -/
abbrev JBContKernelZero : Type _ := Σ G : Type, Σ g : Group G, letI := g; Σ t : TopologicalSpace G, letI := t; Σ a : PLift (IsTopologicalGroup G), letI := a.down; Σ A : TopRep.{0} ℝ G, ↥A.ρ.invariants
noncomputable abbrev JBContKernelZeroProperty (x : JBContKernelZero) : Prop := by
  rcases x with ⟨G,g,t,⟨a⟩,A,x⟩
  exact let e := ContinuousCohomology.d₀kerIso A; e (e.symm x) = x
/-- a morphism from a restriction and two resolution vectors -/
abbrev JBContCohomMap0 : Type _ := Σ G : Type, Σ g : Group G, letI := g; Σ t : TopologicalSpace G, letI := t; Σ a : PLift (IsTopologicalGroup G), letI := a.down; Σ A : TopRep.{0} ℝ G, Σ φ : ContinuousMonoidHom G G, Σ _f : Quiver.Hom (TopRep.res φ.toMonoidHom A) A, Σ n : ℕ, (TopRep.resolutionX A n) × (TopRep.resolutionX A n)
noncomputable abbrev JBContCohomMap0Property (x : JBContCohomMap0) : Prop := by
  rcases x with ⟨G,g,t,⟨a⟩,A,φ,f,n,x,y⟩
  exact let f := (ContinuousCohomology.resolutionMap φ f n).hom; f (x+y) = f x + f y
/-- a morphism from a restriction and two continuous cochains -/
abbrev JBContCohomMap1 : Type _ := Σ G : Type, Σ g : Group G, letI := g; Σ t : TopologicalSpace G, letI := t; Σ a : PLift (IsTopologicalGroup G), letI := a.down; Σ A : TopRep.{0} ℝ G, Σ φ : ContinuousMonoidHom G G, Σ _f : Quiver.Hom (TopRep.res φ.toMonoidHom A) A, Σ n : ℕ, ((TopRep.homogeneousCochains A).X n) × ((TopRep.homogeneousCochains A).X n)
noncomputable abbrev JBContCohomMap1Property (x : JBContCohomMap1) : Prop := by
  rcases x with ⟨G,g,t,⟨a⟩,A,φ,f,n,x,y⟩
  exact let f := ((ContinuousCohomology.cochainsMap φ f).f n).hom; f (x+y) = f x + f y
/-- a morphism from a restriction and two continuous cocycles -/
abbrev JBContCohomMap2 : Type _ := Σ G : Type, Σ g : Group G, letI := g; Σ t : TopologicalSpace G, letI := t; Σ a : PLift (IsTopologicalGroup G), letI := a.down; Σ A : TopRep.{0} ℝ G, Σ φ : ContinuousMonoidHom G G, Σ _f : Quiver.Hom (TopRep.res φ.toMonoidHom A) A, Σ n : ℕ, (ContinuousCohomology.cocycles A n) × (ContinuousCohomology.cocycles A n)
noncomputable abbrev JBContCohomMap2Property (x : JBContCohomMap2) : Prop := by
  rcases x with ⟨G,g,t,⟨a⟩,A,φ,f,n,x,y⟩
  exact let f := (ContinuousCohomology.cocyclesMap φ f n).hom; f (x+y) = f x + f y
/-- a morphism from a restriction and two continuous cohomology classes -/
abbrev JBContCohomMap3 : Type _ := Σ G : Type, Σ g : Group G, letI := g; Σ t : TopologicalSpace G, letI := t; Σ a : PLift (IsTopologicalGroup G), letI := a.down; Σ A : TopRep.{0} ℝ G, Σ φ : ContinuousMonoidHom G G, Σ _f : Quiver.Hom (TopRep.res φ.toMonoidHom A) A, Σ n : ℕ, (continuousCohomology n A) × (continuousCohomology n A)
noncomputable abbrev JBContCohomMap3Property (x : JBContCohomMap3) : Prop := by
  rcases x with ⟨G,g,t,⟨a⟩,A,φ,f,n,x,y⟩
  exact let f := (ContinuousCohomology.map φ f n).hom; f (x+y) = f x + f y
/-- a finite cyclic group with generator and a coinvariant vector -/
abbrev JBRepCyclicCoinvariant : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ G : Type, Σ g : Group G, letI := g; Σ A : Rep.{0} R G, Σ t : Fintype G, letI := t; Σ z : G, PLift (∀ x, x ∈ Subgroup.zpowers z) × A.ρ.Coinvariants
noncomputable abbrev JBRepCyclicCoinvariantProperty (x : JBRepCyclicCoinvariant) : Prop := by
  rcases x with ⟨R,r,G,g,A,t,z,⟨h⟩,x⟩
  exact let e := Representation.FiniteCyclicGroup.coinvariantsEquiv A.ρ z h; e.symm (e x) = x
/-- an inhomogeneous cochain killed by its differential -/
abbrev JBGroupCocycleMk : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ G : Type, Σ g : Group G, letI := g; Σ A : Rep.{0} R G, Σ n : ℕ, Σ f : (Fin n → G) → A, PLift (inhomogeneousCochains.d A n f = 0)
noncomputable abbrev JBGroupCocycleMkProperty (x : JBGroupCocycleMk) : Prop := by
  rcases x with ⟨R,r,G,g,A,n,f,⟨h⟩⟩
  exact groupCohomology.iCocycles A n (groupCohomology.cocyclesMk (A := A) f h) = f
/-- a projective resolution of the trivial representation and a cohomology class -/
abbrev JBGroupCohomResolution : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ G : Type, Σ g : Group G, letI := g; Σ A : Rep.{0} R G, Σ n : ℕ, CategoryTheory.ProjectiveResolution (Rep.trivial R G R) × ↥(groupCohomology A n)
noncomputable abbrev JBGroupCohomResolutionProperty (x : JBGroupCohomResolution) : Prop := by
  rcases x with ⟨R,r,G,g,A,n,P,x⟩
  exact let e := groupCohomologyIso A n P; e.inv (e.hom x) = x
/-- a compatible pair of automorphisms and a group cohomology class -/
abbrev JBGroupCohomFunctor : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ G : Type, Σ g : Group G, letI := g; Σ A : Rep.{0} R G, Σ n : ℕ, Σ e : G ≃* G, Σ l : A.V ≃ₗ[R] A.V, PLift (∀ z, l.toLinearMap.comp (A.ρ z) = (A.ρ (e z)).comp l.toLinearMap) × ↥(groupCohomology A n)
noncomputable abbrev JBGroupCohomFunctorProperty (x : JBGroupCohomFunctor) : Prop := by
  rcases x with ⟨R,r,G,g,A,n,e,l,⟨h⟩,x⟩
  exact let e := groupCohomology.mapIso (A := A) (B := A) e l h n; e.inv (e.hom x) = x
/-- a function satisfying the additive first cocycle condition -/
abbrev JBCocycleTransfer0 : Type _ := Σ G : Type, Σ g : Group G, letI := g; Σ A : Type, Σ a : AddCommGroup A, letI := a; Σ d : DistribMulAction G A, letI := d; Σ f : G → A, PLift (groupCohomology.IsCocycle₁ f)
noncomputable abbrev JBCocycleTransfer0Property (x : JBCocycleTransfer0) : Prop := by
  rcases x with ⟨G,g,A,a,d,f,⟨h⟩⟩
  exact (groupCohomology.cocyclesOfIsCocycle₁ (k := ℤ) h).val = f
/-- a function satisfying the additive second cocycle condition -/
abbrev JBCocycleTransfer1 : Type _ := Σ G : Type, Σ g : Group G, letI := g; Σ A : Type, Σ a : AddCommGroup A, letI := a; Σ d : DistribMulAction G A, letI := d; Σ f : G × G → A, PLift (groupCohomology.IsCocycle₂ f)
noncomputable abbrev JBCocycleTransfer1Property (x : JBCocycleTransfer1) : Prop := by
  rcases x with ⟨G,g,A,a,d,f,⟨h⟩⟩
  exact (groupCohomology.cocyclesOfIsCocycle₂ (k := ℤ) h).val = f
/-- a function satisfying the additive first coboundary condition -/
abbrev JBCocycleTransfer2 : Type _ := Σ G : Type, Σ g : Group G, letI := g; Σ A : Type, Σ a : AddCommGroup A, letI := a; Σ d : DistribMulAction G A, letI := d; Σ f : G → A, PLift (groupCohomology.IsCoboundary₁ f)
noncomputable abbrev JBCocycleTransfer2Property (x : JBCocycleTransfer2) : Prop := by
  rcases x with ⟨G,g,A,a,d,f,⟨h⟩⟩
  exact (groupCohomology.coboundariesOfIsCoboundary₁ (k := ℤ) h).val = f
/-- a function satisfying the additive second coboundary condition -/
abbrev JBCocycleTransfer3 : Type _ := Σ G : Type, Σ g : Group G, letI := g; Σ A : Type, Σ a : AddCommGroup A, letI := a; Σ d : DistribMulAction G A, letI := d; Σ f : G × G → A, PLift (groupCohomology.IsCoboundary₂ f)
noncomputable abbrev JBCocycleTransfer3Property (x : JBCocycleTransfer3) : Prop := by
  rcases x with ⟨G,g,A,a,d,f,⟨h⟩⟩
  exact (groupCohomology.coboundariesOfIsCoboundary₂ (k := ℤ) h).val = f
/-- a function satisfying the multiplicative first cocycle condition -/
abbrev JBMulCocycleTransfer0 : Type _ := Σ G : Type, Σ g : Group G, letI := g; Σ A : Type, Σ a : CommGroup A, letI := a; Σ d : MulDistribMulAction G A, letI := d; Σ f : G → A, PLift (groupCohomology.IsMulCocycle₁ f)
noncomputable abbrev JBMulCocycleTransfer0Property (x : JBMulCocycleTransfer0) : Prop := by
  rcases x with ⟨G,g,A,a,d,f,⟨h⟩⟩
  exact (groupCohomology.cocyclesOfIsMulCocycle₁ h).val = Additive.ofMul ∘ f
/-- a function satisfying the multiplicative second cocycle condition -/
abbrev JBMulCocycleTransfer1 : Type _ := Σ G : Type, Σ g : Group G, letI := g; Σ A : Type, Σ a : CommGroup A, letI := a; Σ d : MulDistribMulAction G A, letI := d; Σ f : G × G → A, PLift (groupCohomology.IsMulCocycle₂ f)
noncomputable abbrev JBMulCocycleTransfer1Property (x : JBMulCocycleTransfer1) : Prop := by
  rcases x with ⟨G,g,A,a,d,f,⟨h⟩⟩
  exact (groupCohomology.cocyclesOfIsMulCocycle₂ h).val = Additive.ofMul ∘ f
/-- a function satisfying the multiplicative first coboundary condition -/
abbrev JBMulCocycleTransfer2 : Type _ := Σ G : Type, Σ g : Group G, letI := g; Σ A : Type, Σ a : CommGroup A, letI := a; Σ d : MulDistribMulAction G A, letI := d; Σ f : G → A, PLift (groupCohomology.IsMulCoboundary₁ f)
noncomputable abbrev JBMulCocycleTransfer2Property (x : JBMulCocycleTransfer2) : Prop := by
  rcases x with ⟨G,g,A,a,d,f,⟨h⟩⟩
  exact (groupCohomology.coboundariesOfIsMulCoboundary₁ h).val = Additive.ofMul ∘ f
/-- a function satisfying the multiplicative second coboundary condition -/
abbrev JBMulCocycleTransfer3 : Type _ := Σ G : Type, Σ g : Group G, letI := g; Σ A : Type, Σ a : CommGroup A, letI := a; Σ d : MulDistribMulAction G A, letI := d; Σ f : G × G → A, PLift (groupCohomology.IsMulCoboundary₂ f)
noncomputable abbrev JBMulCocycleTransfer3Property (x : JBMulCocycleTransfer3) : Prop := by
  rcases x with ⟨G,g,A,a,d,f,⟨h⟩⟩
  exact (groupCohomology.coboundariesOfIsMulCoboundary₂ h).val = Additive.ofMul ∘ f
/-- a group coboundary of degree one -/
abbrev JBGroupCoboundaryInclusion0 : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ G : Type, Σ g : Group G, letI := g; Σ A : Rep.{0} R G, ↥(groupCohomology.coboundaries₁ A)
noncomputable abbrev JBGroupCoboundaryInclusion0Property (x : JBGroupCoboundaryInclusion0) : Prop := by
  rcases x with ⟨R,r,G,g,A,x⟩
  exact (groupCohomology.coboundariesToCocycles₁ A x).val = x.val
/-- a group coboundary of degree two -/
abbrev JBGroupCoboundaryInclusion1 : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ G : Type, Σ g : Group G, letI := g; Σ A : Rep.{0} R G, ↥(groupCohomology.coboundaries₂ A)
noncomputable abbrev JBGroupCoboundaryInclusion1Property (x : JBGroupCoboundaryInclusion1) : Prop := by
  rcases x with ⟨R,r,G,g,A,x⟩
  exact (groupCohomology.coboundariesToCocycles₂ A x).val = x.val
/-- a cochain whose image in a short exact sequence is a differential -/
abbrev JBGroupCocycleLift : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ G : Type, Σ g : Group G, letI := g; Σ X : CategoryTheory.ShortComplex (Rep.{0} R G), Σ _s : PLift X.ShortExact, Σ i : ℕ, Σ y : (Fin i → G) → X.X₂, Σ x : (Fin (i+1) → G) → X.X₁, PLift (X.f.hom ∘ x = (groupCohomology.inhomogeneousCochains X.X₂).d i (i+1) y)
noncomputable abbrev JBGroupCocycleLiftProperty (x : JBGroupCocycleLift) : Prop := by
  rcases x with ⟨R,r,G,g,X,⟨s⟩,i,y,x,⟨h⟩⟩
  exact groupCohomology.iCocycles X.X₁ (i+1) (groupCohomology.cocyclesMkOfCompEqD s (x := x) (y := y) h) = x
/-- a projective resolution of the trivial representation and a homology class -/
abbrev JBGroupHomResolution : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ G : Type, Σ g : Group G, letI := g; Σ A : Rep.{0} R G, Σ n : ℕ, Σ d : DecidableEq G, letI := d; CategoryTheory.ProjectiveResolution (Rep.trivial R G R) × ↥(groupHomology A n)
noncomputable abbrev JBGroupHomResolutionProperty (x : JBGroupHomResolution) : Prop := by
  rcases x with ⟨R,r,G,g,A,n,d,P,x⟩
  exact let e := groupHomologyIso A n P; e.inv (e.hom x) = x
/-- a projective resolution and a class in a derived tensor product -/
abbrev JBGroupHomTor : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ G : Type, Σ g : Group G, letI := g; Σ A : Rep.{0} R G, Σ n : ℕ, Σ B : Rep.{0} R G, CategoryTheory.ProjectiveResolution B × ↥(((Rep.Tor R G n).obj A).obj B)
noncomputable abbrev JBGroupHomTorProperty (x : JBGroupHomTor) : Prop := by
  rcases x with ⟨R,r,G,g,A,n,B,P,x⟩
  exact let e := Rep.torIso A P n; e.inv (e.hom x) = x
/-- a compatible pair of automorphisms and a group homology class -/
abbrev JBGroupHomFunctor : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ G : Type, Σ g : Group G, letI := g; Σ A : Rep.{0} R G, Σ n : ℕ, Σ e : G ≃* G, Σ l : A.V ≃ₗ[R] A.V, PLift (∀ z, l.toLinearMap.comp (A.ρ z) = (A.ρ (e z)).comp l.toLinearMap) × ↥(groupHomology A n)
noncomputable abbrev JBGroupHomFunctorProperty (x : JBGroupHomFunctor) : Prop := by
  rcases x with ⟨R,r,G,g,A,n,e,l,⟨h⟩,x⟩
  exact let e := groupHomology.mapIso (A := A) (B := A) e l h n; e.inv (e.hom x) = x
/-- an inhomogeneous chain killed by its differential -/
abbrev JBGroupCycleMk : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ G : Type, Σ g : Group G, letI := g; Σ A : Rep.{0} R G, Σ n : ℕ, Σ f : (Fin (n+1) → G) →₀ A, PLift ((groupHomology.inhomogeneousChains A).d (n+1) n f = 0)
noncomputable abbrev JBGroupCycleMkProperty (x : JBGroupCycleMk) : Prop := by
  rcases x with ⟨R,r,G,g,A,n,f,⟨h⟩⟩
  exact groupHomology.iCycles A (n+1) (groupHomology.cyclesMk (A := A) (n+1) n (by simp) f h) = f
/-- a chain whose image in a short exact sequence is a boundary -/
abbrev JBGroupCycleLift : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ G : Type, Σ g : Group G, letI := g; Σ X : CategoryTheory.ShortComplex (Rep.{0} R G), Σ _s : PLift X.ShortExact, Σ i : ℕ, Σ y : (Fin (i+1) → G) →₀ X.X₂, Σ x : (Fin i → G) →₀ X.X₁, PLift (Finsupp.mapRange.linearMap X.f.hom.toLinearMap x = (groupHomology.inhomogeneousChains X.X₂).d (i+1) i y)
noncomputable abbrev JBGroupCycleLiftProperty (x : JBGroupCycleLift) : Prop := by
  rcases x with ⟨R,r,G,g,X,⟨s⟩,i,y,x,⟨h⟩⟩
  exact groupHomology.iCycles X.X₁ i (groupHomology.cyclesMkOfCompEqD s (x := x) (y := y) h) = x
/-- a group boundary of degree one -/
abbrev JBGroupBoundaryInclusion0 : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ G : Type, Σ g : Group G, letI := g; Σ A : Rep.{0} R G, ↥(groupHomology.boundaries₁ A)
noncomputable abbrev JBGroupBoundaryInclusion0Property (x : JBGroupBoundaryInclusion0) : Prop := by
  rcases x with ⟨R,r,G,g,A,x⟩
  exact (groupHomology.boundariesToCycles₁ A x).val = x.val
/-- a finitely supported chain satisfying the cycle condition -/
abbrev JBGroupCycleTransfer0 : Type _ := Σ G : Type, Σ g : Group G, letI := g; Σ A : Type, Σ a : AddCommGroup A, letI := a; Σ d : DistribMulAction G A, letI := d; Σ x : G →₀ A, PLift (groupHomology.IsCycle₁ x)
noncomputable abbrev JBGroupCycleTransfer0Property (x : JBGroupCycleTransfer0) : Prop := by
  rcases x with ⟨G,g,A,a,d,x,⟨h⟩⟩
  exact (groupHomology.cyclesOfIsCycle₁ (k := ℤ) x h).val = x
/-- a group boundary of degree two -/
abbrev JBGroupBoundaryInclusion1 : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ G : Type, Σ g : Group G, letI := g; Σ A : Rep.{0} R G, ↥(groupHomology.boundaries₂ A)
noncomputable abbrev JBGroupBoundaryInclusion1Property (x : JBGroupBoundaryInclusion1) : Prop := by
  rcases x with ⟨R,r,G,g,A,x⟩
  exact (groupHomology.boundariesToCycles₂ A x).val = x.val
/-- a finitely supported chain satisfying the cycle condition -/
abbrev JBGroupCycleTransfer1 : Type _ := Σ G : Type, Σ g : Group G, letI := g; Σ A : Type, Σ a : AddCommGroup A, letI := a; Σ d : DistribMulAction G A, letI := d; Σ x : G × G →₀ A, PLift (groupHomology.IsCycle₂ x)
noncomputable abbrev JBGroupCycleTransfer1Property (x : JBGroupCycleTransfer1) : Prop := by
  rcases x with ⟨G,g,A,a,d,x,⟨h⟩⟩
  exact (groupHomology.cyclesOfIsCycle₂ (k := ℤ) x h).val = x
/-- a first homology class with trivial action -/
abbrev JBGroupHOneTensor : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ G : Type, Σ g : Group G, letI := g; Σ A : Rep.{0} R G, Σ h : PLift A.IsTrivial, letI := h.down; ↥(groupHomology.H1 A)
noncomputable abbrev JBGroupHOneTensorProperty (x : JBGroupHOneTensor) : Prop := by
  rcases x with ⟨R,r,G,g,A,⟨h⟩,x⟩
  exact let e := groupHomology.H1AddEquivOfIsTrivial A; e.symm (e x) = x
/-- two first homology classes for a trivial action -/
abbrev JBGroupHOneMap : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ G : Type, Σ g : Group G, letI := g; Σ A : Rep.{0} R G, Σ h : PLift A.IsTrivial, letI := h.down; (groupHomology.H1 A) × (groupHomology.H1 A)
noncomputable abbrev JBGroupHOneMapProperty (x : JBGroupHOneMap) : Prop := by
  rcases x with ⟨R,r,G,g,A,⟨h⟩,x,y⟩
  exact let f := groupHomology.H1ToTensorOfIsTrivial A; f (x+y) = f x + f y
/-- an abelianization element and two coefficients with trivial action -/
abbrev JBGroupHOneClass : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ G : Type, Σ g : Group G, letI := g; Σ A : Rep.{0} R G, Σ h : PLift A.IsTrivial, letI := h.down; Additive (Abelianization G) × A × A
noncomputable abbrev JBGroupHOneClassProperty (x : JBGroupHOneClass) : Prop := by
  rcases x with ⟨R,r,G,g,A,⟨h⟩,z,x,y⟩
  exact let f := groupHomology.mkH1OfIsTrivial A z; f (x+y) = f x + f y
/-- an element of a complex computed using a projective resolution -/
abbrev JBShapiroComplex0 : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ G : Type, Σ g : Group G, letI := g; Σ S : Subgroup G, Σ A : Rep.{0} R S, Σ P : CategoryTheory.ProjectiveResolution (Rep.trivial R G R), Σ n : ℕ, ↥((P.complex.coinvariantsTensorObj (Rep.ind S.subtype A)).X n)
noncomputable abbrev JBShapiroComplex0Property (x : JBShapiroComplex0) : Prop := by
  rcases x with ⟨R,r,G,g,S,A,P,n,x⟩
  exact let e := (HomologicalComplex.eval (ModuleCat R) (ComplexShape.down ℕ) n).mapIso (groupHomology.coinvariantsTensorResProjectiveResolutionIso S A P); e.hom (e.inv x) = x
/-- an element of a complex computed using a projective resolution -/
abbrev JBShapiroComplex1 : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ G : Type, Σ g : Group G, letI := g; Σ S : Subgroup G, Σ A : Rep.{0} R S, Σ P : CategoryTheory.ProjectiveResolution (Rep.trivial R G R), Σ n : ℕ, ↥((P.complex.linearYonedaObj R (Rep.coind S.subtype A)).X n)
noncomputable abbrev JBShapiroComplex1Property (x : JBShapiroComplex1) : Prop := by
  rcases x with ⟨R,r,G,g,S,A,P,n,x⟩
  exact let e := (HomologicalComplex.eval (ModuleCat R) (ComplexShape.up ℕ) n).mapIso (groupCohomology.linearYonedaObjResProjectiveResolutionIso P A); e.hom (e.inv x) = x
/-- two chains in the standard complex -/
abbrev JBRepStandardD : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ G : Type, Σ g : Group G, letI := g; Σ n : ℕ, MonoidAlgebra R (Fin (n+1) → G) × MonoidAlgebra R (Fin (n+1) → G)
noncomputable abbrev JBRepStandardDProperty (x : JBRepStandardD) : Prop := by
  rcases x with ⟨R,r,G,g,n,x,y⟩
  exact let f := Rep.standardComplex.d R G n; f (x+y) = f x + f y
/-- two chains in the bar complex -/
abbrev JBRepBarD : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ G : Type, Σ g : Group G, letI := g; Σ n : ℕ, (Rep.free R G (Fin (n+1) → G)) × (Rep.free R G (Fin (n+1) → G))
noncomputable abbrev JBRepBarDProperty (x : JBRepBarD) : Prop := by
  rcases x with ⟨R,r,G,g,n,x,y⟩
  exact let f := (Rep.barComplex.d R G n).hom; f (x+y) = f x + f y
/-- a vector in a diagonal permutation representation -/
abbrev JBRepStandardX : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ G : Type, Σ g : Group G, letI := g; Σ n : ℕ, ↥(Rep.ofMulAction R G (Fin (n+1) → G))
noncomputable abbrev JBRepStandardXProperty (x : JBRepStandardX) : Prop := by
  rcases x with ⟨R,r,G,g,n,x⟩
  exact let e := Rep.standardComplex.xIso R G n; e.hom (e.inv x) = x
/-- two standard chains of degree zero -/
abbrev JBRepStandardAug : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ G : Type, Σ g : Group G, letI := g; (Rep.ofMulAction R G (Fin 1 → G)) × (Rep.ofMulAction R G (Fin 1 → G))
noncomputable abbrev JBRepStandardAugProperty (x : JBRepStandardAug) : Prop := by
  rcases x with ⟨R,r,G,g,x,y⟩
  exact let f := (Rep.standardComplex.ε R G).hom; f (x+y) = f x + f y
/-- two vectors in the initial term of the resolution -/
abbrev JBRepResolutionAug0 : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ G : Type, Σ g : Group G, letI := g; ((Rep.standardResolution R G).complex.X 0) × ((Rep.standardResolution R G).complex.X 0)
noncomputable abbrev JBRepResolutionAug0Property (x : JBRepResolutionAug0) : Prop := by
  rcases x with ⟨R,r,G,g,x,y⟩
  exact let f := ((Rep.standardResolution R G).π.f 0).hom; f (x+y) = f x + f y
/-- two vectors in the initial term of the resolution -/
abbrev JBRepResolutionAug1 : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ G : Type, Σ g : Group G, letI := g; ((Rep.barResolution R G).complex.X 0) × ((Rep.barResolution R G).complex.X 0)
noncomputable abbrev JBRepResolutionAug1Property (x : JBRepResolutionAug1) : Prop := by
  rcases x with ⟨R,r,G,g,x,y⟩
  exact let f := ((Rep.barResolution R G).π.f 0).hom; f (x+y) = f x + f y
/-- two chains of degree zero for a finite group -/
abbrev JBRepTateConnect : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ G : Type, Σ g : Group G, letI := g; Σ A : Rep.{0} R G, Σ t : Fintype G, letI := t; ((groupHomology.inhomogeneousChains A).X 0) × ((groupHomology.inhomogeneousChains A).X 0)
noncomputable abbrev JBRepTateConnectProperty (x : JBRepTateConnect) : Prop := by
  rcases x with ⟨R,r,G,g,A,t,x,y⟩
  exact let f := (tateComplexConnectData A).d₀.hom; f (x+y) = f x + f y
/-- a simplex of the universal cover of a classifying space -/
abbrev JBRepClassifyingIso : Type _ := Σ G : Type, Σ g : Group G, letI := g; Σ n : Opposite SimplexCategory, ((classifyingSpaceUniversalCover G).obj n).V
noncomputable abbrev JBRepClassifyingIsoProperty (x : JBRepClassifyingIso) : Prop := by
  rcases x with ⟨G,g,n,x⟩
  exact let e := (classifyingSpaceUniversalCover.cechNerveTerminalFromIso G).app n; e.hom.hom (e.inv.hom x) = x
/-- a simplex of the universal cover of a classifying space -/
abbrev JBRepClassifyingForget : Type _ := Σ G : Type, Σ g : Group G, letI := g; Σ n : Opposite SimplexCategory, ((classifyingSpaceUniversalCover G).obj n).V
noncomputable abbrev JBRepClassifyingForgetProperty (x : JBRepClassifyingForget) : Prop := by
  rcases x with ⟨G,g,n,x⟩
  exact let e := (classifyingSpaceUniversalCover.cechNerveTerminalFromIsoCompForget G).app n; e.hom (e.inv x) = x
/-- an integer and a natural number assignment -/
abbrev JBDiophConstant : Type _ := Σ A : Type, ℤ × (A → ℕ)
noncomputable abbrev JBDiophConstantProperty (x : JBDiophConstant) : Prop := by
  rcases x with ⟨A,z,x⟩
  exact Poly.const z x = z
/-- a list of polynomial functions and an assignment -/
abbrev JBDiophSum : Type _ := Σ A : Type, List (Poly A) × (A → ℕ)
noncomputable abbrev JBDiophSumProperty (x : JBDiophSum) : Prop := by
  rcases x with ⟨A,f,x⟩
  exact 0 ≤ Poly.sumsq f x
/-- a variable substitution, a polynomial function and an assignment -/
abbrev JBDiophReindex : Type _ := Σ A : Type, Σ B : Type, (A → B) × Poly A × (B → ℕ)
noncomputable abbrev JBDiophReindexProperty (x : JBDiophReindex) : Prop := by
  rcases x with ⟨A,B,f,p,x⟩
  exact Poly.map f p x = p (x ∘ f)
/-- an integer and a square root of its image in a commutative ring -/
abbrev JBZsqrtdLift : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ d : ℤ, { x : R // x * x = (d : R) }
noncomputable abbrev JBZsqrtdLiftProperty (x : JBZsqrtdLift) : Prop := by
  rcases x with ⟨R,r,d,x⟩
  exact let e := Zsqrtd.lift (R := R) (d := d); e.symm (e x) = x
/-- a radicand and an integer -/
abbrev JBZsqrtdInt : Type _ := ℤ × ℤ
noncomputable abbrev JBZsqrtdIntProperty (x : JBZsqrtdInt) : Prop := by
  rcases x with ⟨d,x⟩
  exact (Zsqrtd.ofInt x : Zsqrtd d) = x
/-- a positive modulus nonzero in the coefficient field -/
abbrev JBPrimitiveCharacter0 : Type _ := Σ K : Type, Σ k : Field K, letI := k; Σ n : PNat, PLift ((n : K) ≠ 0)
noncomputable abbrev JBPrimitiveCharacter0Property (x : JBPrimitiveCharacter0) : Prop := by
  rcases x with ⟨K,k,n,⟨h⟩⟩
  exact AddChar.IsPrimitive (AddChar.primitiveZModChar n K h).char
/-- a finite field and a field of different characteristic -/
abbrev JBPrimitiveCharacter1 : Type _ := Σ K : Type, Σ k : Field K, letI := k; Σ F : Type, Σ f : Field F, letI := f; Σ t : Fintype F, letI := t; PLift (ringChar K ≠ ringChar F)
noncomputable abbrev JBPrimitiveCharacter1Property (x : JBPrimitiveCharacter1) : Prop := by
  rcases x with ⟨K,k,F,f,t,⟨h⟩⟩
  exact AddChar.IsPrimitive (AddChar.FiniteField.primitiveChar F K h).char
/-- a nonzero exponent, a Dirichlet character and two indices -/
abbrev JBDirichletSummand : Type _ := Σ n : ℕ, Σ s : ℂ, PLift (s ≠ 0) × DirichletCharacter ℂ n × ℕ × ℕ
noncomputable abbrev JBDirichletSummandProperty (x : JBDirichletSummand) : Prop := by
  rcases x with ⟨n,s,⟨h⟩,χ,x,y⟩
  exact let f := dirichletSummandHom χ h; f (x*y) = f x * f y
/-- a bounding sieve and a divisor of its product of primes -/
abbrev JBSelbergPositive : Type _ := Σ s : BoundingSieve, Σ l : ℕ, PLift (l ∣ s.prodPrimes)
noncomputable abbrev JBSelbergPositiveProperty (x : JBSelbergPositive) : Prop := by
  rcases x with ⟨s,l,⟨h⟩⟩
  exact 0 < s.selbergTerms l
/-- a coefficient ring for the Fibonacci recurrence -/
abbrev JBFibonacciPolynomial : Type _ := Σ R : Type, CommRing R
noncomputable abbrev JBFibonacciPolynomialProperty (x : JBFibonacciPolynomial) : Prop := by
  rcases x with ⟨R,r⟩
  exact (Real.fibRec (α := R)).charPoly = Polynomial.X ^ 2 - (Polynomial.X + 1)
/-- a value in the value group with zero of a nonarchimedean local field -/
abbrev JBNonarchLocalValue : Type _ := Σ K : Type, Σ k : Field K, letI := k; Σ v : ValuativeRel K, letI := v; Σ t : TopologicalSpace K, letI := t; Σ l : PLift (IsNonarchimedeanLocalField K), letI := l.down; ValuativeRel.ValueGroupWithZero K
noncomputable abbrev JBNonarchLocalValueProperty (x : JBNonarchLocalValue) : Prop := by
  rcases x with ⟨K,k,v,t,⟨l⟩,x⟩
  exact let e := IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K; e.symm (e x) = x
/-- a nontrivial valuation trivial on constants with the variable of value at most one -/
abbrev JBRatFuncPrime : Type _ := Σ K : Type, Σ k : Field K, letI := k; Σ Γ : Type, Σ g : LinearOrderedCommGroupWithZero Γ, letI := g; Σ v : Valuation (RatFunc K) Γ, Σ a : PLift v.IsNontrivial, letI := a.down; Σ b : PLift (v.IsTrivialOn K), letI := b.down; PLift (v RatFunc.X ≤ 1)
noncomputable abbrev JBRatFuncPrimeProperty (x : JBRatFuncPrime) : Prop := by
  rcases x with ⟨K,k,Γ,g,v,⟨a⟩,⟨b⟩,⟨h⟩⟩
  exact (RatFunc.valuationIdeal h).asIdeal.IsPrime
/-- initial indices, even and odd recursion rules and a stage -/
abbrev JBParityRecIndex0 : Type _ := (Fin 1 × Fin 2) × (∀ m : ℕ, (∀ k < 2*(m+1), Fin (k+1)) → Fin (2*(m+1)+1)) × (∀ m : ℕ, (∀ k < 2*(m+1)+1, Fin (k+1)) → Fin (2*(m+1)+1+1)) × ℕ
noncomputable abbrev JBParityRecIndex0Property (x : JBParityRecIndex0) : Prop := by
  rcases x with ⟨⟨a,b⟩,u,v,n⟩
  exact let x := complEDSRec' (P := fun i => Fin (i+1)) a b u v n; x.val + x.rev.val = n
/-- initial indices, even and odd recursion rules and a stage -/
abbrev JBParityRecIndex1 : Type _ := (Fin 1 × Fin 2 × Fin 3 × Fin 4 × Fin 5) × (∀ m : ℕ, (∀ k < 2*(m+3), Fin (k+1)) → Fin (2*(m+3)+1)) × (∀ m : ℕ, (∀ k < 2*(m+2)+1, Fin (k+1)) → Fin (2*(m+2)+1+1)) × ℕ
noncomputable abbrev JBParityRecIndex1Property (x : JBParityRecIndex1) : Prop := by
  rcases x with ⟨⟨a,b,c,d,e⟩,u,v,n⟩
  exact let x := normEDSRec' (P := fun i => Fin (i+1)) a b c d e u v n; x.val + x.rev.val = n
/-- Absolute galois restriction datum. -/
noncomputable abbrev AbsoluteGalTransport (F E : Type) [Field F] [Field E] : Type :=
  (F →+* E) × Field.absoluteGaloisGroup E
noncomputable abbrev AbsoluteGalRestrictionClass {E F : Type} [Field F] [Field E] (x : AbsoluteGalTransport F E) : Set (Field.absoluteGaloisGroup F) := {g | IsConj (Field.absoluteGaloisGroup.map x.1 x.2) g}
noncomputable abbrev AbsoluteGalLiftedClass {E F : Type} [Field F] [Field E] (x : AbsoluteGalTransport F E) : Set (Field.absoluteGaloisGroup F) := letI : Algebra F E := x.1.toAlgebra; letI j : AlgebraicClosure F →ₐ[F] AlgebraicClosure E := IsAlgClosed.lift; letI : Algebra (AlgebraicClosure F) (AlgebraicClosure E) := j.toAlgebra; {g | IsConj (Field.absoluteGaloisGroup.mapOfAlgebra F E x.2) g}
/-- Normal galois action datum. -/
noncomputable abbrev NormalGaloisOrbit (F E : Type) [Field F] [Field E] [Algebra F E] : Type :=
  Σ H : {U : ClosedSubgroup (E ≃ₐ[F] E) // U.Normal}, (E ≃ₐ[F] E) × IntermediateField.fixedField H.val.1
noncomputable abbrev QuotientGaloisOrbit {E F : Type} [Field F] [Field E] [Algebra F E] [IsGalois F E] (x : NormalGaloisOrbit F E) : E := let _ := x.1.property; (InfiniteGalois.normalAutEquivQuotient x.1.val (QuotientGroup.mk x.2.1) x.2.2).val
noncomputable abbrev AmbientGaloisOrbit {E F : Type} [Field F] [Field E] [Algebra F E] [IsGalois F E] (x : NormalGaloisOrbit F E) : E := x.2.1 x.2.2.val
section
open CategoryTheory CochainComplex.HomComplex
/-- Homogeneous complex cochain. -/
noncomputable abbrev HomogeneousComplexCochain (X : Type) [SmallCategory X] [Preadditive X] : Type :=
  Σ K L : CochainComplex X ℤ, Σ m : ℤ, Cochain K L m
/-- Cochain shift datum. -/
noncomputable abbrev ShiftedComplexCochain (X : Type) [SmallCategory X] [Preadditive X] : Type :=
  HomogeneousComplexCochain X × ℤ
noncomputable abbrev ComplexOriginalCochain {X : Type} [SmallCategory X] [Preadditive X] (x : ShiftedComplexCochain X) : HomogeneousComplexCochain X := x.1
noncomputable abbrev ComplexLeftShift {X : Type} [SmallCategory X] [Preadditive X] (x : ShiftedComplexCochain X) : HomogeneousComplexCochain X := let K := x.1.1; let L := x.1.2.1; let m := x.1.2.2.1; let y := x.1.2.2.2; let a := x.2; ⟨K⟦a⟧, L, m + a, Cochain.leftShift y a (m + a) rfl⟩
noncomputable abbrev ComplexLeftTransport {X : Type} [SmallCategory X] [Preadditive X] (x : ShiftedComplexCochain X) : HomogeneousComplexCochain X := let K := x.1.1; let L := x.1.2.1; let m := x.1.2.2.1; let y := x.1.2.2.2; let a := x.2; ⟨K⟦a⟧, L, m + a, Cochain.leftShiftAddEquiv K L m a (m + a) rfl y⟩
noncomputable abbrev ComplexLeftUnshift {X : Type} [SmallCategory X] [Preadditive X] (x : ShiftedComplexCochain X) : HomogeneousComplexCochain X := let K := x.1.1; let L := x.1.2.1; let m := x.1.2.2.1; let y := x.1.2.2.2; let a := x.2; ⟨K,L,m,Cochain.leftUnshift (Cochain.leftShift y a (m + a) rfl) m rfl⟩
noncomputable abbrev ComplexRightShift {X : Type} [SmallCategory X] [Preadditive X] (x : ShiftedComplexCochain X) : HomogeneousComplexCochain X := let K := x.1.1; let L := x.1.2.1; let m := x.1.2.2.1; let y := x.1.2.2.2; let a := x.2; ⟨K, L⟦a⟧, m - a, Cochain.rightShift y a (m - a) (sub_add_cancel m a)⟩
noncomputable abbrev ComplexRightTransport {X : Type} [SmallCategory X] [Preadditive X] (x : ShiftedComplexCochain X) : HomogeneousComplexCochain X := let K := x.1.1; let L := x.1.2.1; let m := x.1.2.2.1; let y := x.1.2.2.2; let a := x.2; ⟨K, L⟦a⟧, m - a, Cochain.rightShiftAddEquiv K L m a (m - a) (sub_add_cancel m a) y⟩
noncomputable abbrev ComplexRightUnshift {X : Type} [SmallCategory X] [Preadditive X] (x : ShiftedComplexCochain X) : HomogeneousComplexCochain X := let K := x.1.1; let L := x.1.2.1; let m := x.1.2.2.1; let y := x.1.2.2.2; let a := x.2; ⟨K,L,m,Cochain.rightUnshift (Cochain.rightShift y a (m - a) (sub_add_cancel m a)) m (sub_add_cancel m a)⟩
noncomputable abbrev ComplexBothShift {X : Type} [SmallCategory X] [Preadditive X] (x : ShiftedComplexCochain X) : HomogeneousComplexCochain X := let K := x.1.1; let L := x.1.2.1; let m := x.1.2.2.1; let y := x.1.2.2.2; let a := x.2; ⟨K⟦a⟧, L⟦a⟧, m, Cochain.shift y a⟩
noncomputable abbrev ComplexBothTransport {X : Type} [SmallCategory X] [Preadditive X] (x : ShiftedComplexCochain X) : HomogeneousComplexCochain X := let K := x.1.1; let L := x.1.2.1; let m := x.1.2.2.1; let y := x.1.2.2.2; let a := x.2; ⟨K⟦a⟧, L⟦a⟧, m, Cochain.shiftAddHom K L m a y⟩
end
section
open CategoryTheory CochainComplex.HomComplex
/-- Homogeneous complex cocycle. -/
noncomputable abbrev HomogeneousComplexCocycle (X : Type) [SmallCategory X] [Preadditive X] : Type :=
  Σ K L : CochainComplex X ℤ, Σ m : ℤ, Cocycle K L m
/-- Cocycle shift datum. -/
noncomputable abbrev ShiftedComplexCocycle (X : Type) [SmallCategory X] [Preadditive X] : Type :=
  HomogeneousComplexCocycle X × ℤ
noncomputable abbrev ComplexOriginalCocycle {X : Type} [SmallCategory X] [Preadditive X] (x : ShiftedComplexCocycle X) : HomogeneousComplexCocycle X := x.1
noncomputable abbrev CocycleLeftShift {X : Type} [SmallCategory X] [Preadditive X] (x : ShiftedComplexCocycle X) : HomogeneousComplexCocycle X := let K := x.1.1; let L := x.1.2.1; let m := x.1.2.2.1; let y := x.1.2.2.2; let a := x.2; ⟨K⟦a⟧, L, m + a, Cocycle.leftShift y a (m + a) rfl⟩
noncomputable abbrev CocycleLeftTransport {X : Type} [SmallCategory X] [Preadditive X] (x : ShiftedComplexCocycle X) : HomogeneousComplexCocycle X := let K := x.1.1; let L := x.1.2.1; let m := x.1.2.2.1; let y := x.1.2.2.2; let a := x.2; ⟨K⟦a⟧, L, m + a, Cocycle.leftShiftAddEquiv m a (m + a) rfl y⟩
noncomputable abbrev CocycleLeftUnshift {X : Type} [SmallCategory X] [Preadditive X] (x : ShiftedComplexCocycle X) : HomogeneousComplexCocycle X := let K := x.1.1; let L := x.1.2.1; let m := x.1.2.2.1; let y := x.1.2.2.2; let a := x.2; ⟨K,L,m,Cocycle.leftUnshift (Cocycle.leftShift y a (m + a) rfl) m rfl⟩
noncomputable abbrev CocycleRightShift {X : Type} [SmallCategory X] [Preadditive X] (x : ShiftedComplexCocycle X) : HomogeneousComplexCocycle X := let K := x.1.1; let L := x.1.2.1; let m := x.1.2.2.1; let y := x.1.2.2.2; let a := x.2; ⟨K, L⟦a⟧, m - a, Cocycle.rightShift y a (m - a) (sub_add_cancel m a)⟩
noncomputable abbrev CocycleRightTransport {X : Type} [SmallCategory X] [Preadditive X] (x : ShiftedComplexCocycle X) : HomogeneousComplexCocycle X := let K := x.1.1; let L := x.1.2.1; let m := x.1.2.2.1; let y := x.1.2.2.2; let a := x.2; ⟨K, L⟦a⟧, m - a, Cocycle.rightShiftAddEquiv m a (m - a) (sub_add_cancel m a) y⟩
noncomputable abbrev CocycleRightUnshift {X : Type} [SmallCategory X] [Preadditive X] (x : ShiftedComplexCocycle X) : HomogeneousComplexCocycle X := let K := x.1.1; let L := x.1.2.1; let m := x.1.2.2.1; let y := x.1.2.2.2; let a := x.2; ⟨K,L,m,Cocycle.rightUnshift (Cocycle.rightShift y a (m - a) (sub_add_cancel m a)) m (sub_add_cancel m a)⟩
end
section
open CategoryTheory CochainComplex.HomComplex
/-- Morphism to a shifted complex. -/
noncomputable abbrev ShiftTargetComplexArrow (X : Type) [SmallCategory X] [Preadditive X] : Type :=
  Σ K L : CochainComplex X ℤ, Σ m : ℤ, K ⟶ L⟦m⟧
/-- Cocycle precomposition datum. -/
noncomputable abbrev CocyclePrePair (X : Type) [SmallCategory X] [Preadditive X] : Type :=
  Σ K L M : CochainComplex X ℤ, Σ m : ℤ, (K ⟶ L) × Cocycle L M m
noncomputable abbrev CocyclePreCocycle {X : Type} [SmallCategory X] [Preadditive X] (x : CocyclePrePair X) : ShiftTargetComplexArrow X := let m := x.2.2.2.1; let y := x.2.2.2.2; ⟨x.1,x.2.2.1,m,Cocycle.equivHomShift.symm (Cocycle.precomp y.2 y.1)⟩
noncomputable abbrev CocyclePreArrow {X : Type} [SmallCategory X] [Preadditive X] (x : CocyclePrePair X) : ShiftTargetComplexArrow X := let m := x.2.2.2.1; let y := x.2.2.2.2; ⟨x.1,x.2.2.1,m,y.1 ≫ Cocycle.equivHomShift.symm y.2⟩
/-- Cocycle postcomposition datum. -/
noncomputable abbrev CocyclePostPair (X : Type) [SmallCategory X] [Preadditive X] : Type :=
  Σ K L M : CochainComplex X ℤ, Σ m : ℤ, Cocycle K L m × (L ⟶ M)
noncomputable abbrev CocyclePostCocycle {X : Type} [SmallCategory X] [Preadditive X] (x : CocyclePostPair X) : ShiftTargetComplexArrow X := let m := x.2.2.2.1; let y := x.2.2.2.2; ⟨x.1,x.2.2.1,m,Cocycle.equivHomShift.symm (Cocycle.postcomp y.1 y.2)⟩
noncomputable abbrev CocyclePostArrow {X : Type} [SmallCategory X] [Preadditive X] (x : CocyclePostPair X) : ShiftTargetComplexArrow X := let m := x.2.2.2.1; let y := x.2.2.2.2; ⟨x.1,x.2.2.1,m,Cocycle.equivHomShift.symm y.1 ≫ y.2⟦m⟧'⟩
end
section
open CategoryTheory CochainComplex.HomComplex
/-- Outgoing single complex datum. -/
noncomputable abbrev FromSingleCycleData (X : Type) [SmallCategory X] [Abelian X] : Type :=
  Σ K : CochainComplex X ℤ, Σ Y : X, Σ p m : ℤ, {f : Y ⟶ K.X (p+m) // f ≫ K.d (p+m) (p+m+1) = 0}
/-- Outgoing single complex cochain value. -/
noncomputable abbrev FromSingleCochainValue (X : Type) [SmallCategory X] [Abelian X] : Type :=
  Σ K : CochainComplex X ℤ, Σ Y : X, Σ p m : ℤ, Cochain ((CochainComplex.singleFunctor X (p)).obj Y) K m
noncomputable abbrev FromSingleCycleDirect {X : Type} [SmallCategory X] [Abelian X] (x : FromSingleCycleData X) : FromSingleCochainValue X := let K := x.1; let Y := x.2.1; let p := x.2.2.1; let m := x.2.2.2.1; let a := x.2.2.2.2; ⟨K,Y,p,m,Cochain.fromSingleMk a.val (show p+m=p+m from rfl)⟩
noncomputable abbrev FromSingleCycleEquiv {X : Type} [SmallCategory X] [Abelian X] (x : FromSingleCycleData X) : FromSingleCochainValue X := let K := x.1; let Y := x.2.1; let p := x.2.2.1; let m := x.2.2.2.1; let a := x.2.2.2.2; ⟨K,Y,p,m,(Cochain.fromSingleEquiv (show p+m=p+m from rfl)).symm a.val⟩
noncomputable abbrev FromSingleCycleCycle {X : Type} [SmallCategory X] [Abelian X] (x : FromSingleCycleData X) : FromSingleCochainValue X := let K := x.1; let Y := x.2.1; let p := x.2.2.1; let m := x.2.2.2.1; let a := x.2.2.2.2; ⟨K,Y,p,m,(Cocycle.fromSingleMk a.val (show p+m=p+m from rfl) (p+m+1) rfl a.property).val⟩
/-- Incoming single complex datum. -/
noncomputable abbrev ToSingleCycleData (X : Type) [SmallCategory X] [Abelian X] : Type :=
  Σ K : CochainComplex X ℤ, Σ Y : X, Σ p _m : ℤ, {f : K.X p ⟶ Y // K.d (p-1) p ≫ f = 0}
/-- Incoming single complex cochain value. -/
noncomputable abbrev ToSingleCochainValue (X : Type) [SmallCategory X] [Abelian X] : Type :=
  Σ K : CochainComplex X ℤ, Σ Y : X, Σ p m : ℤ, Cochain K ((CochainComplex.singleFunctor X (p+m)).obj Y) m
noncomputable abbrev ToSingleCycleDirect {X : Type} [SmallCategory X] [Abelian X] (x : ToSingleCycleData X) : ToSingleCochainValue X := let K := x.1; let Y := x.2.1; let p := x.2.2.1; let m := x.2.2.2.1; let a := x.2.2.2.2; ⟨K,Y,p,m,Cochain.toSingleMk a.val (show p+m=p+m from rfl)⟩
noncomputable abbrev ToSingleCycleEquiv {X : Type} [SmallCategory X] [Abelian X] (x : ToSingleCycleData X) : ToSingleCochainValue X := let K := x.1; let Y := x.2.1; let p := x.2.2.1; let m := x.2.2.2.1; let a := x.2.2.2.2; ⟨K,Y,p,m,(Cochain.toSingleEquiv (show p+m=p+m from rfl)).symm a.val⟩
noncomputable abbrev ToSingleCycleCycle {X : Type} [SmallCategory X] [Abelian X] (x : ToSingleCycleData X) : ToSingleCochainValue X := let K := x.1; let Y := x.2.1; let p := x.2.2.1; let m := x.2.2.2.1; let a := x.2.2.2.2; ⟨K,Y,p,m,(Cocycle.toSingleMk a.val (show p+m=p+m from rfl) (p-1) (sub_add_cancel p 1) a.property).val⟩
end
section
open CategoryTheory CochainComplex.HomComplex
/-- Cochain homotopy datum. -/
noncomputable abbrev HomotopicCochainPair (X : Type) [SmallCategory X] [Preadditive X] : Type :=
  Σ K L : CochainComplex X ℤ, Σ f g : K ⟶ L, Homotopy f g
/-- Degree zero complex cochain. -/
noncomputable abbrev DegreeZeroComplexCochain (X : Type) [SmallCategory X] [Preadditive X] : Type :=
  Σ K L : CochainComplex X ℤ, Cochain K L 0
noncomputable abbrev HomotopicCochainDifferential {X : Type} [SmallCategory X] [Preadditive X] (x : HomotopicCochainPair X) : DegreeZeroComplexCochain X := ⟨x.1,x.2.1,((CochainComplex.HomComplex x.1 x.2.1).d (-1) 0) (Cochain.ofHomotopy x.2.2.2.2)⟩
noncomputable abbrev HomotopicCochainDifference {X : Type} [SmallCategory X] [Preadditive X] (x : HomotopicCochainPair X) : DegreeZeroComplexCochain X := ⟨x.1,x.2.1,Cochain.ofHoms x.2.2.1.f - Cochain.ofHoms x.2.2.2.1.f⟩
end
section
open CategoryTheory CochainComplex.HomComplex
/-- Homogeneous cochain component. -/
noncomputable abbrev HomogeneousComplexComponent (X : Type) [SmallCategory X] [Preadditive X] : Type :=
  Σ K L : CochainComplex X ℤ, Σ p m : ℤ, K.X p ⟶ L.X (p+m)
/-- Cochain component transport datum. -/
noncomputable abbrev CochainComponentAction (X : Type) [SmallCategory X] [Preadditive X] : Type :=
  {F : X ⥤ X // F.Additive} × HomogeneousComplexComponent X
noncomputable abbrev CochainComponentDirect {X : Type} [SmallCategory X] [Preadditive X] (x : CochainComponentAction X) : HomogeneousComplexComponent X := let F := x.1.val; let _ := x.1.property; let U := F.mapHomologicalComplex (ComplexShape.up ℤ); let K := x.2.1; let L := x.2.2.1; let p := x.2.2.2.1; let m := x.2.2.2.2.1; let f := x.2.2.2.2.2; ⟨U.obj K,U.obj L,p,m,F.map f⟩
noncomputable abbrev CochainComponentSingle {X : Type} [SmallCategory X] [Preadditive X] (x : CochainComponentAction X) : HomogeneousComplexComponent X := let F := x.1.val; let _ := x.1.property; let U := F.mapHomologicalComplex (ComplexShape.up ℤ); let K := x.2.1; let L := x.2.2.1; let p := x.2.2.2.1; let m := x.2.2.2.2.1; let f := x.2.2.2.2.2; ⟨U.obj K,U.obj L,p,m,(Cochain.map (Cochain.single (K := K) (L := L) (p := p) (q := p+m) f m) F).v p (p+m) rfl⟩
noncomputable abbrev CochainComponentRebuilt {X : Type} [SmallCategory X] [Preadditive X] (x : CochainComponentAction X) : HomogeneousComplexComponent X := let F := x.1.val; let _ := x.1.property; let U := F.mapHomologicalComplex (ComplexShape.up ℤ); let K := x.2.1; let L := x.2.2.1; let p := x.2.2.2.1; let m := x.2.2.2.2.1; let f := x.2.2.2.2.2; ⟨U.obj K,U.obj L,p,m,(Cochain.mk (F := U.obj K) (G := U.obj L) (n := m) (fun i j e => F.map ((Cochain.single (K := K) (L := L) (p := p) (q := p+m) f m).v i j e))).v p (p+m) rfl⟩
end
section
open CategoryTheory
/-- Bounded below homotopy transport datum. -/
noncomputable abbrev BoundedBelowHomotopyTransport (X : Type) [SmallCategory X] [Preadditive X] : Type :=
  {F : X ⥤ X // F.Additive} × HomotopyCategory.Plus X
/-- Object of the cochain homotopy category. -/
noncomputable abbrev IntegerCochainHomotopyObject (X : Type) [SmallCategory X] [Preadditive X] : Type :=
  HomotopyCategory X (ComplexShape.up ℤ)
noncomputable abbrev BoundedBelowHomotopyPlus {X : Type} [SmallCategory X] [Preadditive X] (x : BoundedBelowHomotopyTransport X) : IntegerCochainHomotopyObject X := let _ := x.1.property; (HomotopyCategory.Plus.ι X).obj ((CategoryTheory.Functor.mapHomotopyCategoryPlus x.1.val).obj x.2)
noncomputable abbrev BoundedBelowHomotopyFull {X : Type} [SmallCategory X] [Preadditive X] (x : BoundedBelowHomotopyTransport X) : IntegerCochainHomotopyObject X := let _ := x.1.property; (x.1.val.mapHomotopyCategory (ComplexShape.up ℤ)).obj ((HomotopyCategory.Plus.ι X).obj x.2)
end
section
open CategoryTheory
/-- Bounded below homotopy morphism. -/
noncomputable abbrev BoundedBelowHomotopyArrow (X : Type) [SmallCategory X] [Abelian X] : Type :=
  Σ K L : HomotopyCategory.Plus X, K ⟶ L
/-- Cochain homotopy morphism. -/
noncomputable abbrev IntegerCochainHomotopyArrow (X : Type) [SmallCategory X] [Abelian X] : Type :=
  Σ K L : HomotopyCategory X (ComplexShape.up ℤ), K ⟶ L
noncomputable abbrev BoundedBelowHomotopyInclude {X : Type} [SmallCategory X] [Abelian X] (x : BoundedBelowHomotopyArrow X) : IntegerCochainHomotopyArrow X := ⟨_,_,(HomotopyCategory.Plus.ι X).map x.2.2⟩
noncomputable abbrev BoundedBelowHomotopyQuasi {X : Type} [SmallCategory X] [Abelian X]  (x : BoundedBelowHomotopyArrow X) : Prop := HomotopyCategory.Plus.quasiIso X x.2.2
noncomputable abbrev IntegerCochainHomotopyQuasi {X : Type} [SmallCategory X] [Abelian X]  (x : IntegerCochainHomotopyArrow X) : Prop := HomotopyCategory.quasiIso X (ComplexShape.up ℤ) x.2.2
end
section
open CategoryTheory CategoryTheory.Limits CategoryTheory.ShortComplex
/-- Kernel homology datum. -/
noncomputable abbrev KernelSelectedHomology (X : Type) [SmallCategory X] [Preadditive X] : Type :=
  Σ S : {S : ShortComplex X // S.f = 0}, Σ a : KernelFork S.val.g, IsLimit a
noncomputable abbrev KernelSelectedLeft {X : Type} [SmallCategory X] [Preadditive X] (x : KernelSelectedHomology X) : X := (CategoryTheory.ShortComplex.LeftHomologyData.ofIsLimitKernelFork x.1.val x.1.property x.2.1 x.2.2).H
noncomputable abbrev KernelSelectedRight {X : Type} [SmallCategory X] [Preadditive X] (x : KernelSelectedHomology X) : X := (CategoryTheory.ShortComplex.RightHomologyData.ofIsLimitKernelFork x.1.val x.1.property x.2.1 x.2.2).H
noncomputable abbrev KernelSelectedBoth {X : Type} [SmallCategory X] [Preadditive X] (x : KernelSelectedHomology X) : X := (CategoryTheory.ShortComplex.HomologyData.ofIsLimitKernelFork x.1.val x.1.property x.2.1 x.2.2).left.H
noncomputable abbrev KernelSelectedChosen {X : Type} [SmallCategory X] [Preadditive X] (x : KernelSelectedHomology X) : X := x.2.1.pt
/-- Cokernel homology datum. -/
noncomputable abbrev CokernelSelectedHomology (X : Type) [SmallCategory X] [Preadditive X] : Type :=
  Σ S : {S : ShortComplex X // S.g = 0}, Σ a : CokernelCofork S.val.f, IsColimit a
noncomputable abbrev CokernelSelectedLeft {X : Type} [SmallCategory X] [Preadditive X] (x : CokernelSelectedHomology X) : X := (CategoryTheory.ShortComplex.LeftHomologyData.ofIsColimitCokernelCofork x.1.val x.1.property x.2.1 x.2.2).H
noncomputable abbrev CokernelSelectedRight {X : Type} [SmallCategory X] [Preadditive X] (x : CokernelSelectedHomology X) : X := (CategoryTheory.ShortComplex.RightHomologyData.ofIsColimitCokernelCofork x.1.val x.1.property x.2.1 x.2.2).H
noncomputable abbrev CokernelSelectedBoth {X : Type} [SmallCategory X] [Preadditive X] (x : CokernelSelectedHomology X) : X := (CategoryTheory.ShortComplex.HomologyData.ofIsColimitCokernelCofork x.1.val x.1.property x.2.1 x.2.2).left.H
noncomputable abbrev CokernelSelectedChosen {X : Type} [SmallCategory X] [Preadditive X] (x : CokernelSelectedHomology X) : X := x.2.1.pt
end
section
open CategoryTheory CategoryTheory.Limits
/-- Complex splicing datum. -/
noncomputable abbrev SplicedChainData (X : Type) [SmallCategory X] [Preadditive X] : Type :=
  Σ K : ChainComplex X ℕ, Σ L : CochainComplex X ℕ, CochainComplex.ConnectData K L
/-- Map of degree zero terms. -/
noncomputable abbrev SpliceArrow (X : Type) [SmallCategory X] [Preadditive X] : Type :=
  Σ K : ChainComplex X ℕ, Σ L : CochainComplex X ℕ, K.X 0 ⟶ L.X 0
noncomputable abbrev SplicedChainGiven {X : Type} [SmallCategory X] [Preadditive X] (x : SplicedChainData X) : SpliceArrow X := ⟨x.1,x.2.1,x.2.2.d₀⟩
noncomputable abbrev SplicedChainDirect {X : Type} [SmallCategory X] [Preadditive X] (x : SplicedChainData X) : SpliceArrow X := ⟨x.1,x.2.1,CochainComplex.ConnectData.d x.2.2 (Int.negSucc 0) (Int.ofNat 0)⟩
noncomputable abbrev SplicedChainFull {X : Type} [SmallCategory X] [Preadditive X] (x : SplicedChainData X) : SpliceArrow X := ⟨x.1,x.2.1,(CochainComplex.ConnectData.cochainComplex x.2.2).d (Int.negSucc 0) (Int.ofNat 0)⟩
end
section
open CategoryTheory CategoryTheory.Limits CategoryTheory.ShortComplex
/-- Short complex transport datum. -/
noncomputable abbrev HomologyTransportInput (X : Type) [SmallCategory X] [Preadditive X] : Type :=
  Σ S T : ShortComplex X, {f : S ⟶ T // Epi f.τ₁ ∧ IsIso f.τ₂ ∧ Mono f.τ₃} × S.HomologyData
noncomputable abbrev HomologyTransportLeftSource {X : Type} [SmallCategory X] [Preadditive X] (x : HomologyTransportInput X) : X := x.2.2.2.left.H
noncomputable abbrev HomologyTransportLeftTarget {X : Type} [SmallCategory X] [Preadditive X] (x : HomologyTransportInput X) : X := let f := x.2.2.1; let _ := f.property.1; let _ := f.property.2.1; let _ := f.property.2.2; (LeftHomologyData.ofEpiOfIsIsoOfMono f.val x.2.2.2.left).H
noncomputable abbrev HomologyTransportLeftBack {X : Type} [SmallCategory X] [Preadditive X] (x : HomologyTransportInput X) : X := let f := x.2.2.1; let _ := f.property.1; let _ := f.property.2.1; let _ := f.property.2.2; (LeftHomologyData.ofEpiOfIsIsoOfMono' f.val (LeftHomologyData.ofEpiOfIsIsoOfMono f.val x.2.2.2.left)).H
noncomputable abbrev HomologyTransportRightSource {X : Type} [SmallCategory X] [Preadditive X] (x : HomologyTransportInput X) : X := x.2.2.2.right.H
noncomputable abbrev HomologyTransportRightTarget {X : Type} [SmallCategory X] [Preadditive X] (x : HomologyTransportInput X) : X := let f := x.2.2.1; let _ := f.property.1; let _ := f.property.2.1; let _ := f.property.2.2; (RightHomologyData.ofEpiOfIsIsoOfMono f.val x.2.2.2.right).H
noncomputable abbrev HomologyTransportRightBack {X : Type} [SmallCategory X] [Preadditive X] (x : HomologyTransportInput X) : X := let f := x.2.2.1; let _ := f.property.1; let _ := f.property.2.1; let _ := f.property.2.2; (RightHomologyData.ofEpiOfIsIsoOfMono' f.val (RightHomologyData.ofEpiOfIsIsoOfMono f.val x.2.2.2.right)).H
end
section
open CategoryTheory CategoryTheory.Limits CategoryTheory.ShortComplex
/-- Homology factorization datum. -/
noncomputable abbrev HomologyFactorInput (X : Type) [SmallCategory X] [Abelian X] : Type :=
  Σ S : ShortComplex X, Σ k : KernelFork S.g, Σ c : CokernelCofork S.f, Σ H : X, Σ p : k.pt ⟶ H, Σ i : H ⟶ c.pt, IsLimit k × IsColimit c × PLift (Epi p ∧ Mono i ∧ k.ι ≫ c.π = p ≫ i)
noncomputable abbrev HomologyFactorMiddle {X : Type} [SmallCategory X] [Abelian X] (x : HomologyFactorInput X) : X := x.2.2.2.1
noncomputable abbrev HomologyFactorLeft {X : Type} [SmallCategory X] [Abelian X] (x : HomologyFactorInput X) : X := let h := x.2.2.2.2.2.2; let _ := h.2.2.down.1; let _ := h.2.2.down.2.1; (CategoryTheory.ShortComplex.HomologyData.ofEpiMonoFactorisation.leftHomologyData x.1 h.1 h.2.1 h.2.2.down.2.2).H
noncomputable abbrev HomologyFactorRight {X : Type} [SmallCategory X] [Abelian X] (x : HomologyFactorInput X) : X := let h := x.2.2.2.2.2.2; let _ := h.2.2.down.1; let _ := h.2.2.down.2.1; (CategoryTheory.ShortComplex.HomologyData.ofEpiMonoFactorisation.rightHomologyData x.1 h.1 h.2.1 h.2.2.down.2.2).H
noncomputable abbrev HomologyFactorProjection {X : Type} [SmallCategory X] [Abelian X] (x : HomologyFactorInput X) : ArrowsOf X := let h := x.2.2.2.2.2.2; let _ := h.2.2.down.1; let _ := h.2.2.down.2.1; ⟨_,_,x.2.2.2.2.1 ≫ (CategoryTheory.ShortComplex.HomologyData.ofEpiMonoFactorisation.isoHomology x.1 h.1 h.2.1 h.2.2.down.2.2).hom⟩
noncomputable abbrev HomologyFactorCycles {X : Type} [SmallCategory X] [Abelian X] (x : HomologyFactorInput X) : ArrowsOf X := ⟨_,_,(CategoryTheory.ShortComplex.isoCyclesOfIsLimit x.1 x.2.2.2.2.2.2.1).hom ≫ x.1.homologyπ⟩
noncomputable abbrev HomologyFactorInclusion {X : Type} [SmallCategory X] [Abelian X] (x : HomologyFactorInput X) : ArrowsOf X := let h := x.2.2.2.2.2.2; let _ := h.2.2.down.1; let _ := h.2.2.down.2.1; ⟨_,_,(CategoryTheory.ShortComplex.HomologyData.ofEpiMonoFactorisation.isoHomology x.1 h.1 h.2.1 h.2.2.down.2.2).inv ≫ x.2.2.2.2.2.1⟩
noncomputable abbrev HomologyFactorOpcycles {X : Type} [SmallCategory X] [Abelian X] (x : HomologyFactorInput X) : ArrowsOf X := ⟨_,_,x.1.homologyι ≫ (CategoryTheory.ShortComplex.isoOpcyclesOfIsColimit x.1 x.2.2.2.2.2.2.2.1).inv⟩
end
section
open CategoryTheory CategoryTheory.Limits CategoryTheory.ShortComplex
/-- Marked graded differential. -/
noncomputable abbrev GradedDifferentialMark (X : Type) [SmallCategory X] [Preadditive X] : Type :=
  Σ b : ℤ, HomologicalComplex X (ComplexShape.up' b) × ℤ
noncomputable abbrev GradedDifferentialOriginal {X : Type} [SmallCategory X] [Preadditive X] (x : GradedDifferentialMark X) : X := x.2.1.X x.2.2
noncomputable abbrev GradedDifferentialGraded {X : Type} [SmallCategory X] [Preadditive X] (x : GradedDifferentialMark X) : X := ((HomologicalComplex.homologicalComplexToDGO x.1 X).obj x.2.1).obj x.2.2
noncomputable abbrev GradedDifferentialRebuilt {X : Type} [SmallCategory X] [Preadditive X] (x : GradedDifferentialMark X) : X := ((HomologicalComplex.dgoToHomologicalComplex x.1 X).obj ((HomologicalComplex.homologicalComplexToDGO x.1 X).obj x.2.1)).X x.2.2
end
section
open CategoryTheory CategoryTheory.Limits CategoryTheory.ShortComplex
/-- Bicomplex evaluation datum. -/
noncomputable abbrev BicomplexEvaluationInput (X : Type) [SmallCategory X] [Preadditive X] : Type :=
  {F : X ⥤ X ⥤ X // F.PreservesZeroMorphisms ∧ ∀ Y, (F.obj Y).PreservesZeroMorphisms} × CochainComplex X ℤ × CochainComplex X ℤ × ℤ × ℤ
noncomputable abbrev BicomplexEvaluationDirect {X : Type} [SmallCategory X] [Preadditive X] (x : BicomplexEvaluationInput X) : X := let F := x.1.val; let K := x.2.1; let L := x.2.2.1; let p := x.2.2.2.1; let q := x.2.2.2.2; (F.obj (K.X p)).obj (L.X q)
noncomputable abbrev BicomplexEvaluationBicomplex {X : Type} [SmallCategory X] [Preadditive X] (x : BicomplexEvaluationInput X) : X := let F := x.1.val; let K := x.2.1; let L := x.2.2.1; let p := x.2.2.2.1; let q := x.2.2.2.2; let _ := x.1.property.1; let _ := x.1.property.2; let D := ((CategoryTheory.Functor.mapBifunctorHomologicalComplex F (ComplexShape.up ℤ) (ComplexShape.up ℤ)).obj K).obj L; (D.X p).X q
noncomputable abbrev BicomplexEvaluationRow {X : Type} [SmallCategory X] [Preadditive X] (x : BicomplexEvaluationInput X) : ArrowsOf X := let F := x.1.val; let K := x.2.1; let L := x.2.2.1; let p := x.2.2.2.1; let q := x.2.2.2.2; let _ := x.1.property.1; let _ := x.1.property.2; let D := ((CategoryTheory.Functor.mapBifunctorHomologicalComplex F (ComplexShape.up ℤ) (ComplexShape.up ℤ)).obj K).obj L; ⟨_,_,(D.d p (p+1)).f q⟩
noncomputable abbrev BicomplexMappedRow {X : Type} [SmallCategory X] [Preadditive X] (x : BicomplexEvaluationInput X) : ArrowsOf X := let F := x.1.val; let K := x.2.1; let L := x.2.2.1; let p := x.2.2.2.1; let q := x.2.2.2.2; ⟨_,_,(F.map (K.d p (p+1))).app (L.X q)⟩
noncomputable abbrev BicomplexEvaluationColumn {X : Type} [SmallCategory X] [Preadditive X] (x : BicomplexEvaluationInput X) : ArrowsOf X := let F := x.1.val; let K := x.2.1; let L := x.2.2.1; let p := x.2.2.2.1; let q := x.2.2.2.2; let _ := x.1.property.1; let _ := x.1.property.2; let D := ((CategoryTheory.Functor.mapBifunctorHomologicalComplex F (ComplexShape.up ℤ) (ComplexShape.up ℤ)).obj K).obj L; ⟨_,_,(D.X p).d q (q+1)⟩
noncomputable abbrev BicomplexMappedColumn {X : Type} [SmallCategory X] [Preadditive X] (x : BicomplexEvaluationInput X) : ArrowsOf X := let F := x.1.val; let K := x.2.1; let L := x.2.2.1; let p := x.2.2.2.1; let q := x.2.2.2.2; ⟨_,_,(F.obj (K.X p)).map (L.d q (q+1))⟩
end
section
open CategoryTheory CochainComplex CochainComplex.HomComplex
/-- Outgoing cone cochain datum. -/
noncomputable abbrev ConeCochainDesc (X : Type) [SmallCategory X] [Abelian X] : Type :=
  Σ K L M : CochainComplex X ℤ, Σ m : ℤ, (K ⟶ L) × ℤ × Cochain K M m × Cochain L M (m+1)
noncomputable abbrev ConeCochainDescDirect {X : Type} [SmallCategory X] [Abelian X] (x : ConeCochainDesc X) : ArrowsOf X := let y := x.2.2.2.2.2.2; let p := x.2.2.2.2.2.1; ⟨_,_,(y.2).v p _ rfl⟩
noncomputable abbrev ConeCochainDescCone {X : Type} [SmallCategory X] [Abelian X] (x : ConeCochainDesc X) : ArrowsOf X := let f := x.2.2.2.2.1; let y := x.2.2.2.2.2.2; let p := x.2.2.2.2.2.1; ⟨_,_,((Cochain.ofHom (mappingCone.inr f)).comp (mappingCone.descCochain f y.1 y.2 rfl) (zero_add _)).v p _ rfl⟩
noncomputable abbrev ConeCochainDescCocone {X : Type} [SmallCategory X] [Abelian X] (x : ConeCochainDesc X) : ArrowsOf X := let f := x.2.2.2.2.1; let y := x.2.2.2.2.2.2; let p := x.2.2.2.2.2.1; ⟨_,_,((mappingCocone.inr f).1.comp (mappingCocone.descCochain f y.1 y.2 rfl) (add_comm _ _)).v p _ rfl⟩
/-- Incoming cone cochain datum. -/
noncomputable abbrev ConeCochainLift (X : Type) [SmallCategory X] [Abelian X] : Type :=
  Σ K L M : CochainComplex X ℤ, Σ m : ℤ, (K ⟶ L) × ℤ × Cochain M K (m+1) × Cochain M L m
noncomputable abbrev ConeCochainLiftDirect {X : Type} [SmallCategory X] [Abelian X] (x : ConeCochainLift X) : ArrowsOf X := let y := x.2.2.2.2.2.2; let p := x.2.2.2.2.2.1; ⟨_,_,(y.2).v p _ rfl⟩
noncomputable abbrev ConeCochainLiftCone {X : Type} [SmallCategory X] [Abelian X] (x : ConeCochainLift X) : ArrowsOf X := let f := x.2.2.2.2.1; let y := x.2.2.2.2.2.2; let p := x.2.2.2.2.2.1; ⟨_,_,((mappingCone.liftCochain f y.1 y.2 rfl).comp (mappingCone.snd f) (add_zero _)).v p _ rfl⟩
noncomputable abbrev ConeCochainLiftCocone {X : Type} [SmallCategory X] [Abelian X] (x : ConeCochainLift X) : ArrowsOf X := let f := x.2.2.2.2.1; let y := x.2.2.2.2.2.2; let p := x.2.2.2.2.2.1; ⟨_,_,((mappingCocone.liftCochain f y.1 y.2 rfl).comp (mappingCocone.snd f) (Int.add_neg_cancel_right _ _)).v p _ rfl⟩
end
section
open CategoryTheory CochainComplex CochainComplex.HomComplex
/-- Outgoing cone morphism datum. -/
noncomputable abbrev ConeConstructorDesc (X : Type) [SmallCategory X] [Abelian X] : Type :=
  Σ K L M : CochainComplex X ℤ, Σ f : K ⟶ L, Σ _p : ℤ, Σ a : Cochain K M (-1), {b : L ⟶ M // δ (-1) 0 a = Cochain.ofHom (f ≫ b)}
noncomputable abbrev ConeConstructorDescDirect {X : Type} [SmallCategory X] [Abelian X] (x : ConeConstructorDesc X) : ArrowsOf X := let f := x.2.2.2.1; let p := x.2.2.2.2.1; let a := x.2.2.2.2.2.1; let b := x.2.2.2.2.2.2.val; ⟨_,_,(Cochain.ofHom (mappingCone.desc f a b x.2.2.2.2.2.2.property)).v p p (add_zero p)⟩
noncomputable abbrev ConeConstructorDescUnderlying {X : Type} [SmallCategory X] [Abelian X] (x : ConeConstructorDesc X) : ArrowsOf X := let f := x.2.2.2.1; let p := x.2.2.2.2.1; let a := x.2.2.2.2.2.1; let b := x.2.2.2.2.2.2.val; ⟨_,_,(mappingCone.descCochain f a (Cochain.ofHom b) (neg_add_cancel 1)).v p p (add_zero p)⟩
/-- Incoming cone morphism datum. -/
noncomputable abbrev ConeConstructorLift (X : Type) [SmallCategory X] [Abelian X] : Type :=
  Σ K L M : CochainComplex X ℤ, Σ f : K ⟶ L, Σ _p : ℤ, Σ a : Cocycle M K 1, {b : Cochain M L 0 // δ 0 1 b + a.1.comp (Cochain.ofHom f) (add_zero 1) = 0}
noncomputable abbrev ConeConstructorLiftDirect {X : Type} [SmallCategory X] [Abelian X] (x : ConeConstructorLift X) : ArrowsOf X := let f := x.2.2.2.1; let p := x.2.2.2.2.1; let a := x.2.2.2.2.2.1; let b := x.2.2.2.2.2.2.val; ⟨_,_,(Cochain.ofHom (mappingCone.lift f a b x.2.2.2.2.2.2.property)).v p p (add_zero p)⟩
noncomputable abbrev ConeConstructorLiftUnderlying {X : Type} [SmallCategory X] [Abelian X] (x : ConeConstructorLift X) : ArrowsOf X := let f := x.2.2.2.1; let p := x.2.2.2.2.1; let a := x.2.2.2.2.2.1; let b := x.2.2.2.2.2.2.val; ⟨_,_,(mappingCone.liftCochain f a.val b (zero_add 1)).v p p (add_zero p)⟩
end
section
open CategoryTheory CochainComplex CochainComplex.HomComplex
/-- Outgoing cocone morphism datum. -/
noncomputable abbrev CoconeConstructorDesc (X : Type) [SmallCategory X] [Abelian X] : Type :=
  Σ K L M : CochainComplex X ℤ, Σ f : K ⟶ L, Σ _p : ℤ, Σ a : Cochain K M 0, {b : Cocycle L M 1 // δ 0 1 a + (Cochain.ofHom f).comp b.1 (zero_add 1) = 0}
noncomputable abbrev CoconeConstructorDescDirect {X : Type} [SmallCategory X] [Abelian X] (x : CoconeConstructorDesc X) : ArrowsOf X := let f := x.2.2.2.1; let p := x.2.2.2.2.1; let a := x.2.2.2.2.2.1; let b := x.2.2.2.2.2.2.val; ⟨_,_,(Cochain.ofHom (mappingCocone.desc f a b x.2.2.2.2.2.2.property)).v p p (add_zero p)⟩
noncomputable abbrev CoconeConstructorDescUnderlying {X : Type} [SmallCategory X] [Abelian X] (x : CoconeConstructorDesc X) : ArrowsOf X := let f := x.2.2.2.1; let p := x.2.2.2.2.1; let a := x.2.2.2.2.2.1; let b := x.2.2.2.2.2.2.val; ⟨_,_,(mappingCocone.descCochain f a b.val (zero_add 1)).v p p (add_zero p)⟩
/-- Incoming cocone morphism datum. -/
noncomputable abbrev CoconeConstructorLift (X : Type) [SmallCategory X] [Abelian X] : Type :=
  Σ K L M : CochainComplex X ℤ, Σ f : K ⟶ L, Σ _p : ℤ, Σ a : M ⟶ K, {b : Cochain M L (-1) // δ (-1) 0 b + Cochain.ofHom (a ≫ f) = 0}
noncomputable abbrev CoconeConstructorLiftDirect {X : Type} [SmallCategory X] [Abelian X] (x : CoconeConstructorLift X) : ArrowsOf X := let f := x.2.2.2.1; let p := x.2.2.2.2.1; let a := x.2.2.2.2.2.1; let b := x.2.2.2.2.2.2.val; ⟨_,_,(Cochain.ofHom (mappingCocone.lift f a b x.2.2.2.2.2.2.property)).v p p (add_zero p)⟩
noncomputable abbrev CoconeConstructorLiftUnderlying {X : Type} [SmallCategory X] [Abelian X] (x : CoconeConstructorLift X) : ArrowsOf X := let f := x.2.2.2.1; let p := x.2.2.2.2.1; let a := x.2.2.2.2.2.1; let b := x.2.2.2.2.2.2.val; ⟨_,_,(mappingCocone.liftCochain f (Cochain.ofHom a) b (neg_add_cancel 1)).v p p (add_zero p)⟩
end
section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
/-- Resolution comparison datum. -/
noncomputable abbrev LeftResolutionArrowData (X : Type) [SmallCategory X] [Abelian X] : Type :=
  Σ F : {F : X ⥤ X // F.Full ∧ F.Faithful}, LeftResolution F.val × ArrowsOf X × ℕ
noncomputable abbrev LeftResolutionArrowComponent {X : Type} [SmallCategory X] [Abelian X] (x : LeftResolutionArrowData X) : ArrowsOf X := let _ := x.1.property.1; let _ := x.1.property.2; let R := x.2.1; let f := x.2.2.1.2.2; let n := x.2.2.2; ⟨_,_,(LeftResolution.chainComplexMap R f).f n⟩
noncomputable abbrev LeftResolutionArrowFunctor {X : Type} [SmallCategory X] [Abelian X] (x : LeftResolutionArrowData X) : ArrowsOf X := let _ := x.1.property.1; let _ := x.1.property.2; let R := x.2.1; let f := x.2.2.1.2.2; let n := x.2.2.2; ⟨_,_,(LeftResolution.chainComplexFunctor R |>.map f).f n⟩
end
section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
/-- Marked left resolution. -/
noncomputable abbrev MarkedLeftResolution (X : Type) [SmallCategory X] [Abelian X] : Type :=
  Σ F : {F : X ⥤ X // F.Full ∧ F.Faithful}, LeftResolution F.val × X × ℕ
noncomputable abbrev MarkedResolutionZeroComposite {X : Type} [SmallCategory X] [Abelian X] (x : MarkedLeftResolution X) : ArrowsOf X := let _ := x.1.property.1; let _ := x.1.property.2; let R := x.2.1; let Y := x.2.2.1; let e := LeftResolution.chainComplexXZeroIso R Y; ⟨_,_,e.hom ≫ e.inv⟩
noncomputable abbrev MarkedResolutionZeroIdentity {X : Type} [SmallCategory X] [Abelian X] (x : MarkedLeftResolution X) : ArrowsOf X := let _ := x.1.property.1; let _ := x.1.property.2; let R := x.2.1; let Y := x.2.2.1; ⟨_,_,𝟙 ((LeftResolution.chainComplex R Y).X 0)⟩
noncomputable abbrev MarkedResolutionOneComposite {X : Type} [SmallCategory X] [Abelian X] (x : MarkedLeftResolution X) : ArrowsOf X := let _ := x.1.property.1; let _ := x.1.property.2; let R := x.2.1; let Y := x.2.2.1; let e := LeftResolution.chainComplexXOneIso R Y; ⟨_,_,e.hom ≫ e.inv⟩
noncomputable abbrev MarkedResolutionOneIdentity {X : Type} [SmallCategory X] [Abelian X] (x : MarkedLeftResolution X) : ArrowsOf X := let _ := x.1.property.1; let _ := x.1.property.2; let R := x.2.1; let Y := x.2.2.1; ⟨_,_,𝟙 ((LeftResolution.chainComplex R Y).X 1)⟩
noncomputable abbrev MarkedResolutionStepComposite {X : Type} [SmallCategory X] [Abelian X] (x : MarkedLeftResolution X) : ArrowsOf X := let _ := x.1.property.1; let _ := x.1.property.2; let R := x.2.1; let Y := x.2.2.1; let e := LeftResolution.chainComplexXIso R Y x.2.2.2; ⟨_,_,e.hom ≫ e.inv⟩
noncomputable abbrev MarkedResolutionStepIdentity {X : Type} [SmallCategory X] [Abelian X] (x : MarkedLeftResolution X) : ArrowsOf X := let _ := x.1.property.1; let _ := x.1.property.2; let R := x.2.1; let Y := x.2.2.1; ⟨_,_,𝟙 ((LeftResolution.chainComplex R Y).X (x.2.2.2+2))⟩
end
section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian CategoryTheory.Idempotents
/-- Resolution extension datum. -/
noncomputable abbrev KaroubiResolutionInput (X : Type) [SmallCategory X] [Abelian X] : Type :=
  Σ F : {F : X ⥤ X // F.Additive}, LeftResolution F.val × X
noncomputable abbrev KaroubiResolutionInitial {X : Type} [SmallCategory X] [Abelian X] (x : KaroubiResolutionInput X) : X := let _ := x.1.property; let R := x.2.1; let Y := x.2.2; ((LeftResolution.karoubi.F' R).obj Y).X
noncomputable abbrev KaroubiResolutionExtended {X : Type} [SmallCategory X] [Abelian X] (x : KaroubiResolutionInput X) : X := let _ := x.1.property; let R := x.2.1; let Y := x.2.2; ((LeftResolution.karoubi.F R).obj ((toKaroubi X).obj Y)).X
noncomputable abbrev KaroubiResolutionBundled {X : Type} [SmallCategory X] [Abelian X] (x : KaroubiResolutionInput X) : X := let _ := x.1.property; let R := x.2.1; let Y := x.2.2; ((LeftResolution.karoubi R).F.obj ((toKaroubi X).obj Y)).X
noncomputable abbrev KaroubiResolutionSource {X : Type} [SmallCategory X] [Abelian X] (x : KaroubiResolutionInput X) : ArrowsOf X := let _ := x.1.property; let R := x.2.1; let Y := x.2.2; ⟨_,_,((LeftResolution.karoubi.π' R).app Y).f⟩
noncomputable abbrev KaroubiResolutionTarget {X : Type} [SmallCategory X] [Abelian X] (x : KaroubiResolutionInput X) : ArrowsOf X := let _ := x.1.property; let R := x.2.1; let Y := x.2.2; ⟨_,_,((LeftResolution.karoubi.π R).app ((toKaroubi X).obj Y)).f⟩
end
section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
/-- Resolution equivalence datum. -/
noncomputable abbrev TransportResolutionEquiv (X : Type) [SmallCategory X] [Abelian X] : Type :=
  Σ F G : X ⥤ X, Σ A B : X ≌ X, (G ⋙ A.functor ≅ B.functor ⋙ F) × LeftResolution F × X
noncomputable abbrev TransportResolutionEquivInduced {X : Type} [SmallCategory X] [Abelian X] (x : TransportResolutionEquiv X) : X := let A := x.2.2.1; let B := x.2.2.2.1; let z := x.2.2.2.2; (LeftResolution.transport z.2.1 A B z.1).F.obj z.2.2
noncomputable abbrev TransportResolutionEquivDirect {X : Type} [SmallCategory X] [Abelian X] (x : TransportResolutionEquiv X) : X := let A := x.2.2.1; let B := x.2.2.2.1; let z := x.2.2.2.2; B.inverse.obj (z.2.1.F.obj (A.functor.obj z.2.2))
/-- Resolution factorization datum. -/
noncomputable abbrev TransportResolutionComp (X : Type) [SmallCategory X] [Abelian X] : Type :=
  Σ F G H : X ⥤ X, (G ⋙ H ≅ F) × LeftResolution F × X
noncomputable abbrev TransportResolutionCompInduced {X : Type} [SmallCategory X] [Abelian X] (x : TransportResolutionComp X) : X := let z := x.2.2.2; (LeftResolution.ofCompIso z.2.1 z.1).F.obj z.2.2
noncomputable abbrev TransportResolutionCompDirect {X : Type} [SmallCategory X] [Abelian X] (x : TransportResolutionComp X) : X := let G := x.2.1; let z := x.2.2.2; G.obj (z.2.1.F.obj z.2.2)
end
section
open CategoryTheory CategoryTheory.Limits CategoryTheory.ShortComplex
attribute [local instance] HasDerivedCategory.standard
/-- Shifted stalk morphism. -/
noncomputable abbrev ShiftedStalkMorphism (X : Type) [SmallCategory X] [Abelian X] : Type :=
  Σ U V : X, Σ m : ℕ, ShiftedHom ((DerivedCategory.singleFunctor X 0).obj U) ((DerivedCategory.singleFunctor X 0).obj V) (m : ℤ)
noncomputable abbrev ShiftedStalkDirect {X : Type} [SmallCategory X] [Abelian X] (x : JEExtClassOf X) : ShiftedStalkMorphism X := let _ := HasExt.standard X; ⟨x.1,x.2.1,x.2.2.1,CategoryTheory.Abelian.Ext.hom x.2.2.2⟩
noncomputable abbrev ShiftedStalkEquiv {X : Type} [SmallCategory X] [Abelian X] (x : JEExtClassOf X) : ShiftedStalkMorphism X := let _ := HasExt.standard X; ⟨x.1,x.2.1,x.2.2.1,CategoryTheory.Abelian.Ext.homEquiv x.2.2.2⟩
noncomputable abbrev ShiftedStalkAdd {X : Type} [SmallCategory X] [Abelian X] (x : JEExtClassOf X) : ShiftedStalkMorphism X := let _ := HasExt.standard X; ⟨x.1,x.2.1,x.2.2.1,CategoryTheory.Abelian.Ext.homAddEquiv x.2.2.2⟩
noncomputable abbrev ShiftedStalkLinear {X : Type} [SmallCategory X] [Abelian X] (x : JEExtClassOf X) : ShiftedStalkMorphism X := let _ := HasExt.standard X; ⟨x.1,x.2.1,x.2.2.1,CategoryTheory.Abelian.Ext.homLinearEquiv (R := ℤ) x.2.2.2⟩
end
/-- a unit modulo torsion -/
abbrev JBLogUnitModel0 : Type _ := Σ R : Type, Σ r : Field R, letI := r; Σ a : PLift (NumberField R), letI := a.down; Additive ((NumberField.RingOfIntegers R)ˣ ⧸ NumberField.Units.torsion R)
noncomputable abbrev JBLogUnitModel0Property (x : JBLogUnitModel0) : Prop := by
  rcases x with ⟨R,r,⟨a⟩,x⟩
  let intMod : Module ℤ (Additive ((NumberField.RingOfIntegers R)ˣ ⧸ NumberField.Units.torsion R)) := AddCommGroup.toIntModule (Additive ((NumberField.RingOfIntegers R)ˣ ⧸ NumberField.Units.torsion R))
  exact let e := (NumberField.Units.basisModTorsion R).repr; e.symm (e x) = x
/-- a point of the logarithmic unit lattice -/
abbrev JBLogUnitModel1 : Type _ := Σ R : Type, Σ r : Field R, letI := r; Σ a : PLift (NumberField R), letI := a.down; ↥(NumberField.Units.unitLattice R)
noncomputable abbrev JBLogUnitModel1Property (x : JBLogUnitModel1) : Prop := by
  rcases x with ⟨R,r,⟨a⟩,x⟩
  exact let e := (NumberField.Units.basisUnitLattice R).repr; e.symm (e x) = x
/-- a unit modulo torsion -/
abbrev JBLogUnitModel2 : Type _ := Σ R : Type, Σ r : Field R, letI := r; Σ a : PLift (NumberField R), letI := a.down; Additive ((NumberField.RingOfIntegers R)ˣ ⧸ NumberField.Units.torsion R)
noncomputable abbrev JBLogUnitModel2Property (x : JBLogUnitModel2) : Prop := by
  rcases x with ⟨R,r,⟨a⟩,x⟩
  exact let e := (NumberField.Units.logEmbeddingEquiv R); e.symm (e x) = x
/-- two units in additive notation -/
abbrev JBLogUnitSum0 : Type _ := Σ R : Type, Σ r : Field R, letI := r; Σ a : PLift (NumberField R), letI := a.down; Additive ((NumberField.RingOfIntegers R)ˣ) × Additive ((NumberField.RingOfIntegers R)ˣ)
noncomputable abbrev JBLogUnitSum0Property (x : JBLogUnitSum0) : Prop := by
  rcases x with ⟨R,r,⟨a⟩,x,y⟩
  exact let f := NumberField.Units.logEmbedding R; f (x+y) = f x + f y
/-- two units in additive notation modulo torsion -/
abbrev JBLogUnitSum1 : Type _ := Σ R : Type, Σ r : Field R, letI := r; Σ a : PLift (NumberField R), letI := a.down; Additive ((NumberField.RingOfIntegers R)ˣ ⧸ NumberField.Units.torsion R) × Additive ((NumberField.RingOfIntegers R)ˣ ⧸ NumberField.Units.torsion R)
noncomputable abbrev JBLogUnitSum1Property (x : JBLogUnitSum1) : Prop := by
  rcases x with ⟨R,r,⟨a⟩,x,y⟩
  exact let f := NumberField.Units.logEmbeddingQuot R; f (x+y) = f x + f y
/-- a complex embedding and two units -/
abbrev JBEmbeddedUnitProduct : Type _ := Σ R : Type, Σ r : Field R, letI := r; Σ a : PLift (NumberField R), letI := a.down; (R →+* ℂ) × (NumberField.RingOfIntegers R)ˣ × (NumberField.RingOfIntegers R)ˣ
noncomputable abbrev JBEmbeddedUnitProductProperty (x : JBEmbeddedUnitProduct) : Prop := by
  rcases x with ⟨R,r,⟨a⟩,f,x,y⟩
  exact let g := NumberField.Units.complexEmbedding f; g (x*y) = g x * g y
/-- a family of units of maximal rank and a vector in logarithmic space -/
abbrev JBIndependentUnitBasis : Type _ := Σ R : Type, Σ r : Field R, letI := r; Σ a : PLift (NumberField R), letI := a.down; Σ f : Fin (NumberField.Units.rank R) → (NumberField.RingOfIntegers R)ˣ, PLift (NumberField.Units.IsMaxRank f) × NumberField.Units.dirichletUnitTheorem.logSpace R
noncomputable abbrev JBIndependentUnitBasisProperty (x : JBIndependentUnitBasis) : Prop := by
  rcases x with ⟨R,r,⟨a⟩,f,⟨h⟩,x⟩
  exact let e := (NumberField.Units.basisOfIsMaxRank h).repr; e.symm (e x) = x
/-- an index below the unit rank -/
abbrev JBUnitRankIndex : Type _ := Σ R : Type, Σ r : Field R, letI := r; Σ a : PLift (NumberField R), letI := a.down; Fin (NumberField.Units.rank R)
noncomputable abbrev JBUnitRankIndexProperty (x : JBUnitRankIndex) : Prop := by
  rcases x with ⟨R,r,⟨a⟩,x⟩
  exact let e := NumberField.Units.equivFinRank R; e.symm (e x) = x
/-- a vector in the mixed embedding space -/
abbrev JBMixedRealModel : Type _ := Σ R : Type, Σ r : Field R, letI := r; Σ a : PLift (NumberField R), letI := a.down; NumberField.mixedEmbedding.mixedSpace R
noncomputable abbrev JBMixedRealModelProperty (x : JBMixedRealModel) : Prop := by
  rcases x with ⟨R,r,⟨a⟩,x⟩
  exact let e := NumberField.mixedEmbedding.mixedSpaceToRealMixedSpace R; e.symm (e x) = x
/-- a vector in the mixed embedding space -/
abbrev JBMixedEuclideanModel : Type _ := Σ R : Type, Σ r : Field R, letI := r; Σ a : PLift (NumberField R), letI := a.down; NumberField.mixedEmbedding.mixedSpace R
noncomputable abbrev JBMixedEuclideanModelProperty (x : JBMixedEuclideanModel) : Prop := by
  rcases x with ⟨R,r,⟨a⟩,x⟩
  exact let e := NumberField.mixedEmbedding.euclidean.toMixed R; e (e.symm x) = x
/-- an embedding into the complex numbers -/
abbrev JBMixedIndex : Type _ := Σ R : Type, Σ r : Field R, letI := r; Σ a : PLift (NumberField R), letI := a.down; (R →+* ℂ)
noncomputable abbrev JBMixedIndexProperty (x : JBMixedIndex) : Prop := by
  rcases x with ⟨R,r,⟨a⟩,x⟩
  exact let e := NumberField.mixedEmbedding.indexEquiv R; e (e.symm x) = x
/-- two families of coordinates -/
abbrev JBMixedSpaceSum0 : Type _ := Σ R : Type, Σ r : Field R, letI := r; Σ a : PLift (NumberField R), letI := a.down; ((R →+* ℂ) → ℂ) × ((R →+* ℂ) → ℂ)
noncomputable abbrev JBMixedSpaceSum0Property (x : JBMixedSpaceSum0) : Prop := by
  rcases x with ⟨R,r,⟨a⟩,x,y⟩
  exact let f := NumberField.mixedEmbedding.commMap R; f (x+y) = f x + f y
/-- two families of coordinates -/
abbrev JBMixedSpaceSum1 : Type _ := Σ R : Type, Σ r : Field R, letI := r; Σ a : PLift (NumberField R), letI := a.down; NumberField.mixedEmbedding.realSpace R × NumberField.mixedEmbedding.realSpace R
noncomputable abbrev JBMixedSpaceSum1Property (x : JBMixedSpaceSum1) : Prop := by
  rcases x with ⟨R,r,⟨a⟩,x,y⟩
  exact let f := NumberField.mixedEmbedding.mixedSpaceOfRealSpace (K := R); f (x+y) = f x + f y
/-- a point in the source of the polar chart -/
abbrev JBMixedPolar0 : Type _ := Σ R : Type, Σ r : Field R, letI := r; Σ a : PLift (NumberField R), letI := a.down; {x : NumberField.mixedEmbedding.mixedSpace R // x ∈ (NumberField.mixedEmbedding.polarCoord R).source}
noncomputable abbrev JBMixedPolar0Property (x : JBMixedPolar0) : Prop := by
  rcases x with ⟨R,r,⟨a⟩,x,hx⟩
  exact let f := NumberField.mixedEmbedding.polarCoord R; f.symm (f x) = x
/-- a point in the source of the polar chart -/
abbrev JBMixedPolar1 : Type _ := Σ R : Type, Σ r : Field R, letI := r; Σ a : PLift (NumberField R), letI := a.down; {x : NumberField.mixedEmbedding.realMixedSpace R // x ∈ (NumberField.mixedEmbedding.polarCoordReal R).source}
noncomputable abbrev JBMixedPolar1Property (x : JBMixedPolar1) : Prop := by
  rcases x with ⟨R,r,⟨a⟩,x,hx⟩
  exact let f := NumberField.mixedEmbedding.polarCoordReal R; f.symm (f x) = x
/-- a point in the source of the polar chart -/
abbrev JBMixedPolar2 : Type _ := Σ R : Type, Σ r : Field R, letI := r; Σ a : PLift (NumberField R), letI := a.down; {x : NumberField.mixedEmbedding.mixedSpace R // x ∈ (NumberField.mixedEmbedding.polarSpaceCoord R).source}
noncomputable abbrev JBMixedPolar2Property (x : JBMixedPolar2) : Prop := by
  rcases x with ⟨R,r,⟨a⟩,x,hx⟩
  exact let f := NumberField.mixedEmbedding.polarSpaceCoord R; f.symm (f x) = x
/-- two mixed space vectors of nonzero norm -/
abbrev JBLogMixedProduct : Type _ := Σ R : Type, Σ r : Field R, letI := r; Σ a : PLift (NumberField R), letI := a.down; {x : NumberField.mixedEmbedding.mixedSpace R // NumberField.mixedEmbedding.norm x ≠ 0} × {y : NumberField.mixedEmbedding.mixedSpace R // NumberField.mixedEmbedding.norm y ≠ 0}
noncomputable abbrev JBLogMixedProductProperty (x : JBLogMixedProduct) : Prop := by
  rcases x with ⟨R,r,⟨a⟩,⟨x,hx⟩,y,hy⟩
  exact NumberField.mixedEmbedding.logMap (x*y) = NumberField.mixedEmbedding.logMap x + NumberField.mixedEmbedding.logMap y
/-- a mixed coordinate vector and an infinite place -/
abbrev JBMixedNormCoordinate0 : Type _ := Σ R : Type, Σ r : Field R, letI := r; Σ a : PLift (NumberField R), letI := a.down; NumberField.mixedEmbedding.mixedSpace R × NumberField.InfinitePlace R
noncomputable abbrev JBMixedNormCoordinate0Property (x : JBMixedNormCoordinate0) : Prop := by
  rcases x with ⟨R,r,⟨a⟩,x,w⟩
  exact NumberField.mixedEmbedding.normAtAllPlaces x w = NumberField.mixedEmbedding.normAtPlace w x
/-- a mixed coordinate vector and an infinite place -/
abbrev JBMixedNormCoordinate1 : Type _ := Σ R : Type, Σ r : Field R, letI := r; Σ a : PLift (NumberField R), letI := a.down; NumberField.mixedEmbedding.mixedSpace R × {w : NumberField.InfinitePlace R // w.IsComplex}
noncomputable abbrev JBMixedNormCoordinate1Property (x : JBMixedNormCoordinate1) : Prop := by
  rcases x with ⟨R,r,⟨a⟩,x,w⟩
  exact NumberField.mixedEmbedding.normAtComplexPlaces x w.val = ‖x.2 w‖
/-- a mixed coordinate vector and an infinite place -/
abbrev JBMixedNormCoordinate2 : Type _ := Σ R : Type, Σ r : Field R, letI := r; Σ a : PLift (NumberField R), letI := a.down; NumberField.mixedEmbedding.mixedSpace R × {w : NumberField.InfinitePlace R // w.IsReal}
noncomputable abbrev JBMixedNormCoordinate2Property (x : JBMixedNormCoordinate2) : Prop := by
  rcases x with ⟨R,r,⟨a⟩,x,w⟩
  exact (NumberField.mixedEmbedding.negAt (NumberField.mixedEmbedding.signSet x) x).1 w = ‖x.1 w‖
/-- nonnegative bounds on the infinite places -/
abbrev JBConvexPlaceBody0 : Type _ := Σ R : Type, Σ r : Field R, letI := r; Σ a : PLift (NumberField R), letI := a.down; (NumberField.InfinitePlace R → NNReal)
noncomputable abbrev JBConvexPlaceBody0Property (x : JBConvexPlaceBody0) : Prop := by
  rcases x with ⟨R,r,⟨a⟩,f⟩
  exact Convex ℝ (NumberField.mixedEmbedding.convexBodyLT R f)
/-- nonnegative bounds on the infinite places and a distinguished complex place -/
abbrev JBConvexPlaceBody1 : Type _ := Σ R : Type, Σ r : Field R, letI := r; Σ a : PLift (NumberField R), letI := a.down; (NumberField.InfinitePlace R → NNReal) × {w : NumberField.InfinitePlace R // w.IsComplex}
noncomputable abbrev JBConvexPlaceBody1Property (x : JBConvexPlaceBody1) : Prop := by
  rcases x with ⟨R,r,⟨a⟩,f,w⟩
  exact Convex ℝ (NumberField.mixedEmbedding.convexBodyLT' R f w)
/-- a vector in the real mixed space -/
abbrev JBPolarMeasurable : Type _ := Σ R : Type, Σ r : Field R, letI := r; Σ a : PLift (NumberField R), letI := a.down; NumberField.mixedEmbedding.realMixedSpace R
noncomputable abbrev JBPolarMeasurableProperty (x : JBPolarMeasurable) : Prop := by
  rcases x with ⟨R,r,⟨a⟩,x⟩
  exact let e := NumberField.mixedEmbedding.measurableEquivRealMixedSpacePolarSpace R; e.symm (e x) = x
/-- a point of the real mixed space -/
abbrev JBPolarDifferential : Type _ := Σ R : Type, Σ r : Field R, letI := r; Σ a : PLift (NumberField R), letI := a.down; NumberField.mixedEmbedding.realMixedSpace R
noncomputable abbrev JBPolarDifferentialProperty (x : JBPolarDifferential) : Prop := by
  rcases x with ⟨R,r,⟨a⟩,x⟩
  exact HasFDerivAt (NumberField.mixedEmbedding.polarCoordReal R).symm (NumberField.mixedEmbedding.FDerivPolarCoordRealSymm R x) x
/-- an embedding vector respecting conjugation and a coordinate index -/
abbrev JBMixedMatrixCoordinates : Type _ := Σ R : Type, Σ r : Field R, letI := r; Σ a : PLift (NumberField R), letI := a.down; Σ f : (R →+* ℂ) → ℂ, PLift (∀ φ, star (f φ) = f (NumberField.ComplexEmbedding.conjugate φ)) × NumberField.mixedEmbedding.index R
noncomputable abbrev JBMixedMatrixCoordinatesProperty (x : JBMixedMatrixCoordinates) : Prop := by
  rcases x with ⟨R,r,⟨a⟩,f,⟨h⟩,i⟩
  classical
  exact ((NumberField.mixedEmbedding.stdBasis R).repr (NumberField.mixedEmbedding.commMap R f) i : ℂ) = Matrix.mulVec (NumberField.mixedEmbedding.matrixToStdBasis R) (f ∘ NumberField.mixedEmbedding.indexEquiv R) i
/-- a point of the ideal in the fundamental cone -/
abbrev JBConeIntegerPoint : Type _ := Σ R : Type, Σ r : Field R, letI := r; Σ a : PLift (NumberField R), letI := a.down; Σ J : ↥(nonZeroDivisors (Ideal (NumberField.RingOfIntegers R))), NumberField.mixedEmbedding.fundamentalCone.idealSet R J
noncomputable abbrev JBConeIntegerPointProperty (x : JBConeIntegerPoint) : Prop := by
  rcases x with ⟨R,r,⟨a⟩,J,x⟩
  exact (NumberField.mixedEmbedding.fundamentalCone.idealSetMap R J x : NumberField.mixedEmbedding.mixedSpace R) = x.val
/-- a point of the ideal of a specified norm -/
abbrev JBIdealPointNorm : Type _ := Σ R : Type, Σ r : Field R, letI := r; Σ a : PLift (NumberField R), letI := a.down; Σ J : ↥(nonZeroDivisors (Ideal (NumberField.RingOfIntegers R))), Σ n : ℕ, {x : NumberField.mixedEmbedding.fundamentalCone.idealSet R J // NumberField.mixedEmbedding.norm x.val = n}
noncomputable abbrev JBIdealPointNormProperty (x : JBIdealPointNorm) : Prop := by
  rcases x with ⟨R,r,⟨a⟩,J,n,x⟩
  exact let e := NumberField.mixedEmbedding.fundamentalCone.idealSetEquivNorm R J n; e.symm (e x) = x
/-- an infinite place and a real parameter -/
abbrev JBSinglePlaceDerivative : Type _ := Σ R : Type, Σ r : Field R, letI := r; Σ a : PLift (NumberField R), letI := a.down; NumberField.InfinitePlace R × ℝ
noncomputable abbrev JBSinglePlaceDerivativeProperty (x : JBSinglePlaceDerivative) : Prop := by
  rcases x with ⟨R,r,⟨a⟩,w,x⟩
  exact HasDerivAt (NumberField.mixedEmbedding.fundamentalCone.expMap_single w) (NumberField.mixedEmbedding.fundamentalCone.deriv_expMap_single w x) x
/-- a vector of real parameters at the infinite places -/
abbrev JBAllPlacesDerivative : Type _ := Σ R : Type, Σ r : Field R, letI := r; Σ a : PLift (NumberField R), letI := a.down; NumberField.mixedEmbedding.realSpace R
noncomputable abbrev JBAllPlacesDerivativeProperty (x : JBAllPlacesDerivative) : Prop := by
  rcases x with ⟨R,r,⟨a⟩,x⟩
  exact HasFDerivAt NumberField.mixedEmbedding.fundamentalCone.expMap (NumberField.mixedEmbedding.fundamentalCone.fderiv_expMap x) x
/-- a vector of real place coordinates -/
abbrev JBCompleteConeBasis : Type _ := Σ R : Type, Σ r : Field R, letI := r; Σ a : PLift (NumberField R), letI := a.down; NumberField.mixedEmbedding.realSpace R
noncomputable abbrev JBCompleteConeBasisProperty (x : JBCompleteConeBasis) : Prop := by
  rcases x with ⟨R,r,⟨a⟩,x⟩
  exact let e := (NumberField.mixedEmbedding.fundamentalCone.completeBasis R).repr; e.symm (e x) = x
/-- an index of a fundamental unit -/
abbrev JBConeFinRank : Type _ := Σ R : Type, Σ r : Field R, letI := r; Σ a : PLift (NumberField R), letI := a.down; Fin (NumberField.Units.rank R)
noncomputable abbrev JBConeFinRankProperty (x : JBConeFinRank) : Prop := by
  rcases x with ⟨R,r,⟨a⟩,x⟩
  exact let e := NumberField.mixedEmbedding.fundamentalCone.equivFinRank (K := R); e.symm (e x) = x
/-- an index place -/
abbrev JBCompleteConeFamily : Type _ := Σ R : Type, Σ r : Field R, letI := r; Σ a : PLift (NumberField R), letI := a.down; NumberField.InfinitePlace R
noncomputable abbrev JBCompleteConeFamilyProperty (x : JBCompleteConeFamily) : Prop := by
  rcases x with ⟨R,r,⟨a⟩,w⟩
  exact NumberField.mixedEmbedding.fundamentalCone.completeBasis R w = NumberField.mixedEmbedding.fundamentalCone.completeFamily R w
/-- a pair of real coordinate vectors -/
abbrev JBConeLogSum : Type _ := Σ R : Type, Σ r : Field R, letI := r; Σ a : PLift (NumberField R), letI := a.down; NumberField.mixedEmbedding.realSpace R × NumberField.mixedEmbedding.realSpace R
noncomputable abbrev JBConeLogSumProperty (x : JBConeLogSum) : Prop := by
  rcases x with ⟨R,r,⟨a⟩,x,y⟩
  exact let f := NumberField.mixedEmbedding.fundamentalCone.realSpaceToLogSpace (K := R); f (x+y) = f x + f y
/-- the parameter region of a number field -/
abbrev JBConeParameter : Type _ := Σ R : Type, Σ r : Field R, letI := r; PLift (NumberField R)
noncomputable abbrev JBConeParameterProperty (x : JBConeParameter) : Prop := by
  rcases x with ⟨R,r,⟨a⟩⟩
  exact MeasurableSet (NumberField.mixedEmbedding.fundamentalCone.paramSet R)
/-- the compact region of a number field -/
abbrev JBConeCompactSet : Type _ := Σ R : Type, Σ r : Field R, letI := r; PLift (NumberField R)
noncomputable abbrev JBConeCompactSetProperty (x : JBConeCompactSet) : Prop := by
  rcases x with ⟨R,r,⟨a⟩⟩
  exact IsCompact (NumberField.mixedEmbedding.fundamentalCone.compactSet R)
/-- a point of the source of the exponential basis chart -/
abbrev JBConeBasisChart : Type _ := Σ R : Type, Σ r : Field R, letI := r; Σ a : PLift (NumberField R), letI := a.down; {x : NumberField.mixedEmbedding.realSpace R // x ∈ (NumberField.mixedEmbedding.fundamentalCone.expMapBasis (K := R)).source}
noncomputable abbrev JBConeBasisChartProperty (x : JBConeBasisChart) : Prop := by
  rcases x with ⟨R,r,⟨a⟩,x,hx⟩
  exact let f := NumberField.mixedEmbedding.fundamentalCone.expMapBasis (K := R); f.symm (f x) = x
/-- a distinguished place, an admissible positive bound and a sequence index -/
abbrev JBDirichletBound : Type _ := Σ R : Type, Σ r : Field R, letI := r; Σ a : PLift (NumberField R), letI := a.down; NumberField.InfinitePlace R × (Σ B : ℕ, PLift (NumberField.mixedEmbedding.minkowskiBound R 1 < NumberField.mixedEmbedding.convexBodyLTFactor R * B) × ℕ)
noncomputable abbrev JBDirichletBoundProperty (x : JBDirichletBound) : Prop := by
  rcases x with ⟨R,r,⟨a⟩,w,B,⟨h⟩,n⟩
  exact Int.natAbs (Algebra.norm ℤ (NumberField.Units.dirichletUnitTheorem.seq R w h n : NumberField.RingOfIntegers R)) ≤ B
/-- an infinite place of a CM number field -/
abbrev JBCMPlace : Type _ := Σ R : Type, Σ r : Field R, letI := r; Σ a : PLift (NumberField R), letI := a.down; Σ h : PLift (NumberField.IsCMField R), letI := h.down; NumberField.InfinitePlace R
noncomputable abbrev JBCMPlaceProperty (x : JBCMPlace) : Prop := by
  rcases x with ⟨R,r,⟨a⟩,⟨h⟩,x⟩
  exact let e := NumberField.IsCMField.equivInfinitePlace R; e.symm (e x) = x
/-- an algebraic integer in a CM number field -/
abbrev JBCMIntegerConjugation : Type _ := Σ R : Type, Σ r : Field R, letI := r; Σ a : PLift (NumberField R), letI := a.down; Σ h : PLift (NumberField.IsCMField R), letI := h.down; NumberField.RingOfIntegers R
noncomputable abbrev JBCMIntegerConjugationProperty (x : JBCMIntegerConjugation) : Prop := by
  rcases x with ⟨R,r,⟨a⟩,⟨h⟩,x⟩
  exact let e := NumberField.IsCMField.ringOfIntegersComplexConj R; e.symm (e x) = x
/-- two units of a CM number field -/
abbrev JBCMUnitRatio : Type _ := Σ R : Type, Σ r : Field R, letI := r; Σ a : PLift (NumberField R), letI := a.down; Σ h : PLift (NumberField.IsCMField R), letI := h.down; (NumberField.RingOfIntegers R)ˣ × (NumberField.RingOfIntegers R)ˣ
noncomputable abbrev JBCMUnitRatioProperty (x : JBCMUnitRatio) : Prop := by
  rcases x with ⟨R,r,⟨a⟩,⟨h⟩,x,y⟩
  exact let f := NumberField.IsCMField.unitsMulComplexConjInv R; f (x*y) = f x * f y
/-- an element of a reduced Artinian ring -/
abbrev JBArtinianResidues0 : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ h : PLift (IsArtinianRing R), letI := h.down; PLift (IsReduced R) × R
noncomputable abbrev JBArtinianResidues0Property (x : JBArtinianResidues0) : Prop := by
  rcases x with ⟨R,r,⟨h⟩,⟨k⟩,x⟩
  exact let e := IsArtinianRing.equivPi R; e.symm (e x) = x
/-- an element modulo the nilradical of an Artinian ring -/
abbrev JBArtinianResidues1 : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ h : PLift (IsArtinianRing R), letI := h.down; (R ⧸ nilradical R)
noncomputable abbrev JBArtinianResidues1Property (x : JBArtinianResidues1) : Prop := by
  rcases x with ⟨R,r,⟨h⟩,x⟩
  exact let e := IsArtinianRing.quotNilradicalEquivPi R; e.symm (e x) = x
/-- an element modulo a power of the nilradical of an Artinian ring -/
abbrev JBArtinianResidues2 : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ h : PLift (IsArtinianRing R), letI := h.down; Σ m : ℕ, (R ⧸ (nilradical R ^ m))
noncomputable abbrev JBArtinianResidues2Property (x : JBArtinianResidues2) : Prop := by
  rcases x with ⟨R,r,⟨h⟩,m,x⟩
  exact let e := IsArtinianRing.quotNilradicalPowEquivPi R m; e.symm (e x) = x
/-- a class of a domain -/
abbrev JBClassPicComparison : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ h : PLift (IsDomain R), letI := h.down; ClassGroup R
noncomputable abbrev JBClassPicComparisonProperty (x : JBClassPicComparison) : Prop := by
  rcases x with ⟨R,r,⟨h⟩,x⟩
  exact let e := ClassGroup.equivPic R; e.symm (e x) = x
/-- a class of a domain -/
abbrev JBClassUnitComparison : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ h : PLift (IsDomain R), letI := h.down; ClassGroup R
noncomputable abbrev JBClassUnitComparisonProperty (x : JBClassUnitComparison) : Prop := by
  rcases x with ⟨R,r,⟨h⟩,x⟩
  exact let e := @MulEquiv.toEquiv _ _ (_) (_) (ClassGroup.mulEquivUnitsSubmoduleQuotRange (R := R)); e.symm (e x) = x
/-- a domain isomorphism and an ideal class -/
abbrev JBClassIsoComparison : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ h : PLift (IsDomain R), letI := h.down; Σ S : Type, Σ s : CommRing S, letI := s; PLift (IsDomain S) × (R ≃+* S) × ClassGroup R
noncomputable abbrev JBClassIsoComparisonProperty (x : JBClassIsoComparison) : Prop := by
  rcases x with ⟨R,r,⟨h⟩,S,s,⟨k⟩,f,x⟩
  exact let e := ClassGroup.mulEquiv f; e.symm (e x) = x
/-- a nonzero fractional ideal of a domain -/
abbrev JBIntegralRepNonzero : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ h : PLift (IsDomain R), letI := h.down; {I : FractionalIdeal (nonZeroDivisors R) (FractionRing R) // I ≠ 0}
noncomputable abbrev JBIntegralRepNonzeroProperty (x : JBIntegralRepNonzero) : Prop := by
  rcases x with ⟨R,r,⟨h⟩,I,hI⟩
  exact ClassGroup.integralRep I ∈ nonZeroDivisors (Ideal R)
/-- a relative Picard class of a faithful algebra -/
abbrev JBRelativePicardClass : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ A : Type, Σ s : CommRing A, letI := s; Σ u : Algebra R A, letI := u; PLift (FaithfulSMul R A) × ↥(CommRing.relPic R A)
noncomputable abbrev JBRelativePicardClassProperty (x : JBRelativePicardClass) : Prop := by
  rcases x with ⟨R,r,A,s,u,⟨h⟩,x⟩
  exact let e := Submodule.unitsQuotEquivRelPic R A; e (e.symm x) = x
/-- a nonunital subring -/
abbrev JBClosedNonUnitalSubring : Type _ := Σ R : Type, Σ r : NonUnitalNonAssocRing R, letI := r; NonUnitalSubring R
noncomputable abbrev JBClosedNonUnitalSubringProperty (x : JBClosedNonUnitalSubring) : Prop := by
  rcases x with ⟨R,r,x⟩
  exact let g := NonUnitalSubring.gi (R := R); g.choice (x : Set R) (le_of_eq (congrArg SetLike.coe (g.l_u_eq x))) = x
/-- a nonunital subsemiring -/
abbrev JBClosedNonUnitalSubsemiring : Type _ := Σ R : Type, Σ r : NonUnitalNonAssocSemiring R, letI := r; NonUnitalSubsemiring R
noncomputable abbrev JBClosedNonUnitalSubsemiringProperty (x : JBClosedNonUnitalSubsemiring) : Prop := by
  rcases x with ⟨R,r,x⟩
  exact let g := NonUnitalSubsemiring.gi (R := R); g.choice (x : Set R) (le_of_eq (congrArg SetLike.coe (g.l_u_eq x))) = x
/-- a surjective ring map and an ideal of the target -/
abbrev JBSurjectiveIdealChoice : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ S : Type, Σ s : CommRing S, letI := s; Σ f : R →+* S, PLift (Function.Surjective f) × Ideal S
noncomputable abbrev JBSurjectiveIdealChoiceProperty (x : JBSurjectiveIdealChoice) : Prop := by
  rcases x with ⟨R,r,S,s,f,⟨h⟩,x⟩
  exact let g := Ideal.giMapComap f h; g.choice (Ideal.comap f x) (le_of_eq (congrArg (Ideal.comap f) (g.l_u_eq x))) = x
/-- a selection of isotypic components in a semisimple module -/
abbrev JBComponentCoinsertion : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ M : Type, Σ m : AddCommGroup M, letI := m; Σ a : Module R M, letI := a; PLift (IsSemisimpleModule R M) × Set (isotypicComponents R M)
noncomputable abbrev JBComponentCoinsertionProperty (x : JBComponentCoinsertion) : Prop := by
  rcases x with ⟨R,r,M,m,a,⟨h⟩,x⟩
  exact let g := GaloisCoinsertion.setIsotypicComponents R M; let e := OrderIso.setIsotypicComponents (R := R) (M := M); g.choice (e x) (le_of_eq (e.apply_symm_apply (e x)).symm) = x
/-- a module class modulo scalar multiples -/
abbrev JBQuotientTensorModel0 : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ M : Type, Σ m : AddCommGroup M, letI := m; Σ a : Module R M, letI := a; Σ c : R, QuotSMulTop c M
noncomputable abbrev JBQuotientTensorModel0Property (x : JBQuotientTensorModel0) : Prop := by
  rcases x with ⟨R,r,M,m,a,c,x⟩
  exact let e := QuotSMulTop.equivQuotTensor c M; e.symm (e x) = x
/-- a module class modulo scalar multiples -/
abbrev JBQuotientTensorModel1 : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ M : Type, Σ m : AddCommGroup M, letI := m; Σ a : Module R M, letI := a; Σ c : R, QuotSMulTop c M
noncomputable abbrev JBQuotientTensorModel1Property (x : JBQuotientTensorModel1) : Prop := by
  rcases x with ⟨R,r,M,m,a,c,x⟩
  exact let e := QuotSMulTop.equivTensorQuot c M; e.symm (e x) = x
/-- an algebra map and a power basis of its source -/
abbrev JBPowerLiftModel0 : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ S : Type, Σ s : CommRing S, letI := s; Σ a : Algebra R S, letI := a; Σ T : Type, Σ t : CommRing T, letI := t; Σ b : Algebra R T, letI := b; PowerBasis R S × (S →ₐ[R] T)
noncomputable abbrev JBPowerLiftModel0Property (x : JBPowerLiftModel0) : Prop := by
  rcases x with ⟨R,r,S,s,a,T,t,b,p,x⟩
  exact let e := PowerBasis.liftEquiv (S' := T) p; e.symm (e x) = x
/-- an algebra map and a power basis of its source -/
abbrev JBPowerLiftModel1 : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ S : Type, Σ s : CommRing S, letI := s; Σ a : Algebra R S, letI := a; Σ T : Type, Σ t : CommRing T, letI := t; Σ b : Algebra R T, letI := b; PLift (IsDomain T) × PowerBasis R S × (S →ₐ[R] T)
noncomputable abbrev JBPowerLiftModel1Property (x : JBPowerLiftModel1) : Prop := by
  rcases x with ⟨R,r,S,s,a,T,t,b,⟨h⟩,p,x⟩
  exact let e := PowerBasis.liftEquiv' (B := T) p; e.symm (e x) = x
/-- a finite basis enumerating powers of a specified element -/
abbrev JBPowerBasisRecognition : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ S : Type, Σ s : CommRing S, letI := s; Σ a : Algebra R S, letI := a; Σ n : ℕ, Σ B : Module.Basis (Fin n) R S, Σ x : S, Σ e : Fin n ≃ Fin (Fintype.card (Fin n)), PLift (∀ i, B i = x ^ (e i : ℕ))
noncomputable abbrev JBPowerBasisRecognitionProperty (x : JBPowerBasisRecognition) : Prop := by
  rcases x with ⟨R,r,S,s,a,n,B,x,e,⟨h⟩⟩
  exact (Module.Basis.PowerBasis B e h).gen = x
/-- a fractional ideal and a set equal to its underlying set -/
abbrev JBIdealCarrierReplacement : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ h : PLift (IsDomain R), letI := h.down; Σ I : FractionalIdeal (nonZeroDivisors R) (FractionRing R), {s : Set (FractionRing R) // s = ↑I}
noncomputable abbrev JBIdealCarrierReplacementProperty (x : JBIdealCarrierReplacement) : Prop := by
  rcases x with ⟨R,r,⟨h⟩,I,s,hs⟩
  exact FractionalIdeal.copy I s hs = I
/-- two fractional ideals and a ring map compatible with the denominators -/
abbrev JBFractionalIdealExtension : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ S : Type, Σ s : CommRing S, letI := s; Σ M : Submonoid R, Σ N : Submonoid S, Σ f : R →+* S, PLift (M ≤ Submonoid.comap f N) × FractionalIdeal M (Localization M) × FractionalIdeal M (Localization M)
noncomputable abbrev JBFractionalIdealExtensionProperty (x : JBFractionalIdealExtension) : Prop := by
  rcases x with ⟨R,r,S,s,M,N,f,⟨h⟩,x,y⟩
  exact let f := FractionalIdeal.extendedHom' (K := Localization M) (Localization N) h; f (x+y) = f x + f y
/-- two Witt vectors over the reduction modulo the prime and a component index -/
abbrev JBFontaineSum0 : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ p : ℕ, Σ h : PLift (Fact p.Prime), letI := h.down; ℕ × WittVector p (R ⧸ Ideal.span {(p : R)}) × WittVector p (R ⧸ Ideal.span {(p : R)})
noncomputable abbrev JBFontaineSum0Property (x : JBFontaineSum0) : Prop := by
  rcases x with ⟨R,r,p,⟨h⟩,n,x,y⟩
  exact let f := WittVector.ghostComponentModPPow (R := R) (p := p) n; f (x+y) = f x + f y
/-- two Witt vectors of the pretilt over an adically complete ring with the prime noninvertible -/
abbrev JBFontaineSum1 : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ p : ℕ, Σ h : PLift (Fact p.Prime), letI := h.down; PLift (Fact (¬ IsUnit (p : R))) × PLift (IsAdicComplete (Ideal.span {(p : R)}) R) × ℕ × WittVector p (PreTilt R p) × WittVector p (PreTilt R p)
noncomputable abbrev JBFontaineSum1Property (x : JBFontaineSum1) : Prop := by
  rcases x with ⟨R,r,p,⟨h⟩,⟨u⟩,⟨c⟩,n,x,y⟩
  exact let f := WittVector.fontaineThetaModPPow R p n; f (x+y) = f x + f y
/-- two Witt vectors of the pretilt over an adically complete ring with the prime noninvertible -/
abbrev JBFontaineSum2 : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ p : ℕ, Σ h : PLift (Fact p.Prime), letI := h.down; PLift (Fact (¬ IsUnit (p : R))) × PLift (IsAdicComplete (Ideal.span {(p : R)}) R) × WittVector p (PreTilt R p) × WittVector p (PreTilt R p)
noncomputable abbrev JBFontaineSum2Property (x : JBFontaineSum2) : Prop := by
  rcases x with ⟨R,r,p,⟨h⟩,⟨u⟩,⟨c⟩,x,y⟩
  exact let f := WittVector.fontaineTheta R p; f (x+y) = f x + f y
/-- a polynomial law and a scalar extension -/
abbrev JBPolynomialLawLift : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ M : Type, Σ m : AddCommGroup M, letI := m; Σ a : Module R M, letI := a; Σ N : Type, Σ n : AddCommGroup N, letI := n; Σ b : Module R N, letI := b; Σ S : Type, Σ s : CommRing S, letI := s; Σ c : Algebra R S, letI := c; PolynomialLaw R M N
noncomputable abbrev JBPolynomialLawLiftProperty (x : JBPolynomialLawLift) : Prop := by
  rcases x with ⟨R,r,M,m,a,N,n,b,S,s,c,f⟩
  exact Function.FactorsThrough (PolynomialLaw.toFunLifted S f) (PolynomialLaw.π R M S)
/-- an irreducible associate and a finite multiset of irreducibles -/
abbrev JBFiniteFactorCount : Type _ := Σ R : Type, Σ r : CommMonoidWithZero R, letI := r; {a : Associates R // Irreducible a} × Multiset {a : Associates R // Irreducible a}
noncomputable abbrev JBFiniteFactorCountProperty (x : JBFiniteFactorCount) : Prop := by
  rcases x with ⟨R,r,p,s⟩
  classical
  exact Associates.bcount p (WithTop.some s) = s.count p
/-- two elements of a field generated by an algebraically independent family -/
abbrev JBRationalRepresentationSum : Type _ := Σ R : Type, Σ r : Field R, letI := r; Σ S : Type, Σ s : Field S, letI := s; Σ a : Algebra R S, letI := a; Σ I : Type, Σ f : I → S, PLift (AlgebraicIndependent R f) × (IntermediateField.adjoin R (Set.range f)) × (IntermediateField.adjoin R (Set.range f))
noncomputable abbrev JBRationalRepresentationSumProperty (x : JBRationalRepresentationSum) : Prop := by
  rcases x with ⟨R,r,S,s,a,I,f,⟨h⟩,x,y⟩
  exact let f := AlgebraicIndependent.reprField h; f (x+y) = f x + f y
/-- two cotangent vectors of a presentation with finitely many relations -/
abbrev JBPreCotangentSum : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ S : Type, Σ s : CommRing S, letI := s; Σ a : Algebra R S, letI := a; Σ I : Type, Σ J : Type, Σ h : PLift (Finite J), letI := h.down; Σ P : Algebra.PreSubmersivePresentation R S I J, P.toExtension.Cotangent × P.toExtension.Cotangent
noncomputable abbrev JBPreCotangentSumProperty (x : JBPreCotangentSum) : Prop := by
  rcases x with ⟨R,r,S,s,a,I,J,⟨h⟩,P,x,y⟩
  exact P.cotangentComplexAux (x+y) = P.cotangentComplexAux x + P.cotangentComplexAux y
/-- a cotangent vector of a submersive presentation -/
abbrev JBSubmersiveSection : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ S : Type, Σ s : CommRing S, letI := s; Σ a : Algebra R S, letI := a; Σ I : Type, Σ J : Type, Σ h : PLift (Finite J), letI := h.down; Σ P : Algebra.SubmersivePresentation R S I J, P.toExtension.Cotangent
noncomputable abbrev JBSubmersiveSectionProperty (x : JBSubmersiveSection) : Prop := by
  rcases x with ⟨R,r,S,s,a,I,J,⟨h⟩,P,x⟩
  exact P.sectionCotangent (P.toExtension.cotangentComplex x) = x
/-- a first cotangent homology class and two formally smooth presentations -/
abbrev JBHOneSmooth : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ S : Type, Σ s : CommRing S, letI := s; Σ a : Algebra R S, letI := a; Σ P : Algebra.Extension.{0,0,0} R S, Σ Q : Algebra.Extension.{0,0,0} R S, PLift (Algebra.FormallySmooth R P.Ring) × PLift (Algebra.FormallySmooth R Q.Ring) × P.H1Cotangent
noncomputable abbrev JBHOneSmoothProperty (x : JBHOneSmooth) : Prop := by
  rcases x with ⟨R,r,S,s,a,P,Q,⟨h⟩,⟨k⟩,x⟩
  exact let e := Algebra.Extension.H1Cotangent.equivOfFormallySmooth P Q; e.symm (e x) = x
/-- a section of a square zero extension and a kernel element -/
abbrev JBSplitKerComparison : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ S : Type, Σ s : CommRing S, letI := s; Σ a : Algebra R S, letI := a; Σ T : Type, Σ t : CommRing T, letI := t; Σ b : Algebra R T, letI := b; Σ c : Algebra S T, letI := c; Σ l : PLift (IsScalarTower R S T), letI := l.down; Σ g : T →ₐ[R] S, PLift ((RingHom.ker (algebraMap S T)) ^ 2 = ⊥) × PLift ((IsScalarTower.toAlgHom R S T).comp g = AlgHom.id R T) × ↥(RingHom.ker (algebraMap S T))
noncomputable abbrev JBSplitKerComparisonProperty (x : JBSplitKerComparison) : Prop := by
  rcases x with ⟨R,r,S,s,a,T,t,b,c,⟨l⟩,g,⟨h⟩,⟨k⟩,x⟩
  exact retractionOfSectionOfKerSqZero g h k (KaehlerDifferential.kerToTensor R S T x) = x
/-- a coordinate corner of the module of columns -/
abbrev JBMatrixModuleCorner : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ M : Type, Σ m : AddCommGroup M, letI := m; Σ a : Module R M, letI := a; Σ n : ℕ, Σ i : Fin n, (open Matrix.Module in MatrixModCat.toModuleCatObj R (Fin n → M) i)
noncomputable abbrev JBMatrixModuleCornerProperty (x : JBMatrixModuleCorner) : Prop := by
  rcases x with ⟨R,r,M,m,a,n,i,x⟩
  exact open Matrix.Module in let e := fromModuleCatToModuleCatLinearEquivtoModuleCatObj R M i; e (e.symm x) = x
/-- a module element and a chosen matrix index -/
abbrev JBMatrixMorita : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ M : Type, Σ m : AddCommGroup M, letI := m; Σ a : Module R M, letI := a; Σ n : ℕ, Fin n × M
noncomputable abbrev JBMatrixMoritaProperty (x : JBMatrixMorita) : Prop := by
  rcases x with ⟨R,r,M,m,a,n,i,x⟩
  exact let e := (moritaEquivalenceMatrix R R i).eqv.unitIso.app (ModuleCat.of R M); e.inv (e.hom x) = x
/-- a residue class and an algebraic integer whose order exponent is prime to the residue characteristic -/
abbrev JBIntegralPrimeReduction : Type _ := Σ R : Type, Σ r : Field R, letI := r; Σ a : PLift (NumberField R), letI := a.down; Σ p : ℕ, Σ h : PLift (Fact p.Prime), letI := h.down; Σ z : NumberField.RingOfIntegers R, PLift (¬ p ∣ RingOfIntegers.exponent z) × (NumberField.RingOfIntegers R ⧸ Ideal.span {(p : NumberField.RingOfIntegers R)})
noncomputable abbrev JBIntegralPrimeReductionProperty (x : JBIntegralPrimeReduction) : Prop := by
  rcases x with ⟨R,r,⟨a⟩,p,⟨h⟩,z,⟨hp⟩,x⟩
  exact let e := RingOfIntegers.ZModXQuotSpanEquivQuotSpan hp; e (e.symm x) = x
/-- a monic factor at a prime not dividing the order exponent -/
abbrev JBPrimeFactorReduction : Type _ := Σ R : Type, Σ r : Field R, letI := r; Σ a : PLift (NumberField R), letI := a.down; Σ p : ℕ, Σ h : PLift (Fact p.Prime), letI := h.down; Σ z : NumberField.RingOfIntegers R, PLift (¬ p ∣ RingOfIntegers.exponent z) × ↥(RingOfIntegers.monicFactorsMod z p)
noncomputable abbrev JBPrimeFactorReductionProperty (x : JBPrimeFactorReduction) : Prop := by
  rcases x with ⟨R,r,⟨a⟩,p,⟨h⟩,z,⟨hp⟩,x⟩
  exact let e := NumberField.Ideal.primesOverSpanEquivMonicFactorsMod hp; e (e.symm x) = x
/-- a lifted monic factor and a polynomial residue class at a prime not dividing the order exponent -/
abbrev JBPairedPrimeReduction : Type _ := Σ R : Type, Σ r : Field R, letI := r; Σ a : PLift (NumberField R), letI := a.down; Σ p : ℕ, Σ h : PLift (Fact p.Prime), letI := h.down; Σ z : NumberField.RingOfIntegers R, PLift (¬ p ∣ RingOfIntegers.exponent z) × (Σ Q : Polynomial ℤ, PLift (Q.map (Int.castRingHom (ZMod p)) ∈ RingOfIntegers.monicFactorsMod z p) × (Polynomial (ZMod p) ⧸ Ideal.span {Q.map (Int.castRingHom (ZMod p))}))
noncomputable abbrev JBPairedPrimeReductionProperty (x : JBPairedPrimeReduction) : Prop := by
  rcases x with ⟨R,r,⟨a⟩,p,⟨h⟩,z,⟨hp⟩,Q,⟨hq⟩,x⟩
  exact let e := RingOfIntegers.ZModXQuotSpanEquivQuotSpanPair hp hq; e.symm (e x) = x
/-- an integral ideal and two torsion units -/
abbrev JBTorsionResidueProduct0 : Type _ := Σ R : Type, Σ r : Field R, letI := r; Σ a : PLift (NumberField R), letI := a.down; Ideal (NumberField.RingOfIntegers R) × (Σ n : ℕ, ↥(rootsOfUnity n (NumberField.RingOfIntegers R)) × ↥(rootsOfUnity n (NumberField.RingOfIntegers R)))
noncomputable abbrev JBTorsionResidueProduct0Property (x : JBTorsionResidueProduct0) : Prop := by
  rcases x with ⟨R,r,⟨a⟩,I,n,x,y⟩
  exact let f := Ideal.rootsOfUnityMapQuot I n; f (x*y) = f x * f y
/-- an integral ideal and two torsion units -/
abbrev JBTorsionResidueProduct1 : Type _ := Σ R : Type, Σ r : Field R, letI := r; Σ a : PLift (NumberField R), letI := a.down; Ideal (NumberField.RingOfIntegers R) × ↥(NumberField.Units.torsion R) × ↥(NumberField.Units.torsion R)
noncomputable abbrev JBTorsionResidueProduct1Property (x : JBTorsionResidueProduct1) : Prop := by
  rcases x with ⟨R,r,⟨a⟩,I,x,y⟩
  exact let f := Ideal.torsionMapQuot I; f (x*y) = f x * f y
/-- an associate class of nonzero algebraic integers -/
abbrev JBConeIntegerSurjection : Type _ := Σ R : Type, Σ r : Field R, letI := r; Σ a : PLift (NumberField R), letI := a.down; Associates ↥(nonZeroDivisors (NumberField.RingOfIntegers R))
noncomputable abbrev JBConeIntegerSurjectionProperty (x : JBConeIntegerSurjection) : Prop := by
  rcases x with ⟨R,r,⟨a⟩,x⟩
  exact ∃ y, NumberField.mixedEmbedding.fundamentalCone.integerSetToAssociates R y = x
/-- a vector of real place coordinates -/
abbrev JBConeBasisDifferential : Type _ := Σ R : Type, Σ r : Field R, letI := r; Σ a : PLift (NumberField R), letI := a.down; NumberField.mixedEmbedding.realSpace R
noncomputable abbrev JBConeBasisDifferentialProperty (x : JBConeBasisDifferential) : Prop := by
  rcases x with ⟨R,r,⟨a⟩,x⟩
  exact HasFDerivAt NumberField.mixedEmbedding.fundamentalCone.expMapBasis (NumberField.mixedEmbedding.fundamentalCone.fderiv_expMapBasis R x) x
/-- an element of the Euclidean integer lattice -/
abbrev JBEuclideanIntegerLattice : Type _ := Σ R : Type, Σ r : Field R, letI := r; Σ a : PLift (NumberField R), letI := a.down; ↥(NumberField.mixedEmbedding.euclidean.integerLattice R)
noncomputable abbrev JBEuclideanIntegerLatticeProperty (x : JBEuclideanIntegerLattice) : Prop := by
  rcases x with ⟨R,r,⟨a⟩,x⟩
  exact NumberField.mixedEmbedding.euclidean.toMixed R x.val ∈ NumberField.mixedEmbedding.integerLattice R
/-- two algebraic integers in a finite extension -/
abbrev JBIntegerNormProduct : Type _ := Σ R : Type, Σ r : Field R, letI := r; Σ S : Type, Σ s : Field S, letI := s; Σ a : Algebra R S, letI := a; PLift (FiniteDimensional R S) × NumberField.RingOfIntegers S × NumberField.RingOfIntegers S
noncomputable abbrev JBIntegerNormProductProperty (x : JBIntegerNormProduct) : Prop := by
  rcases x with ⟨R,r,S,s,a,⟨h⟩,x,y⟩
  exact let f := RingOfIntegers.norm (L := S) R; f (x*y) = f x * f y
/-- a CM number field and its real fundamental units -/
abbrev JBCMRealGenerators : Type _ := Σ R : Type, Σ r : Field R, letI := r; Σ a : PLift (NumberField R), letI := a.down; PLift (NumberField.IsCMField R)
noncomputable abbrev JBCMRealGeneratorsProperty (x : JBCMRealGenerators) : Prop := by
  rcases x with ⟨R,r,⟨a⟩,⟨h⟩⟩
  exact Subgroup.closure (Set.range (NumberField.IsCMField.realFundSystem R)) ⊔ NumberField.Units.torsion R = NumberField.IsCMField.realUnits R ⊔ NumberField.Units.torsion R
/-- a modulus for the quadratic sequence algebra -/
abbrev JBLucasUnitPair : Type _ := ℕ
noncomputable abbrev JBLucasUnitPairProperty (x : JBLucasUnitPair) : Prop := by
  let m := x
  exact (LucasLehmer.X.ω : LucasLehmer.X m) * LucasLehmer.X.ωb = 1
/-- a modulus for the quadratic sequence algebra -/
abbrev JBLucasRoot : Type _ := ℕ
noncomputable abbrev JBLucasRootProperty (x : JBLucasRoot) : Prop := by
  let m := x
  exact (LucasLehmer.X.α : LucasLehmer.X m) ^ 2 = 3
/-- a Lucas parameter and an exponent -/
abbrev JBLucasUnitPower : Type _ := ℕ × ℕ
noncomputable abbrev JBLucasUnitPowerProperty (x : JBLucasUnitPower) : Prop := by
  rcases x with ⟨p,n⟩
  exact ((LucasLehmer.ωUnit p ^ n : (LucasLehmer.X (LucasLehmer.q p))ˣ) : LucasLehmer.X (LucasLehmer.q p)) = LucasLehmer.X.ω ^ n
/-- an integral basis of a number field -/
abbrev JBIntegerApproxSet : Type _ := Σ R : Type, Σ r : Field R, letI := r; Σ a : PLift (NumberField R), letI := a.down; Σ n : ℕ, Module.Basis (Fin n) ℤ (NumberField.RingOfIntegers R)
noncomputable abbrev JBIntegerApproxSetProperty (x : JBIntegerApproxSet) : Prop := by
  rcases x with ⟨R,r,⟨a⟩,n,B⟩
  exact (0 : ℤ) ∉ ClassGroup.finsetApprox B AbsoluteValue.absIsAdmissible
/-- an integral basis of a number field -/
abbrev JBIntegerApproxDistinct : Type _ := Σ R : Type, Σ r : Field R, letI := r; Σ a : PLift (NumberField R), letI := a.down; Σ n : ℕ, Module.Basis (Fin n) ℤ (NumberField.RingOfIntegers R)
noncomputable abbrev JBIntegerApproxDistinctProperty (x : JBIntegerApproxDistinct) : Prop := by
  rcases x with ⟨R,r,⟨a⟩,n,B⟩
  exact Function.Injective (ClassGroup.distinctElems B AbsoluteValue.absIsAdmissible : Fin (ClassGroup.cardM B AbsoluteValue.absIsAdmissible).succ → ℤ)
/-- an integral basis of a number field -/
abbrev JBIntegerApproxClass : Type _ := Σ R : Type, Σ r : Field R, letI := r; Σ a : PLift (NumberField R), letI := a.down; Σ n : ℕ, Module.Basis (Fin n) ℤ (NumberField.RingOfIntegers R)
noncomputable abbrev JBIntegerApproxClassProperty (x : JBIntegerApproxClass) : Prop := by
  rcases x with ⟨R,r,⟨a⟩,n,B⟩
  exact Function.Surjective (ClassGroup.mkMMem B AbsoluteValue.absIsAdmissible)
/-- a primitive root generating a cyclotomic number field and an algebraic integer -/
abbrev JBCyclotomicAdjoin0 : Type _ := Σ R : Type, Σ r : Field R, letI := r; Σ a : PLift (NumberField R), letI := a.down; Σ m : ℕ, Σ b : PLift (NeZero m), letI := b.down; Σ z : R, PLift (IsCyclotomicExtension {m} ℚ R) × PLift (IsPrimitiveRoot z m) × NumberField.RingOfIntegers R
noncomputable abbrev JBCyclotomicAdjoin0Property (x : JBCyclotomicAdjoin0) : Prop := by
  rcases x with ⟨R,r,⟨a⟩,m,⟨b⟩,z,⟨c⟩,⟨u⟩,x⟩
  exact let e := u.adjoinEquivRingOfIntegers; e (e.symm x) = x
/-- a primitive root generating a cyclotomic number field -/
abbrev JBCyclotomicGen00 : Type _ := Σ R : Type, Σ r : Field R, letI := r; Σ a : PLift (NumberField R), letI := a.down; Σ m : ℕ, Σ b : PLift (NeZero m), letI := b.down; Σ z : R, PLift (IsCyclotomicExtension {m} ℚ R) × PLift (IsPrimitiveRoot z m)
noncomputable abbrev JBCyclotomicGen00Property (x : JBCyclotomicGen00) : Prop := by
  rcases x with ⟨R,r,⟨a⟩,m,⟨b⟩,z,⟨c⟩,⟨u⟩⟩
  exact u.integralPowerBasis.gen.val = z
/-- a primitive root generating a cyclotomic number field -/
abbrev JBCyclotomicGen01 : Type _ := Σ R : Type, Σ r : Field R, letI := r; Σ a : PLift (NumberField R), letI := a.down; Σ m : ℕ, Σ b : PLift (NeZero m), letI := b.down; Σ z : R, PLift (IsCyclotomicExtension {m} ℚ R) × PLift (IsPrimitiveRoot z m)
noncomputable abbrev JBCyclotomicGen01Property (x : JBCyclotomicGen01) : Prop := by
  rcases x with ⟨R,r,⟨a⟩,m,⟨b⟩,z,⟨c⟩,⟨u⟩⟩
  exact u.subOneIntegralPowerBasis.gen.val = z - 1
/-- a primitive root generating a cyclotomic number field of prime power order and an algebraic integer -/
abbrev JBCyclotomicAdjoin1 : Type _ := Σ R : Type, Σ r : Field R, letI := r; Σ a : PLift (NumberField R), letI := a.down; Σ p : ℕ, Σ h : PLift (Fact p.Prime), letI := h.down; Σ k : ℕ, Σ z : R, PLift (IsCyclotomicExtension {(p ^ k)} ℚ R) × PLift (IsPrimitiveRoot z (p ^ k)) × NumberField.RingOfIntegers R
noncomputable abbrev JBCyclotomicAdjoin1Property (x : JBCyclotomicAdjoin1) : Prop := by
  rcases x with ⟨R,r,⟨a⟩,p,⟨h⟩,k,z,⟨c⟩,⟨u⟩,x⟩
  exact let e := u.adjoinEquivRingOfIntegersOfPrimePow; e (e.symm x) = x
/-- a primitive root generating a cyclotomic number field of prime power order -/
abbrev JBCyclotomicGen10 : Type _ := Σ R : Type, Σ r : Field R, letI := r; Σ a : PLift (NumberField R), letI := a.down; Σ p : ℕ, Σ h : PLift (Fact p.Prime), letI := h.down; Σ k : ℕ, Σ z : R, PLift (IsCyclotomicExtension {(p ^ k)} ℚ R) × PLift (IsPrimitiveRoot z (p ^ k))
noncomputable abbrev JBCyclotomicGen10Property (x : JBCyclotomicGen10) : Prop := by
  rcases x with ⟨R,r,⟨a⟩,p,⟨h⟩,k,z,⟨c⟩,⟨u⟩⟩
  exact u.integralPowerBasisOfPrimePow.gen.val = z
/-- a primitive root generating a cyclotomic number field of prime power order -/
abbrev JBCyclotomicGen11 : Type _ := Σ R : Type, Σ r : Field R, letI := r; Σ a : PLift (NumberField R), letI := a.down; Σ p : ℕ, Σ h : PLift (Fact p.Prime), letI := h.down; Σ k : ℕ, Σ z : R, PLift (IsCyclotomicExtension {(p ^ k)} ℚ R) × PLift (IsPrimitiveRoot z (p ^ k))
noncomputable abbrev JBCyclotomicGen11Property (x : JBCyclotomicGen11) : Prop := by
  rcases x with ⟨R,r,⟨a⟩,p,⟨h⟩,k,z,⟨c⟩,⟨u⟩⟩
  exact u.subOneIntegralPowerBasisOfPrimePow.gen.val = z - 1
/-- a primitive root generating a cyclotomic extension -/
abbrev JBPrimitiveFieldGen0 : Type _ := Σ R : Type, Σ r : Field R, letI := r; Σ S : Type, Σ s : Field S, letI := s; Σ a : Algebra R S, letI := a; Σ m : ℕ, Σ u : PLift (NeZero m), letI := u.down; Σ z : S, PLift (IsCyclotomicExtension {m} R S) × PLift (IsPrimitiveRoot z m)
noncomputable abbrev JBPrimitiveFieldGen0Property (x : JBPrimitiveFieldGen0) : Prop := by
  rcases x with ⟨R,r,S,s,a,m,⟨u⟩,z,⟨c⟩,⟨h⟩⟩
  exact (h.powerBasis R).gen = z
/-- a primitive root generating a cyclotomic extension -/
abbrev JBPrimitiveFieldGen1 : Type _ := Σ R : Type, Σ r : Field R, letI := r; Σ S : Type, Σ s : Field S, letI := s; Σ a : Algebra R S, letI := a; Σ m : ℕ, Σ u : PLift (NeZero m), letI := u.down; Σ z : S, PLift (IsCyclotomicExtension {m} R S) × PLift (IsPrimitiveRoot z m)
noncomputable abbrev JBPrimitiveFieldGen1Property (x : JBPrimitiveFieldGen1) : Prop := by
  rcases x with ⟨R,r,S,s,a,m,⟨u⟩,z,⟨c⟩,⟨h⟩⟩
  exact (h.subOnePowerBasis R).gen = z - 1
/-- a cyclotomic extension with irreducible cyclotomic polynomial and a residue unit -/
abbrev JBCyclotomicGroupCoord0 : Type _ := Σ R : Type, Σ r : Field R, letI := r; Σ S : Type, Σ s : Field S, letI := s; Σ a : Algebra R S, letI := a; Σ m : ℕ, Σ u : PLift (NeZero m), letI := u.down; PLift (IsCyclotomicExtension {m} R S) × PLift (Irreducible (Polynomial.cyclotomic m R)) × (ZMod m)ˣ
noncomputable abbrev JBCyclotomicGroupCoord0Property (x : JBCyclotomicGroupCoord0) : Prop := by
  rcases x with ⟨R,r,S,s,a,m,⟨u⟩,⟨c⟩,⟨h⟩,x⟩
  exact let e := galCyclotomicEquivUnitsZMod (L := S) h; e (e.symm x) = x
/-- a cyclotomic extension with irreducible cyclotomic polynomial and a residue unit -/
abbrev JBCyclotomicGroupCoord1 : Type _ := Σ R : Type, Σ r : Field R, letI := r; Σ S : Type, Σ s : Field S, letI := s; Σ a : Algebra R S, letI := a; Σ m : ℕ, Σ u : PLift (NeZero m), letI := u.down; PLift (IsCyclotomicExtension {m} R S) × PLift (Irreducible (Polynomial.cyclotomic m R)) × (ZMod m)ˣ
noncomputable abbrev JBCyclotomicGroupCoord1Property (x : JBCyclotomicGroupCoord1) : Prop := by
  rcases x with ⟨R,r,S,s,a,m,⟨u⟩,⟨c⟩,⟨h⟩,x⟩
  exact let e := galXPowEquivUnitsZMod (L := S) h; e (e.symm x) = x
/-- an automorphism of a domain containing primitive roots of all powers of the prime -/
abbrev JBCyclotomicCharacterValue : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ h : PLift (IsDomain R), letI := h.down; Σ p : ℕ, Σ h : PLift (Fact p.Prime), letI := h.down; PLift (∀ i : ℕ, ∃ z : R, IsPrimitiveRoot z (p ^ i)) × (R ≃+* R)
noncomputable abbrev JBCyclotomicCharacterValueProperty (x : JBCyclotomicCharacterValue) : Prop := by
  rcases x with ⟨R,r,⟨h⟩,p,⟨a⟩,⟨_b⟩,g⟩
  exact (cyclotomicCharacter R p g).val = cyclotomicCharacter.toFun p g
/-- two automorphisms of a domain containing primitive roots of all powers of the prime -/
abbrev JBCyclotomicCharacterProduct : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ h : PLift (IsDomain R), letI := h.down; Σ p : ℕ, Σ h : PLift (Fact p.Prime), letI := h.down; PLift (∀ i : ℕ, ∃ z : R, IsPrimitiveRoot z (p ^ i)) × (R ≃+* R) × (R ≃+* R)
noncomputable abbrev JBCyclotomicCharacterProductProperty (x : JBCyclotomicCharacterProduct) : Prop := by
  rcases x with ⟨R,r,⟨h⟩,p,⟨a⟩,⟨_b⟩,f,g⟩
  exact cyclotomicCharacter R p (f*g) = cyclotomicCharacter R p f * cyclotomicCharacter R p g
/-- a Galois subgroup of a cyclotomic number field -/
abbrev JBCyclotomicSubgroup0 : Type _ := Σ R : Type, Σ r : Field R, letI := r; Σ a : PLift (NumberField R), letI := a.down; Σ m : ℕ, Σ u : PLift (NeZero m), letI := u.down; PLift (IsCyclotomicExtension {m} ℚ R) × Subgroup (R ≃ₐ[ℚ] R)
noncomputable abbrev JBCyclotomicSubgroup0Property (x : JBCyclotomicSubgroup0) : Prop := by
  rcases x with ⟨R,r,⟨a⟩,m,⟨u⟩,⟨h⟩,x⟩
  exact let e := IsCyclotomicExtension.Rat.subgroupGalEquivSubgroupChar m R ℂ; e.symm (e x) = x
/-- an intermediate field of a cyclotomic extension -/
abbrev JBCyclotomicSubgroup1 : Type _ := Σ R : Type, Σ r : Field R, letI := r; Σ a : PLift (NumberField R), letI := a.down; Σ m : ℕ, Σ u : PLift (NeZero m), letI := u.down; PLift (IsCyclotomicExtension {m} ℚ R) × PLift (IsAbelianGalois ℚ R) × IntermediateField ℚ R
noncomputable abbrev JBCyclotomicSubgroup1Property (x : JBCyclotomicSubgroup1) : Prop := by
  rcases x with ⟨R,r,⟨a⟩,m,⟨u⟩,⟨h⟩,⟨g⟩,x⟩
  exact let e := IsCyclotomicExtension.Rat.intermediateFieldEquivSubgroupChar m R ℂ; e.symm (e x) = x
/-- a finite field and a positive tolerance -/
abbrev JBPolynomialAdmissibility : Type _ := Σ F : Type, Σ f : Field F, letI := f; Fintype F × {ε : ℝ // 0 < ε}
noncomputable abbrev JBPolynomialAdmissibilityProperty (x : JBPolynomialAdmissibility) : Prop := by
  rcases x with ⟨F,f,c,ε⟩
  exact (Polynomial.cardPowDegreeIsAdmissible (Fq := F)).card ε.val = Fintype.card F ^ ⌈-Real.log ε.val / Real.log (Fintype.card F)⌉₊
/-- an integer point in the fundamental cone -/
abbrev JBIntegralConeRep : Type _ := Σ R : Type, Σ r : Field R, letI := r; Σ a : PLift (NumberField R), letI := a.down; NumberField.mixedEmbedding.fundamentalCone.integerSet R
noncomputable abbrev JBIntegralConeRepProperty (x : JBIntegralConeRep) : Prop := by
  rcases x with ⟨R,r,⟨a⟩,x⟩
  exact let e := NumberField.mixedEmbedding.fundamentalCone.integerSetEquiv R; e.symm (e x) = x
/-- an integral point of fixed norm in the fundamental cone -/
abbrev JBIntegralConeNorm : Type _ := Σ R : Type, Σ r : Field R, letI := r; Σ a : PLift (NumberField R), letI := a.down; Σ n : ℕ, {x : NumberField.mixedEmbedding.fundamentalCone.integerSet R // NumberField.mixedEmbedding.norm x.val = n}
noncomputable abbrev JBIntegralConeNormProperty (x : JBIntegralConeNorm) : Prop := by
  rcases x with ⟨R,r,⟨a⟩,n,x⟩
  exact let e := NumberField.mixedEmbedding.fundamentalCone.integerSetEquivNorm R n; e.symm (e x) = x
/-- a point of an ideal in the fundamental cone -/
abbrev JBIdealConeRep : Type _ := Σ R : Type, Σ r : Field R, letI := r; Σ a : PLift (NumberField R), letI := a.down; Σ J : ↥(nonZeroDivisors (Ideal (NumberField.RingOfIntegers R))), NumberField.mixedEmbedding.fundamentalCone.idealSet R J
noncomputable abbrev JBIdealConeRepProperty (x : JBIdealConeRep) : Prop := by
  rcases x with ⟨R,r,⟨a⟩,J,x⟩
  exact let e := NumberField.mixedEmbedding.fundamentalCone.idealSetEquiv R J; e.symm (e x) = x
/-- a nonzero algebraic integer up to associates -/
abbrev JBIntegralConeOrbit : Type _ := Σ R : Type, Σ r : Field R, letI := r; Σ a : PLift (NumberField R), letI := a.down; Associates ↥(nonZeroDivisors (NumberField.RingOfIntegers R))
noncomputable abbrev JBIntegralConeOrbitProperty (x : JBIntegralConeOrbit) : Prop := by
  rcases x with ⟨R,r,⟨a⟩,x⟩
  exact let e := NumberField.mixedEmbedding.fundamentalCone.integerSetQuotEquivAssociates R; e (e.symm x) = x
/-- an integral cone point -/
abbrev JBOrbitIntNorm : Type _ := Σ R : Type, Σ r : Field R, letI := r; Σ a : PLift (NumberField R), letI := a.down; NumberField.mixedEmbedding.fundamentalCone.integerSet R
noncomputable abbrev JBOrbitIntNormProperty (x : JBOrbitIntNorm) : Prop := by
  rcases x with ⟨R,r,⟨a⟩,x⟩
  exact NumberField.mixedEmbedding.fundamentalCone.quotIntNorm (Quotient.mk'' x) = NumberField.mixedEmbedding.fundamentalCone.intNorm x
/-- an element of a number field -/
abbrev JBDiagonalAdele : Type _ := Σ R : Type, Σ r : Field R, letI := r; Σ a : PLift (NumberField R), letI := a.down; R
noncomputable abbrev JBDiagonalAdeleProperty (x : JBDiagonalAdele) : Prop := by
  rcases x with ⟨R,r,⟨a⟩,x⟩
  exact algebraMap R (NumberField.AdeleRing (NumberField.RingOfIntegers R) R) x ∈ NumberField.AdeleRing.principalSubgroup (NumberField.RingOfIntegers R) R
/-- a rational number -/
abbrev JBRationalInfinitePlace : Type _ := ℚ
noncomputable abbrev JBRationalInfinitePlaceProperty (x : JBRationalInfinitePlace) : Prop := by
  let y := x
  exact Rat.infinitePlace y = (↑|y| : ℝ)
/-- a copy of a complete graph and a vertex -/
abbrev JBCompleteCopy : Type _ := Σ V : Type, Σ W : Type, Σ H : SimpleGraph W, SimpleGraph.Copy (⊤ : SimpleGraph V) H × V
noncomputable abbrev JBCompleteCopyProperty (x : JBCompleteCopy) : Prop := by
  rcases x with ⟨V,W,H,f,x⟩
  exact SimpleGraph.Copy.topEmbedding f x = f x
/-- a choice of one vertex per part and a part index -/
abbrev JBCompletePart : Type _ := Σ I : Type, Σ V : I → Type, ((i : I) → V i) × I
noncomputable abbrev JBCompletePartProperty (x : JBCompletePart) : Prop := by
  rcases x with ⟨I,V,f,i⟩
  exact SimpleGraph.completeMultipartiteGraph.topEmbedding V f i = ⟨i,f i⟩
/-- a vertex bijection and a vertex -/
abbrev JBCompleteIso : Type _ := Σ V : Type, Σ W : Type, (V ≃ W) × V
noncomputable abbrev JBCompleteIsoProperty (x : JBCompleteIso) : Prop := by
  rcases x with ⟨V,W,f,x⟩
  exact (SimpleGraph.Iso.completeGraph f).symm (f x) = x
/-- an injective placement of the vertices of an edgeless graph on the line -/
abbrev JBEmptyDistance : Type _ := Σ V : Type, (V ↪ ℝ) × V
noncomputable abbrev JBEmptyDistanceProperty (x : JBEmptyDistance) : Prop := by
  rcases x with ⟨V,f,x⟩
  exact (SimpleGraph.UnitDistEmbedding.bot f).p x = f x
/-- a planar unit distance realization and a vertex of a subgraph -/
abbrev JBUnitDistanceRestriction0 : Type _ := Σ V : Type, Σ W : Type, Σ G : SimpleGraph V, Σ H : SimpleGraph W, H.UnitDistEmbedding (EuclideanSpace ℝ (Fin 2)) × SimpleGraph.Copy G H × V
noncomputable abbrev JBUnitDistanceRestriction0Property (x : JBUnitDistanceRestriction0) : Prop := by
  rcases x with ⟨V,W,G,H,p,f,x⟩
  exact (p.copy f).p x = p.p (f x)
/-- a planar unit distance realization and a vertex of a subgraph -/
abbrev JBUnitDistanceRestriction1 : Type _ := Σ V : Type, Σ W : Type, Σ G : SimpleGraph V, Σ H : SimpleGraph W, H.UnitDistEmbedding (EuclideanSpace ℝ (Fin 2)) × SimpleGraph.Embedding G H × V
noncomputable abbrev JBUnitDistanceRestriction1Property (x : JBUnitDistanceRestriction1) : Prop := by
  rcases x with ⟨V,W,G,H,p,f,x⟩
  exact (p.embed f).p x = p.p (f x)
/-- a graph embedding, a vertex and its neighbor -/
abbrev JBEmbeddingNeighbor : Type _ := Σ V : Type, Σ W : Type, Σ G : SimpleGraph V, Σ H : SimpleGraph W, SimpleGraph.Embedding G H × (Σ x : V, ↥(G.neighborSet x))
noncomputable abbrev JBEmbeddingNeighborProperty (x : JBEmbeddingNeighbor) : Prop := by
  rcases x with ⟨V,W,G,H,f,x,y⟩
  exact (SimpleGraph.Embedding.mapNeighborSet f x y).val = f y.val
/-- a symmetric natural valued function and an adjacent pair -/
abbrev JBSymmetricEdge : Type _ := Σ V : Type, Σ G : SimpleGraph V, Σ f : V → V → ℕ, PLift (∀ x y, f x y = f y x) × (Σ x : V, Σ y : V, PLift (G.Adj x y))
noncomputable abbrev JBSymmetricEdgeProperty (x : JBSymmetricEdge) : Prop := by
  rcases x with ⟨V,G,f,⟨h⟩,x,y,⟨a⟩⟩
  exact (SimpleGraph.EdgeLabeling.mk (G := G) (fun u v _ => f u v) (fun u v _ => h v u)).get x y a = f x y
/-- a function constant along paths and a vertex -/
abbrev JBPathInvariant : Type _ := Σ V : Type, Σ G : SimpleGraph V, Σ f : V → ℕ, PLift (∀ u v, G.Reachable u v → f u = f v) × V
noncomputable abbrev JBPathInvariantProperty (x : JBPathInvariant) : Prop := by
  rcases x with ⟨V,G,f,⟨h⟩,x⟩
  exact SimpleGraph.ConnectedComponent.recOn (motive := fun _ => ℕ) (G.connectedComponentMk x) f (fun u v p _ => by simpa using h u v p.reachable) = f x
/-- an integral closure of the base integers in a field extension and an algebraic integer -/
abbrev JBRelativeIntegerClosure : Type _ := Σ R : Type, Σ r : Field R, letI := r; Σ S : Type, Σ s : Field S, letI := s; Σ a : Algebra R S, letI := a; Σ A : Type, Σ m : CommRing A, letI := m; Σ u : Algebra (NumberField.RingOfIntegers R) A, letI := u; Σ v : Algebra A S, letI := v; PLift (IsScalarTower (NumberField.RingOfIntegers R) A S) × PLift (IsIntegralClosure A (NumberField.RingOfIntegers R) S) × NumberField.RingOfIntegers S
noncomputable abbrev JBRelativeIntegerClosureProperty (x : JBRelativeIntegerClosure) : Prop := by
  rcases x with ⟨R,r,S,s,a,A,m,u,v,⟨h⟩,⟨k⟩,x⟩
  exact let e := NumberField.RingOfIntegers.algEquiv R S A; e.symm (e x) = x
/-- an invariant submodule, a group element and a vector -/
abbrev JBInvariantAction0 : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ M : Type, Σ m : AddCommGroup M, letI := m; Σ a : Module R M, letI := a; Σ G : Type, Σ g : Group G, letI := g; Σ ρ : Representation R G M, Σ W : Submodule R M, PLift (∀ z, W ≤ W.comap (ρ z)) × G × ↥W
noncomputable abbrev JBInvariantAction0Property (x : JBInvariantAction0) : Prop := by
  rcases x with ⟨R,r,M,m,a,G,g,ρ,W,⟨h⟩,z,x⟩
  exact (ρ.subrepresentation W h z x).val = ρ z x.val
/-- an invariant submodule, a group element and a vector -/
abbrev JBInvariantAction1 : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ M : Type, Σ m : AddCommGroup M, letI := m; Σ a : Module R M, letI := a; Σ G : Type, Σ g : Group G, letI := g; Σ ρ : Representation R G M, Σ W : Submodule R M, PLift (∀ z, W ≤ W.comap (ρ z)) × G × M
noncomputable abbrev JBInvariantAction1Property (x : JBInvariantAction1) : Prop := by
  rcases x with ⟨R,r,M,m,a,G,g,ρ,W,⟨h⟩,z,x⟩
  exact ρ.quotient W h z (Submodule.Quotient.mk x) = Submodule.Quotient.mk (ρ z x)
/-- an element of a group algebra -/
abbrev JBRegularActionModule : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ G : Type, Σ g : Group G, letI := g; MonoidAlgebra R G
noncomputable abbrev JBRegularActionModuleProperty (x : JBRegularActionModule) : Prop := by
  rcases x with ⟨R,r,G,g,x⟩
  exact let e := Representation.ofMulActionSelfAsModuleEquiv (k := R) (G := G); e (e.symm x) = x
/-- a finitely supported family of group algebra elements -/
abbrev JBFreeActionModule : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ G : Type, Σ g : Group G, letI := g; Σ I : Type, I →₀ MonoidAlgebra R G
noncomputable abbrev JBFreeActionModuleProperty (x : JBFreeActionModule) : Prop := by
  rcases x with ⟨R,r,G,g,I,x⟩
  exact let e := Representation.finsuppLEquivFreeAsModule R G I; e.symm (e x) = x
/-- an element of the free representation -/
abbrev JBFreeActionBasis : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ G : Type, Σ g : Group G, letI := g; Σ I : Type, (Representation.free R G I).asModule
noncomputable abbrev JBFreeActionBasisProperty (x : JBFreeActionBasis) : Prop := by
  rcases x with ⟨R,r,G,g,I,x⟩
  exact let e := (Representation.freeAsModuleBasis R G I).repr; e.symm (e x) = x
/-- a representation, a group element and a vector -/
abbrev JBGroupActionUnit : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ M : Type, Σ m : AddCommGroup M, letI := m; Σ a : Module R M, letI := a; Σ G : Type, Σ g : Group G, letI := g; Σ _ρ : Representation R G M, G × M
noncomputable abbrev JBGroupActionUnitProperty (x : JBGroupActionUnit) : Prop := by
  rcases x with ⟨R,r,M,m,a,G,g,ρ,z,x⟩
  exact (ρ.asGroupHom z).val x = ρ z x
/-- a multiplicative action on a commutative group and two arguments -/
abbrev JBMultiplicativeAction : Type _ := Σ G : Type, Σ g : CommGroup G, letI := g; Σ M : Type, Σ m : Monoid M, letI := m; Σ a : MulDistribMulAction M G, letI := a; M × G
noncomputable abbrev JBMultiplicativeActionProperty (x : JBMultiplicativeAction) : Prop := by
  rcases x with ⟨G,g,M,m,a,z,x⟩
  exact (Representation.ofMulDistribMulAction M G z (Additive.ofMul x)).toMul = z • x
/-- a representation trivial on a normal subgroup, a group element and a vector -/
abbrev JBTrivialNormalAction : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ M : Type, Σ m : AddCommGroup M, letI := m; Σ a : Module R M, letI := a; Σ G : Type, Σ g : Group G, letI := g; Σ ρ : Representation R G M, Σ H : Subgroup G, PLift H.Normal × PLift (Representation.IsTrivial (ρ.comp H.subtype)) × G × M
noncomputable abbrev JBTrivialNormalActionProperty (x : JBTrivialNormalAction) : Prop := by
  rcases x with ⟨R,r,M,m,a,G,g,ρ,H,⟨h⟩,⟨k⟩,z,x⟩
  exact ρ.ofQuotient H (z : G ⧸ H) x = ρ z x
/-- a compatible group algebra module and a vector -/
abbrev JBGroupModuleAction : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ M : Type, Σ m : AddCommGroup M, letI := m; Σ a : Module R M, letI := a; Σ G : Type, Σ g : Group G, letI := g; Σ u : Module (MonoidAlgebra R G) M, letI := u; PLift (IsScalarTower R (MonoidAlgebra R G) M) × M
noncomputable abbrev JBGroupModuleActionProperty (x : JBGroupModuleAction) : Prop := by
  rcases x with ⟨R,r,M,m,a,G,g,u,⟨h⟩,x⟩
  exact Representation.ofModule' (k := R) (G := G) M 1 x = x
/-- a subrepresentation -/
abbrev JBSubrepresentationOrder : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ M : Type, Σ m : AddCommGroup M, letI := m; Σ a : Module R M, letI := a; Σ G : Type, Σ g : Group G, letI := g; Σ ρ : Representation R G M, Subrepresentation ρ
noncomputable abbrev JBSubrepresentationOrderProperty (x : JBSubrepresentationOrder) : Prop := by
  rcases x with ⟨R,r,M,m,a,G,g,ρ,x⟩
  exact let e := Subrepresentation.subrepresentationSubmoduleOrderIso (ρ := ρ); e.symm (e x) = x
/-- a group algebra submodule -/
abbrev JBGroupModuleOrder : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ G : Type, Σ g : Group G, letI := g; Σ M : Type, Σ m : AddCommGroup M, letI := m; Σ u : Module (MonoidAlgebra R G) M, letI := u; Submodule (MonoidAlgebra R G) M
noncomputable abbrev JBGroupModuleOrderProperty (x : JBGroupModuleOrder) : Prop := by
  rcases x with ⟨R,r,G,g,M,m,u,x⟩
  exact let e := Subrepresentation.submoduleSubrepresentationOrderIso (A := R) (G := G) (M := M); e.symm (e x) = x
/-- a subrepresentation -/
abbrev JBSubrepBack : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ M : Type, Σ m : AddCommGroup M, letI := m; Σ a : Module R M, letI := a; Σ G : Type, Σ g : Group G, letI := g; Σ ρ : Representation R G M, Subrepresentation ρ
noncomputable abbrev JBSubrepBackProperty (x : JBSubrepBack) : Prop := by
  rcases x with ⟨R,r,M,m,a,G,g,ρ,x⟩
  exact Subrepresentation.ofSubmodule' (ρ := ρ) (Subrepresentation.asSubmodule x) = x
/-- a group algebra submodule -/
abbrev JBModuleBack : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ G : Type, Σ g : Group G, letI := g; Σ M : Type, Σ m : AddCommGroup M, letI := m; Σ u : Module (MonoidAlgebra R G) M, letI := u; Submodule (MonoidAlgebra R G) M
noncomputable abbrev JBModuleBackProperty (x : JBModuleBack) : Prop := by
  rcases x with ⟨R,r,G,g,M,m,u,x⟩
  exact Subrepresentation.asSubmodule' (Subrepresentation.ofSubmodule (A := R) (G := G) x) = x
/-- a subrepresentation, an element and a vector in the subrepresentation -/
abbrev JBSubrepEvaluation : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ M : Type, Σ m : AddCommGroup M, letI := m; Σ a : Module R M, letI := a; Σ G : Type, Σ g : Group G, letI := g; Σ ρ : Representation R G M, Σ W : Subrepresentation ρ, G × ↥W.toSubmodule
noncomputable abbrev JBSubrepEvaluationProperty (x : JBSubrepEvaluation) : Prop := by
  rcases x with ⟨R,r,M,m,a,G,g,ρ,W,z,x⟩
  exact (W.toRepresentation z x).val = ρ z x.val
/-- a family of representations, a group element and two direct sum vectors -/
abbrev JBRepresentationDirectSum : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ M : Type, Σ m : AddCommGroup M, letI := m; Σ a : Module R M, letI := a; Σ G : Type, Σ g : Group G, letI := g; Σ I : Type, (I → Representation R G M) × G × DirectSum I (fun _ => M) × DirectSum I (fun _ => M)
noncomputable abbrev JBRepresentationDirectSumProperty (x : JBRepresentationDirectSum) : Prop := by
  rcases x with ⟨R,r,M,m,a,G,g,I,f,z,x,y⟩
  exact let f := Representation.directSum (V := fun _ : I => M) f z; f (x+y) = f x + f y
/-- a vector in a representation -/
abbrev JBRegularIntertwiner : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ M : Type, Σ m : AddCommGroup M, letI := m; Σ a : Module R M, letI := a; Σ G : Type, Σ g : Group G, letI := g; Σ _ρ : Representation R G M, M
noncomputable abbrev JBRegularIntertwinerProperty (x : JBRegularIntertwiner) : Prop := by
  rcases x with ⟨R,r,M,m,a,G,g,ρ,x⟩
  exact let e := Representation.leftRegularMapEquiv ρ; e (e.symm x) = x
/-- a family of vectors in a representation -/
abbrev JBFreeIntertwiner : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ M : Type, Σ m : AddCommGroup M, letI := m; Σ a : Module R M, letI := a; Σ G : Type, Σ g : Group G, letI := g; Σ _ρ : Representation R G M, Σ I : Type, I → M
noncomputable abbrev JBFreeIntertwinerProperty (x : JBFreeIntertwiner) : Prop := by
  rcases x with ⟨R,r,M,m,a,G,g,ρ,I,x⟩
  exact let e := Representation.freeLiftLEquiv ρ I; e (e.symm x) = x
/-- a vector family and a scaled group basis element -/
abbrev JBFreeLiftGenerator : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ M : Type, Σ m : AddCommGroup M, letI := m; Σ a : Module R M, letI := a; Σ G : Type, Σ g : Group G, letI := g; Σ _ρ : Representation R G M, Σ I : Type, (I → M) × I × G × R
noncomputable abbrev JBFreeLiftGeneratorProperty (x : JBFreeLiftGenerator) : Prop := by
  rcases x with ⟨R,r,M,m,a,G,g,ρ,I,f,i,z,c⟩
  exact Representation.freeLift ρ f (Finsupp.single i (MonoidAlgebra.single z c)) = c • ρ z (f i)
/-- a pair of representations and a finitely supported family of tensors -/
abbrev JBTensorFinsupp0 : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ M : Type, Σ m : AddCommGroup M, letI := m; Σ a : Module R M, letI := a; Σ G : Type, Σ g : Group G, letI := g; Σ _ρ : Representation R G M, Representation R G M × (Σ I : Type, Σ d : DecidableEq I, letI := d; I →₀ TensorProduct R M M)
noncomputable abbrev JBTensorFinsupp0Property (x : JBTensorFinsupp0) : Prop := by
  rcases x with ⟨R,r,M,m,a,G,g,ρ,σ,I,d,x⟩
  exact let e := (Representation.finsuppTensorLeft ρ σ I).toLinearEquiv; e (e.symm x) = x
/-- a pair of representations and a finitely supported family of tensors -/
abbrev JBTensorFinsupp1 : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ M : Type, Σ m : AddCommGroup M, letI := m; Σ a : Module R M, letI := a; Σ G : Type, Σ g : Group G, letI := g; Σ _ρ : Representation R G M, Representation R G M × (Σ I : Type, Σ d : DecidableEq I, letI := d; I →₀ TensorProduct R M M)
noncomputable abbrev JBTensorFinsupp1Property (x : JBTensorFinsupp1) : Prop := by
  rcases x with ⟨R,r,M,m,a,G,g,ρ,σ,I,d,x⟩
  exact let e := (Representation.finsuppTensorRight ρ σ I).toLinearEquiv; e (e.symm x) = x
/-- a vector of the free representation -/
abbrev JBRegularTensorFree : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ G : Type, Σ g : Group G, letI := g; Σ I : Type, I →₀ MonoidAlgebra R G
noncomputable abbrev JBRegularTensorFreeProperty (x : JBRegularTensorFree) : Prop := by
  rcases x with ⟨R,r,G,g,I,x⟩
  exact let e := (Representation.leftRegularTensorTrivialIsoFree (k := R) (G := G) I).toLinearEquiv; e (e.symm x) = x
/-- a scalar in the trivial representation -/
abbrev JBSingletonTrivialAction : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ G : Type, Σ g : Group G, letI := g; R
noncomputable abbrev JBSingletonTrivialActionProperty (x : JBSingletonTrivialAction) : Prop := by
  rcases x with ⟨R,r,G,g,x⟩
  exact let e := (Representation.ofMulActionSubsingletonEquivTrivial R G Unit).toLinearEquiv; e (e.symm x) = x
/-- Marked algebra generator. -/
noncomputable abbrev DifferentialGeneratorInput (R M : Type) [CommRing R] [CommRing M] [Algebra R M] : Type 1 :=
  Σ p : AlgebraPresentationData R M, p.1
noncomputable abbrev GeneratorDifferentialPresentation {M R : Type} [CommRing R] [CommRing M] [Algebra R M] (x : DifferentialGeneratorInput R M) : KaehlerDifferential R M := (Algebra.Presentation.differentials x.1.2.2).var x.2
noncomputable abbrev GeneratorDifferentialSolution {M R : Type} [CommRing R] [CommRing M] [Algebra R M] (x : DifferentialGeneratorInput R M) : KaehlerDifferential R M := (Algebra.Presentation.differentialsSolution x.1.2.2).var x.2
noncomputable abbrev GeneratorDifferentialDirect {M R : Type} [CommRing R] [CommRing M] [Algebra R M] (x : DifferentialGeneratorInput R M) : KaehlerDifferential R M := KaehlerDifferential.D R M (x.1.2.2.val x.2)
/-- Marked algebra relation. -/
noncomputable abbrev DifferentialRelationInput (R M : Type) [CommRing R] [CommRing M] [Algebra R M] : Type 1 :=
  Σ p : AlgebraPresentationData R M, p.2.1
/-- Presented cotangent class. -/
noncomputable abbrev CotangentRelationClass (R M : Type) [CommRing R] [CommRing M] [Algebra R M] : Type 1 :=
  Σ p : AlgebraPresentationData R M, p.2.2.toExtension.Cotangent
noncomputable abbrev CotangentRelationViaMap {M R : Type} [CommRing R] [CommRing M] [Algebra R M] (x : DifferentialRelationInput R M) : CotangentRelationClass R M := ⟨x.1, Algebra.Presentation.differentials.hom₁ x.1.2.2 (Finsupp.single x.2 1)⟩
noncomputable abbrev CotangentRelationDirect {M R : Type} [CommRing R] [CommRing M] [Algebra R M] (x : DifferentialRelationInput R M) : CotangentRelationClass R M := ⟨x.1, Algebra.Extension.Cotangent.mk ⟨x.1.2.2.relation x.2, x.1.2.2.relation_mem_ker x.2⟩⟩
/-- Differential relation row. -/
noncomputable abbrev DifferentialRelationRow (R M : Type) [CommRing R] [CommRing M] [Algebra R M] : Type 1 :=
  Σ p : AlgebraPresentationData R M, p.1 →₀ M
noncomputable abbrev DifferentialRowRelations {M R : Type} [CommRing R] [CommRing M] [Algebra R M] (x : DifferentialRelationInput R M) : DifferentialRelationRow R M := ⟨x.1, (Algebra.Presentation.differentialsRelations x.1.2.2).relation x.2⟩
noncomputable abbrev DifferentialRowInduced {M R : Type} [CommRing R] [CommRing M] [Algebra R M] (x : DifferentialRelationInput R M) : DifferentialRelationRow R M := ⟨x.1, (Algebra.Presentation.differentials x.1.2.2).relation x.2⟩
/-- Cartan ideal datum. -/
noncomputable abbrev CartanIdealInput (K L : Type) [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] : Type :=
  Σ H : LieSubalgebra K L, PLift (FiniteDimensional K L ∧ H.IsCartanSubalgebra) × LieIdeal K L
noncomputable abbrev CartanIdealRoot {L K : Type} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] (x : CartanIdealInput K L) : Set L := let H := x.1; letI := x.2.1.down.1; letI := x.2.1.down.2; let I := x.2.2; {z | ∃ α : H.root, α ∈ LieIdeal.rootSet I ∧ z ∈ LieAlgebra.rootSpace H α.1}
noncomputable abbrev CartanIdealRestriction {L K : Type} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] (x : CartanIdealInput K L) : Set L := let H := x.1; letI := x.2.1.down.1; letI := x.2.1.down.2; let I := x.2.2; {z | ∃ α : H.root, LieAlgebra.rootSpace H α.1 ≤ I.restr H ∧ z ∈ LieAlgebra.rootSpace H α.1}
/-- Marked split lie basis. -/
noncomputable abbrev MarkedLieBasis (K L : Type) [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] : Type 1 :=
  Σ H : LieSubalgebra K L, PLift (FiniteDimensional K L ∧ LieAlgebra.IsKilling K L ∧ LieModule.IsTriangularizable K H L) × (Σ I : Type, Σ t : Fintype I, letI := t; LieAlgebra.Basis I H × I)
noncomputable abbrev MarkedLieIndex {L K : Type} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] (x : MarkedLieBasis K L) : Set L := let H := x.1; letI := x.2.1.down.1; letI := x.2.1.down.2.1; letI := x.2.1.down.2.2; letI := x.2.2.2.1; let b := x.2.2.2.2.1; let i := x.2.2.2.2.2; letI := b.isCartanSubalgebra; {z | ∃ hz : z ∈ H, (b.baseSupp i) ⟨z,hz⟩ = 0}
noncomputable abbrev MarkedLieRoot {L K : Type} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] (x : MarkedLieBasis K L) : Set L := let H := x.1; letI := x.2.1.down.1; letI := x.2.1.down.2.1; letI := x.2.1.down.2.2; letI := x.2.2.2.1; let b := x.2.2.2.2.1; let i := x.2.2.2.2.2; letI := b.isCartanSubalgebra; {z | ∃ hz : z ∈ H, (((LieAlgebra.Basis.baseSupp' b i).val : H →ₗ[K] K)) ⟨z,hz⟩ = 0}
noncomputable abbrev MarkedLieSupport {L K : Type} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] (x : MarkedLieBasis K L) : Set L := let H := x.1; letI := x.2.1.down.1; letI := x.2.1.down.2.1; letI := x.2.1.down.2.2; letI := x.2.2.2.1; let b := x.2.2.2.2.1; let i := x.2.2.2.2.2; letI := b.isCartanSubalgebra; {z | ∃ hz : z ∈ H, ((((LieAlgebra.Basis.baseSupportEquiv b i : (LieAlgebra.Basis.base b).support).val).val : H →ₗ[K] K)) ⟨z,hz⟩ = 0}
/-- Bracket evaluation input. -/
noncomputable abbrev LieWordAssignment (K L : Type) [CommRing K] [LieRing L] [LieAlgebra K L] : Type 1 :=
  Σ I : Type, (I → L) × FreeNonUnitalNonAssocAlgebra K I
noncomputable abbrev BracketValueDirect {L K : Type} [CommRing K] [LieRing L] [LieAlgebra K L] (x : LieWordAssignment K L) : L := FreeLieAlgebra.liftAux K (L := L) x.2.1 x.2.2
noncomputable abbrev BracketValueQuotient {L K : Type} [CommRing K] [LieRing L] [LieAlgebra K L] (x : LieWordAssignment K L) : L := FreeLieAlgebra.lift K x.2.1 (FreeLieAlgebra.mk K x.2.2)
noncomputable abbrev BracketValueAlgebra {L K : Type} [CommRing K] [LieRing L] [LieAlgebra K L] (x : LieWordAssignment K L) : L := LieHom.toNonUnitalAlgHom (FreeLieAlgebra.lift K x.2.1) (FreeLieAlgebra.mk K x.2.2)
/-- Free lie element. -/
noncomputable abbrev FreeLiePointedAlphabet (K : Type) [CommRing K] : Type 1 :=
  Σ I : Type, FreeLieAlgebra K I
/-- Free lie envelope element. -/
noncomputable abbrev FreeLieEnvelopePoint (K : Type) [CommRing K] : Type 1 :=
  Σ I : Type, UniversalEnvelopingAlgebra K (FreeLieAlgebra K I)
/-- Free associative polynomial. -/
noncomputable abbrev AssociativeLieImage (K : Type) [CommRing K] : Type 1 :=
  Σ I : Type, FreeAlgebra K I
noncomputable abbrev LieEnvelopeDirect {K : Type} [CommRing K] (x : FreeLiePointedAlphabet K) : FreeLieEnvelopePoint K := ⟨x.1,UniversalEnvelopingAlgebra.ι K x.2⟩
noncomputable abbrev LieEnvelopeTensor {K : Type} [CommRing K] (x : FreeLiePointedAlphabet K) : FreeLieEnvelopePoint K := ⟨x.1,UniversalEnvelopingAlgebra.mkAlgHom K (FreeLieAlgebra K x.1) (TensorAlgebra.ι K x.2)⟩
noncomputable abbrev LieEnvelopePolynomial {K : Type} [CommRing K] (x : FreeLieEnvelopePoint K) : AssociativeLieImage K := ⟨x.1,FreeLieAlgebra.universalEnvelopingEquivFreeAlgebra K x.1 x.2⟩
noncomputable abbrev LieEnvelopeRecover {K : Type} [CommRing K] (x : AssociativeLieImage K) : FreeLieEnvelopePoint K := ⟨x.1,(FreeLieAlgebra.universalEnvelopingEquivFreeAlgebra K x.1).symm x.2⟩
/-- Loop residue datum. -/
noncomputable abbrev LoopResidueInput (K L : Type) [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] : Type :=
  {b : LinearMap.BilinForm K L // b.lieInvariant L ∧ b.IsSymm} × TensorProduct K (LaurentPolynomial K) L × TensorProduct K (LaurentPolynomial K) L
noncomputable abbrev LoopResiduePair {L K : Type} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] (x : LoopResidueInput K L) : K := let e := (LieAlgebra.loopAlgebraEquivLaurent K L).symm; let f := e x.2.1; let g := e x.2.2; let b := x.1.val; LieAlgebra.LoopAlgebra.residuePairing K ℤ L b f g
noncomputable abbrev LoopResidueCochain {L K : Type} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] (x : LoopResidueInput K L) : K := let e := (LieAlgebra.loopAlgebraEquivLaurent K L).symm; let f := e x.2.1; let g := e x.2.2; let b := x.1.val; TrivialLieModule.equiv K (LieAlgebra.loopAlgebra K ℤ L) K ((LieAlgebra.LoopAlgebra.twoCochainOfBilinear K ℤ L b x.1.property.2).val f g)
noncomputable abbrev LoopResidueCocycle {L K : Type} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] (x : LoopResidueInput K L) : K := let e := (LieAlgebra.loopAlgebraEquivLaurent K L).symm; let f := e x.2.1; let g := e x.2.2; let b := x.1.val; TrivialLieModule.equiv K (LieAlgebra.loopAlgebra K ℤ L) K ((LieAlgebra.LoopAlgebra.twoCocycleOfBilinear K ℤ L b x.1.property.1 x.1.property.2).val.val f g)
/-- Marked invariant linear map. -/
noncomputable abbrev MarkedInvariantLieMap (K L : Type) [CommRing K] [LieRing L] [LieAlgebra K L] : Type :=
  LieModule.maxTrivSubmodule K L (L →ₗ[K] L) × L
noncomputable abbrev InvariantLieMapValue {L K : Type} [CommRing K] [LieRing L] [LieAlgebra K L] (x : MarkedInvariantLieMap K L) : L := x.1.val x.2
noncomputable abbrev InvariantLieIntertwinerValue {L K : Type} [CommRing K] [LieRing L] [LieAlgebra K L] (x : MarkedInvariantLieMap K L) : L := (LieModule.maxTrivLinearMapEquivLieModuleHom (R := K) (L := L) (M := L) (N := L) x.1) x.2
/-- Central transport datum. -/
noncomputable abbrev MarkedCentralSymmetry (K L : Type) [CommRing K] [LieRing L] [LieAlgebra K L] : Type :=
  LieModuleEquiv K L L L × LieModule.maxTrivSubmodule K L L
noncomputable abbrev MarkedCentralImage {L K : Type} [CommRing K] [LieRing L] [LieAlgebra K L] (x : MarkedCentralSymmetry K L) : L := x.1 x.2.val
noncomputable abbrev MarkedCentralRestriction {L K : Type} [CommRing K] [LieRing L] [LieAlgebra K L] (x : MarkedCentralSymmetry K L) : L := (LieModule.maxTrivHom (x.1 : LieModuleHom K L L L) x.2).val
noncomputable abbrev MarkedCentralEquiv {L K : Type} [CommRing K] [LieRing L] [LieAlgebra K L] (x : MarkedCentralSymmetry K L) : L := (LieModule.maxTrivEquiv x.1 x.2).val
/-- Lie restriction datum. -/
noncomputable abbrev MarkedLieRestriction (K L : Type) [CommRing K] [LieRing L] [LieAlgebra K L] : Type :=
  Σ H : LieSubalgebra K L, LieModuleHom K L L L × H
noncomputable abbrev AdjointRestrictDirect {L K : Type} [CommRing K] [LieRing L] [LieAlgebra K L] (x : MarkedLieRestriction K L) : L := x.2.1 x.2.2.val
noncomputable abbrev AdjointRestrictSource {L K : Type} [CommRing K] [LieRing L] [LieAlgebra K L] (x : MarkedLieRestriction K L) : L := (LieModuleHom.restrictLie x.2.1 x.1) (LieSubalgebra.incl' x.1 x.2.2)
noncomputable abbrev AdjointRestrictTarget {L K : Type} [CommRing K] [LieRing L] [LieAlgebra K L] (x : MarkedLieRestriction K L) : L := (LieModuleHom.codRestrict x.2.1.range x.2.1 (fun m => ⟨m, rfl⟩) x.2.2.val).val
noncomputable abbrev AdjointRestrictTop {L K : Type} [CommRing K] [LieRing L] [LieAlgebra K L] (x : MarkedLieRestriction K L) : L := LieModuleEquiv.ofTop K L L (LieModuleHom.codRestrict ⊤ x.2.1 (fun _ => LieSubmodule.mem_top _) x.2.2.val)
/-- Lie submodule image datum. -/
noncomputable abbrev LieImageData (K L : Type) [CommRing K] [LieRing L] [LieAlgebra K L] : Type :=
  Σ U : LieSubmodule K L L, LieModuleEquiv K L L L × U
noncomputable abbrev LieImageDataDirect {L K : Type} [CommRing K] [LieRing L] [LieAlgebra K L] (x : LieImageData K L) : L := x.2.1 x.2.2.val
noncomputable abbrev LieImageDataInduced {L K : Type} [CommRing K] [LieRing L] [LieAlgebra K L] (x : LieImageData K L) : L := (LieSubmodule.equivMapOfInjective (f := (x.2.1 : LieModuleHom K L L L)) x.1 x.2.1.injective x.2.2).val
noncomputable abbrev LieImageDataInverse {L K : Type} [CommRing K] [LieRing L] [LieAlgebra K L] (x : LieImageData K L) : L := LieModuleHom.inverse (x.2.1 : LieModuleHom K L L L) x.2.1.symm x.2.1.symm_apply_apply x.2.1.apply_symm_apply (x.2.1 x.2.2.val)
noncomputable abbrev LieImageDataOriginal {L K : Type} [CommRing K] [LieRing L] [LieAlgebra K L] (x : LieImageData K L) : L := x.2.2.val
noncomputable abbrev LieImageDataMap {L K : Type} [CommRing K] [LieRing L] [LieAlgebra K L] (x : LieImageData K L) : Set L := ↑(x.1.map (x.2.1 : LieModuleHom K L L L))
noncomputable abbrev LieImageDataOrder {L K : Type} [CommRing K] [LieRing L] [LieAlgebra K L] (x : LieImageData K L) : Set L := ↑(LieSubmodule.orderIsoMapComap x.2.1 x.1)
/-- Marked ring derivation. -/
noncomputable abbrev RinehartPoint (R : Type) [CommRing R] : Type :=
  Σ H : LieRinehartSubalgebra R (Derivation ℤ R R), H × R
noncomputable abbrev RinehartPointDirect {R : Type} [CommRing R] (x : RinehartPoint R) : R := x.2.1.val x.2.2
noncomputable abbrev RinehartPointAnchor {R : Type} [CommRing R] (x : RinehartPoint R) : R := LieRinehartAlgebra.anchor ℤ R x.1 x.2.1 x.2.2
noncomputable abbrev RinehartPointLinear {R : Type} [CommRing R] (x : RinehartPoint R) : R := (LieRinehartSubalgebra.incl x.1 ℤ).toLinearMap' x.2.1 x.2.2
noncomputable abbrev RinehartPointComposite {R : Type} [CommRing R] (x : RinehartPoint R) : R := (LieRinehartAlgebra.Hom.comp (LieRinehartSubalgebra.incl x.1 ℤ) LieRinehartAlgebra.Hom.id) x.2.1 x.2.2
noncomputable abbrev RinehartPointLie {R : Type} [CommRing R] (x : RinehartPoint R) : R := (x.1.toLieSubalgebra ℤ).incl ⟨x.2.1.val, x.2.1.property⟩ x.2.2
/-- Lie tensor evaluation datum. -/
noncomputable abbrev EquivariantLieTensor (K L : Type) [CommRing K] [LieRing L] [LieAlgebra K L] : Type :=
  LieModuleHom K L L (L →ₗ[K] L) × L × L
noncomputable abbrev EquivariantLieTensorDirect {L K : Type} [CommRing K] [LieRing L] [LieAlgebra K L] (x : EquivariantLieTensor K L) : L := x.1 x.2.1 x.2.2
noncomputable abbrev EquivariantLieTensorLinear {L K : Type} [CommRing K] [LieRing L] [LieAlgebra K L] (x : EquivariantLieTensor K L) : L := TensorProduct.LieModule.lift K L L L L x.1.toLinearMap (TensorProduct.tmul K x.2.1 x.2.2)
noncomputable abbrev EquivariantLieTensorLie {L K : Type} [CommRing K] [LieRing L] [LieAlgebra K L] (x : EquivariantLieTensor K L) : L := TensorProduct.LieModule.liftLie K L L L L x.1 (TensorProduct.tmul K x.2.1 x.2.2)
/-- Ideal tensor datum. -/
noncomputable abbrev IdealTensorEvaluation (K L : Type) [CommRing K] [LieRing L] [LieAlgebra K L] : Type :=
  Σ I J : LieSubmodule K L L, TensorProduct K I J
noncomputable abbrev IdealTensorEvaluationMap {L K : Type} [CommRing K] [LieRing L] [LieAlgebra K L] (x : IdealTensorEvaluation K L) : L := LieModule.toModuleHom K L L ((TensorProduct.LieModule.mapIncl x.1 x.2.1) x.2.2)
noncomputable abbrev IdealTensorEvaluationFactors {L K : Type} [CommRing K] [LieRing L] [LieAlgebra K L] (x : IdealTensorEvaluation K L) : L := LieModule.toModuleHom K L L ((TensorProduct.LieModule.map x.1.incl x.2.1.incl) x.2.2)
/-- Marked lie derivation. -/
noncomputable abbrev AdjointDerivationPoint (K L : Type) [CommRing K] [LieRing L] [LieAlgebra K L] : Type :=
  LieDerivation K L L × L
noncomputable abbrev AdjointDerivationPointDirect {L K : Type} [CommRing K] [LieRing L] [LieAlgebra K L] (x : AdjointDerivationPoint K L) : L := x.1 x.2
noncomputable abbrev AdjointDerivationPointAdd {L K : Type} [CommRing K] [LieRing L] [LieAlgebra K L] (x : AdjointDerivationPoint K L) : L := LieDerivation.coeFnAddMonoidHom x.1 x.2
noncomputable abbrev AdjointDerivationPointLie {L K : Type} [CommRing K] [LieRing L] [LieAlgebra K L] (x : AdjointDerivationPoint K L) : L := LieDerivation.toLinearMapLieHom K L x.1 x.2
noncomputable abbrev AdjointDerivationPointInner {L K : Type} [CommRing K] [LieRing L] [LieAlgebra K L] (x : AdjointDerivationPoint K L) : L := LieDerivation.inner K L L x.2 (x.1 x.2)
noncomputable abbrev AdjointDerivationPointBracket {L K : Type} [CommRing K] [LieRing L] [LieAlgebra K L] (x : AdjointDerivationPoint K L) : L := ⁅x.1 x.2, x.2⁆
/-- Root vector pair. -/
noncomputable abbrev LieRootProductData (K L : Type) [CommRing K] [LieRing L] [LieAlgebra K L] : Type :=
  Σ H : { U : LieSubalgebra K L // LieRing.IsNilpotent U }, let := H.property; (Σ a b : H.val → K, LieAlgebra.rootSpace H.val a × LieAlgebra.rootSpace H.val b)
noncomputable abbrev LieRootProductDataBracket {L K : Type} [CommRing K] [LieRing L] [LieAlgebra K L] (x : LieRootProductData K L) : L := let := x.1.property; ⁅x.2.2.2.1.val, x.2.2.2.2.val⁆
noncomputable abbrev LieRootProductDataProduct {L K : Type} [CommRing K] [LieRing L] [LieAlgebra K L] (x : LieRootProductData K L) : L := let := x.1.property; (LieAlgebra.rootSpaceProduct K L x.1.val x.2.1 x.2.2.1 _ rfl (TensorProduct.tmul K x.2.2.2.1 x.2.2.2.2)).val
noncomputable abbrev LieRootProductDataWeight {L K : Type} [CommRing K] [LieRing L] [LieAlgebra K L] (x : LieRootProductData K L) : L := let := x.1.property; (LieAlgebra.rootSpaceWeightSpaceProduct K L x.1.val L x.2.1 x.2.2.1 _ rfl (TensorProduct.tmul K x.2.2.2.1 x.2.2.2.2)).val
/-- Lie section comparison datum. -/
noncomputable abbrev LieExtensionSplittingPair (K L : Type) [CommRing K] [LieRing L] [LieAlgebra K L] : Type 1 :=
  Σ E : LieAlgebra.Extension.{0,0,0,0} K (LieAlgebra.center K L) L, (let S := {s : L →ₗ[K] E.L // Function.LeftInverse E.proj s}; S × S × L × L)
noncomputable abbrev LieExtensionSplittingComparison {L K : Type} [CommRing K] [LieRing L] [LieAlgebra K L] (x : LieExtensionSplittingPair K L) : L := let E := x.1; let a := x.2.1; let b := x.2.2.1; let u := x.2.2.2.1; (E.oneCochainOfTwoSplitting a.property b.property u).val
noncomputable abbrev LieExtensionSplittingDifference {L K : Type} [CommRing K] [LieRing L] [LieAlgebra K L] (x : LieExtensionSplittingPair K L) : L := let E := x.1; let a := x.2.1; let b := x.2.2.1; let u := x.2.2.2.1; (E.toKer.symm ⟨a.val u - b.val u, LieHom.mem_ker.mpr (by rw [map_sub, sub_eq_zero, a.property u, b.property u])⟩).val
noncomputable abbrev LieExtensionSplittingCocycle {L K : Type} [CommRing K] [LieRing L] [LieAlgebra K L] (x : LieExtensionSplittingPair K L) : L := let E := x.1; let a := x.2.1; let u := x.2.2.2.1; let v := x.2.2.2.2; ((E.twoCocycleOf a.property).val.val u v).val
noncomputable abbrev LieExtensionSplittingDefect {L K : Type} [CommRing K] [LieRing L] [LieAlgebra K L] (x : LieExtensionSplittingPair K L) : L := let E := x.1; let a := x.2.1; let u := x.2.2.2.1; let v := x.2.2.2.2; (E.toKer.symm ⟨⁅a.val u, a.val v⁆ - a.val ⁅u, v⁆, LieHom.mem_ker.mpr (by rw [map_sub, LieHom.map_lie, a.property u, a.property v, a.property _, sub_self])⟩).val
/-- Marked bialgebra isomorphism. -/
noncomputable abbrev BialgCatCounitTransport (R : Type) [CommRing R] : Type 1 :=
  Σ X Y : BialgCat.{0,0} R, CategoryTheory.Iso X Y × X
noncomputable abbrev BialgCatCounitTransportHom {R : Type} [CommRing R] (x : BialgCatCounitTransport R) : R := Coalgebra.counit (R := R) ((BialgCat.Hom.toBialgHom x.2.2.1.hom) x.2.2.2)
noncomputable abbrev BialgCatCounitTransportEquiv {R : Type} [CommRing R] (x : BialgCatCounitTransport R) : R := Coalgebra.counit (R := R) ((CategoryTheory.Iso.toBialgEquiv x.2.2.1) x.2.2.2)
/-- Marked hopf algebra isomorphism. -/
noncomputable abbrev HopfAlgCatCounitTransport (R : Type) [CommRing R] : Type 1 :=
  Σ X Y : HopfAlgCat.{0,0} R, CategoryTheory.Iso X Y × X
noncomputable abbrev HopfAlgCatCounitTransportHom {R : Type} [CommRing R] (x : HopfAlgCatCounitTransport R) : R := Coalgebra.counit (R := R) ((HopfAlgCat.Hom.toBialgHom x.2.2.1.hom) x.2.2.2)
noncomputable abbrev HopfAlgCatCounitTransportEquiv {R : Type} [CommRing R] (x : HopfAlgCatCounitTransport R) : R := Coalgebra.counit (R := R) ((CategoryTheory.Iso.toHopfAlgEquiv x.2.2.1) x.2.2.2)
noncomputable abbrev RingAdditiveRightMultiplication {R : Type} [Ring R] (a : R) : R → R := AddMonoid.End.mulRight a
noncomputable abbrev RingAdditiveLeftMultiplication {R : Type} [Ring R] (a : R) : R → R := AddMonoid.End.mulLeft a
/-- Marked group homomorphism. -/
noncomputable abbrev MarkedGroupTransferHom (G H : Type) [Group G] [Group H] : Type :=
  (G →* H) × G
noncomputable abbrev MarkedGroupTransferHomInduced {H G : Type} [Group G] [Group H] (x : MarkedGroupTransferHom G H) : Abelianization H := Abelianization.map x.1 (Abelianization.of x.2)
noncomputable abbrev MarkedGroupTransferHomDirect {H G : Type} [Group G] [Group H] (x : MarkedGroupTransferHom G H) : Abelianization H := Abelianization.of (x.1 x.2)
/-- Marked group isomorphism. -/
noncomputable abbrev MarkedGroupTransferIso (G H : Type) [Group G] [Group H] : Type :=
  (G ≃* H) × G
noncomputable abbrev MarkedGroupTransferIsoInduced {H G : Type} [Group G] [Group H] (x : MarkedGroupTransferIso G H) : H := (MulEquiv.toGrpIso (X := GrpCat.of G) (Y := GrpCat.of H) x.1).hom x.2
noncomputable abbrev MarkedGroupTransferIsoDirect {H G : Type} [Group G] [Group H] (x : MarkedGroupTransferIso G H) : H := x.1 x.2
noncomputable abbrev MarkedGroupTransferIsoTransport {H G : Type} [Group G] [Group H] (x : MarkedGroupTransferIso G H) : H := ((mulEquivIsoGroupIso (X := GrpCat.of G) (Y := GrpCat.of H)).hom x.1).hom x.2
/-- Marked algebra automorphism. -/
noncomputable abbrev MarkedCommAlgebraSymmetry (R A : Type) [CommRing R] [CommRing A] [Algebra R A] : Type :=
  (A ≃ₐ[R] A) × A
noncomputable abbrev MarkedCommAlgebraSymmetryRing {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (x : MarkedCommAlgebraSymmetry R A) : A := (RingEquiv.toCommRingCatIso x.1.toRingEquiv).hom x.2
noncomputable abbrev MarkedCommAlgebraSymmetryUnder {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (x : MarkedCommAlgebraSymmetry R A) : A := (AlgEquiv.toUnder (R := CommRingCat.of R) x.1).hom.right x.2
noncomputable abbrev MarkedCommAlgebraSymmetryDirect {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (x : MarkedCommAlgebraSymmetry R A) : A := x.1 x.2
/-- Categorical group morphism. -/
noncomputable abbrev GroupCosetArrow (G H : Type) [Group G] [Group H] : Type :=
  GrpCat.Hom (GrpCat.of G) (GrpCat.of H)
noncomputable abbrev GroupCosetArrowRange {H G : Type} [Group G] [Group H] (x : GroupCosetArrow G H) : Set H := ↑x.hom.range
noncomputable abbrev GroupCosetArrowAgreement {H G : Type} [Group G] [Group H] (x : GroupCosetArrow G H) : Set H := {y | GrpCat.SurjectiveOfEpiAuxs.h x y = GrpCat.SurjectiveOfEpiAuxs.g x y}
/-- Cycle transport datum. -/
noncomputable abbrev MarkedCycleTransport (G : Type) [Fintype G] [DecidableEq G] : Type :=
  Σ g : Equiv.Perm G, g.Basis × Equiv.Perm.OnCycleFactors.range_toPermHom' g × G
noncomputable abbrev MarkedCycleTransportDirect {G : Type} [Fintype G] [DecidableEq G] (x : MarkedCycleTransport G) : G := Equiv.Perm.Basis.ofPermHomFun x.2.1 x.2.2.1 x.2.2.2
noncomputable abbrev MarkedCycleTransportLift {G : Type} [Fintype G] [DecidableEq G] (x : MarkedCycleTransport G) : G := Equiv.Perm.Basis.ofPermHom x.2.1 x.2.2.1 x.2.2.2
noncomputable abbrev MarkedCycleTransportCentralizer {G : Type} [Fintype G] [DecidableEq G] (x : MarkedCycleTransport G) : G := (Equiv.Perm.Basis.toCentralizer x.2.1 x.2.2.1).val x.2.2.2
/-- Pointed permutation datum. -/
noncomputable abbrev MarkedPartialPermutation (G : Type) [Fintype G] [DecidableEq G] : Type :=
  Equiv.Perm (Option G) × G
noncomputable abbrev MarkedPartialPermutationDirect {G : Type} [Fintype G] [DecidableEq G] (x : MarkedPartialPermutation G) : G := Equiv.removeNone x.1 x.2
noncomputable abbrev MarkedPartialPermutationSplit {G : Type} [Fintype G] [DecidableEq G] (x : MarkedPartialPermutation G) : G := (Equiv.Perm.decomposeOption x.1).2 x.2
/-- Group pullback datum. -/
noncomputable abbrev MulFiniteNormalPullback (G H : Type) [Group G] [Group H] : Type :=
  (G →* H) × FiniteIndexNormalSubgroup H
noncomputable abbrev MulFiniteNormalPullbackNormal {H G : Type} [Group G] [Group H] (x : MulFiniteNormalPullback G H) : Set G := ↑(FiniteIndexNormalSubgroup.comap x.1 x.2)
noncomputable abbrev MulFiniteNormalPullbackDirect {H G : Type} [Group G] [Group H] (x : MulFiniteNormalPullback G H) : Set G := {y | x.1 y ∈ x.2}
/-- Additive group pullback datum. -/
noncomputable abbrev AddFiniteNormalPullback (G H : Type) [AddGroup G] [AddGroup H] : Type :=
  (G →+ H) × FiniteIndexNormalAddSubgroup H
noncomputable abbrev AddFiniteNormalPullbackNormal {H G : Type} [AddGroup G] [AddGroup H] (x : AddFiniteNormalPullback G H) : Set G := ↑(FiniteIndexNormalAddSubgroup.comap x.1 x.2)
noncomputable abbrev AddFiniteNormalPullbackDirect {H G : Type} [AddGroup G] [AddGroup H] (x : AddFiniteNormalPullback G H) : Set G := {y | x.1 y ∈ x.2}
section
open Polynomial
/-- Nonconstant polynomial. -/
noncomputable abbrev NonconstantSplittingInput (X : Type) [Field X] : Type :=
  {f : Polynomial X // f.natDegree ≠ 0}
noncomputable abbrev NonconstantSplittingResidual {X : Type} [Field X] (x : NonconstantSplittingInput X) : ℝ := ((x.val.removeFactor.natDegree) : ℕ)
noncomputable abbrev NonconstantSplittingPredecessor {X : Type} [Field X] (x : NonconstantSplittingInput X) : ℝ := ((x.val.natDegree - 1) : ℕ)
end
end Leanify.Types
