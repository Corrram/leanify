import Leanify.Library.TypesModel.Base
import Leanify.Library.TypesModel.Part03

namespace Leanify.Types
variable {α β : Type}

section ShrinkYonedaSections
open CategoryTheory CategoryTheory.Limits Opposite
structure JFShYnScQData (C : Type) [Leanify.Types.SmallCategory C] where
  J : JFCatSmallOf
  F : J ⥤ Cᵒᵖ
  c : Cone F
  d : Cocone (F.leftOp ⋙ shrinkYoneda.{0})
  h : IsColimit d
  P : Cᵒᵖ ⥤ Type
  x : P.obj c.pt
abbrev JFShYnScQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFShYnScQData C
open Classical in
noncomputable abbrev JFShYnScQCompositeOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFShYnScQInputOf C) : S.d.pt ⟶ S.P := Presheaf.coconePtToShrinkYoneda S.c S.h ≫ shrinkYonedaEquiv.symm S.x
open Classical in
noncomputable abbrev JFShYnScQSectionOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFShYnScQInputOf C) : S.d.pt ⟶ S.P := (Presheaf.coconeCompShrinkYonedaHomEquiv S.h).symm (Types.sectionOfCone (S.P.mapCone S.c) S.x)
end ShrinkYonedaSections
section PullbackBaseMonomorphisms
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPlBmQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  Y : C
  Z : C
  U : C
  V : C
  W : C
  f : X ⟶ Z
  g : Y ⟶ Z
  a : U ⟶ W
  b : V ⟶ W
  i : X ⟶ U
  j : Y ⟶ V
  k : Z ⟶ W
  p : f ≫ k = i ≫ a
  q : g ≫ k = j ≫ b
  m : Mono k
  h : HasPullbacks C
abbrev JFPlBmQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFPlBmQData C
open Classical in
noncomputable abbrev JFPlBmQMapOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPlBmQInputOf C) : letI := S.h; pullback S.f S.g ⟶ pullback S.a S.b := letI := S.h; pullback.map S.f S.g S.a S.b S.i S.j S.k S.p S.q
open Classical in
noncomputable abbrev JFPlBmQProjectedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPlBmQInputOf C) : letI := S.h; pullback S.f S.g ⟶ pullback S.a S.b := letI := S.h; letI := S.m; (pullbackFstFstIso S.f S.g S.a S.b S.i S.j S.k S.p S.q).inv ≫ pullback.snd _ _ ≫ pullback.fst _ _
end PullbackBaseMonomorphisms
section StrictLimitSteps
open CategoryTheory CategoryTheory.Limits Opposite
structure JFStrLSQData (C : Type) [Leanify.Types.SmallCategory C] where
  I : Type
  J : I → JFCatSmallOf
  P : ObjectProperty C
  Q : ObjectProperty C
abbrev JFStrLSQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFStrLSQData C
open Classical in
noncomputable abbrev JFStrLSQOrderedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFStrLSQInputOf C) : Prop := S.P ≤ S.Q
open Classical in
noncomputable abbrev JFStrLSQPreservedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFStrLSQInputOf C) : Prop := S.P.strictLimitsClosureStep (fun i => (S.J i : Type)) ≤ S.Q.strictLimitsClosureStep (fun i => (S.J i : Type))
end StrictLimitSteps
section ContravariantCoyonedaColimits
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCrCoYQData (C : Type) [Leanify.Types.SmallCategory C] where
  I : JFCatSmallOf
  F : Iᵒᵖ ⥤ C
  h : HasColimit F
  i : I
abbrev JFCrCoYQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCrCoYQData C
open Classical in
noncomputable abbrev JFCrCoYQProjectionOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCrCoYQInputOf C) : letI := S.h; coyoneda.obj (op (colimit S.F)) ⟶ coyoneda.obj (op (S.F.obj (op S.i))) := letI := S.h; (coyonedaOpColimitIsoLimitCoyoneda' S.F).hom ≫ limit.π (S.F.rightOp ⋙ coyoneda) S.i
open Classical in
noncomputable abbrev JFCrCoYQInjectionOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCrCoYQInputOf C) : letI := S.h; coyoneda.obj (op (colimit S.F)) ⟶ coyoneda.obj (op (S.F.obj (op S.i))) := letI := S.h; coyoneda.map (colimit.ι S.F (op S.i)).op
end ContravariantCoyonedaColimits
section FunctorTensorUnits
open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.MonoidalCategory
abbrev JFFnTsUnQInputOf (C : Type) [Leanify.Types.SmallCategory C] := (C ⥤ Type) × (C ⥤ Type)
open Classical in
noncomputable abbrev JFFnTsUnQUnitOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFnTsUnQInputOf C) : S.2 ⟶ (FunctorToTypes.rightAdj.{0} S.1).obj (S.1 ⊗ S.2) := (FunctorToTypes.adj S.1).unit.app S.2
open Classical in
noncomputable abbrev JFFnTsUnQTransposeOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFnTsUnQInputOf C) : S.2 ⟶ (FunctorToTypes.rightAdj.{0} S.1).obj (S.1 ⊗ S.2) := (FunctorToTypes.functorHomEquiv S.1 S.2 (S.1 ⊗ S.2)).symm (𝟙 _)
end FunctorTensorUnits
section YonedaExtensionLegs
open CategoryTheory CategoryTheory.Limits Opposite
structure JFYExtLQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : JFCatSmallOf
  F : C ⥤ D
  G : (Cᵒᵖ ⥤ Type) ⥤ Dᵒᵖ ⥤ Type
  p : F ⋙ uliftYoneda.{0} ⟶ uliftYoneda.{0} ⋙ G
  P : Cᵒᵖ ⥤ Type
  x : P.Elements
abbrev JFYExtLQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFYExtLQData C
open Classical in
noncomputable abbrev JFYExtLQExtendedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFYExtLQInputOf C) : uliftYoneda.{0}.obj S.x.1.unop ⟶ (S.F.op ⋙ S.G.obj S.P) := (Presheaf.coconeOfRepresentable.{0} S.P).ι.app (op S.x) ≫ Presheaf.compULiftYonedaIsoULiftYonedaCompLan.presheafHom.{0} S.p S.P
open Classical in
noncomputable abbrev JFYExtLQLegOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFYExtLQInputOf C) : uliftYoneda.{0}.obj S.x.1.unop ⟶ (S.F.op ⋙ S.G.obj S.P) := Presheaf.compULiftYonedaIsoULiftYonedaCompLan.coconeApp.{0} S.p S.x
end YonedaExtensionLegs
section SetProductFunctorMaps
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSetPrFQData (C : Type) where
  X : Type
  Z : Type
  f : X ⟶ C
  x : X × Z
abbrev JFSetPrFQInputOf (C : Type) := JFSetPrFQData C
open Classical in
noncomputable abbrev JFSetPrFQProjectedOf {C : Type} (S : JFSetPrFQInputOf C) : C := (((Limits.Types.binaryProductFunctor.map S.f).app S.Z) S.x).1
open Classical in
noncomputable abbrev JFSetPrFQValueOf {C : Type} (S : JFSetPrFQInputOf C) : C := S.f S.x.1
end SetProductFunctorMaps
section ExactFunctorArrowComparisons
open CategoryTheory CategoryTheory.Limits Opposite
open Classical in
noncomputable abbrev JFExFnArQArrowOf {C : Type} [Leanify.Types.SmallCategory C] [Abelian C] (S : JFExImInputOf C) : Prop := let _ := S.ab; let _ := S.add; let _ := S.left; let _ := S.right; IsIso (Abelian.PreservesCoimageImageComparison.iso S.F S.f).hom
end ExactFunctorArrowComparisons
section FilteredTriangleChoices
open CategoryTheory CategoryTheory.Limits Opposite
structure JFFiTrCQUpperData (C : Type) [Leanify.Types.SmallCategory C] where
  O : Finset C
  H : Finset (Σ' (X Y : C) (_ : X ∈ O) (_ : Y ∈ O), X ⟶ Y)
  X : C
  Y : C
  a : X ∈ O
  b : Y ∈ O
  f : X ⟶ Y
  m : (⟨X,Y,a,b,f⟩ : Σ' (X Y : C) (_ : X ∈ O) (_ : Y ∈ O), X ⟶ Y) ∈ H
  h : IsFiltered C
abbrev JFFiTrCQUpperInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFFiTrCQUpperData C
open Classical in
noncomputable abbrev JFFiTrCQUpperLegOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFiTrCQUpperInputOf C) : letI := S.h; S.X ⟶ IsFiltered.sup S.O S.H := letI := S.h; IsFiltered.toSup S.O S.H S.a
open Classical in
noncomputable abbrev JFFiTrCQUpperPathOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFiTrCQUpperInputOf C) : letI := S.h; S.X ⟶ IsFiltered.sup S.O S.H := letI := S.h; S.f ≫ IsFiltered.toSup S.O S.H S.b
structure JFFiTrCQLowerData (C : Type) [Leanify.Types.SmallCategory C] where
  O : Finset C
  H : Finset (Σ' (X Y : C) (_ : X ∈ O) (_ : Y ∈ O), X ⟶ Y)
  X : C
  Y : C
  a : X ∈ O
  b : Y ∈ O
  f : X ⟶ Y
  m : (⟨X,Y,a,b,f⟩ : Σ' (X Y : C) (_ : X ∈ O) (_ : Y ∈ O), X ⟶ Y) ∈ H
  h : IsCofiltered C
abbrev JFFiTrCQLowerInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFFiTrCQLowerData C
open Classical in
noncomputable abbrev JFFiTrCQLowerLegOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFiTrCQLowerInputOf C) : letI := S.h; IsCofiltered.inf S.O S.H ⟶ S.Y := letI := S.h; IsCofiltered.infTo S.O S.H S.b
open Classical in
noncomputable abbrev JFFiTrCQLowerPathOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFiTrCQLowerInputOf C) : letI := S.h; IsCofiltered.inf S.O S.H ⟶ S.Y := letI := S.h; IsCofiltered.infTo S.O S.H S.a ≫ S.f
end FilteredTriangleChoices
section InternalRightTranslations
open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.MonoidalCategory
structure JFIntrRTQMulData (C : Type) [Leanify.Types.SmallCategory C] [CartesianMonoidalCategory C] where
  A : C
  g : GrpObj A
  x : 𝟙_ C ⟶ A
abbrev JFIntrRTQMulInputOf (C : Type) [Leanify.Types.SmallCategory C] [CartesianMonoidalCategory C] := JFIntrRTQMulData C
open Classical in
noncomputable abbrev JFIntrRTQMulOf {C : Type} [Leanify.Types.SmallCategory C] [CartesianMonoidalCategory C] (S : JFIntrRTQMulInputOf C) : S.A ⟶ S.A := let _ := S.g; (GrpObj.mulRight S.x).hom
structure JFIntrRTQAddData (C : Type) [Leanify.Types.SmallCategory C] [CartesianMonoidalCategory C] where
  A : C
  g : AddGrpObj A
  x : 𝟙_ C ⟶ A
abbrev JFIntrRTQAddInputOf (C : Type) [Leanify.Types.SmallCategory C] [CartesianMonoidalCategory C] := JFIntrRTQAddData C
open Classical in
noncomputable abbrev JFIntrRTQAddOf {C : Type} [Leanify.Types.SmallCategory C] [CartesianMonoidalCategory C] (S : JFIntrRTQAddInputOf C) : S.A ⟶ S.A := let _ := S.g; (AddGrpObj.addRight S.x).hom
end InternalRightTranslations
section CartesianTensorComponents
open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.MonoidalCategory
structure JFCtnCmpQData (C : Type) [Leanify.Types.SmallCategory C] [CartesianMonoidalCategory C] where
  X : C
  Y : C
  Z : C
  f : Z ⟶ X ⊗ Y
abbrev JFCtnCmpQInputOf (C : Type) [Leanify.Types.SmallCategory C] [CartesianMonoidalCategory C] := JFCtnCmpQData C
open Classical in
noncomputable abbrev JFCtnCmpQLiftOf {C : Type} [Leanify.Types.SmallCategory C] [CartesianMonoidalCategory C] (S : JFCtnCmpQInputOf C) : S.Z ⟶ (S.X ⊗ S.Y) := let t := CartesianMonoidalCategory.homEquivToProd S.f; CartesianMonoidalCategory.lift t.1 t.2
open Classical in
noncomputable abbrev JFCtnCmpQOriginalOf {C : Type} [Leanify.Types.SmallCategory C] [CartesianMonoidalCategory C] (S : JFCtnCmpQInputOf C) : S.Z ⟶ (S.X ⊗ S.Y) := S.f
end CartesianTensorComponents
section CodiscreteObjectFunctions
open CategoryTheory CategoryTheory.Limits Opposite
abbrev JFCdFnQLabelsOf (C : Type) [Leanify.Types.SmallCategory C] := Σ A : Type, C → A
abbrev JFCdFnQTargetOf (C : Type) [Leanify.Types.SmallCategory C] := Σ A : Type, C ⥤ Codiscrete A
open Classical in
noncomputable abbrev JFCdFnQLiftOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCdFnQLabelsOf C) : JFCdFnQTargetOf C := ⟨S.1,Codiscrete.functor S.2⟩
open Classical in
noncomputable abbrev JFCdFnQForgetOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCdFnQTargetOf C) : JFCdFnQLabelsOf C := ⟨S.1,Codiscrete.invFunctor S.2⟩
end CodiscreteObjectFunctions
section DiscreteFunctorLegs
open CategoryTheory CategoryTheory.Limits Opposite
structure JFDscrFnQProductData (C : Type) [Leanify.Types.SmallCategory C] where
  I : Type
  X : I → C
  i : I
  h : HasProductsOfShape I C
abbrev JFDscrFnQProductInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFDscrFnQProductData C
open Classical in
noncomputable abbrev JFDscrFnQProductLegOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFDscrFnQProductInputOf C) : letI := S.h; piObj S.X ⟶ S.X S.i := letI := S.h; (Limits.Pi.functorπ S.i).app S.X
open Classical in
noncomputable abbrev JFDscrFnQProductDiagramOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFDscrFnQProductInputOf C) : letI := S.h; piObj S.X ⟶ S.X S.i := letI := S.h; (Limits.lim.π (Discrete.mk S.i)).app (Discrete.functor S.X)
structure JFDscrFnQCoproductData (C : Type) [Leanify.Types.SmallCategory C] where
  I : Type
  X : I → C
  i : I
  h : HasCoproductsOfShape I C
abbrev JFDscrFnQCoproductInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFDscrFnQCoproductData C
open Classical in
noncomputable abbrev JFDscrFnQCoproductLegOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFDscrFnQCoproductInputOf C) : letI := S.h; S.X S.i ⟶ sigmaObj S.X := letI := S.h; (Limits.Sigma.functorι S.i).app S.X
open Classical in
noncomputable abbrev JFDscrFnQCoproductDiagramOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFDscrFnQCoproductInputOf C) : letI := S.h; S.X S.i ⟶ sigmaObj S.X := letI := S.h; (Limits.colim.ι (Discrete.mk S.i)).app (Discrete.functor S.X)
end DiscreteFunctorLegs
section WeakLimitTriangles
open CategoryTheory CategoryTheory.Limits Opposite
structure JFWkLtTrQData (C : Type) [Leanify.Types.SmallCategory C] where
  I : JFCatSmallOf
  F : I ⥤ C
  h : HasWeakLimit F
  c : Cone F
  i : I
abbrev JFWkLtTrQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFWkLtTrQData C
open Classical in
noncomputable abbrev JFWkLtTrQLiftOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFWkLtTrQInputOf C) : S.c.pt ⟶ S.F.obj S.i := letI := S.h; weakLimit.lift S.F S.c ≫ weakLimit.π S.F S.i
open Classical in
noncomputable abbrev JFWkLtTrQLegOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFWkLtTrQInputOf C) : S.c.pt ⟶ S.F.obj S.i := S.c.π.app S.i
end WeakLimitTriangles
section WeakKernelTriangles
open CategoryTheory CategoryTheory.Limits Opposite
structure JFWkKrTrQData (C : Type) [Leanify.Types.SmallCategory C] [HasZeroMorphisms C] where
  X : C
  Y : C
  Z : C
  f : X ⟶ Y
  h : HasWeakKernel f
  k : Z ⟶ X
  p : k ≫ f = 0
abbrev JFWkKrTrQInputOf (C : Type) [Leanify.Types.SmallCategory C] [HasZeroMorphisms C] := JFWkKrTrQData C
open Classical in
noncomputable abbrev JFWkKrTrQLiftOf {C : Type} [Leanify.Types.SmallCategory C] [HasZeroMorphisms C] (S : JFWkKrTrQInputOf C) : S.Z ⟶ S.X := letI := S.h; weakKernel.lift S.f S.k S.p ≫ weakKernel.ι S.f
open Classical in
noncomputable abbrev JFWkKrTrQMapOf {C : Type} [Leanify.Types.SmallCategory C] [HasZeroMorphisms C] (S : JFWkKrTrQInputOf C) : S.Z ⟶ S.X := S.k
end WeakKernelTriangles
section DinaturalFactorizations
open CategoryTheory CategoryTheory.Limits Opposite
structure JFDiNaFQEndData (C : Type) [Leanify.Types.SmallCategory C] where
  J : JFCatSmallOf
  F : Jᵒᵖ ⥤ J ⥤ C
  X : C
  f : ∀ i : J, X ⟶ (F.obj (op i)).obj i
  w : ∀ ⦃i j : J⦄ (g : i ⟶ j), f i ≫ (F.obj (op i)).map g = f j ≫ (F.map g.op).app j
  h : HasEnd F
  i : J
abbrev JFDiNaFQEndInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFDiNaFQEndData C
open Classical in
noncomputable abbrev JFDiNaFQEndCompositeOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFDiNaFQEndInputOf C) : S.X ⟶ (S.F.obj (op S.i)).obj S.i := letI := S.h; end_.lift (F := S.F) S.f S.w ≫ end_.π S.F S.i
open Classical in
noncomputable abbrev JFDiNaFQEndLegOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFDiNaFQEndInputOf C) : S.X ⟶ (S.F.obj (op S.i)).obj S.i := S.f S.i
structure JFDiNaFQCoendData (C : Type) [Leanify.Types.SmallCategory C] where
  J : JFCatSmallOf
  F : Jᵒᵖ ⥤ J ⥤ C
  X : C
  f : ∀ i : J, (F.obj (op i)).obj i ⟶ X
  w : ∀ ⦃i j : J⦄ (g : i ⟶ j), (F.map g.op).app i ≫ f i = (F.obj (op j)).map g ≫ f j
  h : HasCoend F
  i : J
abbrev JFDiNaFQCoendInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFDiNaFQCoendData C
open Classical in
noncomputable abbrev JFDiNaFQCoendCompositeOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFDiNaFQCoendInputOf C) : (S.F.obj (op S.i)).obj S.i ⟶ S.X := letI := S.h; coend.ι S.F S.i ≫ coend.desc (F := S.F) S.f S.w
open Classical in
noncomputable abbrev JFDiNaFQCoendLegOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFDiNaFQCoendInputOf C) : (S.F.obj (op S.i)).obj S.i ⟶ S.X := S.f S.i
end DinaturalFactorizations
section PostcompositionVertices
open CategoryTheory CategoryTheory.Limits Opposite
open Classical in
noncomputable abbrev JFPstVtQOverVertexOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSlDLQMarkedConeOf C) : S.2.2.1.pt ⟶ S.2.1.obj S.2.2.2 := (S.2.2.1.overPost S.2.2.2).pt.hom
open Classical in
noncomputable abbrev JFPstVtQUnderVertexOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSlDLQMarkedCoconeOf C) : S.2.1.obj S.2.2.2 ⟶ S.2.2.1.pt := (S.2.2.1.underPost S.2.2.2).pt.hom
end PostcompositionVertices
section SlicePullbackProjections
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSlPbPrQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  Y : C
  Z : C
  P : C
  f : X ⟶ Z
  g : Y ⟶ Z
  a : P ⟶ X
  b : P ⟶ Y
  sq : IsPullback a b f g
  h : HasPullbacksAlong g
abbrev JFSlPbPrQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSlPbPrQData C
open Classical in
noncomputable abbrev JFSlPbPrQProjectedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSlPbPrQInputOf C) : S.P ⟶ S.Y := letI : HasPullbacksAlong S.g := fun f => S.h f; S.sq.isoOverPullback.hom.left ≫ pullback.snd S.f S.g
open Classical in
noncomputable abbrev JFSlPbPrQSecondOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSlPbPrQInputOf C) : S.P ⟶ S.Y := S.b
end SlicePullbackProjections
section SliceDiagramLiftings
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSlDgLQConeData (C : Type) [Leanify.Types.SmallCategory C] where
  J : JFCatSmallOf
  F : J ⥤ C
  i : J
  X : C
  s : F ⟶ (Functor.const J).obj X
  c : Cone F
  p : c.pt ⟶ X
  hp : ∀ j, c.π.app j ≫ s.app j = p
abbrev JFSlDgLQConeInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSlDgLQConeData C
open Classical in
noncomputable abbrev JFSlDgLQConeLiftOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSlDgLQConeInputOf C) : S.c.pt ⟶ S.F.obj S.i := ((Over.liftCone S.F S.s S.c S.p S.hp).π.app S.i).left
open Classical in
noncomputable abbrev JFSlDgLQConeLegOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSlDgLQConeInputOf C) : S.c.pt ⟶ S.F.obj S.i := S.c.π.app S.i
structure JFSlDgLQCoconeData (C : Type) [Leanify.Types.SmallCategory C] where
  J : JFCatSmallOf
  F : J ⥤ C
  i : J
  X : C
  c : Cocone F
  p : c.pt ⟶ X
abbrev JFSlDgLQCoconeInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSlDgLQCoconeData C
open Classical in
noncomputable abbrev JFSlDgLQCoconeLiftOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSlDgLQCoconeInputOf C) : S.F.obj S.i ⟶ S.c.pt := ((Over.liftCocone S.c S.p).ι.app S.i).left
open Classical in
noncomputable abbrev JFSlDgLQCoconeLegOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSlDgLQCoconeInputOf C) : S.F.obj S.i ⟶ S.c.pt := S.c.ι.app S.i
structure JFSlDgLQColimitData (C : Type) [Leanify.Types.SmallCategory C] where
  J : JFCatSmallOf
  F : J ⥤ C
  i : J
  h : HasColimit F
abbrev JFSlDgLQColimitInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSlDgLQColimitData C
open Classical in
noncomputable abbrev JFSlDgLQColimitLiftOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSlDgLQColimitInputOf C) : letI := S.h; S.F.obj S.i ⟶ colimit S.F := letI := S.h; ((colimit.toOver S.F).ι.app S.i).left
open Classical in
noncomputable abbrev JFSlDgLQColimitLegOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSlDgLQColimitInputOf C) : letI := S.h; S.F.obj S.i ⟶ colimit S.F := letI := S.h; colimit.ι S.F S.i
end SliceDiagramLiftings
section ConstantFamilyProducts
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCstFmPQProductData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Type
  I : A → JFCatSmallOf
  X : A → C
  j : ∀ i, I i
  h : HasProductsOfShape A C
abbrev JFCstFmPQProductInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCstFmPQProductData C
open Classical in
noncomputable abbrev JFCstFmPQProductComparisonOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCstFmPQProductInputOf C) : letI := S.h; piObj S.X ⟶ piObj S.X := letI := S.h; (Limits.Pi.constCompPiIsoConst (I := fun i => (S.I i : Type)) S.X).hom.app S.j
open Classical in
noncomputable abbrev JFCstFmPQProductIdentityOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCstFmPQProductInputOf C) : letI := S.h; piObj S.X ⟶ piObj S.X := letI := S.h; 𝟙 (piObj S.X)
structure JFCstFmPQCoproductData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Type
  I : A → JFCatSmallOf
  X : A → C
  j : ∀ i, I i
  h : HasCoproductsOfShape A C
abbrev JFCstFmPQCoproductInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCstFmPQCoproductData C
open Classical in
noncomputable abbrev JFCstFmPQCoproductComparisonOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCstFmPQCoproductInputOf C) : letI := S.h; sigmaObj S.X ⟶ sigmaObj S.X := letI := S.h; (Limits.Sigma.constCompSigmaIsoConst (I := fun i => (S.I i : Type)) S.X).hom.app S.j
open Classical in
noncomputable abbrev JFCstFmPQCoproductIdentityOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCstFmPQCoproductInputOf C) : letI := S.h; sigmaObj S.X ⟶ sigmaObj S.X := letI := S.h; 𝟙 (sigmaObj S.X)
end ConstantFamilyProducts
section CosliceDiagramLiftings
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCsDgLQCoconeData (C : Type) [Leanify.Types.SmallCategory C] where
  J : JFCatSmallOf
  F : J ⥤ C
  i : J
  X : C
  s : (Functor.const J).obj X ⟶ F
  c : Cocone F
  p : X ⟶ c.pt
  hp : ∀ j, s.app j ≫ c.ι.app j = p
abbrev JFCsDgLQCoconeInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCsDgLQCoconeData C
open Classical in
noncomputable abbrev JFCsDgLQCoconeLiftOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCsDgLQCoconeInputOf C) : S.F.obj S.i ⟶ S.c.pt := ((Under.liftCocone S.F S.s S.c S.p S.hp).ι.app S.i).right
open Classical in
noncomputable abbrev JFCsDgLQCoconeLegOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCsDgLQCoconeInputOf C) : S.F.obj S.i ⟶ S.c.pt := S.c.ι.app S.i
structure JFCsDgLQConeData (C : Type) [Leanify.Types.SmallCategory C] where
  J : JFCatSmallOf
  F : J ⥤ C
  i : J
  X : C
  c : Cone F
  p : X ⟶ c.pt
abbrev JFCsDgLQConeInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCsDgLQConeData C
open Classical in
noncomputable abbrev JFCsDgLQConeLiftOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCsDgLQConeInputOf C) : S.c.pt ⟶ S.F.obj S.i := ((Under.liftCone S.c S.p).π.app S.i).right
open Classical in
noncomputable abbrev JFCsDgLQConeLegOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCsDgLQConeInputOf C) : S.c.pt ⟶ S.F.obj S.i := S.c.π.app S.i
structure JFCsDgLQLimitData (C : Type) [Leanify.Types.SmallCategory C] where
  J : JFCatSmallOf
  F : J ⥤ C
  i : J
  h : HasLimit F
abbrev JFCsDgLQLimitInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCsDgLQLimitData C
open Classical in
noncomputable abbrev JFCsDgLQLimitLiftOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCsDgLQLimitInputOf C) : letI := S.h; limit S.F ⟶ S.F.obj S.i := letI := S.h; ((limit.toUnder S.F).π.app S.i).right
open Classical in
noncomputable abbrev JFCsDgLQLimitLegOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCsDgLQLimitInputOf C) : letI := S.h; limit S.F ⟶ S.F.obj S.i := letI := S.h; limit.π S.F S.i
end CosliceDiagramLiftings
section PreservationComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPrCmpTQLimitData (C : Type) [Leanify.Types.SmallCategory C] where
  J : JFCatSmallOf
  D : JFCatSmallOf
  F : J ⥤ D
  G : D ⥤ C
  a : HasLimitsOfShape J D
  b : HasLimitsOfShape J C
  h : PreservesLimitsOfShape J G
abbrev JFPrCmpTQLimitInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFPrCmpTQLimitData C
open Classical in
noncomputable abbrev JFPrCmpTQLimitNaturalOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPrCmpTQLimitInputOf C) : letI := S.a; letI := S.b; S.G.obj (limit S.F) ⟶ limit (S.F ⋙ S.G) := letI := S.a; letI := S.b; letI := S.h; (preservesLimitNatIso (J := S.J) S.G).hom.app S.F
open Classical in
noncomputable abbrev JFPrCmpTQLimitIndividualOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPrCmpTQLimitInputOf C) : letI := S.a; letI := S.b; S.G.obj (limit S.F) ⟶ limit (S.F ⋙ S.G) := letI := S.a; letI := S.b; letI := S.h; (preservesLimitIso S.G S.F).hom
structure JFPrCmpTQColimitData (C : Type) [Leanify.Types.SmallCategory C] where
  J : JFCatSmallOf
  D : JFCatSmallOf
  F : J ⥤ D
  G : D ⥤ C
  a : HasColimitsOfShape J D
  b : HasColimitsOfShape J C
  h : PreservesColimitsOfShape J G
abbrev JFPrCmpTQColimitInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFPrCmpTQColimitData C
open Classical in
noncomputable abbrev JFPrCmpTQColimitNaturalOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPrCmpTQColimitInputOf C) : letI := S.a; letI := S.b; S.G.obj (colimit S.F) ⟶ colimit (S.F ⋙ S.G) := letI := S.a; letI := S.b; letI := S.h; (preservesColimitNatIso (J := S.J) S.G).hom.app S.F
open Classical in
noncomputable abbrev JFPrCmpTQColimitIndividualOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPrCmpTQColimitInputOf C) : letI := S.a; letI := S.b; S.G.obj (colimit S.F) ⟶ colimit (S.F ⋙ S.G) := letI := S.a; letI := S.b; letI := S.h; (preservesColimitIso S.G S.F).hom
end PreservationComponents
section SwappedFunctorLimits
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSwFnLQLimitData (C : Type) [Leanify.Types.SmallCategory C] where
  J : JFCatSmallOf
  K : JFCatSmallOf
  G : J ⥤ K ⥤ C
  x : K
  h : HasLimitsOfShape J C
abbrev JFSwFnLQLimitInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSwFnLQLimitData C
open Classical in
noncomputable abbrev JFSwFnLQLimitMapOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSwFnLQLimitInputOf C) : (let _ := S.h; (limit S.G).obj S.x) ⟶ (let _ := S.h; (Functor.curry.obj (CategoryTheory.Prod.swap S.K S.J ⋙ Functor.uncurry.obj S.G) ⋙ lim).obj S.x) := letI := S.h; (limitIsoSwapCompLim S.G).hom.app S.x
structure JFSwFnLQColimitData (C : Type) [Leanify.Types.SmallCategory C] where
  J : JFCatSmallOf
  K : JFCatSmallOf
  G : J ⥤ K ⥤ C
  x : K
  h : HasColimitsOfShape J C
abbrev JFSwFnLQColimitInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSwFnLQColimitData C
open Classical in
noncomputable abbrev JFSwFnLQColimitMapOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSwFnLQColimitInputOf C) : (let _ := S.h; (colimit S.G).obj S.x) ⟶ (let _ := S.h; (Functor.curry.obj (CategoryTheory.Prod.swap S.K S.J ⋙ Functor.uncurry.obj S.G) ⋙ colim).obj S.x) := letI := S.h; (colimitIsoSwapCompColim S.G).hom.app S.x
end SwappedFunctorLimits
section ClosedTensorAdjunctions
open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.MonoidalCategory
structure JFClsTsAQData (C : Type) [Leanify.Types.SmallCategory C] [MonoidalCategory C] where
  A : C
  X : C
  h : Closed A
abbrev JFClsTsAQInputOf (C : Type) [Leanify.Types.SmallCategory C] [MonoidalCategory C] := JFClsTsAQData C
open Classical in
noncomputable abbrev JFClsTsAQUnitOf {C : Type} [Leanify.Types.SmallCategory C] [MonoidalCategory C] (S : JFClsTsAQInputOf C) : letI := S.h; S.X ⟶ (ihom S.A).obj (S.A ⊗ S.X) := letI := S.h; (Closed.adj (X := S.A)).unit.app S.X
open Classical in
noncomputable abbrev JFClsTsAQCoevaluationOf {C : Type} [Leanify.Types.SmallCategory C] [MonoidalCategory C] (S : JFClsTsAQInputOf C) : letI := S.h; S.X ⟶ (ihom S.A).obj (S.A ⊗ S.X) := letI := S.h; (ihom.coev S.A).app S.X
open Classical in
noncomputable abbrev JFClsTsAQCounitOf {C : Type} [Leanify.Types.SmallCategory C] [MonoidalCategory C] (S : JFClsTsAQInputOf C) : letI := S.h; (S.A ⊗ (ihom S.A).obj S.X) ⟶ S.X := letI := S.h; (Closed.adj (X := S.A)).counit.app S.X
open Classical in
noncomputable abbrev JFClsTsAQEvaluationOf {C : Type} [Leanify.Types.SmallCategory C] [MonoidalCategory C] (S : JFClsTsAQInputOf C) : letI := S.h; (S.A ⊗ (ihom S.A).obj S.X) ⟶ S.X := letI := S.h; (ihom.ev S.A).app S.X
end ClosedTensorAdjunctions
section StrongMonoidalUnitMaps
open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.MonoidalCategory
structure JFSMnUnQData (C : Type) [Leanify.Types.SmallCategory C] [MonoidalCategory C] where
  D : JFCatSmallOf
  [m : MonoidalCategory D]
  F : D ⥤ C
  h : F.Monoidal
abbrev JFSMnUnQInputOf (C : Type) [Leanify.Types.SmallCategory C] [MonoidalCategory C] := JFSMnUnQData C
open Classical in
noncomputable abbrev JFSMnUnQForwardOf {C : Type} [Leanify.Types.SmallCategory C] [MonoidalCategory C] (S : JFSMnUnQInputOf C) : (𝟙_ C) ⟶ (let _ := S.m; S.F.obj (𝟙_ S.D)) := let _ := S.m; let _ := S.h; (Functor.Monoidal.εIso S.F).hom
open Classical in
noncomputable abbrev JFSMnUnQBackwardOf {C : Type} [Leanify.Types.SmallCategory C] [MonoidalCategory C] (S : JFSMnUnQInputOf C) : (let _ := S.m; S.F.obj (𝟙_ S.D)) ⟶ (𝟙_ C) := let _ := S.m; let _ := S.h; (Functor.Monoidal.εIso S.F).inv
end StrongMonoidalUnitMaps
section EnrichedIdentityElements
open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.MonoidalCategory
structure JFEnIdElQData (C : Type) [Leanify.Types.SmallCategory C] [MonoidalCategory C] where
  D : JFCatSmallOf
  h : EnrichedOrdinaryCategory C D
  X : D
abbrev JFEnIdElQInputOf (C : Type) [Leanify.Types.SmallCategory C] [MonoidalCategory C] := JFEnIdElQData C
open Classical in
noncomputable abbrev JFEnIdElQImageOf {C : Type} [Leanify.Types.SmallCategory C] [MonoidalCategory C] (S : JFEnIdElQInputOf C) : letI := S.h; (𝟙_ C) ⟶ (S.X ⟶[C] S.X) := letI := S.h; EnrichedOrdinaryCategory.homEquiv (V := C) (𝟙 S.X)
open Classical in
noncomputable abbrev JFEnIdElQIdentityOf {C : Type} [Leanify.Types.SmallCategory C] [MonoidalCategory C] (S : JFEnIdElQInputOf C) : letI := S.h; (𝟙_ C) ⟶ (S.X ⟶[C] S.X) := letI := S.h; eId C S.X
end EnrichedIdentityElements
section LocalArrowFactorizations
open CategoryTheory CategoryTheory.Limits Opposite
structure JFLcArFcQLocalData (C : Type) [Leanify.Types.SmallCategory C] where
  P : ObjectProperty C
  X : C
  Y : C
  Z : C
  f : X ⟶ Y
  h : P.isLocal f
  z : P Z
  g : X ⟶ Z
abbrev JFLcArFcQLocalInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFLcArFcQLocalData C
open Classical in
noncomputable abbrev JFLcArFcQLocalFactorOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLcArFcQLocalInputOf C) : S.Y ⟶ S.Z := (ObjectProperty.isLocal.homEquiv S.h S.Z S.z).symm S.g
open Classical in
noncomputable abbrev JFLcArFcQLocalCompositeOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLcArFcQLocalInputOf C) : S.X ⟶ S.Z := S.f ≫ (ObjectProperty.isLocal.homEquiv S.h S.Z S.z).symm S.g
open Classical in
noncomputable abbrev JFLcArFcQLocalArrowOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLcArFcQLocalInputOf C) : S.X ⟶ S.Z := S.g
structure JFLcArFcQColocalData (C : Type) [Leanify.Types.SmallCategory C] where
  P : ObjectProperty C
  X : C
  Y : C
  Z : C
  f : X ⟶ Y
  h : P.isColocal f
  z : P Z
  g : Z ⟶ Y
abbrev JFLcArFcQColocalInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFLcArFcQColocalData C
open Classical in
noncomputable abbrev JFLcArFcQColocalFactorOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLcArFcQColocalInputOf C) : S.Z ⟶ S.X := (ObjectProperty.isColocal.homEquiv S.h S.Z S.z).symm S.g
open Classical in
noncomputable abbrev JFLcArFcQColocalCompositeOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLcArFcQColocalInputOf C) : S.Z ⟶ S.Y := (ObjectProperty.isColocal.homEquiv S.h S.Z S.z).symm S.g ≫ S.f
open Classical in
noncomputable abbrev JFLcArFcQColocalArrowOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLcArFcQColocalInputOf C) : S.Z ⟶ S.Y := S.g
end LocalArrowFactorizations
section YonedaExtensionTransposes
open CategoryTheory CategoryTheory.Limits Opposite
structure JFYoXtTpQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : JFCatSmallOf
  A : D ⥤ C
  t : (uliftYoneda.{0}).HasPointwiseLeftKanExtension A
  L : (Dᵒᵖ ⥤ Type) ⥤ C
  a : A ⟶ uliftYoneda.{0} ⋙ L
  h : L.IsLeftKanExtension a
  P : Dᵒᵖ ⥤ Type
  X : C
  f : L.obj P ⟶ X
abbrev JFYoXtTpQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFYoXtTpQData C
open Classical in
noncomputable abbrev JFYoXtTpQAdjointOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFYoXtTpQInputOf C) : S.P ⟶ (Presheaf.restrictedULiftYoneda.{0} S.A).obj S.X := letI := S.t; letI := S.h; (Presheaf.uliftYonedaAdjunction.{0} S.L S.a).homEquiv S.P S.X S.f
open Classical in
noncomputable abbrev JFYoXtTpQRestrictedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFYoXtTpQInputOf C) : S.P ⟶ (Presheaf.restrictedULiftYoneda.{0} S.A).obj S.X := letI := S.t; letI := S.h; Presheaf.restrictedULiftYonedaHomEquiv.{0} S.L S.a S.P S.X S.f
end YonedaExtensionTransposes
section InterchangeLegs
open CategoryTheory CategoryTheory.Limits Opposite
structure JFIxLtCQData (C : Type) [Leanify.Types.SmallCategory C] where
  J : JFCatSmallOf
  K : JFCatSmallOf
  F : J ⥤ K ⥤ C
  a : K
  b : J
  l : HasLimitsOfShape J C
  [k : HasColimitsOfShape K C]
  h : PreservesLimitsOfShape J (colim : (K ⥤ C) ⥤ C)
abbrev JFIxLtCQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFIxLtCQData C
open Classical in
noncomputable abbrev JFIxLtCQInterchangeOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFIxLtCQInputOf C) : letI := S.l; letI := S.k; (limit S.F).obj S.a ⟶ (colimit S.F.flip).obj S.b := letI := S.l; letI := S.k; letI := S.h; colimit.ι (limit S.F) S.a ≫ (colimitLimitIso S.F).hom ≫ limit.π (colimit S.F.flip) S.b
open Classical in
noncomputable abbrev JFIxLtCQComponentOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFIxLtCQInputOf C) : letI := S.l; letI := S.k; (limit S.F).obj S.a ⟶ (colimit S.F.flip).obj S.b := letI := S.l; letI := S.k; (limit.π S.F S.b).app S.a ≫ (colimit.ι S.F.flip S.a).app S.b
end InterchangeLegs
section ProjectiveHomotopySteps
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPrjHtSQInitialData (C : Type) [Leanify.Types.SmallCategory C] [Abelian C] where
  Y : C
  Z : C
  P : ProjectiveResolution Y
  Q : ProjectiveResolution Z
  f : P.complex ⟶ Q.complex
  h : f ≫ Q.π = 0
abbrev JFPrjHtSQInitialInputOf (C : Type) [Leanify.Types.SmallCategory C] [Abelian C] := JFPrjHtSQInitialData C
open Classical in
noncomputable abbrev JFPrjHtSQInitialBoundaryOf {C : Type} [Leanify.Types.SmallCategory C] [Abelian C] (S : JFPrjHtSQInitialInputOf C) : S.P.complex.X 1 ⟶ S.Q.complex.X 1 := ProjectiveResolution.liftHomotopyZeroOne S.f S.h ≫ S.Q.complex.d 2 1
open Classical in
noncomputable abbrev JFPrjHtSQInitialDifferenceOf {C : Type} [Leanify.Types.SmallCategory C] [Abelian C] (S : JFPrjHtSQInitialInputOf C) : S.P.complex.X 1 ⟶ S.Q.complex.X 1 := S.f.f 1 - S.P.complex.d 1 0 ≫ ProjectiveResolution.liftHomotopyZeroZero S.f S.h
structure JFPrjHtSQStepData (C : Type) [Leanify.Types.SmallCategory C] [Abelian C] where
  Y : C
  Z : C
  P : ProjectiveResolution Y
  Q : ProjectiveResolution Z
  f : P.complex ⟶ Q.complex
  n : ℕ
  g : P.complex.X n ⟶ Q.complex.X (n + 1)
  k : P.complex.X (n + 1) ⟶ Q.complex.X (n + 2)
  w : f.f (n + 1) = P.complex.d (n + 1) n ≫ g + k ≫ Q.complex.d (n + 2) (n + 1)
abbrev JFPrjHtSQStepInputOf (C : Type) [Leanify.Types.SmallCategory C] [Abelian C] := JFPrjHtSQStepData C
open Classical in
noncomputable abbrev JFPrjHtSQStepBoundaryOf {C : Type} [Leanify.Types.SmallCategory C] [Abelian C] (S : JFPrjHtSQStepInputOf C) : S.P.complex.X (S.n + 2) ⟶ S.Q.complex.X (S.n + 2) := ProjectiveResolution.liftHomotopyZeroSucc S.f S.n S.g S.k S.w ≫ S.Q.complex.d (S.n + 3) (S.n + 2)
open Classical in
noncomputable abbrev JFPrjHtSQStepDifferenceOf {C : Type} [Leanify.Types.SmallCategory C] [Abelian C] (S : JFPrjHtSQStepInputOf C) : S.P.complex.X (S.n + 2) ⟶ S.Q.complex.X (S.n + 2) := S.f.f (S.n + 2) - S.P.complex.d (S.n + 2) (S.n + 1) ≫ S.k
end ProjectiveHomotopySteps
section FinestPresheafTopologies
open CategoryTheory CategoryTheory.Limits Opposite
structure JFFnPsTQData (C : Type) [Leanify.Types.SmallCategory C] where
  P : Set (Cᵒᵖ ⥤ Type)
  J : GrothendieckTopology C
abbrev JFFnPsTQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFFnPsTQData C
open Classical in
noncomputable abbrev JFFnPsTQCompatibleOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFnPsTQInputOf C) : Prop := ∀ P ∈ S.P, Presieve.IsSheaf S.J P
open Classical in
noncomputable abbrev JFFnPsTQBoundedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFnPsTQInputOf C) : Prop := S.J ≤ Sheaf.finestTopology S.P
end FinestPresheafTopologies
section SigmaTransformationComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSmTrCmQData (C : Type) [Leanify.Types.SmallCategory C] where
  I : Type
  D : I → JFCatSmallOf
  F : (Σ i, D i) ⥤ C
  G : (Σ i, D i) ⥤ C
  h : ∀ i, CategoryTheory.Sigma.incl (C := fun i => (D i : Type)) i ⋙ F ⟶ CategoryTheory.Sigma.incl (C := fun i => (D i : Type)) i ⋙ G
  i : I
  X : D i
abbrev JFSmTrCmQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSmTrCmQData C
open Classical in
noncomputable abbrev JFSmTrCmQGlobalOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSmTrCmQInputOf C) : S.F.obj ⟨S.i,S.X⟩ ⟶ S.G.obj ⟨S.i,S.X⟩ := (CategoryTheory.Sigma.natTrans (C := fun i => (S.D i : Type)) (F := S.F) (G := S.G) S.h).app ⟨S.i,S.X⟩
open Classical in
noncomputable abbrev JFSmTrCmQFamilyOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSmTrCmQInputOf C) : S.F.obj ⟨S.i,S.X⟩ ⟶ S.G.obj ⟨S.i,S.X⟩ := (S.h S.i).app S.X
end SigmaTransformationComponents
section PresheafRangeClosures
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPsRgClQData (C : Type) [Leanify.Types.SmallCategory C] where
  J : GrothendieckTopology C
  F : Cᵒᵖ ⥤ Type
  G : Cᵒᵖ ⥤ Type
  f : F ⟶ G
abbrev JFPsRgClQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFPsRgClQData C
open Classical in
noncomputable abbrev JFPsRgClQCompositeOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPsRgClQInputOf C) : S.F ⟶ S.G := Subfunctor.toRangeSheafify S.J S.f ≫ ((Subfunctor.range S.f).sheafify S.J).ι
open Classical in
noncomputable abbrev JFPsRgClQMapOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPsRgClQInputOf C) : S.F ⟶ S.G := S.f
end PresheafRangeClosures
section CurriedTensorators
open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.MonoidalCategory
structure JFCurTsRQData (C : Type) [Leanify.Types.SmallCategory C] [MonoidalCategory C] where
  D : JFCatSmallOf
  [m : MonoidalCategory D]
  F : D ⥤ C
  h : F.Monoidal
  X : D
  Y : D
abbrev JFCurTsRQInputOf (C : Type) [Leanify.Types.SmallCategory C] [MonoidalCategory C] := JFCurTsRQData C
open Classical in
noncomputable abbrev JFCurTsRQCurriedOf {C : Type} [Leanify.Types.SmallCategory C] [MonoidalCategory C] (S : JFCurTsRQInputOf C) : letI := S.m; (S.F.obj S.X ⊗ S.F.obj S.Y) ⟶ S.F.obj (S.X ⊗ S.Y) := letI := S.m; letI := S.h; ((MonoidalCategory.Functor.curriedTensorPreIsoPost S.F).hom.app S.X).app S.Y
open Classical in
noncomputable abbrev JFCurTsRQPairedOf {C : Type} [Leanify.Types.SmallCategory C] [MonoidalCategory C] (S : JFCurTsRQInputOf C) : letI := S.m; (S.F.obj S.X ⊗ S.F.obj S.Y) ⟶ S.F.obj (S.X ⊗ S.Y) := letI := S.m; letI := S.h; (Functor.Monoidal.μNatIso S.F).hom.app (S.X,S.Y)
end CurriedTensorators
section RegularFrobeniusMaps
open CategoryTheory CategoryTheory.Limits Opposite
structure JFRgFrMQData (C : Type) [Leanify.Types.SmallCategory C] where
  h : Regular C
  X : C
  Y : C
  f : X ⟶ Y
  a : Subobject X
  b : Subobject Y
abbrev JFRgFrMQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFRgFrMQData C
open Classical in
noncomputable abbrev JFRgFrMQRegularOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFRgFrMQInputOf C) : Prop := let _ := S.h; IsRegularEpi (Regular.frobeniusMorphism S.f S.a S.b)
end RegularFrobeniusMaps
section DiagonalTensorComparisons
open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.MonoidalCategory
structure JFDgTsCQData (C : Type) [Leanify.Types.SmallCategory C] [MonoidalCategory C] where
  I : JFCatSmallOf
  F : I ⥤ C
  G : I ⥤ C
  i : I
abbrev JFDgTsCQInputOf (C : Type) [Leanify.Types.SmallCategory C] [MonoidalCategory C] := JFDgTsCQData C
open Classical in
noncomputable abbrev JFDgTsCQDiagonalOf {C : Type} [Leanify.Types.SmallCategory C] [MonoidalCategory C] (S : JFDgTsCQInputOf C) : (S.F.obj S.i ⊗ S.G.obj S.i) ⟶ (S.F.obj S.i ⊗ S.G.obj S.i) := ((externalProductCompDiagIso S.I C).hom.app (S.F,S.G)).app S.i
open Classical in
noncomputable abbrev JFDgTsCQIdentityOf {C : Type} [Leanify.Types.SmallCategory C] [MonoidalCategory C] (S : JFDgTsCQInputOf C) : (S.F.obj S.i ⊗ S.G.obj S.i) ⟶ (S.F.obj S.i ⊗ S.G.obj S.i) := 𝟙 (S.F.obj S.i ⊗ S.G.obj S.i)
end DiagonalTensorComparisons
section CofilteredFiberCocones
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCfFbCcQData (C : Type) [Leanify.Types.SmallCategory C] where
  N : JFCatSmallOf
  t : IsCofiltered N
  p : N ⥤ C
  J : GrothendieckTopology C
  h : ∀ ⦃X : C⦄ (R : Sieve X) (_ : R ∈ J X) ⦃U : N⦄ (f : p.obj U ⟶ X),
    ∃ (Y : C) (g : Y ⟶ X) (_ : R g) (V : N) (q : V ⟶ U) (a : p.obj V ⟶ Y),
      a ≫ g = p.map q ≫ f
  P : Cᵒᵖ ⥤ Type
  U : N
abbrev JFCfFbCcQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCfFbCcQData C
open Classical in
noncomputable abbrev JFCfFbCcQLegOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCfFbCcQInputOf C) : letI := S.t; letI := InitiallySmall.mk' (𝟭 S.N); S.P.obj (op (S.p.obj S.U)) ⟶ (GrothendieckTopology.Point.ofIsCofiltered.{0} (J := S.J) S.p S.h).presheafFiber.obj S.P := letI := S.t; letI := InitiallySmall.mk' (𝟭 S.N); (GrothendieckTopology.Point.presheafFiberOfIsCofilteredCocone.{0} (J := S.J) S.p S.h S.P).ι.app (op S.U)
open Classical in
noncomputable abbrev JFCfFbCcQMapOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCfFbCcQInputOf C) : letI := S.t; letI := InitiallySmall.mk' (𝟭 S.N); S.P.obj (op (S.p.obj S.U)) ⟶ (GrothendieckTopology.Point.ofIsCofiltered.{0} (J := S.J) S.p S.h).presheafFiber.obj S.P := letI := S.t; letI := InitiallySmall.mk' (𝟭 S.N); GrothendieckTopology.Point.toPresheafFiberOfIsCofiltered.{0} (J := S.J) S.p S.h S.U S.P
end CofilteredFiberCocones
section SpectralTriangleComponents
open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.ComposableArrows
structure JFSpTriCQData (C : Type) [Leanify.Types.SmallCategory C] [Preadditive C] [HasZeroObject C] [Leanify.Types.PretriangulatedCat C] where
  I : JFCatSmallOf
  X : Triangulated.SpectralObject C I
  Y : Triangulated.SpectralObject C I
  p : X ⟶ Y
  i : I
  j : I
  k : I
  f : i ⟶ j
  g : j ⟶ k
abbrev JFSpTriCQInputOf (C : Type) [Leanify.Types.SmallCategory C] [Preadditive C] [HasZeroObject C] [Leanify.Types.PretriangulatedCat C] := JFSpTriCQData C
open Classical in
noncomputable abbrev JFSpTriCQMiddleOf {C : Type} [Leanify.Types.SmallCategory C] [Preadditive C] [HasZeroObject C] [Leanify.Types.PretriangulatedCat C] (S : JFSpTriCQInputOf C) : S.X.ω₁.obj (mk₁ (S.f ≫ S.g)) ⟶ S.Y.ω₁.obj (mk₁ (S.f ≫ S.g)) := (Triangulated.SpectralObject.triangleMap S.p S.f S.g).hom₂
open Classical in
noncomputable abbrev JFSpTriCQCompositeOf {C : Type} [Leanify.Types.SmallCategory C] [Preadditive C] [HasZeroObject C] [Leanify.Types.PretriangulatedCat C] (S : JFSpTriCQInputOf C) : S.X.ω₁.obj (mk₁ (S.f ≫ S.g)) ⟶ S.Y.ω₁.obj (mk₁ (S.f ≫ S.g)) := S.p.hom.app (mk₁ (S.f ≫ S.g))
end SpectralTriangleComponents
section RingObjectYonedaMaps
open CategoryTheory CategoryTheory.Limits Opposite
structure JFRgYoMQData (C : Type) [Leanify.Types.SmallCategory C] [CartesianMonoidalCategory C] where
  [t : BraidedCategory C]
  R : C
  r : CommRingObj R
  X : C
  Y : C
  f : X ⟶ Y
  x : Y ⟶ R
abbrev JFRgYoMQInputOf (C : Type) [Leanify.Types.SmallCategory C] [CartesianMonoidalCategory C] := JFRgYoMQData C
open Classical in
noncomputable abbrev JFRgYoMQActionOf {C : Type} [Leanify.Types.SmallCategory C] [CartesianMonoidalCategory C] (S : JFRgYoMQInputOf C) : S.X ⟶ S.R := let _ := S.t; let _ := S.r; (yonedaCommRingObj S.R).map S.f.op S.x
open Classical in
noncomputable abbrev JFRgYoMQCompositeOf {C : Type} [Leanify.Types.SmallCategory C] [CartesianMonoidalCategory C] (S : JFRgYoMQInputOf C) : S.X ⟶ S.R := S.f ≫ S.x
end RingObjectYonedaMaps
section InternalModuleMonoids
open CategoryTheory CategoryTheory.Limits Opposite
abbrev JFIntMoAQInternalOf (C : Type) [CommRing C] := CategoryTheory.Mon (ModuleCat.{0} C)
open Classical in
noncomputable abbrev JFIntMoAQAlgebraOf {C : Type} [CommRing C] (S : JFIntMoAQInternalOf C) : JFAlgCatOf C := (ModuleCat.MonModuleEquivalenceAlgebra.functor (R := C)).obj S
open Classical in
noncomputable abbrev JFIntMoAQMonoidOf {C : Type} [CommRing C] (S : JFAlgCatOf C) : JFIntMoAQInternalOf C := (ModuleCat.MonModuleEquivalenceAlgebra.inverse (R := C)).obj S
open Classical in
noncomputable abbrev JFIntMoAQIsoOf {C : Type} [CommRing C] (S : JFAlgCatOf C) (T : JFAlgCatOf C) : Prop := Nonempty (T ≅ S)
end InternalModuleMonoids
section InternalSetMonoids
open CategoryTheory CategoryTheory.Limits Opposite
abbrev JFIntMoSQInternalOf := CategoryTheory.Mon (Type)
open Classical in
noncomputable abbrev JFIntMoSQMonoidOf (S : JFIntMoSQInternalOf) : JFMonCatOf := MonTypeEquivalenceMon.functor.obj S
open Classical in
noncomputable abbrev JFIntMoSQInternalMapOf (S : JFMonCatOf) : JFIntMoSQInternalOf := MonTypeEquivalenceMon.inverse.obj S
open Classical in
noncomputable abbrev JFIntMoSQIsoOf (S : JFMonCatOf) (T : JFMonCatOf) : Prop := Nonempty (T ≅ S)
end InternalSetMonoids
section WhiskeredLimitComparisons
open CategoryTheory CategoryTheory.Limits Opposite
open Classical in
noncomputable abbrev JFWhLmtCQLimitNaturalOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSwFnLQLimitInputOf C) : letI := S.h; (limit S.G).obj S.x ⟶ limit (S.G.flip.obj S.x) := letI := S.h; ((limIsoFlipCompWhiskerLim (J := S.J) (K := S.K) (C := C)).hom.app S.G).app S.x
open Classical in
noncomputable abbrev JFWhLmtCQLimitIndividualOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSwFnLQLimitInputOf C) : letI := S.h; (limit S.G).obj S.x ⟶ limit (S.G.flip.obj S.x) := letI := S.h; (limitIsoFlipCompLim S.G).hom.app S.x
open Classical in
noncomputable abbrev JFWhLmtCQLimitReverseOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSwFnLQLimitInputOf C) : letI := S.h; (limit S.G).obj S.x ⟶ limit (S.G.flip.obj S.x) := letI := S.h; ((limCompFlipIsoWhiskerLim (J := S.J) (K := S.K) (C := C)).hom.app S.G.flip).app S.x
open Classical in
noncomputable abbrev JFWhLmtCQLimitFlippedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSwFnLQLimitInputOf C) : letI := S.h; (limit S.G).obj S.x ⟶ limit (S.G.flip.obj S.x) := letI := S.h; (limitFlipIsoCompLim S.G.flip).hom.app S.x
open Classical in
noncomputable abbrev JFWhLmtCQColimitNaturalOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSwFnLQColimitInputOf C) : letI := S.h; (colimit S.G).obj S.x ⟶ colimit (S.G.flip.obj S.x) := letI := S.h; ((colimIsoFlipCompWhiskerColim (J := S.J) (K := S.K) (C := C)).hom.app S.G).app S.x
open Classical in
noncomputable abbrev JFWhLmtCQColimitIndividualOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSwFnLQColimitInputOf C) : letI := S.h; (colimit S.G).obj S.x ⟶ colimit (S.G.flip.obj S.x) := letI := S.h; (colimitIsoFlipCompColim S.G).hom.app S.x
open Classical in
noncomputable abbrev JFWhLmtCQColimitReverseOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSwFnLQColimitInputOf C) : letI := S.h; (colimit S.G).obj S.x ⟶ colimit (S.G.flip.obj S.x) := letI := S.h; ((colimCompFlipIsoWhiskerColim (J := S.J) (K := S.K) (C := C)).hom.app S.G.flip).app S.x
open Classical in
noncomputable abbrev JFWhLmtCQColimitFlippedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSwFnLQColimitInputOf C) : letI := S.h; (colimit S.G).obj S.x ⟶ colimit (S.G.flip.obj S.x) := letI := S.h; (colimitFlipIsoCompColim S.G.flip).hom.app S.x
end WhiskeredLimitComparisons
section BinaryFunctorComparisons
open CategoryTheory CategoryTheory.Limits Opposite
structure JFBinFnCQProductData (C : Type) [Leanify.Types.SmallCategory C] where
  D : JFCatSmallOf
  F : D ⥤ C
  X : D
  Y : D
  [a : HasBinaryProducts D]
  [b : HasBinaryProducts C]
  h : ∀ Z : D, IsIso (prodComparison F X Z)
abbrev JFBinFnCQProductInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFBinFnCQProductData C
open Classical in
noncomputable abbrev JFBinFnCQProductIsoOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFBinFnCQProductInputOf C) : letI := S.a; letI := S.b; S.F.obj (Limits.prod S.X S.Y) ⟶ Limits.prod (S.F.obj S.X) (S.F.obj S.Y) := letI := S.a; letI := S.b; letI := S.h; (prodComparisonNatIso S.F S.X).hom.app S.Y
open Classical in
noncomputable abbrev JFBinFnCQProductMapOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFBinFnCQProductInputOf C) : letI := S.a; letI := S.b; S.F.obj (Limits.prod S.X S.Y) ⟶ Limits.prod (S.F.obj S.X) (S.F.obj S.Y) := letI := S.a; letI := S.b; (prodComparisonNatTrans S.F S.X).app S.Y
structure JFBinFnCQCoproductData (C : Type) [Leanify.Types.SmallCategory C] where
  D : JFCatSmallOf
  F : D ⥤ C
  X : D
  Y : D
  [a : HasBinaryCoproducts D]
  [b : HasBinaryCoproducts C]
  h : ∀ Z : D, IsIso (coprodComparison F X Z)
abbrev JFBinFnCQCoproductInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFBinFnCQCoproductData C
open Classical in
noncomputable abbrev JFBinFnCQCoproductIsoOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFBinFnCQCoproductInputOf C) : letI := S.a; letI := S.b; Limits.coprod (S.F.obj S.X) (S.F.obj S.Y) ⟶ S.F.obj (Limits.coprod S.X S.Y) := letI := S.a; letI := S.b; letI := S.h; (coprodComparisonNatIso S.F S.X).hom.app S.Y
open Classical in
noncomputable abbrev JFBinFnCQCoproductMapOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFBinFnCQCoproductInputOf C) : letI := S.a; letI := S.b; Limits.coprod (S.F.obj S.X) (S.F.obj S.Y) ⟶ S.F.obj (Limits.coprod S.X S.Y) := letI := S.a; letI := S.b; (coprodComparisonNatTrans S.F S.X).app S.Y
end BinaryFunctorComparisons
section FubiniComparisons
open CategoryTheory CategoryTheory.Limits Opposite
structure JFFubCmpQLimitData (C : Type) [Leanify.Types.SmallCategory C] where
  J : JFCatSmallOf
  K : JFCatSmallOf
  G : J × K ⥤ C
  a : HasLimitsOfShape J C
  b : HasLimitsOfShape K C
abbrev JFFubCmpQLimitInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFFubCmpQLimitData C
open Classical in
noncomputable abbrev JFFubCmpQLimitMapOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFubCmpQLimitInputOf C) : (letI := S.a; letI := S.b; limit (Functor.curry.obj (CategoryTheory.Prod.swap S.K S.J ⋙ S.G) ⋙ lim)) ⟶ (letI := S.a; letI := S.b; limit (Functor.curry.obj S.G ⋙ lim)) := letI := S.a; letI := S.b; (limitCurrySwapCompLimIsoLimitCurryCompLim S.G).hom
structure JFFubCmpQColimitData (C : Type) [Leanify.Types.SmallCategory C] where
  J : JFCatSmallOf
  K : JFCatSmallOf
  G : J × K ⥤ C
  a : HasColimitsOfShape J C
  b : HasColimitsOfShape K C
abbrev JFFubCmpQColimitInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFFubCmpQColimitData C
open Classical in
noncomputable abbrev JFFubCmpQColimitMapOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFubCmpQColimitInputOf C) : (letI := S.a; letI := S.b; colimit (Functor.curry.obj (CategoryTheory.Prod.swap S.K S.J ⋙ S.G) ⋙ colim)) ⟶ (letI := S.a; letI := S.b; colimit (Functor.curry.obj S.G ⋙ colim)) := letI := S.a; letI := S.b; (colimitCurrySwapCompColimIsoColimitCurryCompColim S.G).hom
end FubiniComparisons
section DinaturalFunctorMaps
open CategoryTheory CategoryTheory.Limits Opposite
structure JFDinFnMQEndData (C : Type) [Leanify.Types.SmallCategory C] where
  J : JFCatSmallOf
  F : Jᵒᵖ ⥤ J ⥤ C
  G : Jᵒᵖ ⥤ J ⥤ C
  f : F ⟶ G
  h : ∀ H : Jᵒᵖ ⥤ J ⥤ C, HasEnd H
abbrev JFDinFnMQEndInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFDinFnMQEndData C
open Classical in
noncomputable abbrev JFDinFnMQEndFunctorOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFDinFnMQEndInputOf C) : letI := S.h; end_ S.F ⟶ end_ S.G := letI := S.h; (endFunctor (J := S.J) (C := C)).map S.f
open Classical in
noncomputable abbrev JFDinFnMQEndMapOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFDinFnMQEndInputOf C) : letI := S.h; end_ S.F ⟶ end_ S.G := letI := S.h; end_.map S.f
structure JFDinFnMQCoendData (C : Type) [Leanify.Types.SmallCategory C] where
  J : JFCatSmallOf
  F : Jᵒᵖ ⥤ J ⥤ C
  G : Jᵒᵖ ⥤ J ⥤ C
  f : F ⟶ G
  h : ∀ H : Jᵒᵖ ⥤ J ⥤ C, HasCoend H
abbrev JFDinFnMQCoendInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFDinFnMQCoendData C
open Classical in
noncomputable abbrev JFDinFnMQCoendFunctorOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFDinFnMQCoendInputOf C) : letI := S.h; coend S.F ⟶ coend S.G := letI := S.h; (coendFunctor (J := S.J) (C := C)).map S.f
open Classical in
noncomputable abbrev JFDinFnMQCoendMapOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFDinFnMQCoendInputOf C) : letI := S.h; coend S.F ⟶ coend S.G := letI := S.h; coend.map S.f
structure JFDinFnMQChosenEndData (C : Type) [Leanify.Types.SmallCategory C] where
  J : JFCatSmallOf
  F : Jᵒᵖ ⥤ J ⥤ C
  G : Jᵒᵖ ⥤ J ⥤ C
  f : F ⟶ G
  h : ChosenEndsOfShape J C
abbrev JFDinFnMQChosenEndInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFDinFnMQChosenEndData C
open Classical in
noncomputable abbrev JFDinFnMQChosenEndFunctorOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFDinFnMQChosenEndInputOf C) : letI := S.h; chosenEnd S.F ⟶ chosenEnd S.G := letI := S.h; (chosenEndFunctor (J := S.J) (C := C)).map S.f
open Classical in
noncomputable abbrev JFDinFnMQChosenEndMapOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFDinFnMQChosenEndInputOf C) : letI := S.h; chosenEnd S.F ⟶ chosenEnd S.G := letI := S.h; chosenEnd.map S.f
structure JFDinFnMQChosenCoendData (C : Type) [Leanify.Types.SmallCategory C] where
  J : JFCatSmallOf
  F : Jᵒᵖ ⥤ J ⥤ C
  G : Jᵒᵖ ⥤ J ⥤ C
  f : F ⟶ G
  h : ChosenCoendsOfShape J C
abbrev JFDinFnMQChosenCoendInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFDinFnMQChosenCoendData C
open Classical in
noncomputable abbrev JFDinFnMQChosenCoendFunctorOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFDinFnMQChosenCoendInputOf C) : letI := S.h; chosenCoend S.F ⟶ chosenCoend S.G := letI := S.h; (chosenCoendFunctor (J := S.J) (C := C)).map S.f
open Classical in
noncomputable abbrev JFDinFnMQChosenCoendMapOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFDinFnMQChosenCoendInputOf C) : letI := S.h; chosenCoend S.F ⟶ chosenCoend S.G := letI := S.h; chosenCoend.map S.f
end DinaturalFunctorMaps
section NestedFamilyProducts
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNestFPQProductData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Type
  I : A → Type
  X : ∀ i, I i → C
  [a : ∀ i, HasProduct (X i)]
  b : HasProduct (fun i => piObj (X i))
abbrev JFNestFPQProductInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNestFPQProductData C
open Classical in
noncomputable abbrev JFNestFPQProductMapOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNestFPQProductInputOf C) : (letI := S.a; letI := S.b; piObj (fun i => piObj (S.X i))) ⟶ (letI := S.a; letI := S.b; piObj (fun p : Σ i, S.I i => S.X p.1 p.2)) := letI := S.a; letI := S.b; (piPiIso S.I S.X).hom
structure JFNestFPQCoproductData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Type
  I : A → Type
  X : ∀ i, I i → C
  [a : ∀ i, HasCoproduct (X i)]
  b : HasCoproduct (fun i => sigmaObj (X i))
abbrev JFNestFPQCoproductInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNestFPQCoproductData C
open Classical in
noncomputable abbrev JFNestFPQCoproductMapOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNestFPQCoproductInputOf C) : (letI := S.a; letI := S.b; sigmaObj (fun i => sigmaObj (S.X i))) ⟶ (letI := S.a; letI := S.b; sigmaObj (fun p : Σ i, S.I i => S.X p.1 p.2)) := letI := S.a; letI := S.b; (sigmaSigmaIso S.I S.X).hom
end NestedFamilyProducts
section BiproductIndexComplements
open CategoryTheory CategoryTheory.Limits Opposite
structure JFBpIxCtQData (C : Type) [Leanify.Types.SmallCategory C] [HasZeroMorphisms C] where
  I : Type
  X : I → C
  i : I
  a : HasBiproduct X
  b : HasBiproduct (Subtype.restrict (fun j => j ≠ i) X)
abbrev JFBpIxCtQInputOf (C : Type) [Leanify.Types.SmallCategory C] [HasZeroMorphisms C] := JFBpIxCtQData C
open Classical in
noncomputable abbrev JFBpIxCtQKernelOf {C : Type} [Leanify.Types.SmallCategory C] [HasZeroMorphisms C] (S : JFBpIxCtQInputOf C) : (letI := S.a; letI := S.b; kernel (biproduct.π S.X S.i)) ⟶ (letI := S.b; biproduct (Subtype.restrict (fun j => j ≠ S.i) S.X)) := letI := S.a; letI := S.b; (kernelBiproductπIso S.X S.i).hom
open Classical in
noncomputable abbrev JFBpIxCtQCokernelOf {C : Type} [Leanify.Types.SmallCategory C] [HasZeroMorphisms C] (S : JFBpIxCtQInputOf C) : (letI := S.a; letI := S.b; cokernel (biproduct.ι S.X S.i)) ⟶ (letI := S.b; biproduct (Subtype.restrict (fun j => j ≠ S.i) S.X)) := letI := S.a; letI := S.b; (cokernelBiproductιIso S.X S.i).hom
end BiproductIndexComplements
section NestedBiproducts
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNestBpQData (C : Type) [Leanify.Types.SmallCategory C] [HasZeroMorphisms C] where
  A : Type
  I : A → Type
  X : ∀ i, I i → C
  [a : ∀ i, HasBiproduct (X i)]
  b : HasBiproduct (fun i => biproduct (X i))
abbrev JFNestBpQInputOf (C : Type) [Leanify.Types.SmallCategory C] [HasZeroMorphisms C] := JFNestBpQData C
open Classical in
noncomputable abbrev JFNestBpQComparisonOf {C : Type} [Leanify.Types.SmallCategory C] [HasZeroMorphisms C] (S : JFNestBpQInputOf C) : (letI := S.a; letI := S.b; biproduct (fun i => biproduct (S.X i))) ⟶ (letI := S.a; letI := S.b; biproduct (fun p : Σ i, S.I i => S.X p.1 p.2)) := letI := S.a; letI := S.b; (biproductBiproductIso S.I S.X).hom
end NestedBiproducts
section FubiniConeLegs
open CategoryTheory CategoryTheory.Limits Opposite
structure JFFubLgQConeData (C : Type) [Leanify.Types.SmallCategory C] where
  J : JFCatSmallOf
  K : JFCatSmallOf
  G : J × K ⥤ C
  D : DiagramOfCones (Functor.curry.obj G)
  h : ∀ j, IsLimit (D.obj j)
  c : Cone G
  j : J
  k : K
abbrev JFFubLgQConeInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFFubLgQConeData C
open Classical in
noncomputable abbrev JFFubLgQConeCompositeOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFubLgQConeInputOf C) : S.c.pt ⟶ S.G.obj (S.j,S.k) := (coneOfConeCurry S.G (D := S.D) S.h S.c).π.app S.j ≫ (S.D.obj S.j).π.app S.k
open Classical in
noncomputable abbrev JFFubLgQConeLegOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFubLgQConeInputOf C) : S.c.pt ⟶ S.G.obj (S.j,S.k) := S.c.π.app (S.j,S.k)
structure JFFubLgQCoconeData (C : Type) [Leanify.Types.SmallCategory C] where
  J : JFCatSmallOf
  K : JFCatSmallOf
  G : J × K ⥤ C
  D : DiagramOfCocones (Functor.curry.obj G)
  h : ∀ j, IsColimit (D.obj j)
  c : Cocone G
  j : J
  k : K
abbrev JFFubLgQCoconeInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFFubLgQCoconeData C
open Classical in
noncomputable abbrev JFFubLgQCoconeCompositeOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFubLgQCoconeInputOf C) : S.G.obj (S.j,S.k) ⟶ S.c.pt := (S.D.obj S.j).ι.app S.k ≫ (coconeOfCoconeCurry S.G (D := S.D) S.h S.c).ι.app S.j
open Classical in
noncomputable abbrev JFFubLgQCoconeLegOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFubLgQCoconeInputOf C) : S.G.obj (S.j,S.k) ⟶ S.c.pt := S.c.ι.app (S.j,S.k)
end FubiniConeLegs
section GeneralizedElementTransfers
open CategoryTheory CategoryTheory.Limits Opposite
structure JFGnElTfQMulData (C : Type) [Leanify.Types.SmallCategory C] [CartesianMonoidalCategory C] where
  X : C
  M : C
  N : C
  [m : MonObj M]
  [n : MonObj N]
  e : M ≅ N
  h : IsMonHom e.hom
  f : X ⟶ M
abbrev JFGnElTfQMulInputOf (C : Type) [Leanify.Types.SmallCategory C] [CartesianMonoidalCategory C] := JFGnElTfQMulData C
open Classical in
noncomputable abbrev JFGnElTfQMulTransferOf {C : Type} [Leanify.Types.SmallCategory C] [CartesianMonoidalCategory C] (S : JFGnElTfQMulInputOf C) : S.X ⟶ S.N := let _ := S.m; let _ := S.n; let _ := S.h; Hom.mulEquivCongrRight S.e S.X S.f
open Classical in
noncomputable abbrev JFGnElTfQMulPostOf {C : Type} [Leanify.Types.SmallCategory C] [CartesianMonoidalCategory C] (S : JFGnElTfQMulInputOf C) : S.X ⟶ S.N := S.f ≫ S.e.hom
structure JFGnElTfQAddData (C : Type) [Leanify.Types.SmallCategory C] [CartesianMonoidalCategory C] where
  X : C
  M : C
  N : C
  [m : AddMonObj M]
  [n : AddMonObj N]
  e : M ≅ N
  h : IsAddMonHom e.hom
  f : X ⟶ M
abbrev JFGnElTfQAddInputOf (C : Type) [Leanify.Types.SmallCategory C] [CartesianMonoidalCategory C] := JFGnElTfQAddData C
open Classical in
noncomputable abbrev JFGnElTfQAddTransferOf {C : Type} [Leanify.Types.SmallCategory C] [CartesianMonoidalCategory C] (S : JFGnElTfQAddInputOf C) : S.X ⟶ S.N := let _ := S.m; let _ := S.n; let _ := S.h; Hom.addEquivCongrRight S.e S.X S.f
open Classical in
noncomputable abbrev JFGnElTfQAddPostOf {C : Type} [Leanify.Types.SmallCategory C] [CartesianMonoidalCategory C] (S : JFGnElTfQAddInputOf C) : S.X ⟶ S.N := S.f ≫ S.e.hom
end GeneralizedElementTransfers
section ForgetfulConeComparisons
open CategoryTheory CategoryTheory.Limits Opposite
open Classical in
noncomputable abbrev JFFgCnCmQConeCompositeOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSlDLQMarkedConeOf C) : S.2.2.1.pt ⟶ S.2.1.obj S.2.2.2 := S.2.2.1.mapConeToUnder.hom.hom ≫ S.2.2.1.π.app S.2.2.2
open Classical in
noncomputable abbrev JFFgCnCmQConeLegOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSlDLQMarkedConeOf C) : S.2.2.1.pt ⟶ S.2.1.obj S.2.2.2 := (S.2.2.1.toUnder.π.app S.2.2.2).right
open Classical in
noncomputable abbrev JFFgCnCmQCoconeCompositeOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSlDLQMarkedCoconeOf C) : S.2.1.obj S.2.2.2 ⟶ S.2.2.1.pt := S.2.2.1.ι.app S.2.2.2 ≫ S.2.2.1.mapCoconeToOver.inv.hom
open Classical in
noncomputable abbrev JFFgCnCmQCoconeLegOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSlDLQMarkedCoconeOf C) : S.2.1.obj S.2.2.2 ⟶ S.2.2.1.pt := (S.2.2.1.toOver.ι.app S.2.2.2).left
end ForgetfulConeComparisons
section ExternalProductBraiding
open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.MonoidalCategory
structure JFExtPrBQData (C : Type) [Leanify.Types.SmallCategory C] [MonoidalCategory C] where
  I : JFCatSmallOf
  J : JFCatSmallOf
  F : I ⥤ C
  G : J ⥤ C
  i : I
  j : J
  h : BraidedCategory C
abbrev JFExtPrBQInputOf (C : Type) [Leanify.Types.SmallCategory C] [MonoidalCategory C] := JFExtPrBQData C
open Classical in
noncomputable abbrev JFExtPrBQSwapOf {C : Type} [Leanify.Types.SmallCategory C] [MonoidalCategory C] (S : JFExtPrBQInputOf C) : (S.F.obj S.i ⊗ S.G.obj S.j) ⟶ (S.G.obj S.j ⊗ S.F.obj S.i) := letI := S.h; ((externalProductSwap S.I S.J C).hom.app (S.F,S.G)).app (S.j,S.i)
open Classical in
noncomputable abbrev JFExtPrBQFlipOf {C : Type} [Leanify.Types.SmallCategory C] [MonoidalCategory C] (S : JFExtPrBQInputOf C) : (S.F.obj S.i ⊗ S.G.obj S.j) ⟶ (S.G.obj S.j ⊗ S.F.obj S.i) := letI := S.h; ((((externalProductFlip S.I S.J C).hom.app S.F).app S.G).app S.j).app S.i
end ExternalProductBraiding
section TensorFunctorInsertions
open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.MonoidalCategory
structure JFTsFnIQData (C : Type) [Leanify.Types.SmallCategory C] [MonoidalCategory C] where
  D : JFCatSmallOf
  F : D ⥤ C
  X : D
  Y : D
  f : X ⟶ Y
  A : C
abbrev JFTsFnIQInputOf (C : Type) [Leanify.Types.SmallCategory C] [MonoidalCategory C] := JFTsFnIQData C
open Classical in
noncomputable abbrev JFTsFnIQFirstMapOf {C : Type} [Leanify.Types.SmallCategory C] [MonoidalCategory C] (S : JFTsFnIQInputOf C) : (S.F.obj S.X ⊗ S.A) ⟶ (S.F.obj S.Y ⊗ S.A) := ((curriedTensorInsertFunctor₁ S.F).map S.f).app S.A
open Classical in
noncomputable abbrev JFTsFnIQFirstWhiskerOf {C : Type} [Leanify.Types.SmallCategory C] [MonoidalCategory C] (S : JFTsFnIQInputOf C) : (S.F.obj S.X ⊗ S.A) ⟶ (S.F.obj S.Y ⊗ S.A) := S.F.map S.f ▷ S.A
open Classical in
noncomputable abbrev JFTsFnIQSecondMapOf {C : Type} [Leanify.Types.SmallCategory C] [MonoidalCategory C] (S : JFTsFnIQInputOf C) : (S.A ⊗ S.F.obj S.X) ⟶ (S.A ⊗ S.F.obj S.Y) := ((curriedTensorInsertFunctor₂ S.F).obj S.A).map S.f
open Classical in
noncomputable abbrev JFTsFnIQSecondWhiskerOf {C : Type} [Leanify.Types.SmallCategory C] [MonoidalCategory C] (S : JFTsFnIQInputOf C) : (S.A ⊗ S.F.obj S.X) ⟶ (S.A ⊗ S.F.obj S.Y) := S.A ◁ S.F.map S.f
end TensorFunctorInsertions
section FormalCoproductRestrictions
open CategoryTheory CategoryTheory.Limits Opposite
structure JFFmCpRQPresheafData (C : Type) [Leanify.Types.SmallCategory C] where
  D : JFCatSmallOf
  F : Dᵒᵖ ⥤ C
  X : Dᵒᵖ
  h : HasProducts.{0} C
abbrev JFFmCpRQPresheafInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFFmCpRQPresheafData C
open Classical in
noncomputable abbrev JFFmCpRQPresheafMapOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFmCpRQPresheafInputOf C) : (letI := S.h; ((FormalCoproduct.evalOp.{0} S.D C).obj S.F).obj ((FormalCoproduct.incl.{0} S.D).op.obj S.X)) ⟶ S.F.obj S.X := letI := S.h; ((FormalCoproduct.evalOpCompInlIsoId.{0} S.D C).hom.app S.F).app S.X
structure JFFmCpRQCopresheafData (C : Type) [Leanify.Types.SmallCategory C] where
  D : JFCatSmallOf
  F : D ⥤ C
  X : D
  h : HasCoproducts.{0} C
abbrev JFFmCpRQCopresheafInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFFmCpRQCopresheafData C
open Classical in
noncomputable abbrev JFFmCpRQCopresheafMapOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFmCpRQCopresheafInputOf C) : (letI := S.h; ((FormalCoproduct.eval.{0} S.D C).obj S.F).obj ((FormalCoproduct.incl.{0} S.D).obj S.X)) ⟶ S.F.obj S.X := letI := S.h; ((FormalCoproduct.evalCompInclIsoId.{0} S.D C).hom.app S.F).app S.X
end FormalCoproductRestrictions
section ReindexedExternalProducts
open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.MonoidalCategory
structure JFReExtPQData (C : Type) [Leanify.Types.SmallCategory C] [MonoidalCategory C] where
  I : JFCatSmallOf
  J : JFCatSmallOf
  A : JFCatSmallOf
  B : JFCatSmallOf
  F : I ⥤ A
  G : J ⥤ B
  X : A ⥤ C
  Y : B ⥤ C
  i : I
  j : J
abbrev JFReExtPQInputOf (C : Type) [Leanify.Types.SmallCategory C] [MonoidalCategory C] := JFReExtPQData C
open Classical in
noncomputable abbrev JFReExtPQComparisonOf {C : Type} [Leanify.Types.SmallCategory C] [MonoidalCategory C] (S : JFReExtPQInputOf C) : (S.X.obj (S.F.obj S.i) ⊗ S.Y.obj (S.G.obj S.j)) ⟶ (S.X.obj (S.F.obj S.i) ⊗ S.Y.obj (S.G.obj S.j)) := (prodCompExternalProduct S.F S.X S.G S.Y).hom.app (S.i,S.j)
open Classical in
noncomputable abbrev JFReExtPQIdentityOf {C : Type} [Leanify.Types.SmallCategory C] [MonoidalCategory C] (S : JFReExtPQInputOf C) : (S.X.obj (S.F.obj S.i) ⊗ S.Y.obj (S.G.obj S.j)) ⟶ (S.X.obj (S.F.obj S.i) ⊗ S.Y.obj (S.G.obj S.j)) := 𝟙 (S.X.obj (S.F.obj S.i) ⊗ S.Y.obj (S.G.obj S.j))
end ReindexedExternalProducts

section
open MeasureTheory
structure JBVectorDensityOf (X : Type) [m : MeasurableSpace X] where
  μ : VectorMeasure X ℝ
  B : ℝ →L[ℝ] ℝ →L[ℝ] ℝ
  f : X → ℝ
  hf : μ.Integrable f
  n : MeasurableSpace X
  h : n ≤ m
  S : Set X
  hs : MeasurableSet[n] S
structure JBVectorPairOf (X : Type) [MeasurableSpace X] where
  μ : VectorMeasure X ℝ
  ν : VectorMeasure X ℝ
  B : ℝ →L[ℝ] ℝ →L[ℝ] ℝ
structure JBWeightScalarOf (X : Type) [MeasurableSpace X] where
  μ : Measure X
  S : Set X
  hs : MeasurableSet S
  finite : μ S ≠ ⊤
  r : ℝ
variable {X : Type} [MeasurableSpace X]
noncomputable abbrev JBTrimDensityOf (z : JBVectorDensityOf X) : ℝ :=
  (z.μ.withDensity z.f z.B).trim z.h z.S
noncomputable abbrev JBOriginalDensityOf (z : JBVectorDensityOf X) : ℝ :=
  z.μ.withDensity z.f z.B z.S
abbrev JBVectorProductOf (z : JBVectorPairOf X) : Prop :=
  VectorMeasure.HasProd z.μ z.ν z.B
abbrev JBReversedProductOf (z : JBVectorPairOf X) : Prop :=
  VectorMeasure.HasProd z.ν z.μ z.B.flip
noncomputable abbrev JBWeightScalarActionOf (z : JBWeightScalarOf X) : ℝ :=
  weightedSMul z.μ z.S z.r
noncomputable abbrev JBWeightScalarProductOf (z : JBWeightScalarOf X) : ℝ :=
  z.μ.real z.S * z.r
end
section
open MeasureTheory
open scoped ENNReal
structure JBThresholdMeasureOf (X : Type) [MeasurableSpace X] where
  ρ : Measure (X × ℝ)
  r : ℝ
  S : Set X
  h : MeasurableSet S
structure JBJoinedHistoryOf (X : Type) [MeasurableSpace X] where
  a : ℕ
  b : ℕ
  h : a ≤ b
  x : Finset.Iic a → X
  y : Finset.Ioc a b → X
structure JBCurriedArrayOf (X : Type) [MeasurableSpace X] where
  n : ℕ
  k : Fin n → ℕ
  x : (Σ i, Fin (k i)) → X
variable {X : Type} [MeasurableSpace X]
noncomputable abbrev JBThresholdProjectedOf (z : JBThresholdMeasureOf X) : ℝ≥0∞ :=
  z.ρ.IicSnd z.r z.S
noncomputable abbrev JBThresholdRectangleOf (z : JBThresholdMeasureOf X) : ℝ≥0∞ :=
  z.ρ (z.S ×ˢ Set.Iic z.r)
abbrev JBJoinedPrefixOf (z : JBJoinedHistoryOf X) : Prop :=
  Finset.restrict₂ (Finset.Iic_subset_Iic.mpr z.h) (π := fun _ : ℕ => X)
    (IicProdIoc (X := fun _ : ℕ => X) z.a z.b (z.x,z.y)) = z.x
abbrev JBJoinedTailOf (z : JBJoinedHistoryOf X) : Prop :=
  Finset.restrict₂ (Finset.Ioc_subset_Iic_self (a := z.a) (b := z.b)) (π := fun _ : ℕ => X)
    (IicProdIoc (X := fun _ : ℕ => X) z.a z.b (z.x,z.y)) = z.y
abbrev JBCurriedIndexOf (z : JBCurriedArrayOf X) : Prop :=
  ∀ i j, MeasurableEquiv.piCurry (fun i (_ : Fin (z.k i)) => X) z.x i j = z.x ⟨i,j⟩
end
section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
structure JBTightFamilyOf where
  S : Set (Measure ℝ)
structure JBDistributionMappingOf (X : Type) [MeasurableSpace X] where
  μ : Measure X
  [prob : IsProbabilityMeasure μ]
  Y : ℕ → X → ℝ
  Z : X → ℝ
  h : TendstoInDistribution (Ω := fun _ : ℕ => X) Y Filter.atTop Z (fun _ => μ) μ
  f : ContinuousMap ℝ ℝ
structure JBSubgaussianKernelOf (X : Type) [MeasurableSpace X] where
  μ : Measure X
  [prob : IsProbabilityMeasure μ]
  κ : Kernel X X
  [markov : IsMarkovKernel κ]
  f : X → ℝ
  c : ℝ≥0
  h : Kernel.HasSubgaussianMGF f c κ μ
attribute [local instance] JBDistributionMappingOf.prob JBSubgaussianKernelOf.prob JBSubgaussianKernelOf.markov
variable {X : Type} [MeasurableSpace X]
abbrev JBTightFamilyPropOf (z : JBTightFamilyOf) : Prop := IsTightMeasureSet z.S
abbrev JBTightUniformOf (z : JBTightFamilyOf) : Prop :=
  ∀ ε : ℝ≥0∞, 0 < ε → ∃ K : Set ℝ, IsCompact K ∧ ∀ μ ∈ z.S, μ (Kᶜ) ≤ ε
abbrev JBDistributionMappedOf (z : JBDistributionMappingOf X) : Prop :=
  TendstoInDistribution (Ω := fun _ : ℕ => X)
    (fun n => z.f ∘ z.Y n) Filter.atTop (z.f ∘ z.Z) (fun _ => z.μ) z.μ
abbrev JBKernelAllMomentsOf (z : JBSubgaussianKernelOf X) : Prop :=
  ∀ᵐ x ∂z.μ, ∀ t : ℝ, Integrable (fun y => Real.exp (t * z.f y)) (z.κ x)
noncomputable abbrev JBKernelZeroMGFOf (z : JBSubgaussianKernelOf X) : ℝ :=
  mgf z.f (z.κ ∘ₘ z.μ) 0
noncomputable abbrev JBKernelMassOf (z : JBSubgaussianKernelOf X) : ℝ :=
  (z.κ ∘ₘ z.μ).real Set.univ
end
section
open MeasureTheory Filter
open scoped ENNReal _root_.Topology
structure JBPredictableTestOf (X : Type) [m : MeasurableSpace X] where
  F : Filtration ℕ m
  f : ℕ → X → ℝ
structure JBFilteredLimitOf (X : Type) [m : MeasurableSpace X] where
  F : Filtration ℕ m
  f : ℕ → X → ℝ
  μ : Measure X
  g : X → ℝ
  hg : StronglyMeasurable[⨆ i, F i] g
  h : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (g x))
structure JBPathCrossingOf (X : Type) [MeasurableSpace X] where
  f : ℕ → X → ℝ
  a : ℝ
  b : ℝ
  h : a < b
  x : X
variable {X : Type} [MeasurableSpace X]
abbrev JBPredictablePropOf (z : JBPredictableTestOf X) : Prop :=
  IsStronglyPredictable z.F z.f
abbrev JBPredictableStagesOf (z : JBPredictableTestOf X) : Prop :=
  StronglyMeasurable[z.F 0] (z.f 0) ∧ ∀ n, StronglyMeasurable[z.F n] (z.f (n + 1))
abbrev JBFilteredLimitMeasOf (z : JBFilteredLimitOf X) : Prop :=
  StronglyMeasurable[⨆ n, z.F n] (Filtration.limitProcess z.f z.F z.μ)
noncomputable abbrev JBCrossingCountOf (z : JBPathCrossingOf X) : ℝ≥0∞ :=
  upcrossings z.a z.b z.f z.x
noncomputable abbrev JBCrossingSupOf (z : JBPathCrossingOf X) : ℝ≥0∞ :=
  ⨆ n, (upcrossingsBefore z.a z.b z.f n z.x : ℝ≥0∞)
end
section
open MeasureTheory
open scoped ENNReal Pointwise
structure JBInvariantMulOf (X : Type) [MeasurableSpace X] where
  G : Type
  [grp : Group G]
  [act : MulAction G X]
  μ : Measure X
  [inv : SMulInvariantMeasure G X μ]
  g : G
  S : Set X
structure JBInvariantAddOf (X : Type) [MeasurableSpace X] where
  G : Type
  [grp : AddGroup G]
  [act : AddAction G X]
  μ : Measure X
  [inv : VAddInvariantMeasure G X μ]
  g : G
  S : Set X
structure JBHaarDilationOf where
  a : ℝˣ
  S : Set ℝ
  h : MeasurableSet S
attribute [local instance] JBInvariantMulOf.grp JBInvariantMulOf.act JBInvariantMulOf.inv
  JBInvariantAddOf.grp JBInvariantAddOf.act JBInvariantAddOf.inv
variable {X : Type} [MeasurableSpace X]
abbrev JBInvariantMulMemOf (z : JBInvariantMulOf X) : Prop :=
  z.g ∈ MulAction.aestabilizer z.G z.μ z.S
abbrev JBInvariantMulFixedOf (z : JBInvariantMulOf X) : Prop :=
  z.g • z.S =ᵐ[z.μ] z.S
abbrev JBInvariantAddMemOf (z : JBInvariantAddOf X) : Prop :=
  z.g ∈ AddAction.aestabilizer z.G z.μ z.S
abbrev JBInvariantAddFixedOf (z : JBInvariantAddOf X) : Prop :=
  z.g +ᵥ z.S =ᵐ[z.μ] z.S
noncomputable abbrev JBHaarDilationValueOf (z : JBHaarDilationOf) : ℝ≥0∞ :=
  (distribHaarChar ℝ z.a : ℝ≥0∞) * volume z.S
noncomputable abbrev JBHaarDilationMassOf (z : JBHaarDilationOf) : ℝ≥0∞ :=
  volume (z.a • z.S)
end
section
open MeasureTheory
open scoped ENNReal
structure JBVolumeFrameOf where
  n : ℕ
  b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))
  w : AlternatingMap ℝ (EuclideanSpace ℝ (Fin n)) ℝ (Fin n)
structure JBRadialSampleOf where
  n : ℕ
  r : Set.Ioi (0 : ℝ)
abbrev JBVolumeFrameHaarOf (z : JBVolumeFrameOf) : Prop :=
  z.b.toBasis.addHaar (_root_.parallelepiped z.b.toBasis) = 1
abbrev JBVolumeFramePreservingOf (z : JBVolumeFrameOf) : Prop :=
  MeasurePreserving z.b.measurableEquiv volume volume
noncomputable abbrev JBVolumeFrameMassOf (z : JBVolumeFrameOf) : ℝ≥0∞ :=
  let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin z.n)) = z.n) := ⟨by simp⟩
  z.w.measure (_root_.parallelepiped z.b.toBasis)
noncomputable abbrev JBVolumeFrameAbsOf (z : JBVolumeFrameOf) : ℝ≥0∞ :=
  ENNReal.ofReal |z.w z.b.toBasis|
noncomputable abbrev JBRadialMassOf (z : JBRadialSampleOf) : ℝ≥0∞ :=
  Measure.volumeIoiPow z.n (Set.Iio z.r)
noncomputable abbrev JBRadialPowerOf (z : JBRadialSampleOf) : ℝ≥0∞ :=
  ENNReal.ofReal (z.r.val ^ (z.n + 1) / (z.n + 1))
abbrev JBSphericalTotalOf (z : JBRadialSampleOf) : Prop :=
  let E := EuclideanSpace ℝ (Fin z.n)
  (volume : Measure E).toSphere Set.univ =
    (Module.finrank ℝ E : ℝ≥0∞) * volume (Metric.ball (0 : E) 1)
end
section
open MeasureTheory
open scoped ENNReal _root_.Topology
structure JBClosedApproximationOf where
  S : Set ℝ
  h : IsClosed S
  x : ℝ
  hx : x ∈ S
  n : ℕ
structure JBLocalDoublingOf where
  μ : Measure ℝ
  [h : IsUnifLocDoublingMeasure μ]
structure JBFiniteBoxMassOf where
  n : ℕ
  μ : Fin n → OuterMeasure ℝ
  S : Fin n → Set ℝ
structure JBBinomialGraphOf where
  n : ℕ
  p : unitInterval
  G : SimpleGraph (Fin n)
attribute [local instance] JBLocalDoublingOf.h
abbrev JBClosedApproximationOneOf (z : JBClosedApproximationOf) : Prop :=
  z.h.apprSeq z.n z.x = 1
abbrev JBUniformDoublingBoundOf (z : JBLocalDoublingOf) : Prop :=
  ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x, z.μ (Metric.closedBall x (2 * ε)) ≤
    IsUnifLocDoublingMeasure.doublingConstant z.μ * z.μ (Metric.closedBall x ε)
abbrev JBFiniteBoxBoundOf (z : JBFiniteBoxMassOf) : Prop :=
  OuterMeasure.pi (α := fun _ : Fin z.n => ℝ) z.μ (Set.pi Set.univ z.S) ≤ ∏ i, z.μ i (z.S i)
noncomputable abbrev JBBinomialGraphMassOf (z : JBBinomialGraphOf) : ℝ≥0∞ :=
  SimpleGraph.binomialRandom (Fin z.n) z.p {z.G}
noncomputable abbrev JBBinomialEdgeWeightOf (z : JBBinomialGraphOf) : ℝ≥0∞ :=
  (unitInterval.toNNReal z.p : ℝ≥0∞) ^ z.G.edgeSet.ncard *
    (unitInterval.toNNReal (unitInterval.symm z.p) : ℝ≥0∞) ^
      ((Nat.card (Fin z.n)).choose 2 - z.G.edgeSet.ncard)
end
section
structure JBMetricStageOf where
  X : ℕ → Type
  [m : ∀ i, MetricSpace (X i)]
  f : ∀ i, X i → X (i + 1)
  iso : ∀ i, Isometry (f i)
  n : ℕ
  x : X n
  y : X n
noncomputable abbrev JBMetricStageSumOf (z : JBMetricStageOf) : ℝ :=
  let _ := z.m
  Metric.Sigma.dist (⟨z.n, z.x⟩ : Σ n, z.X n) ⟨z.n, z.y⟩
noncomputable abbrev JBMetricStageLimitOf (z : JBMetricStageOf) : ℝ :=
  let _ := z.m
  Metric.inductiveLimitDist z.f ⟨z.n, z.x⟩ ⟨z.n, z.y⟩
noncomputable abbrev JBMetricStageOriginalOf (z : JBMetricStageOf) : ℝ :=
  let _ := z.m
  dist z.x z.y
structure JBSumMappingOf where
  ι : Type
  X : Type
  Y : ι → Type
  [t : TopologicalSpace X]
  [c : ConnectedSpace X]
  [s : ∀ i, TopologicalSpace (Y i)]
  f : ContinuousMap X (Σ i, Y i)
abbrev JBSumMappingLiftOf (z : JBSumMappingOf) : Prop :=
  let _ := z.t
  let _ := z.c
  let _ := z.s
  let e := ContinuousMap.sigmaCodHomeomorph z.X z.Y
  e.symm (e z.f) = z.f
abbrev JBSumMappingProductOf (z : JBSumMappingOf) : Prop :=
  let _ := z.t
  let _ := z.s
  let e : (Σ i, z.Y i) × z.X ≃ₜ Σ i, z.Y i × z.X := Homeomorph.sigmaProdDistrib (Y := z.X)
  ∀ x : z.X, (e (z.f x, x)).2.2 = x
end
section
structure JBHullSampleOf where
  A : Type
  [l : CompleteLattice A]
  T : Set A
  S : Set T
  a : A
abbrev JBHullRelationOf (z : JBHullSampleOf) : Prop :=
  let _ := z.l
  z.a ≤ PrimitiveSpectrum.kernel z.S ↔ z.S ⊆ PrimitiveSpectrum.hull z.T z.a
abbrev JBHullExtensiveOf (z : JBHullSampleOf) : Prop :=
  let _ := z.l
  z.S ⊆ PrimitiveSpectrum.hull z.T (PrimitiveSpectrum.kernel z.S)
structure JBSoberComponentOf where
  X : Type
  [t : TopologicalSpace X]
  [q : QuasiSober X]
  C : irreducibleComponents X
noncomputable abbrev JBSoberRecoverOf (z : JBSoberComponentOf) : JBSoberComponentOf :=
  let _ := z.t
  let _ := z.q
  { z with C := genericPoints.component (genericPoints.ofComponent z.C) }
abbrev JBSoberGenericOf (z : JBSoberComponentOf) : Prop :=
  let _ := z.t
  let _ := z.q
  IsGenericPoint (genericPoints.ofComponent z.C).1 z.C
end
section
open scoped Pointwise
variable {R : Type} [CommRing R]
structure JBAdicModuleOf (R : Type) [CommRing R] where
  I : Ideal R
  M : Type
  [a : AddCommGroup M]
  [m : Module R M]
abbrev JBAdicRingBasisOf (z : JBAdicModuleOf R) : Prop :=
  SubmodulesRingBasis (fun n : ℕ => z.I ^ n • (⊤ : Ideal R))
abbrev JBAdicModuleBasisOf (z : JBAdicModuleOf R) : Prop :=
  let _ := z.I.adicTopology
  let _ := z.a
  let _ := z.m
  SubmodulesBasis (fun n : ℕ => z.I ^ n • (⊤ : Submodule R z.M))
abbrev JBAdicPowerOf (z : JBAdicModuleOf R) : Prop :=
  let _ : WithIdeal R := ⟨z.I⟩
  IsAdic (z.I ^ 2)
noncomputable abbrev JBAdicNilradicalOf (z : JBAdicModuleOf R) : Set R :=
  let _ : WithIdeal R := ⟨z.I⟩
  topologicalNilradical R
noncomputable abbrev JBAdicVanishingOf (z : JBAdicModuleOf R) : Set R :=
  let _ : WithIdeal R := ⟨z.I⟩
  {a : R | IsTopologicallyNilpotent a}
end
section
open Bundle
open scoped Bundle
structure JBMarkedBundleOf where
  B : Type
  F : Type
  E : B → Type
  [tB : TopologicalSpace B]
  [mF : NormedAddCommGroup F]
  [nF : NormedSpace ℝ F]
  [a : ∀ b, AddCommGroup (E b)]
  [m : ∀ b, Module ℝ (E b)]
  [tE : ∀ b, TopologicalSpace (E b)]
  [tT : TopologicalSpace (TotalSpace F E)]
  [fb : FiberBundle F E]
  [vb : VectorBundle ℝ F E]
  b : B
  x : E b
  f : E b →L[ℝ] E b
  n : ℕ
  g : E b [⋀^Fin n]→L[ℝ] E b
noncomputable abbrev JBMarkedBundlePointOf (z : JBMarkedBundleOf) : JBMarkedBundleOf :=
  let _ := z.tB
  let _ := z.mF
  let _ := z.nF
  let _ := z.a
  let _ := z.m
  let _ := z.tE
  let _ := z.tT
  let _ := z.fb
  let _ := z.vb
  let e := FiberBundle.homeomorphAt z.F z.E z.b
  { z with x := e.symm (e z.x) }
noncomputable abbrev JBMarkedBundleVectorOf (z : JBMarkedBundleOf) : JBMarkedBundleOf :=
  let _ := z.tB
  let _ := z.mF
  let _ := z.nF
  let _ := z.a
  let _ := z.m
  let _ := z.tE
  let _ := z.tT
  let _ := z.fb
  let _ := z.vb
  let e := VectorBundle.continuousLinearEquivAt ℝ z.F z.E z.b
  { z with x := e.symm (e z.x) }
abbrev JBMarkedBundleLinearOf (z : JBMarkedBundleOf) : Prop :=
  let _ := z.tB
  let _ := z.mF
  let _ := z.nF
  let _ := z.a
  let _ := z.m
  let _ := z.tE
  let _ := z.tT
  let _ := z.fb
  let _ := z.vb
  let e := VectorBundle.continuousLinearEquivAt ℝ z.F z.E z.b
  ContinuousLinearMap.inCoordinates z.F z.E z.F z.E z.b z.b z.b z.b z.f =
    e.toContinuousLinearMap.comp (z.f.comp e.symm.toContinuousLinearMap)
abbrev JBMarkedBundleAlternatingOf (z : JBMarkedBundleOf) : Prop :=
  let _ := z.tB
  let _ := z.mF
  let _ := z.nF
  let _ := z.a
  let _ := z.m
  let _ := z.tE
  let _ := z.tT
  let _ := z.fb
  let _ := z.vb
  let e := VectorBundle.continuousLinearEquivAt ℝ z.F z.E z.b
  ContinuousAlternatingMap.inCoordinates z.F z.F z.b z.b z.b z.b z.g =
    (e.toContinuousLinearMap.compContinuousAlternatingMap z.g).compContinuousLinearMap
      e.symm.toContinuousLinearMap
end
section
open scoped NNReal
structure JBHyperExpansionOf where
  z : ℂ
  n : ℕ
noncomputable abbrev JBHyperEmptyOf (z : JBHyperExpansionOf) : ℂ :=
  Complex.regularizedHGFun 0 0 z.z
noncomputable abbrev JBHyperExpOf (z : JBHyperExpansionOf) : ℂ :=
  Complex.exp z.z
noncomputable abbrev JBHyperCoeffOf (z : JBHyperExpansionOf) : ℂ :=
  Complex.regularizedHGFunCoeff 0 0 z.n
noncomputable abbrev JBHyperFactorOf (z : JBHyperExpansionOf) : ℂ :=
  1 / (z.n.factorial : ℂ)
structure JBExponentialGrowthOf where
  l : Filter ℂ
  h : Complex.IsExpCmpFilter l
abbrev JBExponentialNormOf (z : JBExponentialGrowthOf) : Prop :=
  Filter.Tendsto (fun w : ℂ => ‖w‖) z.l Filter.atTop
structure JBMeanBoundsOf where
  x : ℝ≥0
  y : ℝ≥0
  n : ℕ
  m : ℕ
abbrev JBMeanBoundsOrderedOf (z : JBMeanBoundsOf) : Prop :=
  (NNReal.agmSequences z.x z.y z.n).1 ≤ (NNReal.agmSequences z.x z.y z.m).2
structure JBAngleDirectionOf where
  x : Real.Angle
abbrev JBAngleDirectionOddOf (z : JBAngleDirectionOf) : Prop :=
  (-z.x).sign = -z.x.sign
end
section
structure JBDirectionalPathOf (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  v : E
  hn : v ≠ 0
  x : E
  y : E
  z : E
  c : ℝ
  hc : 0 < c
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
noncomputable abbrev JBDirectionalPathSpanOf (p : JBDirectionalPathOf E) : ℝ :=
  signedDist p.v p.x p.z
noncomputable abbrev JBDirectionalPathSumOf (p : JBDirectionalPathOf E) : ℝ :=
  signedDist p.v p.x p.y + signedDist p.v p.y p.z
abbrev JBDirectionalPathFilterOf (p : JBDirectionalPathOf E) : Prop :=
  AffineSpace.asymptoticNhds ℝ E (p.c • p.v) = AffineSpace.asymptoticNhds ℝ E p.v
structure JBIntervalBlendOf where
  a : ℝ
  b : ℝ
  x : Set.Icc a b
  y : Set.Icc a b
  t : unitInterval
  d : ℝ
  hd : 0 < d
abbrev JBIntervalBlendSymmOf (p : JBIntervalBlendOf) : Prop :=
  Set.Icc.convexComb p.x p.y (unitInterval.symm p.t) = Set.Icc.convexComb p.y p.x p.t
abbrev JBIntervalBlendInsideOf (p : JBIntervalBlendOf) : Prop :=
  thickenedIndicator p.hd (Set.Icc p.a p.b) (Set.Icc.convexComb p.x p.y p.t).val = 1
end
section
open scoped NNReal
structure JBUnitVariationOf where
  R : Type
  [r : NormedRing R]
  [nt : Nontrivial R]
  [g : HasSummableGeomSeries R]
  x : Rˣ
  t : R
  h : ‖t‖ < ‖(↑x⁻¹ : R)‖⁻¹
  s : ‖t‖ < 1
abbrev JBUnitVariationDiffOf (p : JBUnitVariationOf) : Prop :=
  let _ := p.r
  let _ := p.g
  (Units.oneSub p.t p.s).val = 1 - p.t
abbrev JBUnitVariationSumOf (p : JBUnitVariationOf) : Prop :=
  let _ := p.r
  let _ := p.g
  p.x.add p.t p.h = p.x.ofNearby (p.x.val + p.t) (by simpa using p.h)
structure JBSphereValuationOf where
  z : Metric.sphere (0 : ℂ) 1
  w : AbsoluteValue ℂ ℝ
  r : ℝ
noncomputable abbrev JBSphereUnitValueOf (p : JBSphereValuationOf) : ℂ :=
  (unitSphereToUnits ℂ p.z).val
noncomputable abbrev JBSphereOriginalValueOf (p : JBSphereValuationOf) : ℂ :=
  p.z.val
abbrev JBSphereConjugateOf (p : JBSphereValuationOf) : Prop :=
  (RCLike.conjAe : ℂ ≃ₐ[ℝ] ℂ) p.z.val = star p.z.val
noncomputable abbrev JBSphereRestrictedOf (p : JBSphereValuationOf) : ℝ :=
  p.w.under ℝ p.r
noncomputable abbrev JBSphereEmbeddedOf (p : JBSphereValuationOf) : ℝ :=
  p.w (algebraMap ℝ ℂ p.r)
structure JBCauchyRootOf (K : Type) [NormedField K] where
  p : Polynomial K
  hp : p ≠ 0
  z : K
  hz : p.IsRoot z
abbrev JBCauchyRootBoundOf {K : Type} [NormedField K] (p : JBCauchyRootOf K) : Prop :=
  ‖p.z‖₊ < p.p.cauchyBound
end
section
open BoxIntegral
structure JBBoxShadowOf where
  n : ℕ
  I : Box (Fin (n + 1))
  J : Box (Fin (n + 1))
  h : I ≤ J
  i : Fin (n + 1)
  j : Fin n
noncomputable abbrev JBShadowLowerOf (p : JBBoxShadowOf) : ℝ :=
  (p.I.face p.i).lower p.j
noncomputable abbrev JBShadowOriginalOf (p : JBBoxShadowOf) : ℝ :=
  p.I.lower (p.i.succAbove p.j)
abbrev JBShadowNestedOf (p : JBBoxShadowOf) : Prop :=
  p.I.face p.i ≤ p.J.face p.i
structure JBBoxCompletionOf where
  n : ℕ
  I : Box (Fin n)
  π : TaggedPrepartition I
  ρ : Prepartition I
  h : ρ.iUnion = ↑I \ π.iUnion
  r : (Fin n → ℝ) → Set.Ioi (0 : ℝ)
  l : IntegrationParams
abbrev JBComplementFineOf (p : JBBoxCompletionOf) : Prop :=
  (p.ρ.toSubordinate p.r).IsSubordinate p.r
abbrev JBComplementFullOf (p : JBBoxCompletionOf) : Prop :=
  (p.π.unionComplToSubordinate p.ρ p.h p.r).IsPartition
abbrev JBComplementFilterOf (p : JBBoxCompletionOf) : Prop :=
  p.l.toFilteriUnion p.I (p.ρ.toSubordinate p.r).toPrepartition = p.l.toFilteriUnion p.I p.ρ
end
section
open scoped TensorProduct
structure JBSecondVariationOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  f : E → ℝ
  x : E
  a : E
  b : E
  s : Set E
  hs : IsOpen s
  hx : x ∈ s
  hf : ContDiffAt ℝ 2 f x
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBSecondVariationPureOf (p : JBSecondVariationOf E) : ℝ :=
  tensorIteratedFDerivTwo ℝ p.f p.x (p.a ⊗ₜ[ℝ] p.b)
noncomputable abbrev JBSecondVariationPairOf (p : JBSecondVariationOf E) : ℝ :=
  iteratedFDeriv ℝ 2 p.f p.x ![p.a, p.b]
abbrev JBSecondVariationWithinOf (p : JBSecondVariationOf E) : Prop :=
  tensorIteratedFDerivWithinTwo ℝ p.f p.s p.x (p.a ⊗ₜ[ℝ] p.b) =
    iteratedFDerivWithin ℝ 2 p.f p.s p.x ![p.a, p.b]
abbrev JBSecondVariationHolderOf (p : JBSecondVariationOf E) : Prop :=
  ContDiffPointwiseHolderAt 1 1 p.f p.x
structure JBInverseAtPointOf where
  f : ℝ → ℝ
  x : ℝ
  d : ℝ ≃L[ℝ] ℝ
  hf : HasStrictFDerivAt f d.toContinuousLinearMap x
noncomputable abbrev JBInverseAtImageOf (p : JBInverseAtPointOf) : ℝ :=
  p.hf.localInverse p.f p.d p.x (p.f p.x)
noncomputable abbrev JBInverseAtSourceOf (p : JBInverseAtPointOf) : ℝ := p.x
structure JBRealFilteredSlopeOf where
  f : ℝ → ℝ
  x : ℝ
  y : ℝ
  L : Filter ℝ
  h : HasDerivAtFilter f y (L ×ˢ pure x)
abbrev JBRealFilteredGradientOf (p : JBRealFilteredSlopeOf) : Prop :=
  HasGradientAtFilter p.f p.y p.x p.L
end
section
structure JBNormedColumnsOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  n : ℕ
  f : (Fin n → ℝ) →L[ℝ] E
  a : AlternatingMap ℝ E ℝ (Fin n)
  C : ℝ
  hc : 0 ≤ C
  bound : ∀ v, ‖a v‖ ≤ C * ∏ i, ‖v i‖
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
abbrev JBNormedColumnsRecoverOf (z : JBNormedColumnsOf E) : Prop :=
  let e := ContinuousLinearEquiv.piRing (𝕜 := ℝ) (E := E) (Fin z.n)
  e.symm (e z.f) = z.f
abbrev JBNormedColumnsAltOf (z : JBNormedColumnsOf E) : Prop :=
  ‖z.a.mkContinuous z.C z.bound‖ ≤ z.C
structure JBControlledOperatorOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  ι : Type
  p : SeminormFamily ℝ E ι
  hp : WithSeminorms p
  f : E →ₗ[ℝ] E
  h : Seminorm.IsBounded p p f
abbrev JBControlledOperatorContOf (z : JBControlledOperatorOf E) : Prop :=
  Continuous z.f
structure JBUnitBasisSampleOf where
  K : Type
  L : Type
  [k : NormedField K]
  [l : Ring L]
  [a : Algebra K L]
  n : ℕ
  b : Module.Basis (Fin (n + 1)) K L
  i : Fin (n + 1)
  h : b i = 1
  x : K
noncomputable abbrev JBUnitBasisImageOf (p : JBUnitBasisSampleOf) : ℝ :=
  let _ := p.k
  let _ := p.l
  let _ := p.a
  p.b.norm (algebraMap p.K p.L p.x)
noncomputable abbrev JBUnitBasisOriginalOf (p : JBUnitBasisSampleOf) : ℝ :=
  let _ := p.k
  ‖p.x‖
end
section
structure JBFunctionRestrictionOf where
  S : Set ℝ
  T : Set ℝ
  e : S ≃ₜ T
  f : ContinuousMap T ℝ
  x : S
abbrev JBFunctionRestrictionSepOf (z : JBFunctionRestrictionOf) : Prop :=
  (polynomialFunctions z.S).SeparatesPoints
noncomputable abbrev JBFunctionRestrictionComplexOf (z : JBFunctionRestrictionOf) : ℂ :=
  z.e.compStarAlgEquiv' ℂ ℂ (ContinuousMap.realToRCLikeStarAlgHom z.T ℂ z.f) z.x
noncomputable abbrev JBFunctionRestrictionRealOf (z : JBFunctionRestrictionOf) : ℂ :=
  z.f (z.e z.x)
structure JBCalculusNormalOf where
  A : Type
  [c : CStarAlgebra A]
  a : A
  [n : IsStarNormal a]
abbrev JBCalculusElementalOf (z : JBCalculusNormalOf) : Prop :=
  let _ := z.c
  z.a ∈ StarAlgebra.elemental ℂ z.a
abbrev JBCalculusIdentityOf (z : JBCalculusNormalOf) : Prop :=
  let _ := z.c
  let _ := z.n
  (continuousFunctionalCalculus z.a ((ContinuousMap.id ℂ).restrict (spectrum ℂ z.a))).val = z.a
structure JBApproximationOrderOf where
  A : Type
  [c : NonUnitalCStarAlgebra A]
  [o : PartialOrder A]
  [r : StarOrderedRing A]
abbrev JBApproximationIncreasingOf (z : JBApproximationOrderOf) : Prop :=
  let _ := z.c
  let _ := z.o
  let _ := z.r
  Filter.IsIncreasingApproximateUnit (CStarAlgebra.approximateUnit z.A)
end
section
open scoped NNReal
structure JBPositiveUnitOf where
  A : Type
  [c : CStarAlgebra A]
  [o : PartialOrder A]
  [s : StarOrderedRing A]
  x : Aˣ
  hx : 0 ≤ x.val
  r : ℝ
  y : A
noncomputable abbrev JBPositiveUnitPowerOf (z : JBPositiveUnitOf) : ℝ :=
  let _ := z.c
  let _ := z.o
  let _ := z.s
  ‖CFC.nnrpow z.x.val (1 : ℝ≥0)‖
noncomputable abbrev JBPositiveUnitNormOf (z : JBPositiveUnitOf) : ℝ :=
  let _ := z.c
  ‖z.x.val‖
abbrev JBPositiveUnitConjOf (z : JBPositiveUnitOf) : Prop :=
  let _ := z.c
  let _ := z.o
  let _ := z.s
  CFC.conjSqrt z.x.val z.y = CFC.sqrt z.x.val * z.y * CFC.sqrt z.x.val
abbrev JBPositiveUnitValueOf (z : JBPositiveUnitOf) : Prop :=
  let _ := z.c
  let _ := z.o
  let _ := z.s
  (z.x.cfcRpow z.r z.hx).val = CFC.rpow z.x.val z.r
structure JBSpectralTransferOf where
  A : Type
  [c : CStarAlgebra A]
  e : A ≃⋆ₐ[ℂ] A
  h : ∀ x, IsStarNormal x ↔ IsStarNormal (e x)
  a : A
  ha : IsStarNormal a
  f : ContinuousMap ℂ ℝ
  hs : SpectrumRestricts a f
  hq : QuasispectrumRestricts a f
abbrev JBSpectralTransferIdOf (z : JBSpectralTransferOf) : Prop :=
  let _ := z.c
  let φ := cfcHomTransfer (q := IsStarNormal) z.e z.h z.a z.ha
  z.hs.starAlgHom φ (.restrict (spectrum ℝ z.a) (.id ℝ)) = z.a
abbrev JBSpectralTransferZeroOf (z : JBSpectralTransferOf) : Prop :=
  let _ := z.c
  let φ := cfcₙHomTransfer (q := IsStarNormal) z.e z.h z.a z.ha
  z.hq.nonUnitalStarAlgHom φ (.id _) = z.a
end
section VertexGroupTransport
open CategoryTheory CategoryTheory.Limits Opposite
structure JFVgTrsQData (C : Type) [Leanify.Types.SmallGroupoid C] where
  X : C
  Y : C
  f : X ⟶ Y
  g : X ⟶ X
abbrev JFVgTrsQInputOf (C : Type) [Leanify.Types.SmallGroupoid C] := JFVgTrsQData C
open Classical in
noncomputable abbrev JFVgTrsQTransportOf {C : Type} [Leanify.Types.SmallGroupoid C] (S : JFVgTrsQInputOf C) : S.Y ⟶ S.Y := Groupoid.vertexGroupIsomOfMap S.f S.g
open Classical in
noncomputable abbrev JFVgTrsQConjugateOf {C : Type} [Leanify.Types.SmallGroupoid C] (S : JFVgTrsQInputOf C) : S.Y ⟶ S.Y := Groupoid.invEquiv S.f ≫ S.g ≫ S.f
end VertexGroupTransport
section MonadicAdjointValues
open CategoryTheory CategoryTheory.Limits Opposite
open Classical in
noncomputable abbrev JFMnAdVQMonadicObjectOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFMAdjTQMonadicInputOf C) : C := S.2.2.1.L.obj S.2.2.2
open Classical in
noncomputable abbrev JFMnAdVQMonadicValueOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFMAdjTQMonadicInputOf C) : C := letI := S.2.2.1; (monadicLeftAdjoint S.2.1).obj S.2.2.2
open Classical in
noncomputable abbrev JFMnAdVQComonadicObjectOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFMAdjTQComonadicInputOf C) : C := S.2.2.1.R.obj S.2.2.2
open Classical in
noncomputable abbrev JFMnAdVQComonadicValueOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFMAdjTQComonadicInputOf C) : C := letI := S.2.2.1; (comonadicRightAdjoint S.2.1).obj S.2.2.2
end MonadicAdjointValues
section PseudoelementRepresentatives
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPsElRpQData (C : Type) [Leanify.Types.SmallCategory C] [Abelian C] where
  X : C
  Y : C
  f : X ⟶ Y
  a : Over X
abbrev JFPsElRpQInputOf (C : Type) [Leanify.Types.SmallCategory C] [Abelian C] := JFPsElRpQData C
open Classical in
noncomputable abbrev JFPsElRpQImageOf {C : Type} [Leanify.Types.SmallCategory C] [Abelian C] (S : JFPsElRpQInputOf C) : S.a.left ⟶ S.Y := (Abelian.app S.f S.a).hom
open Classical in
noncomputable abbrev JFPsElRpQCompositeOf {C : Type} [Leanify.Types.SmallCategory C] [Abelian C] (S : JFPsElRpQInputOf C) : S.a.left ⟶ S.Y := S.a.hom ≫ S.f
end PseudoelementRepresentatives
section FunctorialImageSquares
open CategoryTheory CategoryTheory.Limits Opposite
structure JFFnImSqQData (C : Type) [Leanify.Types.SmallCategory C] where
  [h : HasImages C]
  k : HasImageMaps C
  X : Arrow C
  Y : Arrow C
  f : X ⟶ Y
abbrev JFFnImSqQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFFnImSqQData C
open Classical in
noncomputable abbrev JFFnImSqQActionOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFnImSqQInputOf C) : letI := S.h; Limits.image S.X.hom ⟶ Limits.image S.Y.hom := letI := S.h; letI := S.k; Limits.im.map S.f
open Classical in
noncomputable abbrev JFFnImSqQInducedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFnImSqQInputOf C) : letI := S.h; Limits.image S.X.hom ⟶ Limits.image S.Y.hom := letI := S.h; letI := S.k; Limits.image.map S.f
end FunctorialImageSquares
section FunctorialCoimageSquares
open CategoryTheory CategoryTheory.Limits Opposite
abbrev JFFnCoImQInputOf (C : Type) [Leanify.Types.SmallCategory C] [Abelian C] := Σ X Y : Arrow C, X ⟶ Y
open Classical in
noncomputable abbrev JFFnCoImQTopPathOf {C : Type} [Leanify.Types.SmallCategory C] [Abelian C] (S : JFFnCoImQInputOf C) : Abelian.coimage S.1.hom ⟶ Abelian.image S.2.1.hom := (Abelian.coimageImageComparisonFunctor.map S.2.2).left ≫ Abelian.coimageImageComparison S.2.1.hom
open Classical in
noncomputable abbrev JFFnCoImQBottomPathOf {C : Type} [Leanify.Types.SmallCategory C] [Abelian C] (S : JFFnCoImQInputOf C) : Abelian.coimage S.1.hom ⟶ Abelian.image S.2.1.hom := Abelian.coimageImageComparison S.1.hom ≫ (Abelian.coimageImageComparisonFunctor.map S.2.2).right
end FunctorialCoimageSquares
section SliceIsomorphismArrows
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSlIsoAQData (C : Type) [Leanify.Types.SmallCategory C] where
  B : C
  X : C
  Y : C
  [a : OverClass X B]
  [b : OverClass Y B]
  e : X ≅ Y
  h : HomIsOver e.hom B
abbrev JFSlIsoAQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSlIsoAQData C
open Classical in
noncomputable abbrev JFSlIsoAQLiftedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSlIsoAQInputOf C) : S.X ⟶ S.Y := letI := S.a; letI := S.b; letI := S.h; (S.e.asOver S.B).hom.left
open Classical in
noncomputable abbrev JFSlIsoAQUnderlyingOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSlIsoAQInputOf C) : S.X ⟶ S.Y := S.e.hom
end SliceIsomorphismArrows
section SigmaIsomorphismComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSmIsoCQData (C : Type) [Leanify.Types.SmallCategory C] where
  I : Type
  D : I → JFCatSmallOf
  F : (Σ i, D i) ⥤ C
  G : ∀ i, D i ⥤ C
  h : ∀ i, CategoryTheory.Sigma.incl (C := fun i => (D i : Type)) i ⋙ F ≅ G i
  i : I
  X : D i
abbrev JFSmIsoCQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSmIsoCQData C
open Classical in
noncomputable abbrev JFSmIsoCQAssembledOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSmIsoCQInputOf C) : S.F.obj ⟨S.i,S.X⟩ ⟶ (S.G S.i).obj S.X := (CategoryTheory.Sigma.natIso (C := fun i => (S.D i : Type)) (q₁ := S.F) (q₂ := (CategoryTheory.Sigma.desc (C := fun i => (S.D i : Type)) S.G)) (fun i => S.h i ≪≫ (CategoryTheory.Sigma.inclDesc (C := fun i => (S.D i : Type)) S.G i).symm)).hom.app ⟨S.i,S.X⟩
open Classical in
noncomputable abbrev JFSmIsoCQUniversalOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSmIsoCQInputOf C) : S.F.obj ⟨S.i,S.X⟩ ⟶ (S.G S.i).obj S.X := (CategoryTheory.Sigma.descUniq (C := fun i => (S.D i : Type)) S.G S.F S.h).hom.app ⟨S.i,S.X⟩
end SigmaIsomorphismComponents
section SliceAdjunctionLegs
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSlAdLgQOverData (C : Type) [Leanify.Types.SmallCategory C] where
  D : JFCatSmallOf
  F : D ⥤ C
  G : C ⥤ D
  a : F ⊣ G
  B : C
  X : Over B
abbrev JFSlAdLgQOverInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSlAdLgQOverData C
open Classical in
noncomputable abbrev JFSlAdLgQOverInducedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSlAdLgQOverInputOf C) : S.F.obj (S.G.obj S.X.left) ⟶ S.X.left := ((Over.postAdjunctionRight (Y := S.B) S.a).counit.app S.X).left
open Classical in
noncomputable abbrev JFSlAdLgQOverBaseOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSlAdLgQOverInputOf C) : S.F.obj (S.G.obj S.X.left) ⟶ S.X.left := S.a.counit.app S.X.left
structure JFSlAdLgQUnderData (C : Type) [Leanify.Types.SmallCategory C] where
  D : JFCatSmallOf
  F : C ⥤ D
  G : D ⥤ C
  a : F ⊣ G
  B : C
  X : Under B
abbrev JFSlAdLgQUnderInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSlAdLgQUnderData C
open Classical in
noncomputable abbrev JFSlAdLgQUnderInducedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSlAdLgQUnderInputOf C) : S.X.right ⟶ S.G.obj (S.F.obj S.X.right) := ((Under.postAdjunctionLeft (X := S.B) S.a).unit.app S.X).right
open Classical in
noncomputable abbrev JFSlAdLgQUnderBaseOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSlAdLgQUnderInputOf C) : S.X.right ⟶ S.G.obj (S.F.obj S.X.right) := S.a.unit.app S.X.right
end SliceAdjunctionLegs
section ForgetfulSliceLegs
open CategoryTheory CategoryTheory.Limits Opposite
abbrev JFFgSlLgQOverInputOf (C : Type) [Leanify.Types.SmallCategory C] := Σ X : C, Over X
open Classical in
noncomputable abbrev JFFgSlLgQOverLegOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFgSlLgQOverInputOf C) : S.2.left ⟶ S.1 := (Over.forgetCocone S.1).ι.app S.2
open Classical in
noncomputable abbrev JFFgSlLgQOverArrowOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFgSlLgQOverInputOf C) : S.2.left ⟶ S.1 := S.2.hom
abbrev JFFgSlLgQUnderInputOf (C : Type) [Leanify.Types.SmallCategory C] := Σ X : C, Under X
open Classical in
noncomputable abbrev JFFgSlLgQUnderLegOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFgSlLgQUnderInputOf C) : S.1 ⟶ S.2.right := (Under.forgetCone S.1).π.app S.2
open Classical in
noncomputable abbrev JFFgSlLgQUnderArrowOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFgSlLgQUnderInputOf C) : S.1 ⟶ S.2.right := S.2.hom
end ForgetfulSliceLegs
section InternalCommutativeSetMonoids
open CategoryTheory CategoryTheory.Limits Opposite
abbrev JFIntCmSQInternalOf := CategoryTheory.CommMon (Type)
open Classical in
noncomputable abbrev JFIntCmSQMonoidOf (S : JFIntCmSQInternalOf) : JFCommMonCatOf := CommMonTypeEquivalenceCommMon.functor.obj S
open Classical in
noncomputable abbrev JFIntCmSQInternalMapOf (S : JFCommMonCatOf) : JFIntCmSQInternalOf := CommMonTypeEquivalenceCommMon.inverse.obj S
open Classical in
noncomputable abbrev JFIntCmSQIsoOf (S : JFCommMonCatOf) (T : JFCommMonCatOf) : Prop := Nonempty (T ≅ S)
end InternalCommutativeSetMonoids
section AssociativeRingYonedaMaps
open CategoryTheory CategoryTheory.Limits Opposite
structure JFArYoMQData (C : Type) [Leanify.Types.SmallCategory C] [CartesianMonoidalCategory C] where
  [t : BraidedCategory C]
  R : C
  r : RingObj R
  X : C
  Y : C
  f : X ⟶ Y
  x : Y ⟶ R
abbrev JFArYoMQInputOf (C : Type) [Leanify.Types.SmallCategory C] [CartesianMonoidalCategory C] := JFArYoMQData C
open Classical in
noncomputable abbrev JFArYoMQActionOf {C : Type} [Leanify.Types.SmallCategory C] [CartesianMonoidalCategory C] (S : JFArYoMQInputOf C) : S.X ⟶ S.R := let _ := S.t; let _ := S.r; (yonedaRingObj S.R).map S.f.op S.x
open Classical in
noncomputable abbrev JFArYoMQCompositeOf {C : Type} [Leanify.Types.SmallCategory C] [CartesianMonoidalCategory C] (S : JFArYoMQInputOf C) : S.X ⟶ S.R := S.f ≫ S.x
end AssociativeRingYonedaMaps
section CartesianTensorComposition
open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.MonoidalCategory
structure JFCtTsCoQData (C : Type) [Leanify.Types.SmallCategory C] [CartesianMonoidalCategory C] where
  D : JFCatSmallOf
  [m : CartesianMonoidalCategory D]
  I : JFCatSmallOf
  F : I ⥤ D
  G : I ⥤ D
  H : D ⥤ C
  h : PreservesFiniteProducts H
  i : I
abbrev JFCtTsCoQInputOf (C : Type) [Leanify.Types.SmallCategory C] [CartesianMonoidalCategory C] := JFCtTsCoQData C
open Classical in
noncomputable abbrev JFCtTsCoQComparisonOf {C : Type} [Leanify.Types.SmallCategory C] [CartesianMonoidalCategory C] (S : JFCtTsCoQInputOf C) : letI := S.m; S.H.obj (S.F.obj S.i ⊗ S.G.obj S.i) ⟶ (S.H.obj (S.F.obj S.i) ⊗ S.H.obj (S.G.obj S.i)) := letI := S.m; letI := S.h; (Functor.Monoidal.tensorObjComp S.F S.G S.H).hom.app S.i
open Classical in
noncomputable abbrev JFCtTsCoQObjectOf {C : Type} [Leanify.Types.SmallCategory C] [CartesianMonoidalCategory C] (S : JFCtTsCoQInputOf C) : letI := S.m; S.H.obj (S.F.obj S.i ⊗ S.G.obj S.i) ⟶ (S.H.obj (S.F.obj S.i) ⊗ S.H.obj (S.G.obj S.i)) := letI := S.m; letI := S.h; (CartesianMonoidalCategory.prodComparisonIso S.H (S.F.obj S.i) (S.G.obj S.i)).hom
end CartesianTensorComposition
section SigmaIndexChanges
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSmIxChQData (C : Type) [Leanify.Types.SmallCategory C] where
  I : Type
  J : Type
  K : Type
  g : J → I
  f : K → J
  k : K
  D : I → JFCatSmallOf
  H : (Σ i, D i) ⥤ C
  X : D (g (f k))
abbrev JFSmIxChQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSmIxChQData C
open Classical in
noncomputable abbrev JFSmIxChQCompositeOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSmIxChQInputOf C) : S.H.obj (⟨S.g (S.f S.k), S.X⟩ : Σ i, S.D i) ⟶ S.H.obj (⟨S.g (S.f S.k), S.X⟩ : Σ i, S.D i) := S.H.map ((CategoryTheory.Sigma.mapComp (fun i => (S.D i : Type)) S.f S.g).hom.app ⟨S.k,S.X⟩)
open Classical in
noncomputable abbrev JFSmIxChQInclusionOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSmIxChQInputOf C) : S.H.obj (⟨S.g (S.f S.k), S.X⟩ : Σ i, S.D i) ⟶ S.H.obj (⟨S.g (S.f S.k), S.X⟩ : Σ i, S.D i) := S.H.map ((CategoryTheory.Sigma.inclCompMap (fun i => (S.D i : Type)) S.g (S.f S.k)).hom.app S.X)
open Classical in
noncomputable abbrev JFSmIxChQIdentityOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSmIxChQInputOf C) : S.H.obj (⟨S.g (S.f S.k), S.X⟩ : Σ i, S.D i) ⟶ S.H.obj (⟨S.g (S.f S.k), S.X⟩ : Σ i, S.D i) := S.H.map ((CategoryTheory.Sigma.mapId (I := S.I) (C := (fun i => (S.D i : Type)))).hom.app (⟨S.g (S.f S.k), S.X⟩ : Σ i, S.D i))
end SigmaIndexChanges
section BaseChangeAdjunctionTriangles
open CategoryTheory CategoryTheory.Limits Opposite
structure JFBsAdTrQOverData (C : Type) [Leanify.Types.SmallCategory C] where
  D : JFCatSmallOf
  F : C ⥤ D
  G : D ⥤ C
  a : F ⊣ G
  h : HasPullbacks C
  B : C
  X : Over B
abbrev JFBsAdTrQOverInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFBsAdTrQOverData C
open Classical in
noncomputable abbrev JFBsAdTrQOverTriangleOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFBsAdTrQOverInputOf C) : ((Over.post (X := S.B) S.F).obj S.X) ⟶ ((Over.post (X := S.B) S.F).obj S.X) := letI := S.h; let a := Over.postAdjunctionLeft (X := S.B) S.a; (Over.post (X := S.B) S.F).map (a.unit.app S.X) ≫ a.counit.app ((Over.post (X := S.B) S.F).obj S.X)
open Classical in
noncomputable abbrev JFBsAdTrQOverIdentityOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFBsAdTrQOverInputOf C) : ((Over.post (X := S.B) S.F).obj S.X) ⟶ ((Over.post (X := S.B) S.F).obj S.X) := 𝟙 ((Over.post (X := S.B) S.F).obj S.X)
structure JFBsAdTrQUnderData (C : Type) [Leanify.Types.SmallCategory C] where
  D : JFCatSmallOf
  F : D ⥤ C
  G : C ⥤ D
  a : F ⊣ G
  h : HasPushouts C
  B : C
  X : Under B
abbrev JFBsAdTrQUnderInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFBsAdTrQUnderData C
open Classical in
noncomputable abbrev JFBsAdTrQUnderTriangleOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFBsAdTrQUnderInputOf C) : ((Under.post (X := S.B) S.G).obj S.X) ⟶ ((Under.post (X := S.B) S.G).obj S.X) := letI := S.h; let a := Under.postAdjunctionRight (Y := S.B) S.a; a.unit.app ((Under.post (X := S.B) S.G).obj S.X) ≫ (Under.post (X := S.B) S.G).map (a.counit.app S.X)
open Classical in
noncomputable abbrev JFBsAdTrQUnderIdentityOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFBsAdTrQUnderInputOf C) : ((Under.post (X := S.B) S.G).obj S.X) ⟶ ((Under.post (X := S.B) S.G).obj S.X) := 𝟙 ((Under.post (X := S.B) S.G).obj S.X)
end BaseChangeAdjunctionTriangles
section CartesianPairingEquivalences
open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.MonoidalCategory
structure JFCtPrEqQData (C : Type) [Leanify.Types.SmallCategory C] [CartesianMonoidalCategory C] where
  X : C
  Y : C
  T : C
  f : T ⟶ X
  g : T ⟶ Y
abbrev JFCtPrEqQInputOf (C : Type) [Leanify.Types.SmallCategory C] [CartesianMonoidalCategory C] := JFCtPrEqQData C
open Classical in
noncomputable abbrev JFCtPrEqQPairOf {C : Type} [Leanify.Types.SmallCategory C] [CartesianMonoidalCategory C] (S : JFCtPrEqQInputOf C) : S.T ⟶ (S.X ⊗ S.Y) := CartesianMonoidalCategory.liftEquiv (S.f,S.g)
open Classical in
noncomputable abbrev JFCtPrEqQLiftOf {C : Type} [Leanify.Types.SmallCategory C] [CartesianMonoidalCategory C] (S : JFCtPrEqQInputOf C) : S.T ⟶ (S.X ⊗ S.Y) := CartesianMonoidalCategory.lift S.f S.g
end CartesianPairingEquivalences
section SubobjectFamilyBounds
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSbFmBdQData (C : Type) [Leanify.Types.SmallCategory C] where
  w : WellPowered.{0} C
  a : HasWidePullbacks.{0} C
  b : HasCoproducts.{0} C
  i : HasImages C
  X : C
  A : Set (Subobject X)
  x : Subobject X
abbrev JFSbFmBdQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSbFmBdQData C
open Classical in
noncomputable abbrev JFSbFmBdQMemberOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSbFmBdQInputOf C) : Prop := S.x ∈ S.A
open Classical in
noncomputable abbrev JFSbFmBdQBelowOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSbFmBdQInputOf C) : Prop := letI := S.w; letI := S.b; letI := S.i; S.x ≤ Subobject.sSup.{0} S.A
open Classical in
noncomputable abbrev JFSbFmBdQAboveOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSbFmBdQInputOf C) : Prop := letI := S.w; letI := S.a; Subobject.sInf.{0} S.A ≤ S.x
end SubobjectFamilyBounds
section IteratedSliceComparisons
open CategoryTheory CategoryTheory.Limits Opposite
structure JFItSlCmQData (C : Type) [Leanify.Types.SmallCategory C] where
  B : C
  X : Over B
  Y : Over B
  f : X ⟶ Y
  A : Over X
abbrev JFItSlCmQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFItSlCmQData C
open Classical in
noncomputable abbrev JFItSlCmQForwardOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFItSlCmQInputOf C) : S.A.left.left ⟶ S.A.left.left := ((Over.iteratedSliceForwardIsoPost S.B S.X).hom.app S.A).left
open Classical in
noncomputable abbrev JFItSlCmQNaturalOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFItSlCmQInputOf C) : S.A.left.left ⟶ S.A.left.left := ((Over.iteratedSliceForwardNaturalityIso S.f).hom.app S.A).left
open Classical in
noncomputable abbrev JFItSlCmQEquivalenceOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFItSlCmQInputOf C) : S.A.left.left ⟶ S.A.left.left := ((Over.iteratedSliceEquivOverMapIso S.f).hom.app S.A).left.left
end IteratedSliceComparisons
section WideSubobjectIntersections
open CategoryTheory CategoryTheory.Limits Opposite
structure JFWdSbInQData (C : Type) [Leanify.Types.SmallCategory C] where
  w : WellPowered.{0} C
  a : HasWidePullbacks.{0} C
  X : C
  A : Set (Subobject X)
abbrev JFWdSbInQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFWdSbInQData C
open Classical in
noncomputable abbrev JFWdSbInQIntersectionOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFWdSbInQInputOf C) : letI := S.w; letI := S.a; Subobject.widePullback.{0} S.A ⟶ S.X := letI := S.w; letI := S.a; Subobject.widePullbackι.{0} S.A
open Classical in
noncomputable abbrev JFWdSbInQProjectionOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFWdSbInQInputOf C) : letI := S.w; letI := S.a; Subobject.widePullback.{0} S.A ⟶ S.X := letI := S.w; letI := S.a; limit.π (Subobject.wideCospan.{0} S.A) none
end WideSubobjectIntersections
section RepresentableConeComparisons
open CategoryTheory CategoryTheory.Limits Opposite
structure JFRpCnCmQData (C : Type) [Leanify.Types.SmallCategory C] where
  J : JFCatSmallOf
  F : J ⥤ C
  X : C
abbrev JFRpCnCmQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFRpCnCmQData C
open Classical in
noncomputable abbrev JFRpCnCmQConeNaturalOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFRpCnCmQInputOf C) : limit (S.F ⋙ coyoneda.obj (op S.X)) ⟶ ((Functor.const S.J).obj S.X ⟶ S.F) := ((whiskeringLimYonedaIsoCones S.J C).hom.app S.F).app (op S.X)
open Classical in
noncomputable abbrev JFRpCnCmQConeIndividualOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFRpCnCmQInputOf C) : limit (S.F ⋙ coyoneda.obj (op S.X)) ⟶ ((Functor.const S.J).obj S.X ⟶ S.F) := (limitCompCoyonedaIsoCone S.F S.X).hom
open Classical in
noncomputable abbrev JFRpCnCmQCoconeNaturalOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFRpCnCmQInputOf C) : limit (S.F.op ⋙ yoneda.obj S.X) ⟶ (S.F ⟶ (Functor.const S.J).obj S.X) := ((opHomCompWhiskeringLimYonedaIsoCocones S.J C).hom.app (op S.F)).app S.X
open Classical in
noncomputable abbrev JFRpCnCmQCoconeIndividualOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFRpCnCmQInputOf C) : limit (S.F.op ⋙ yoneda.obj S.X) ⟶ (S.F ⟶ (Functor.const S.J).obj S.X) := (limitCompYonedaIsoCocone S.F S.X).hom
end RepresentableConeComparisons
section FiniteBiproductReindexing
open CategoryTheory CategoryTheory.Limits Opposite
structure JFFnBpRxQData (C : Type) [Leanify.Types.SmallCategory C] [Preadditive C] where
  I : Type
  J : Type
  e : I ≃ J
  X : J → C
  t : Finite I
  a : HasBiproduct X
  b : HasBiproduct (X ∘ e)
abbrev JFFnBpRxQInputOf (C : Type) [Leanify.Types.SmallCategory C] [Preadditive C] := JFFnBpRxQData C
open Classical in
noncomputable abbrev JFFnBpRxQReindexOf {C : Type} [Leanify.Types.SmallCategory C] [Preadditive C] (S : JFFnBpRxQInputOf C) : (let _ := S.b; biproduct (S.X ∘ S.e)) ⟶ (let _ := S.a; biproduct S.X) := let _ := S.t; let _ := S.a; let _ := S.b; (biproduct.reindex S.e S.X).hom
end FiniteBiproductReindexing
section SubobjectRestrictionChains
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSbRsChQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  Y : C
  Z : C
  f : X ⟶ Y
  g : Y ⟶ Z
  A : Subobject Z
abbrev JFSbRsChQInputOf (C : Type) [Leanify.Types.SmallCategory C] [Limits.HasPullbacks C] := JFSbRsChQData C
open Classical in
noncomputable abbrev JFSbRsChQCompositeOf {C : Type} [Leanify.Types.SmallCategory C] [Limits.HasPullbacks C] (S : JFSbRsChQInputOf C) : JFSubPVQResultOf C := ⟨S.X,(Subobject.functor C).map (S.f ≫ S.g).op S.A⟩
open Classical in
noncomputable abbrev JFSbRsChQSuccessiveOf {C : Type} [Leanify.Types.SmallCategory C] [Limits.HasPullbacks C] (S : JFSbRsChQInputOf C) : JFSubPVQResultOf C := ⟨S.X,(Subobject.pullback S.f).obj ((Subobject.pullback S.g).obj S.A)⟩
end SubobjectRestrictionChains
section ClosedArrowNames
open CategoryTheory CategoryTheory.Limits Opposite
structure JFClArNmQData (C : Type) [Leanify.Types.SmallCategory C] [MonoidalCategory C] where
  X : C
  Y : C
  h : Closed X
  f : X ⟶ Y
abbrev JFClArNmQInputOf (C : Type) [Leanify.Types.SmallCategory C] [MonoidalCategory C] := JFClArNmQData C
open Classical in
noncomputable abbrev JFClArNmQNameOf {C : Type} [Leanify.Types.SmallCategory C] [MonoidalCategory C] (S : JFClArNmQInputOf C) : S.X ⟶ S.Y := letI := S.h; MonoidalClosed.uncurry' (MonoidalClosed.curryHomEquiv' S.f)
open Classical in
noncomputable abbrev JFClArNmQOriginalOf {C : Type} [Leanify.Types.SmallCategory C] [MonoidalCategory C] (S : JFClArNmQInputOf C) : S.X ⟶ S.Y := S.f
end ClosedArrowNames
section ClosedFunctorCurrying
open CategoryTheory CategoryTheory.Limits Opposite
open MonoidalCategory
open scoped CategoryTheory.MonoidalClosed
structure JFFnClCyQData (C : Type) [Leanify.Types.SmallCategory C] [MonoidalCategory C] where
  [m : MonoidalClosed C]
  J : JFCatSmallOf
  h : ∀ F G : J ⥤ C, Enriched.FunctorCategory.HasFunctorEnrichedHom C F G
  F : J ⥤ C
  G : J ⥤ C
  H : J ⥤ C
  f : F ⊗ G ⟶ H
abbrev JFFnClCyQInputOf (C : Type) [Leanify.Types.SmallCategory C] [MonoidalCategory C] := JFFnClCyQData C
open Classical in
noncomputable abbrev JFFnClCyQRoundOf {C : Type} [Leanify.Types.SmallCategory C] [MonoidalCategory C] (S : JFFnClCyQInputOf C) : Prop := letI := S.m; letI := S.h; let e := MonoidalClosed.FunctorCategory.homEquiv (F₁ := S.F) (F₂ := S.G) (F₃ := S.H); e.symm (e S.f) = S.f
end ClosedFunctorCurrying
section CartesianSliceComparisons
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCartSlCmpQData (C : Type) [Leanify.Types.SmallCategory C] where
  m : CartesianMonoidalCategory C
  h : ChosenPullbacks C
  X : C
  Y : C
  f : Y ⟶ X
abbrev JFCartSlCmpQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCartSlCmpQData C
open Classical in
noncomputable abbrev JFCartSlCmpQUnitOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCartSlCmpQInputOf C) : Prop := letI := S.m; letI : ChosenPullbacks C := S.h; let e := toOverIsoToOverUnit (C := C); e.hom ≫ e.inv = 𝟙 _
open Classical in
noncomputable abbrev JFCartSlCmpQChangeOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCartSlCmpQInputOf C) : Prop := letI := S.m; letI : ChosenPullbacks C := S.h; let e := toOverPullbackIsoToOver S.f; e.hom ≫ e.inv = 𝟙 _
open Classical in
noncomputable abbrev JFCartSlCmpQIteratedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCartSlCmpQInputOf C) : Prop := letI := S.m; letI : ChosenPullbacks C := S.h; let e := toOverIteratedSliceForwardIsoPullback S.f; e.hom ≫ e.inv = 𝟙 _
end CartesianSliceComparisons
section PostcompositionOnSlices
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSliPoCmpQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  D : JFCatSmallOf
  E : JFCatSmallOf
  F : C ⥤ D
  G : D ⥤ E
abbrev JFSliPoCmpQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSliPoCmpQData C
open Classical in
noncomputable abbrev JFSliPoCmpQOverOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSliPoCmpQInputOf C) : Prop := let e := Over.postComp (X := S.X) S.F S.G; e.hom ≫ e.inv = 𝟙 _
open Classical in
noncomputable abbrev JFSliPoCmpQUnderOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSliPoCmpQInputOf C) : Prop := let e := Under.postComp (X := S.X) S.F S.G; e.hom ≫ e.inv = 𝟙 _
end PostcompositionOnSlices
section SliceCoproductMaps
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSlCpMrQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : C
  X : Over A
  Y : Over A
  Z : Over A
  f : X ⟶ Y
abbrev JFSlCpMrQInputOf (C : Type) [Leanify.Types.SmallCategory C] [Limits.HasBinaryCoproducts C] := JFSlCpMrQData C
open Classical in
noncomputable abbrev JFSlCpMrQBundleOf {C : Type} [Leanify.Types.SmallCategory C] [Limits.HasBinaryCoproducts C] (S : JFSlCpMrQInputOf C) : Limits.coprod S.X.left S.Z.left ⟶ Limits.coprod S.Y.left S.Z.left := ((Over.coprod.map S.f).app S.Z).left
open Classical in
noncomputable abbrev JFSlCpMrQDescOf {C : Type} [Leanify.Types.SmallCategory C] [Limits.HasBinaryCoproducts C] (S : JFSlCpMrQInputOf C) : Limits.coprod S.X.left S.Z.left ⟶ Limits.coprod S.Y.left S.Z.left := Limits.coprod.map S.f.left (𝟙 S.Z.left)
end SliceCoproductMaps
section SliceConeComparisons
open CategoryTheory CategoryTheory.Limits Opposite
open Classical in
noncomputable abbrev JFSlCoCpQRoundOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFOPLConeOf C) : Prop := let e := Over.conePostIso S.2.1 S.2.2.2; e.hom.app S.2.2.1 ≫ e.inv.app S.2.2.1 = 𝟙 _
end SliceConeComparisons

section
open CategoryTheory
open scoped Uniformity SetRel
structure JBEqualizedEndOf (E : Type) [NormedAddCommGroup E] where
  f : NormedAddGroupHom E E
  g : NormedAddGroupHom E E
  k : NormedAddGroupHom E E
  h : f.comp k = g.comp k
  x : E
variable {E : Type} [NormedAddCommGroup E]
abbrev JBEqualizedCompletionOf (z : JBEqualizedEndOf E) : Prop :=
  z.k.completion z.x = (z.k z.x : UniformSpace.Completion E)
noncomputable abbrev JBEqualizedLiftOf (z : JBEqualizedEndOf E) : E :=
  (NormedAddGroupHom.Equalizer.liftEquiv (V₁ := E) (f := z.f) (g := z.g) ⟨z.k, z.h⟩ z.x).val
noncomputable abbrev JBEqualizedValueOf (z : JBEqualizedEndOf E) : E :=
  z.k z.x
structure JBUniformLiftOf where
  X : UniformSpaceCat
  Y : CpltSepUniformSpace
  f : X ⟶ (forget₂ CpltSepUniformSpace UniformSpaceCat).obj Y
  x : UniformSpace.Completion X
  u : SetRel X X
  v : SetRel X X
  hu : u ∈ 𝓤 X
  hv : v ∈ 𝓤 X
abbrev JBUniformLiftExtensionOf (z : JBUniformLiftOf) : Prop :=
  UniformSpaceCat.extensionHom z.f z.x = UniformSpace.Completion.extension z.f z.x
abbrev JBUniformLiftProductOf (z : JBUniformLiftOf) : Prop :=
  entourageProd z.u z.v ∈ 𝓤 (z.X × z.X)
structure JBSeparatedPairOf where
  X : Type
  [t : TopologicalSpace X]
  f : X → X → ℝ
  h : ∀ a b c d, Inseparable a c → Inseparable b d → f a b = f c d
  x : X
  y : X
noncomputable abbrev JBSeparatedPairLiftOf (z : JBSeparatedPairOf) : ℝ :=
  let _ := z.t
  SeparationQuotient.lift₂ z.f z.h (SeparationQuotient.mk z.x) (SeparationQuotient.mk z.y)
noncomputable abbrev JBSeparatedPairValueOf (z : JBSeparatedPairOf) : ℝ := z.f z.x z.y
end
section
structure JBOrthogonalCoordinatesOf (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] where
  ι : Type
  V : ι → ℝ →ₗᵢ[ℝ] E
  h : IsHilbertSum ℝ (fun _ : ι => ℝ) V
  x : E
  f : E →L[ℝ] E
structure JBAdjointRelationTestOf (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  g : Submodule ℝ (E × E)
  x : E × E
structure JBCharacterPairingOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  e : AddChar ℝ Circle
  L : E →ₗ[ℝ] E →ₗ[ℝ] ℝ
  he : Continuous e
  hL : Continuous fun p : E × E => L p.1 p.2
  x : E
  y : E
variable {E : Type} [NormedAddCommGroup E]
noncomputable abbrev JBPairingCharacterOf [NormedSpace ℝ E] (p : JBCharacterPairingOf E) : ℂ :=
  BoundedContinuousFunction.char p.he p.hL p.y p.x
noncomputable abbrev JBPairingValueOf [NormedSpace ℝ E] (p : JBCharacterPairingOf E) : ℂ :=
  p.e (p.L p.x p.y)
variable [InnerProductSpace ℝ E]
abbrev JBAdjointRelationOf (p : JBAdjointRelationTestOf E) : Prop :=
  p.x ∈ p.g.adjoint ↔ ∀ a b, (a, b) ∈ p.g → Inner.inner ℝ b p.x.1 - Inner.inner ℝ a p.x.2 = 0
variable [CompleteSpace E]
abbrev JBOrthogonalRecoverOf (p : JBOrthogonalCoordinatesOf E) : Prop :=
  p.h.linearIsometryEquiv.symm (p.h.linearIsometryEquiv p.x) = p.x
abbrev JBOrthogonalCompactOf (p : JBOrthogonalCoordinatesOf E) : Prop :=
  p.f ∈ (compactOperator (RingHom.id ℝ) E E).topologicalClosure ↔ p.f ∈ compactOperator (RingHom.id ℝ) E E
end
section
open scoped NNReal ENNReal
structure JBPicardBallOf (E : Type) [NormedAddCommGroup E] where
  f : ℝ → E → E
  a : ℝ
  b : ℝ
  t : Set.Icc a b
  x : E
  R : ℝ≥0
  r : ℝ≥0
  L : ℝ≥0
  K : ℝ≥0
  h : IsPicardLindelof f t x R r L K
structure JBSpeedIntervalOf (E : Type) [NormedAddCommGroup E] where
  f : ℝ → E
  a : ℝ
  b : ℝ
  hab : a ≤ b
  v : ℝ≥0
  h : HasConstantSpeedOnWith f (Set.Icc a b) v
variable {E : Type} [NormedAddCommGroup E]
abbrev JBPicardCenterOf (p : JBPicardBallOf E) : Prop :=
  ‖p.f p.t p.x‖ ≤ p.L
abbrev JBPicardTimeOf (p : JBPicardBallOf E) : Prop :=
  ContinuousOn (fun t => p.f t p.x) (Set.Icc p.a p.b)
noncomputable abbrev JBSpeedIntervalVariationOf (p : JBSpeedIntervalOf E) : ℝ≥0∞ :=
  eVariationOn p.f (Set.Icc p.a p.b)
noncomputable abbrev JBSpeedIntervalLengthOf (p : JBSpeedIntervalOf E) : ℝ≥0∞ :=
  ENNReal.ofReal (p.v * (p.b - p.a))
structure JBParabolicActionOf where
  g : Matrix.GeneralLinearGroup (Fin 2) ℝ
  h : g.IsParabolic
  x : OnePoint ℝ
abbrev JBParabolicUniqueOf (p : JBParabolicActionOf) : Prop :=
  p.g • p.x = p.x ↔ p.x = p.g.parabolicFixedPoint
end
section
open CategoryTheory TopologicalSpace
structure JBOpenNestOf (X : Type) [TopologicalSpace X] where
  U : Opens X
  V : Opens X
  W : Opens X
  h : U ⟶ V
  k : V ⟶ W
  K : U.compactsInside
  x : W
structure JBCompactNestOf (X : Type) [TopologicalSpace X] where
  K : Compacts X
  L : Compacts X
  M : Compacts X
  h : K ⟶ L
  k : L ⟶ M
  U : M.openNhds
structure JBEmbeddedPatchOf (X : Type) [TopologicalSpace X] where
  e : OpenPartialHomeomorph X X
  i : X → X
  hi : _root_.Topology.IsOpenEmbedding i
  x : X
  hx : x ∈ e.source
structure JBFiberOrbitOf where
  X : Type
  Y : Type
  G : Type
  [tx : TopologicalSpace X]
  [ty : TopologicalSpace Y]
  [g : Group G]
  [a : MulAction G X]
  f : X → Y
  hf : IsQuotientCoveringMap f G
  y : Y
  d : deck f
variable {X : Type} [TopologicalSpace X]
abbrev JBOpenNestCompOf (z : JBOpenNestOf X) : Prop :=
  Opens.baseChangeCompactsInside (z.h ≫ z.k) z.K =
    Opens.baseChangeCompactsInside z.k (Opens.baseChangeCompactsInside z.h z.K)
abbrev JBOpenNestOverOf (z : JBOpenNestOf X) : Prop :=
  z.x ∈ z.W.overEquivalence.functor.obj (Over.mk (z.h ≫ z.k)) ↔ z.x.val ∈ z.U
abbrev JBCompactNestCompOf (z : JBCompactNestOf X) : Prop :=
  Compacts.baseChangeOpenNhds (z.h ≫ z.k) z.U =
    Compacts.baseChangeOpenNhds z.h (Compacts.baseChangeOpenNhds z.k z.U)
noncomputable abbrev JBEmbeddedLiftOf (z : JBEmbeddedPatchOf X) : X :=
  let _ : Nonempty X := ⟨z.x⟩
  z.e.lift_openEmbedding z.hi (z.i z.x)
noncomputable abbrev JBEmbeddedOriginalOf (z : JBEmbeddedPatchOf X) : X :=
  z.e z.x
abbrev JBFiberFaithfulOf (z : JBFiberOrbitOf) : Prop :=
  let _ := z.tx
  let _ := z.ty
  let _ := z.g
  let _ := z.a
  Function.Injective (z.hf.toPermFiber z.y)
abbrev JBFiberInvariantOf (z : JBFiberOrbitOf) : Prop :=
  let _ := z.tx
  z.f ∘ (z.d : z.X ≃ₜ z.X) = z.f
end
section
open CategoryTheory AlgebraicGeometry
structure JBUpperDiagramOf where
  X : TopCat.{0}
  [p : Preorder X]
  [t : _root_.Topology.IsUpperSet X]
  x : X
  F : X ⥤ Type
abbrev JBUpperPrincipalOf (z : JBUpperDiagramOf) : Prop :=
  let _ := z.p
  let _ := z.t
  z.x ∈ ((Alexandrov.principals z.X).obj z.x).unop
abbrev JBUpperSheafOf (z : JBUpperDiagramOf) : Prop :=
  let _ := z.p
  let _ := z.t
  TopCat.Presheaf.IsSheaf (X := z.X) (Alexandrov.principalsKanExtension z.F)
structure JBFiniteQuotientLawOf where
  P : ProfiniteGrp.{0}
  U : OpenNormalSubgroup P
abbrev JBFiniteQuotientIdOf (z : JBFiniteQuotientLawOf) : Prop :=
  z.P.toFiniteQuotientFunctor.map (𝟙 z.U) = 𝟙 _
structure JBRingedFactorOf where
  X : LocallyRingedSpace.{0}
  Y : LocallyRingedSpace.{0}
  Z : LocallyRingedSpace.{0}
  f : X ⟶ Z
  g : Y ⟶ Z
  [h : LocallyRingedSpace.IsOpenImmersion f]
  hr : Set.range g.base ⊆ Set.range f.base
abbrev JBRingedFactorLawOf (z : JBRingedFactorOf) : Prop :=
  let _ := z.h
  LocallyRingedSpace.IsOpenImmersion.lift z.f z.g z.hr ≫ z.f = z.g
structure JBPresheafFactorOf where
  X : PresheafedSpace.{0} CommRingCat.{0}
  Y : PresheafedSpace.{0} CommRingCat.{0}
  Z : PresheafedSpace.{0} CommRingCat.{0}
  f : X ⟶ Z
  g : Y ⟶ Z
  [h : PresheafedSpace.IsOpenImmersion f]
  hr : Set.range g.base ⊆ Set.range f.base
abbrev JBPresheafFactorLawOf (z : JBPresheafFactorOf) : Prop :=
  let _ := z.h
  PresheafedSpace.IsOpenImmersion.lift z.f z.g z.hr ≫ z.f = z.g
structure JBChangeRingsOf where
  F : CommRingCat.{0} ⥤ CommRingCat.{0}
  G : CommRingCat.{0} ⥤ CommRingCat.{0}
  α : F ⟶ G
  X : PresheafedSpace.{0} CommRingCat.{0}
abbrev JBChangeRingsBaseOf (z : JBChangeRingsOf) : Prop :=
  (z.α.onPresheaf.app z.X).base = 𝟙 z.X.carrier
structure JBRingedFamilyOf where
  ι : Type
  F : Discrete ι ⥤ LocallyRingedSpace.{0}
noncomputable abbrev JBRingedCoproductOf (z : JBRingedFamilyOf) : LocallyRingedSpace.{0} :=
  LocallyRingedSpace.coproduct z.F
noncomputable abbrev JBRingedCofanPointOf (z : JBRingedFamilyOf) : LocallyRingedSpace.{0} :=
  (LocallyRingedSpace.coproductCofan z.F).pt
end
section
open scoped Manifold ContDiff
structure JBImmersionPairOf where
  f : ℝ → ℝ × ℝ
  h : Manifold.IsImmersionOfComplement ℝ 𝓘(ℝ) 𝓘(ℝ, ℝ × ℝ) 1 f
  x : ℝ
abbrev JBImmersionLocalOf (_z : JBImmersionPairOf) : Prop :=
  Manifold.IsLocalSourceTargetProperty (Manifold.ImmersionAtProp ℝ 𝓘(ℝ) 𝓘(ℝ, ℝ × ℝ) ℝ (ℝ × ℝ))
abbrev JBImmersionLiftedOf (z : JBImmersionPairOf) : Prop :=
  Manifold.LiftSourceTargetPropertyAt 𝓘(ℝ) 𝓘(ℝ, ℝ × ℝ) 1 z.f z.x
    (Manifold.ImmersionAtProp ℝ 𝓘(ℝ) 𝓘(ℝ, ℝ × ℝ) ℝ (ℝ × ℝ))
structure JBChartOverlapOf where
  e : OpenPartialHomeomorph ℝ ℝ
  f : OpenPartialHomeomorph ℝ ℝ
  h : OpenPartialHomeomorph.MDifferentiable 𝓘(ℝ) 𝓘(ℝ) e
abbrev JBChartOverlapReverseOf (z : JBChartOverlapOf) : Prop :=
  OpenPartialHomeomorph.MDifferentiable 𝓘(ℝ) 𝓘(ℝ) z.e.symm
abbrev JBChartOverlapInverseOf (z : JBChartOverlapOf) : Prop :=
  (𝓘(ℝ).extendCoordChange z.e z.f).symm = 𝓘(ℝ).extendCoordChange z.f z.e
structure JBChartDerivativeOf where
  f : ℝ → ℝ
  x : ℝ
  s : Set ℝ
  hs : IsOpen s
  hx : x ∈ s
  hf : DifferentiableAt ℝ f x
  n : ℕ
noncomputable abbrev JBChartDerivativeValueOf (z : JBChartDerivativeOf) : ℝ :=
  mvfderivWithin 𝓘(ℝ) z.f z.s z.x 1
noncomputable abbrev JBOrdinaryDerivativeValueOf (z : JBChartDerivativeOf) : ℝ :=
  fderivWithin ℝ z.f z.s z.x 1
abbrev JBChartInverseSmoothOf (z : JBChartDerivativeOf) : Prop :=
  ContMDiffInv₀ 𝓘(ℝ) z.n ℝ
structure JBLocalImageOf where
  f : ℝ → ℝ
  h : IsLocalDiffeomorph 𝓘(ℝ) 𝓘(ℝ) 1 f
abbrev JBLocalImageRangeOf (z : JBLocalImageOf) : Prop :=
  z.h.image.1 = Set.range z.f
end
section
open scoped Manifold ContDiff
structure JBLinearPatchOf where
  φ : ℝ → ℝ ≃L[ℝ] ℝ
  U : Set ℝ
  h : IsOpen U
  a : ContMDiffOn 𝓘(ℝ) 𝓘(ℝ, ℝ →L[ℝ] ℝ) 1 (fun t => (φ t : ℝ →L[ℝ] ℝ)) U
  b : ContMDiffOn 𝓘(ℝ) 𝓘(ℝ, ℝ →L[ℝ] ℝ) 1 (fun t => ((φ t).symm : ℝ →L[ℝ] ℝ)) U
  x : U
  y : ℝ
noncomputable abbrev JBLinearPatchImageOf (z : JBLinearPatchOf) : ℝ :=
  (FiberwiseLinear.openPartialHomeomorph z.φ z.h z.a.continuousOn z.b.continuousOn (z.x.val, z.y)).2
noncomputable abbrev JBLinearPatchPointOf (z : JBLinearPatchOf) : ℝ :=
  z.φ z.x z.y
abbrev JBLinearPatchMemberOf (z : JBLinearPatchOf) : Prop :=
  FiberwiseLinear.openPartialHomeomorph z.φ z.h z.a.continuousOn z.b.continuousOn ∈
    contMDiffFiberwiseLinear ℝ ℝ 𝓘(ℝ) 1
structure JBSmoothStalkOf where
  U : TopologicalSpace.Opens (TopCat.of ℝ)
  x : ℝ
  h : x ∈ U
  f : (smoothSheafCommRing 𝓘(ℝ) 𝓘(ℝ) ℝ ℝ).presheaf.obj (Opposite.op U)
noncomputable abbrev JBSmoothStalkEvalOf (z : JBSmoothStalkOf) : ℝ :=
  smoothSheafCommRing.evalHom 𝓘(ℝ) 𝓘(ℝ) ℝ ℝ z.x
    ((smoothSheafCommRing 𝓘(ℝ) 𝓘(ℝ) ℝ ℝ).presheaf.germ z.U z.x z.h z.f)
noncomputable abbrev JBSmoothSectionEvalOf (z : JBSmoothStalkOf) : ℝ :=
  z.f ⟨z.x, z.h⟩
open _root_.Topology
structure JBCellEndpointsOf (X : Type) [TopologicalSpace X] where
  C : Set X
  [c : CWComplex C]
  e : RelCWComplex.cell C 1
  x : RelCWComplex.cell C 0
  y : RelCWComplex.cell C 0
abbrev JBCellEndsOf {X : Type} [TopologicalSpace X] (z : JBCellEndpointsOf X) : Prop :=
  let _ := z.c
  (CWComplex.OneSkeletonGraph z.C).IsLink z.e z.x z.y ↔
    RelCWComplex.cellFrontier 1 z.e = {RelCWComplex.map 0 z.x ![], RelCWComplex.map 0 z.y ![]}
end
section RebundlingSetArrows
open CategoryTheory CategoryTheory.Limits Opposite
open Classical in
noncomputable abbrev JFSetArRbQRoundOf {X Y : Type} (S : TypeCategoryArrow Y X) : Prop := TypeCat.homEquiv.symm (TypeCat.homEquiv S) = S
end RebundlingSetArrows
section CorepresentableWeightedLimits
open CategoryTheory CategoryTheory.Limits Opposite
abbrev JFCoWtLmQInputOf (C : Type) [Leanify.Types.SmallCategory C] := Σ J : JFCatSmallOf, J × (J ⥤ C)
open Classical in
noncomputable abbrev JFCoWtLmQForwardOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCoWtLmQInputOf C) : Prop := let e := Limits.weightedLimObjCoyonedaObjIso (C := C) S.2.1; e.hom.app S.2.2 ≫ e.inv.app S.2.2 = 𝟙 _
open Classical in
noncomputable abbrev JFCoWtLmQReverseOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCoWtLmQInputOf C) : Prop := let e := Limits.weightedLimObjCoyonedaObjIso (C := C) S.2.1; e.inv.app S.2.2 ≫ e.hom.app S.2.2 = 𝟙 _
end CorepresentableWeightedLimits
section CurriedRightActions
open CategoryTheory CategoryTheory.Limits Opposite
attribute [local instance] CategoryTheory.endofunctorMonoidalCategory
structure JFRiActCuQData (C : Type) [Leanify.Types.SmallCategory C] [MonoidalCategory C] where
  D : JFCatSmallOf
  F : C ⥤ (D ⥤ D)
  m : F.Monoidal
abbrev JFRiActCuQInputOf (C : Type) [Leanify.Types.SmallCategory C] [MonoidalCategory C] := JFRiActCuQData C
open Classical in
noncomputable abbrev JFRiActCuQRoundOf {C : Type} [Leanify.Types.SmallCategory C] [MonoidalCategory C] (S : JFRiActCuQInputOf C) : Prop := letI := S.m; let e := MonoidalCategory.MonoidalRightAction.curriedActionActionOfMonoidalFunctorToEndofunctorIso S.F; e.hom ≫ e.inv = 𝟙 _
end CurriedRightActions
section SectionAdjunctionMaps
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSecAdjMpQData (C : Type) [Leanify.Types.SmallCategory C] where
  [m : CartesianMonoidalCategory C]
  [b : BraidedCategory C]
  I : C
  [c : Closed I]
  h : ChosenPullbacksAlong (curryRightUnitorHom I)
  X : C
  Y : Over I
  f : (toOver I).obj X ⟶ Y
abbrev JFSecAdjMpQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSecAdjMpQData C
open Classical in
noncomputable abbrev JFSecAdjMpQRoundOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSecAdjMpQInputOf C) : Prop := letI := S.m; letI := S.b; letI := S.c; letI := S.h; let e := (Over.toOverSectionsAdj S.I).homEquiv S.X S.Y; e.symm (e S.f) = S.f
end SectionAdjunctionMaps
section PointwiseProductReindexing
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPtPrRxQData (C : Type) [Leanify.Types.SmallCategory C] where
  α : Type
  β : Type
  e : β ≃ α
  I : α → JFCatSmallOf
  F : ∀ i, I i ⥤ C
  a : HasProductsOfShape α C
  b : HasProductsOfShape β C
abbrev JFPtPrRxQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFPtPrRxQData C
open Classical in
noncomputable abbrev JFPtPrRxQRoundOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPtPrRxQInputOf C) : Prop := letI := S.a; letI := S.b; let e := Limits.Pi.equivalenceOfEquivCompPointwiseProduct S.F S.e; e.hom ≫ e.inv = 𝟙 _
end PointwiseProductReindexing
section ReflectionTransposition
open CategoryTheory CategoryTheory.Limits Opposite
structure JFRflTrQReflectiveData (C : Type) [Leanify.Types.SmallCategory C] where
  D : JFCatSmallOf
  i : D ⥤ C
  [h : Reflective i]
  X : C
  Y : D
  f : (Reflective.L (R := i)).obj X ⟶ Y
abbrev JFRflTrQReflectiveInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFRflTrQReflectiveData C
open Classical in
noncomputable abbrev JFRflTrQForwardOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFRflTrQReflectiveInputOf C) : Prop := letI := S.h; let e := (Reflective.adj (R := S.i)).homEquiv S.X S.Y; e.symm (e S.f) = S.f
structure JFRflTrQCoreflectiveData (C : Type) [Leanify.Types.SmallCategory C] where
  D : JFCatSmallOf
  i : D ⥤ C
  [h : Coreflective i]
  X : D
  Y : C
  f : X ⟶ (Coreflective.R (L := i)).obj Y
abbrev JFRflTrQCoreflectiveInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFRflTrQCoreflectiveData C
open Classical in
noncomputable abbrev JFRflTrQBackwardOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFRflTrQCoreflectiveInputOf C) : Prop := letI := S.h; let e := (Coreflective.adj (L := S.i)).homEquiv S.X S.Y; e (e.symm S.f) = S.f
end ReflectionTransposition
section MonadicTransposition
open CategoryTheory CategoryTheory.Limits Opposite
structure JFMncdTrQMonadicRightAdjointData (C : Type) [Leanify.Types.SmallCategory C] where
  D : JFCatSmallOf
  i : D ⥤ C
  [h : MonadicRightAdjoint i]
  X : C
  Y : D
  f : (MonadicRightAdjoint.L (R := i)).obj X ⟶ Y
abbrev JFMncdTrQMonadicRightAdjointInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFMncdTrQMonadicRightAdjointData C
open Classical in
noncomputable abbrev JFMncdTrQForwardOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFMncdTrQMonadicRightAdjointInputOf C) : Prop := letI := S.h; let e := (MonadicRightAdjoint.adj (R := S.i)).homEquiv S.X S.Y; e.symm (e S.f) = S.f
structure JFMncdTrQComonadicLeftAdjointData (C : Type) [Leanify.Types.SmallCategory C] where
  D : JFCatSmallOf
  i : D ⥤ C
  [h : ComonadicLeftAdjoint i]
  X : D
  Y : C
  f : X ⟶ (ComonadicLeftAdjoint.R (L := i)).obj Y
abbrev JFMncdTrQComonadicLeftAdjointInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFMncdTrQComonadicLeftAdjointData C
open Classical in
noncomputable abbrev JFMncdTrQBackwardOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFMncdTrQComonadicLeftAdjointInputOf C) : Prop := letI := S.h; let e := (ComonadicLeftAdjoint.adj (L := S.i)).homEquiv S.X S.Y; e (e.symm S.f) = S.f
end MonadicTransposition
section InterchangeConeMaps
open CategoryTheory CategoryTheory.Limits Opposite
structure JFIntrChCoQData (C : Type) [Leanify.Types.SmallCategory C] where
  J : JFCatSmallOf
  K : JFCatSmallOf
  G : J ⥤ K ⥤ C
  j : J
  a : HasLimitsOfShape J C
  b : HasColimitsOfShape K C
  h : HasLimit G
abbrev JFIntrChCoQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFIntrChCoQData C
open Classical in
noncomputable abbrev JFIntrChCoQCommutesOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFIntrChCoQInputOf C) : Prop := letI := S.a; letI := S.b; letI := S.h; (Limits.colimitLimitToLimitColimitCone S.G).hom ≫ limit.π (S.G ⋙ colim) S.j = colim.map (limit.π S.G S.j)
end InterchangeConeMaps
section FubiniConeFactorizations
open CategoryTheory CategoryTheory.Limits Opposite
structure JFFbCoFacQLiftData (C : Type) [Leanify.Types.SmallCategory C] where
  J : JFCatSmallOf
  K : JFCatSmallOf
  G : J × K ⥤ C
  j : J × K
  [a : HasLimitsOfShape K C]
  h : HasLimit (Functor.curry.obj G ⋙ lim)
  T : Cone G
abbrev JFFbCoFacQLiftInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFFbCoFacQLiftData C
open Classical in
noncomputable abbrev JFFbCoFacQLiftOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFbCoFacQLiftInputOf C) : Prop := letI := S.a; letI := S.h; let t := coneOfHasLimitCurryCompLim S.G; let p := isLimitConeOfHasLimitCurryCompLim S.G; p.lift S.T ≫ t.π.app S.j = S.T.π.app S.j
structure JFFbCoFacQDescData (C : Type) [Leanify.Types.SmallCategory C] where
  J : JFCatSmallOf
  K : JFCatSmallOf
  G : J × K ⥤ C
  j : J × K
  [a : HasColimitsOfShape K C]
  h : HasColimit (Functor.curry.obj G ⋙ colim)
  T : Cocone G
abbrev JFFbCoFacQDescInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFFbCoFacQDescData C
open Classical in
noncomputable abbrev JFFbCoFacQDescOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFbCoFacQDescInputOf C) : Prop := letI := S.a; letI := S.h; let t := coconeOfHasColimitCurryCompColim S.G; let p := isColimitCoconeOfHasColimitCurryCompColim S.G; t.ι.app S.j ≫ p.desc S.T = S.T.ι.app S.j
end FubiniConeFactorizations
section CodiscreteComparisons
open CategoryTheory CategoryTheory.Limits Opposite
abbrev JFCdscCmpQPairOf := Σ X Y : Type, (X → Y) × (X → Y)
open Classical in
noncomputable abbrev JFCdscCmpQBundleOf (S : JFCdscCmpQPairOf) : Prop := Codiscrete.equivFunctorToCodiscrete.symm (Codiscrete.functorOfFun S.2.2.1) = S.2.2.1 ∘ Codiscrete.as
open Classical in
noncomputable abbrev JFCdscCmpQCanonicalOf (S : JFCdscCmpQPairOf) : Prop := let F := Codiscrete.functorOfFun S.2.2.1; let G := Codiscrete.functorOfFun S.2.2.2; (Codiscrete.natIso (F := F) (G := G)).hom = Codiscrete.natTrans
end CodiscreteComparisons
section ConstantDiagramTransposes
open CategoryTheory CategoryTheory.Limits Opposite
open Classical in
noncomputable abbrev JFCtDgTrQConeOf {C : Type} [Leanify.Types.SmallCategory C] [Limits.HasLimits C] (S : JFDGCConeOf C) : Prop := let e := (Limits.constLimAdj (J := S.1) (C := C)).homEquiv S.2.2.pt S.2.1; e.symm (e S.2.2.π) = S.2.2.π
open Classical in
noncomputable abbrev JFCtDgTrQCoconeOf {C : Type} [Leanify.Types.SmallCategory C] [Limits.HasColimits C] (S : JFDGCCoconeOf C) : Prop := let e := (Limits.colimConstAdj (J := S.1) (C := C)).homEquiv S.2.1 S.2.2.pt; e (e.symm S.2.2.ι) = S.2.2.ι
end ConstantDiagramTransposes
section SetDiagramTestLegs
open CategoryTheory CategoryTheory.Limits Opposite
abbrev JFSetDgLegQLiftInputOf (C : Type) [Leanify.Types.SmallCategory C] := Σ F : C ⥤ Type, Cone F × C
open Classical in
noncomputable abbrev JFSetDgLegQLiftOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSetDgLegQLiftInputOf C) : Prop := let t := Limits.Types.limitCone S.1; let p := Limits.Types.limitConeIsLimit S.1; p.lift S.2.1 ≫ t.π.app S.2.2 = S.2.1.π.app S.2.2
abbrev JFSetDgLegQDescInputOf (C : Type) [Leanify.Types.SmallCategory C] := Σ F : C ⥤ Type, Cocone F × C
open Classical in
noncomputable abbrev JFSetDgLegQDescOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSetDgLegQDescInputOf C) : Prop := let t := Limits.Types.TypeMax.colimitCocone S.1; let p := Limits.Types.TypeMax.colimitCoconeIsColimit S.1; t.ι.app S.2.2 ≫ p.desc S.2.1 = S.2.1.ι.app S.2.2
end SetDiagramTestLegs
section YonedaColimitComparisons
open CategoryTheory CategoryTheory.Limits Opposite
abbrev JFYonClCpQCorepOf (C : Type) [Leanify.Types.SmallCategory C] := Σ X : C, Cocone (coyoneda.obj (op X)) × C
open Classical in
noncomputable abbrev JFYonClCpQDescOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFYonClCpQCorepOf C) : Prop := let t := Coyoneda.colimitCocone (op S.1); let p := Coyoneda.colimitCoconeIsColimit (op S.1); t.ι.app S.2.2 ≫ p.desc S.2.1 = S.2.1.ι.app S.2.2
abbrev JFYonClCpQPresheafOf (C : Type) [Leanify.Types.SmallCategory C] := Σ J : JFCatSmallOf, (J ⥤ Cᵒᵖ ⥤ Type) × C
open Classical in
noncomputable abbrev JFYonClCpQRoundOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFYonClCpQPresheafOf C) : Prop := let e := yonedaYonedaColimit S.2.1; e.hom.app (op S.2.2) ≫ e.inv.app (op S.2.2) = 𝟙 _
end YonedaColimitComparisons
section DisjointDiagramMaps
open CategoryTheory CategoryTheory.Limits Opposite
structure JFDjDgMpQData (C : Type) [Leanify.Types.SmallCategory C] where
  I : Type
  D : I → JFCatSmallOf
  F : ∀ i, D i ⥤ C
  X : Σ i, D i
  Y : Σ i, D i
  f : X ⟶ Y
structure JFDjDgMpQTransform (C : Type) [Leanify.Types.SmallCategory C] where
  data : JFDjDgMpQData C
  G : ∀ i, data.D i ⥤ C
  t : ∀ i, data.F i ⟶ G i
abbrev JFDjDgMpQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFDjDgMpQData C
open Classical in
noncomputable abbrev JFDjDgMpQDescOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFDjDgMpQInputOf C) : Prop := (CategoryTheory.Sigma.desc S.F).map S.f = CategoryTheory.Sigma.descMap S.F S.X S.Y S.f
abbrev JFDjDgMpQComparisonOf (C : Type) [Leanify.Types.SmallCategory C] := JFDjDgMpQTransform C
open Classical in
noncomputable abbrev JFDjDgMpQSquareOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFDjDgMpQComparisonOf C) : Prop := let a := CategoryTheory.Sigma.natTrans.sigma S.t; (CategoryTheory.Sigma.Functor.sigma S.data.F).map S.data.f ≫ a.app S.data.Y = a.app S.data.X ≫ (CategoryTheory.Sigma.Functor.sigma S.G).map S.data.f
end DisjointDiagramMaps

section
structure JBMulTopPairOf where
  G : Type
  [g : CommGroup G]
  [t : TopologicalSpace G]
  [c : IsTopologicalGroup G]
  f : ContinuousMonoidHom G G
  h : ContinuousMonoidHom G G
  x : G
  y : G
noncomputable abbrev JBMulTopPairTransportOf (z : JBMulTopPairOf) : JBMulTopPairOf :=
  let _ := z.g
  let _ := z.t
  let _ := z.c
  let p := z.f.prodMap z.h (z.x, z.y)
  { z with x := p.1, y := p.2 }
noncomputable abbrev JBMulTopPairSeparateOf (z : JBMulTopPairOf) : JBMulTopPairOf :=
  let _ := z.g
  let _ := z.t
  let _ := z.c
  { z with x := z.f.toContinuousMap z.x, y := z.h.toContinuousMap z.y }
abbrev JBMulTopPairDiagonalOf (z : JBMulTopPairOf) : Prop :=
  let _ := z.g
  let _ := z.t
  let _ := z.c
  z.f.prod z.h z.x = (z.f.prodMap z.h) (ContinuousMonoidHom.diag z.G z.x)
abbrev JBMulTopPairReverseOf (z : JBMulTopPairOf) : Prop :=
  let _ := z.g
  let _ := z.t
  let _ := z.c
  ContinuousMonoidHom.swap z.G z.G (z.x, z.y) =
    (ContinuousMonoidHom.snd z.G z.G (z.x, z.y), ContinuousMonoidHom.fst z.G z.G (z.x, z.y))
abbrev JBMulTopPairIncludeOf (z : JBMulTopPairOf) : Prop :=
  let _ := z.g
  let _ := z.t
  let _ := z.c
  ContinuousMonoidHom.swap z.G z.G (ContinuousMonoidHom.inl z.G z.G z.x) =
    ContinuousMonoidHom.inr z.G z.G (ContinuousMonoidHom.id z.G z.x)
abbrev JBMulTopPairCombineOf (z : JBMulTopPairOf) : Prop :=
  let _ := z.g
  let _ := z.t
  let _ := z.c
  z.f.coprod z.h (z.x, z.y) = ContinuousMonoidHom.mul z.G (z.f z.x, z.h z.y)
abbrev JBMulTopPairInverseOf (z : JBMulTopPairOf) : Prop :=
  let _ := z.g
  let _ := z.t
  let _ := z.c
  ContinuousMonoidHom.inv (E := z.G) z.x = z.x⁻¹
structure JBAddTopPairOf where
  G : Type
  [g : AddCommGroup G]
  [t : TopologicalSpace G]
  [c : IsTopologicalAddGroup G]
  f : ContinuousAddMonoidHom G G
  h : ContinuousAddMonoidHom G G
  x : G
  y : G
noncomputable abbrev JBAddTopPairTransportOf (z : JBAddTopPairOf) : JBAddTopPairOf :=
  let _ := z.g
  let _ := z.t
  let _ := z.c
  let p := z.f.prodMap z.h (z.x, z.y)
  { z with x := p.1, y := p.2 }
noncomputable abbrev JBAddTopPairSeparateOf (z : JBAddTopPairOf) : JBAddTopPairOf :=
  let _ := z.g
  let _ := z.t
  let _ := z.c
  { z with x := z.f.toContinuousMap z.x, y := z.h.toContinuousMap z.y }
abbrev JBAddTopPairDiagonalOf (z : JBAddTopPairOf) : Prop :=
  let _ := z.g
  let _ := z.t
  let _ := z.c
  z.f.prod z.h z.x = (z.f.prodMap z.h) (ContinuousAddMonoidHom.diag z.G z.x)
abbrev JBAddTopPairReverseOf (z : JBAddTopPairOf) : Prop :=
  let _ := z.g
  let _ := z.t
  let _ := z.c
  ContinuousAddMonoidHom.swap z.G z.G (z.x, z.y) =
    (ContinuousAddMonoidHom.snd z.G z.G (z.x, z.y), ContinuousAddMonoidHom.fst z.G z.G (z.x, z.y))
abbrev JBAddTopPairIncludeOf (z : JBAddTopPairOf) : Prop :=
  let _ := z.g
  let _ := z.t
  let _ := z.c
  ContinuousAddMonoidHom.swap z.G z.G (ContinuousAddMonoidHom.inl z.G z.G z.x) =
    ContinuousAddMonoidHom.inr z.G z.G (ContinuousAddMonoidHom.id z.G z.x)
abbrev JBAddTopPairCombineOf (z : JBAddTopPairOf) : Prop :=
  let _ := z.g
  let _ := z.t
  let _ := z.c
  z.f.coprod z.h (z.x, z.y) = ContinuousAddMonoidHom.add z.G (z.f z.x, z.h z.y)
abbrev JBAddTopPairInverseOf (z : JBAddTopPairOf) : Prop :=
  let _ := z.g
  let _ := z.t
  let _ := z.c
  ContinuousAddMonoidHom.neg (E := z.G) z.x = -z.x
end
section
structure JBMulTopIsoOf where
  G : Type
  [g : Monoid G]
  [t : TopologicalSpace G]
  e : ContinuousMulEquiv G G
  x : G
noncomputable abbrev JBMulTopIsoRecoveredOf (z : JBMulTopIsoOf) : JBMulTopIsoOf :=
  let _ := z.g
  let _ := z.t
  { z with x := z.e.trans z.e.symm z.x }
noncomputable abbrev JBMulTopIsoIdentityOf (z : JBMulTopIsoOf) : JBMulTopIsoOf :=
  let _ := z.g
  let _ := z.t
  { z with x := ContinuousMulEquiv.refl z.G z.x }
abbrev JBMulTopIsoHomeoOf (z : JBMulTopIsoOf) : Prop :=
  let _ := z.g
  let _ := z.t
  ContinuousMulEquiv.mk' z.e.toHomeomorph (fun a b => map_mul z.e a b) z.x = z.e z.x
abbrev JBMulTopIsoEquivOf (z : JBMulTopIsoOf) : Prop :=
  let _ := z.g
  let _ := z.t
  z.e.toMulEquiv.toContinuousMulEquiv (fun _ => z.e.toHomeomorph.isOpen_preimage) z.x = z.e z.x
abbrev JBMulTopIsoClassOf (z : JBMulTopIsoOf) : Prop :=
  let _ := z.g
  let _ := z.t
  ContinuousMonoidHom.ofClass z.G z.G (ContinuousMulEquiv z.G z.G) z.e z.x = ContinuousMonoidHom.toContinuousMonoidHom z.e z.x
structure JBAddTopIsoOf where
  G : Type
  [g : AddMonoid G]
  [t : TopologicalSpace G]
  e : ContinuousAddEquiv G G
  x : G
noncomputable abbrev JBAddTopIsoRecoveredOf (z : JBAddTopIsoOf) : JBAddTopIsoOf :=
  let _ := z.g
  let _ := z.t
  { z with x := z.e.trans z.e.symm z.x }
noncomputable abbrev JBAddTopIsoIdentityOf (z : JBAddTopIsoOf) : JBAddTopIsoOf :=
  let _ := z.g
  let _ := z.t
  { z with x := ContinuousAddEquiv.refl z.G z.x }
abbrev JBAddTopIsoHomeoOf (z : JBAddTopIsoOf) : Prop :=
  let _ := z.g
  let _ := z.t
  ContinuousAddEquiv.mk' z.e.toHomeomorph (fun a b => map_add z.e a b) z.x = z.e z.x
abbrev JBAddTopIsoEquivOf (z : JBAddTopIsoOf) : Prop :=
  let _ := z.g
  let _ := z.t
  z.e.toAddEquiv.toContinuousAddEquiv (fun _ => z.e.toHomeomorph.isOpen_preimage) z.x = z.e z.x
abbrev JBAddTopIsoClassOf (z : JBAddTopIsoOf) : Prop :=
  let _ := z.g
  let _ := z.t
  ContinuousAddMonoidHom.ofClass z.G z.G (ContinuousAddEquiv z.G z.G) z.e z.x = ContinuousAddMonoidHom.toContinuousAddMonoidHom z.e z.x
end
section
open Bundle
open scoped Bundle
structure JBLineOverlapOf (X : Type) [TopologicalSpace X] where
  e : Trivialization ℝ (π ℝ (Bundle.Trivial X ℝ))
  f : Trivialization ℝ (π ℝ (Bundle.Trivial X ℝ))
  [le : e.IsLinear ℝ]
  [lf : f.IsLinear ℝ]
  b : X
  he : b ∈ e.baseSet
  hf : b ∈ f.baseSet
  x : Bundle.Trivial X ℝ b
  y : ℝ
variable {X : Type} [TopologicalSpace X]
noncomputable abbrev JBLineLinearChangeOf (z : JBLineOverlapOf X) : ℝ :=
  let _ := z.le
  let _ := z.lf
  z.e.coordChangeL ℝ z.f z.b z.y
noncomputable abbrev JBLineTopChangeOf (z : JBLineOverlapOf X) : ℝ :=
  z.e.coordChangeHomeomorph z.f z.he z.hf z.y
noncomputable abbrev JBLineRawChangeOf (z : JBLineOverlapOf X) : ℝ :=
  z.e.coordChange z.f z.b z.y
abbrev JBLinePreRecoverOf (z : JBLineOverlapOf X) : Prop :=
  let _ := z.le
  let e := z.e.toPretrivialization
  e.symmₗ ℝ z.b (e.linearMapAt ℝ z.b z.x) = z.x
abbrev JBLineRecoverOf (z : JBLineOverlapOf X) : Prop :=
  let _ := z.le
  z.e.symmₗ ℝ z.b (z.e.linearMapAt ℝ z.b z.x) = z.x
abbrev JBLineContRecoverOf (z : JBLineOverlapOf X) : Prop :=
  let _ := z.le
  z.e.symmL ℝ z.b (z.e.continuousLinearMapAt ℝ z.b z.x) = z.x
abbrev JBLineInversesOf (z : JBLineOverlapOf X) : Prop :=
  z.e.symm z.b z.y = z.e.toPretrivialization.symm z.b z.y
abbrev JBLinePreLinearOf (z : JBLineOverlapOf X) : Prop :=
  let _ := z.le
  z.e.toPretrivialization.IsLinear ℝ
abbrev JBLineEquivsOf (z : JBLineOverlapOf X) : Prop :=
  let _ := z.le
  z.e.linearEquivAt ℝ z.b z.he z.x = z.e.toPretrivialization.linearEquivAt ℝ z.b z.he z.x
abbrev JBLineContinuousEquivsOf (z : JBLineOverlapOf X) : Prop :=
  let _ := z.le
  z.e.continuousLinearEquivAt ℝ z.b z.he z.x = z.e.linearEquivAt ℝ z.b z.he z.x
end
section
open Bundle
structure JBRestrictedPatchOf where
  e : Trivialization ℝ (Prod.fst : ℝ × ℝ → ℝ)
  U : Set ℝ
  ho : IsOpen U
  h : (U ∩ e.baseSet).Nonempty
abbrev JBRestrictionPreOf (z : JBRestrictedPatchOf) : Prop :=
  (z.e.restrictPreimage z.h).toPretrivialization.baseSet =
    (z.e.toPretrivialization.restrictPreimage z.h).baseSet
abbrev JBRestrictionAuxOf (z : JBRestrictedPatchOf) : Prop :=
  let _ : Nonempty ((Prod.fst : ℝ × ℝ → ℝ) ⁻¹' z.U) := ⟨⟨(z.h.some, 0), z.h.some_mem.1⟩⟩
  (z.e.restrictPreimage' z.U).toPretrivialization.baseSet =
    (z.e.toPretrivialization.restrictPreimage' z.U).baseSet
abbrev JBRestrictionCodOf (z : JBRestrictedPatchOf) : Prop :=
  let d := z.e.restrictPreimage z.h
  let hU : z.U.Nonempty := ⟨z.h.some, z.h.some_mem.1⟩
  (d.codExtend z.ho hU).toPretrivialization.baseSet = (d.toPretrivialization.codExtend z.ho hU).baseSet
abbrev JBRestrictionCodAuxOf (z : JBRestrictedPatchOf) : Prop :=
  let _ : Nonempty ((Prod.fst : ℝ × ℝ → ℝ) ⁻¹' z.U) := ⟨⟨(z.h.some, 0), z.h.some_mem.1⟩⟩
  let d := z.e.restrictPreimage z.h
  (d.codExtend' z.ho).toPretrivialization.baseSet = (d.toPretrivialization.codExtend' z.ho).baseSet
abbrev JBRestrictionDomOf (z : JBRestrictedPatchOf) : Prop :=
  let hU : z.U.Nonempty := ⟨z.h.some, z.h.some_mem.1⟩
  let d := (z.e.restrictPreimage z.h).codExtend z.ho hU
  (Trivialization.domExtend (proj := Prod.fst) (z.ho.preimage continuous_fst) d).toPretrivialization.baseSet =
    (Pretrivialization.domExtend (proj := Prod.fst) (s := z.U) d.toPretrivialization).baseSet
abbrev JBRestrictionOpenOf (z : JBRestrictedPatchOf) : Prop :=
  (z.e.restrOpen z.U z.ho).baseSet = z.e.baseSet ∩ z.U
structure JBLocalCurveLiftOf where
  e : Trivialization ℝ (Prod.fst : ℝ × ℝ → ℝ)
  x : e.source
  γ : ContinuousMap ℝ e.baseSet
  t : ℝ
noncomputable abbrev JBLocalCurveLiftBaseOf (z : JBLocalCurveLiftOf) : ℝ :=
  (z.e.clift (z.x, z.γ) z.t).val.1
noncomputable abbrev JBLocalCurveLiftValueOf (z : JBLocalCurveLiftOf) : ℝ :=
  (z.γ z.t).val
abbrev JBLocalCurveLiftPointOf (z : JBLocalCurveLiftOf) : Prop :=
  (z.e.liftCM (z.x, z.γ z.t)).val = z.e.lift z.x (z.γ z.t)
end
section
open Bundle
structure JBChartTransportOf where
  e : Trivialization ℝ (Prod.fst : ℝ × ℝ → ℝ)
  U : Set ℝ
  h : U ⊆ e.baseSet
  p : ℝ × ℝ
  hp : p.1 ∈ U
  a : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)
  b : ℝ ≃ₜ ℝ
  c : ℝ ≃ₜ ℝ
noncomputable abbrev JBChartTransportCoordinateOf (z : JBChartTransportOf) : ℝ :=
  (z.e z.p).2
noncomputable abbrev JBChartTransportPreOf (z : JBChartTransportOf) : ℝ :=
  (z.e.preimageHomeomorph z.h ⟨z.p, z.hp⟩).2
noncomputable abbrev JBChartTransportPointOf (z : JBChartTransportOf) : ℝ :=
  z.e.preimageSingletonHomeomorph (z.h z.hp) ⟨z.p, rfl⟩
noncomputable abbrev JBChartTransportSourceOf (z : JBChartTransportOf) : ℝ :=
  (z.e.sourceHomeomorphBaseSetProd ⟨z.p, z.e.mem_source.mpr (z.h z.hp)⟩).2
abbrev JBChartTransportTotalOf (z : JBChartTransportOf) : Prop :=
  (z.e.compHomeomorph z.a).baseSet = z.e.baseSet
abbrev JBChartTransportBaseOf (z : JBChartTransportOf) : Prop :=
  (z.e.homeomorphComp z.b).baseSet = z.b.symm ⁻¹' z.e.baseSet
abbrev JBChartTransportFiberOf (z : JBChartTransportOf) : Prop :=
  (z.e.transFiberHomeomorph z.c z.p).2 = z.c (z.e z.p).2
structure JBChartGlueOf where
  e : Trivialization ℝ (Prod.fst : ℝ × ℝ → ℝ)
  f : Trivialization ℝ (Prod.fst : ℝ × ℝ → ℝ)
  a : ℝ
  h : a ∈ e.baseSet
  k : a ∈ f.baseSet
  u : ∀ p : ℝ × ℝ, p.1 = a → e p = f p
abbrev JBChartGlueDirectOf (z : JBChartGlueOf) : Prop :=
  (z.e.piecewiseLeOfEq z.f z.a z.h z.k z.u).baseSet = (Set.Iic z.a).ite z.e.baseSet z.f.baseSet
abbrev JBChartGlueAdjustedOf (z : JBChartGlueOf) : Prop :=
  (z.e.piecewiseLe z.f z.a z.h z.k).baseSet =
    (z.e.piecewiseLeOfEq z.f z.a z.h z.k z.u).baseSet
structure JBChartFrontierOf where
  e : Trivialization ℝ (Prod.fst : ℝ × ℝ → ℝ)
  f : Trivialization ℝ (Prod.fst : ℝ × ℝ → ℝ)
  U : Set ℝ
  h : e.baseSet ∩ frontier U = f.baseSet ∩ frontier U
  k : Set.EqOn e f (Prod.fst ⁻¹' (e.baseSet ∩ frontier U))
abbrev JBChartGlueFrontierOf (z : JBChartFrontierOf) : Prop :=
  (z.e.piecewise z.f z.U z.h z.k).baseSet = z.U.ite z.e.baseSet z.f.baseSet
structure JBChartDisjointOf where
  e : Trivialization ℝ (Prod.fst : ℝ × ℝ → ℝ)
  f : Trivialization ℝ (Prod.fst : ℝ × ℝ → ℝ)
  h : Disjoint e.baseSet f.baseSet
abbrev JBChartGlueDisjointOf (z : JBChartDisjointOf) : Prop :=
  (z.e.disjointUnion z.f z.h).baseSet = z.e.baseSet ∪ z.f.baseSet
end
section CartesianHomMonoids
open CategoryTheory CategoryTheory.Limits Opposite
open scoped CategoryTheory.Obj CategoryTheory.MonObj CategoryTheory.AddMonObj
structure JFCaHmMnQMulData (C : Type) [Leanify.Types.SmallCategory C] where
  [c : CartesianMonoidalCategory C]
  D : JFCatSmallOf
  [d : CartesianMonoidalCategory D]
  F : C ⥤ D
  m : F.Monoidal
  X : C
  M : C
  h : MonObj M
  f : X ⟶ M
  g : X ⟶ M
abbrev JFCaHmMnQMulInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCaHmMnQMulData C
open Classical in
noncomputable abbrev JFCaHmMnQMulOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCaHmMnQMulInputOf C) : Prop := letI := S.c; letI := S.d; letI := S.m; letI := S.h; let f := Functor.homMonoidHom (X := S.X) (M := S.M) S.F; f (S.f * S.g) = f S.f * f S.g
structure JFCaHmMnQAddData (C : Type) [Leanify.Types.SmallCategory C] where
  [c : CartesianMonoidalCategory C]
  D : JFCatSmallOf
  [d : CartesianMonoidalCategory D]
  F : C ⥤ D
  m : F.Monoidal
  X : C
  M : C
  h : AddMonObj M
  f : X ⟶ M
  g : X ⟶ M
abbrev JFCaHmMnQAddInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCaHmMnQAddData C
open Classical in
noncomputable abbrev JFCaHmMnQAddOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCaHmMnQAddInputOf C) : Prop := letI := S.c; letI := S.d; letI := S.m; letI := S.h; let f := Functor.homAddMonoidHom (X := S.X) (M := S.M) S.F; f (S.f + S.g) = f S.f + f S.g
end CartesianHomMonoids
section SimpleSubobjectWitnesses
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSimSbWQData (C : Type) [Leanify.Types.SmallCategory C] where
  z : HasZeroMorphisms C
  o : HasZeroObject C
  X : C
  h : IsArtinianObject X
  nonzero : ¬ IsZero X
abbrev JFSimSbWQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSimSbWQData C
open Classical in
noncomputable abbrev JFSimSbWQArrowOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSimSbWQInputOf C) : letI := S.z; letI := S.o; letI := S.h; simpleSubobject S.nonzero ⟶ S.X := letI := S.z; letI := S.o; letI := S.h; simpleSubobjectArrow S.nonzero
open Classical in
noncomputable abbrev JFSimSbWQMonoOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSimSbWQInputOf C) : Prop := letI := S.z; letI := S.o; letI := S.h; Mono (simpleSubobjectArrow S.nonzero)
end SimpleSubobjectWitnesses
section SubobjectJoinFunctors
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSbJnFnQData (C : Type) [Leanify.Types.SmallCategory C] where
  a : HasImages C
  b : HasBinaryCoproducts C
  X : C
  Y : Subobject X
  Z : Subobject X
abbrev JFSbJnFnQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSbJnFnQData C
open Classical in
noncomputable abbrev JFSbJnFnQForwardOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSbJnFnQInputOf C) : Prop := letI := S.a; letI := S.b; S.Y ≤ (Subobject.sup.obj S.Y).obj S.Z
open Classical in
noncomputable abbrev JFSbJnFnQReverseOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSbJnFnQInputOf C) : Prop := letI := S.a; letI := S.b; S.Z ≤ (Subobject.sup.obj S.Y).obj S.Z
end SubobjectJoinFunctors
section PushoutProductUnitMaps
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPsPrUnQData (C : Type) [Leanify.Types.SmallCategory C] where
  [a : CartesianMonoidalCategory C]
  [b : BraidedCategory C]
  c : MonoidalClosed C
  p : HasPushouts C
  i : HasInitial C
  X : Arrow C
abbrev JFPsPrUnQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFPsPrUnQData C
open Classical in
noncomputable abbrev JFPsPrUnQLeftOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPsPrUnQInputOf C) : Prop := letI := S.a; letI := S.b; letI := S.c; letI := S.p; letI := S.i; let e := MonoidalCategory.Arrow.PushoutProduct.leftUnitor S.X; e.inv ≫ e.hom = 𝟙 S.X
open Classical in
noncomputable abbrev JFPsPrUnQRightOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPsPrUnQInputOf C) : Prop := letI := S.a; letI := S.b; letI := S.c; letI := S.p; letI := S.i; let e := MonoidalCategory.Arrow.PushoutProduct.rightUnitor S.X; e.inv ≫ e.hom = 𝟙 S.X
end PushoutProductUnitMaps
section ShiftLocalizerActions
open CategoryTheory CategoryTheory.Limits Opposite
structure JFShLocAcQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Type
  [m : AddMonoid A]
  [h : HasShift C A]
  W : MorphismProperty C
  t : W.IsCompatibleWithShift A
  a : A
  X : C
abbrev JFShLocAcQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFShLocAcQData C
open Classical in
noncomputable abbrev JFShLocAcQActionOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFShLocAcQInputOf C) : C := letI := S.m; letI := S.h; letI := S.t; (S.W.shiftLocalizerMorphism S.a).functor.obj S.X
open Classical in
noncomputable abbrev JFShLocAcQShiftOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFShLocAcQInputOf C) : C := letI := S.m; letI := S.h; (shiftFunctor C S.a).obj S.X
end ShiftLocalizerActions
section SingleShapeClosures
open CategoryTheory CategoryTheory.Limits Opposite
abbrev JFSnShClQInputOf (C : Type) [Leanify.Types.SmallCategory C] := ObjectProperty C × JFCatSmallOf
abbrev JFSnShClQResultOf (C : Type) [Leanify.Types.SmallCategory C] := ObjectProperty C
open Classical in
noncomputable abbrev JFSnShClQFixedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSnShClQInputOf C) : JFSnShClQResultOf C := S.1.limitClosure S.2
open Classical in
noncomputable abbrev JFSnShClQFamilyOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSnShClQInputOf C) : JFSnShClQResultOf C := S.1.limitsClosure (fun _ : Unit => (S.2 : Type))
end SingleShapeClosures
section PresheafSliceUnits
open CategoryTheory CategoryTheory.Limits Opposite
abbrev JFPrSlUnQOverOf (C : Type) [Leanify.Types.SmallCategory C] := Σ A : Cᵒᵖ ⥤ Type, Over A
open Classical in
noncomputable abbrev JFPrSlUnQUnitOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPrSlUnQOverOf C) : Prop := (OverPresheafAux.unit S.1).hom.app S.2 ≫ (OverPresheafAux.unitAux S.2).hom = 𝟙 S.2
abbrev JFPrSlUnQMarkedOf (C : Type) [Leanify.Types.SmallCategory C] := (C ⥤ Type) × C
open Classical in
noncomputable abbrev JFPrSlUnQElementsOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPrSlUnQMarkedOf C) : Prop := let e := Functor.Elements.shrinkYonedaCompWhiskeringLeftObjπCompColimIso S.1; e.inv.app S.2 ≫ e.hom.app S.2 = 𝟙 _
end PresheafSliceUnits
section ResolutionLocalizerMaps
open CategoryTheory CategoryTheory.Limits Opposite
structure JFRsLcMpQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : JFCatSmallOf
  W : MorphismProperty C
  V : MorphismProperty D
  h : V.HasTwoOutOfThreeProperty
  F : LocalizerMorphism W V
  R : D ⥤ C
  i : 𝟭 D ⟶ R ⋙ F.functor
  hi : ∀ X, V (i.app X)
  eqv : W = V.inverseImage F.functor
  X : D
  Y : D
  f : X ⟶ Y
abbrev JFRsLcMpQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFRsLcMpQData C
open Classical in
noncomputable abbrev JFRsLcMpQInverseOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFRsLcMpQInputOf C) : S.R.obj S.X ⟶ S.R.obj S.Y := letI := S.h; (LocalizerMorphism.functorialRightResolutions.localizerMorphismInv S.hi S.eqv).functor.map S.f
open Classical in
noncomputable abbrev JFRsLcMpQResolutionOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFRsLcMpQInputOf C) : S.R.obj S.X ⟶ S.R.obj S.Y := S.R.map S.f
end ResolutionLocalizerMaps
section KernelPairPresheaves
open CategoryTheory CategoryTheory.Limits Opposite
structure JFKrPrShQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : JFCatSmallOf
  P : Cᵒᵖ ⥤ D
  h : regularTopology.EqualizerCondition P
  X : C
  B : C
  f : X ⟶ B
  e : EffectiveEpi f
  p : HasPullback f f
abbrev JFKrPrShQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFKrPrShQData C
open Classical in
noncomputable abbrev JFKrPrShQSingleOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFKrPrShQInputOf C) : Prop := regularTopology.SingleEqualizerCondition S.P S.f
end KernelPairPresheaves
section IncludedReflectionMaps
open CategoryTheory CategoryTheory.Limits Opposite
structure JFInRfMpQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : JFCatSmallOf
  i : D ⥤ C
  [h : Reflective i]
  A : C
  B : D
  f : i.obj ((reflector i).obj A) ⟶ i.obj B
abbrev JFInRfMpQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFInRfMpQData C
open Classical in
noncomputable abbrev JFInRfMpQPrecomposeOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFInRfMpQInputOf C) : S.A ⟶ S.i.obj S.B := letI := S.h; (reflectorAdjunction S.i).unit.app S.A ≫ S.f
open Classical in
noncomputable abbrev JFInRfMpQInverseOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFInRfMpQInputOf C) : S.A ⟶ S.i.obj S.B := letI := S.h; (unitCompPartialBijectiveAux (i := S.i) S.A S.B).symm S.f
end IncludedReflectionMaps
section PresheafKanSquares
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPrKnSqQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : JFCatSmallOf
  F : C ⥤ D
  G : (Cᵒᵖ ⥤ Type) ⥤ Dᵒᵖ ⥤ Type
  t : F ⋙ uliftYoneda.{0} ⟶ uliftYoneda.{0} ⋙ G
  P : Cᵒᵖ ⥤ Type
  Q : Cᵒᵖ ⥤ Type
  f : P ⟶ Q
abbrev JFPrKnSqQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFPrKnSqQData C
open Classical in
noncomputable abbrev JFPrKnSqQSquareOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPrKnSqQInputOf C) : Prop := let t := Presheaf.compULiftYonedaIsoULiftYonedaCompLan.natTrans S.t; S.F.op.lan.map S.f ≫ t.app S.Q = t.app S.P ≫ S.G.map S.f
end PresheafKanSquares
section PairedTensorAdjunctions
open CategoryTheory CategoryTheory.Limits Opposite
open MonoidalCategory
structure JFPrTnsAdQLeftData (C : Type) [Leanify.Types.SmallCategory C] [MonoidalCategory C] where
  Y : C
  Z : C
  p : ExactPairing Y Z
  X : C
  W : C
  f : Z ⊗ X ⟶ W
abbrev JFPrTnsAdQLeftInputOf (C : Type) [Leanify.Types.SmallCategory C] [MonoidalCategory C] := JFPrTnsAdQLeftData C
open Classical in
noncomputable abbrev JFPrTnsAdQLeftOf {C : Type} [Leanify.Types.SmallCategory C] [MonoidalCategory C] (S : JFPrTnsAdQLeftInputOf C) : Prop := letI := S.p; let e := (tensorLeftAdjunction S.Y S.Z).homEquiv S.X S.W; e.symm (e S.f) = S.f
structure JFPrTnsAdQRightData (C : Type) [Leanify.Types.SmallCategory C] [MonoidalCategory C] where
  Y : C
  Z : C
  p : ExactPairing Y Z
  X : C
  W : C
  f : X ⊗ Y ⟶ W
abbrev JFPrTnsAdQRightInputOf (C : Type) [Leanify.Types.SmallCategory C] [MonoidalCategory C] := JFPrTnsAdQRightData C
open Classical in
noncomputable abbrev JFPrTnsAdQRightOf {C : Type} [Leanify.Types.SmallCategory C] [MonoidalCategory C] (S : JFPrTnsAdQRightInputOf C) : Prop := letI := S.p; let e := (tensorRightAdjunction S.Y S.Z).homEquiv S.X S.W; e.symm (e S.f) = S.f
end PairedTensorAdjunctions
section ReversedDualTensorMaps
open CategoryTheory CategoryTheory.Limits Opposite
open MonoidalCategory
structure JFRvDuTsQLeftData (C : Type) [Leanify.Types.SmallCategory C] [MonoidalCategory C] where
  X : C
  Y : C
  a : HasLeftDual X
  b : HasLeftDual Y
  c : HasLeftDual (X ⊗ Y)
abbrev JFRvDuTsQLeftInputOf (C : Type) [Leanify.Types.SmallCategory C] [MonoidalCategory C] := JFRvDuTsQLeftData C
open Classical in
noncomputable abbrev JFRvDuTsQLeftOf {C : Type} [Leanify.Types.SmallCategory C] [MonoidalCategory C] (S : JFRvDuTsQLeftInputOf C) : Prop := letI := S.a; letI := S.b; letI := S.c; let e := leftDualTensorIso S.X S.Y; e.hom ≫ e.inv = 𝟙 _
structure JFRvDuTsQRightData (C : Type) [Leanify.Types.SmallCategory C] [MonoidalCategory C] where
  X : C
  Y : C
  a : HasRightDual X
  b : HasRightDual Y
  c : HasRightDual (X ⊗ Y)
abbrev JFRvDuTsQRightInputOf (C : Type) [Leanify.Types.SmallCategory C] [MonoidalCategory C] := JFRvDuTsQRightData C
open Classical in
noncomputable abbrev JFRvDuTsQRightOf {C : Type} [Leanify.Types.SmallCategory C] [MonoidalCategory C] (S : JFRvDuTsQRightInputOf C) : Prop := letI := S.a; letI := S.b; letI := S.c; let e := rightDualTensorIso S.X S.Y; e.hom ≫ e.inv = 𝟙 _
end ReversedDualTensorMaps
section InitialFinalRestrictionMaps
open CategoryTheory CategoryTheory.Limits Opposite
structure JFInFnRsQInitialData (C : Type) [Leanify.Types.SmallCategory C] where
  J : JFCatSmallOf
  K : JFCatSmallOf
  F : J ⥤ K
  h : F.Initial
  G : K ⥤ C
  a : HasLimitsOfShape J C
  b : HasLimitsOfShape K C
abbrev JFInFnRsQInitialInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFInFnRsQInitialData C
open Classical in
noncomputable abbrev JFInFnRsQInitialOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFInFnRsQInitialInputOf C) : Prop := letI := S.a; letI := S.b; letI := S.h; let e := Functor.Initial.limIso (E := C) S.F; e.hom.app S.G ≫ e.inv.app S.G = 𝟙 _
structure JFInFnRsQFinalData (C : Type) [Leanify.Types.SmallCategory C] where
  J : JFCatSmallOf
  K : JFCatSmallOf
  F : J ⥤ K
  h : F.Final
  G : K ⥤ C
  a : HasColimitsOfShape J C
  b : HasColimitsOfShape K C
abbrev JFInFnRsQFinalInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFInFnRsQFinalData C
open Classical in
noncomputable abbrev JFInFnRsQFinalOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFInFnRsQFinalInputOf C) : Prop := letI := S.a; letI := S.b; letI := S.h; let e := Functor.Final.colimIso (E := C) S.F; e.hom.app S.G ≫ e.inv.app S.G = 𝟙 _
end InitialFinalRestrictionMaps
section BiproductPivotElimination
open CategoryTheory CategoryTheory.Limits Opposite
structure JFBpPvElQMapData (C : Type) [Leanify.Types.SmallCategory C] [Preadditive C] where
  [h : HasBinaryBiproducts C]
  X : C
  Y : C
  U : C
  V : C
  f : (X ⊞ Y) ⟶ (U ⊞ V)
  p : IsIso (biprod.inl ≫ f ≫ biprod.fst)
abbrev JFBpPvElQMapInputOf (C : Type) [Leanify.Types.SmallCategory C] [Preadditive C] := JFBpPvElQMapData C
open Classical in
noncomputable abbrev JFBpPvElQMapOf {C : Type} [Leanify.Types.SmallCategory C] [Preadditive C] (S : JFBpPvElQMapInputOf C) : Prop := letI := S.h; letI := S.p; let g := Biprod.gaussian S.f; g.1.hom ≫ S.f ≫ g.2.1.hom = biprod.map (biprod.inl ≫ S.f ≫ biprod.fst) g.2.2.1
structure JFBpPvElQBlocksData (C : Type) [Leanify.Types.SmallCategory C] [Preadditive C] where
  [h : HasBinaryBiproducts C]
  X : C
  Y : C
  U : C
  V : C
  a : X ⟶ U
  b : X ⟶ V
  c : Y ⟶ U
  d : Y ⟶ V
  p : IsIso a
abbrev JFBpPvElQBlocksInputOf (C : Type) [Leanify.Types.SmallCategory C] [Preadditive C] := JFBpPvElQBlocksData C
open Classical in
noncomputable abbrev JFBpPvElQBlocksOf {C : Type} [Leanify.Types.SmallCategory C] [Preadditive C] (S : JFBpPvElQBlocksInputOf C) : Prop := letI := S.h; letI := S.p; let g := Biprod.gaussian' S.a S.b S.c S.d; g.1.hom ≫ Biprod.ofComponents S.a S.b S.c S.d ≫ g.2.1.hom = biprod.map S.a g.2.2.1
end BiproductPivotElimination
section DiagramRepresentingIsomorphisms
open CategoryTheory CategoryTheory.Limits Opposite
open Classical in
noncomputable abbrev JFDgRpIsQLimitOf {C : Type} [Leanify.Types.SmallCategory C] [Limits.HasLimits C] (S : JFFVaCovOf C) : Prop := let e := Limits.limYoneda (J := S.1) (C := C); e.hom.app S.2 ≫ e.inv.app S.2 = 𝟙 _
open Classical in
noncomputable abbrev JFDgRpIsQColimitOf {C : Type} [Leanify.Types.SmallCategory C] [Limits.HasColimits C] (S : JFFVaCovOf C) : Prop := let e := Limits.colimCoyoneda (J := S.1) (C := C); e.hom.app (op S.2) ≫ e.inv.app (op S.2) = 𝟙 _
end DiagramRepresentingIsomorphisms
section LeftFactorAssociators
open CategoryTheory CategoryTheory.Limits Opposite
abbrev JFLtFacAsQInputOf (C : Type) [Leanify.Types.SmallCategory C] := C × C × C
open Classical in
noncomputable abbrev JFLtFacAsQProductOf {C : Type} [Leanify.Types.SmallCategory C] [Limits.HasBinaryProducts C] (S : JFLtFacAsQInputOf C) : Prop := let e := Limits.prod.functorLeftComp S.1 S.2.1; e.hom.app S.2.2 ≫ e.inv.app S.2.2 = 𝟙 _
open Classical in
noncomputable abbrev JFLtFacAsQCoproductOf {C : Type} [Leanify.Types.SmallCategory C] [Limits.HasBinaryCoproducts C] (S : JFLtFacAsQInputOf C) : Prop := let e := Limits.coprod.functorLeftComp S.1 S.2.1; e.hom.app S.2.2 ≫ e.inv.app S.2.2 = 𝟙 _
end LeftFactorAssociators
section SmallDiagramTestLegs
open CategoryTheory CategoryTheory.Limits Opposite
open Classical in
noncomputable abbrev JFSmDgLegQLiftOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSetDgLegQLiftInputOf C) : Prop := let t := Limits.Types.Small.limitCone S.1; let p := Limits.Types.Small.limitConeIsLimit S.1; p.lift S.2.1 ≫ t.π.app S.2.2 = S.2.1.π.app S.2.2
open Classical in
noncomputable abbrev JFSmDgLegQDescOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSetDgLegQDescInputOf C) : Prop := let t := Limits.Types.colimitCocone S.1; let p := Limits.Types.colimitCoconeIsColimit S.1; t.ι.app S.2.2 ≫ p.desc S.2.1 = S.2.1.ι.app S.2.2
end SmallDiagramTestLegs
section WideFactorizationMaps
open CategoryTheory CategoryTheory.Limits Opposite
structure JFWdFacMpQLiftData (C : Type) [Leanify.Types.SmallCategory C] where
  J : Type
  a : Nonempty J
  X : C
  Y : C
  W : C
  f : J → (X ⟶ Y)
  k : W ⟶ X
  h : ∀ i j, k ≫ f i = k ≫ f j
  b : HasWideEqualizer f
abbrev JFWdFacMpQLiftInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFWdFacMpQLiftData C
open Classical in
noncomputable abbrev JFWdFacMpQLiftOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFWdFacMpQLiftInputOf C) : Prop := letI := S.a; letI := S.b; wideEqualizer.lift S.k S.h ≫ wideEqualizer.ι S.f = S.k
structure JFWdFacMpQDescData (C : Type) [Leanify.Types.SmallCategory C] where
  J : Type
  a : Nonempty J
  X : C
  Y : C
  W : C
  f : J → (X ⟶ Y)
  k : Y ⟶ W
  h : ∀ i j, f i ≫ k = f j ≫ k
  b : HasWideCoequalizer f
abbrev JFWdFacMpQDescInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFWdFacMpQDescData C
open Classical in
noncomputable abbrev JFWdFacMpQDescOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFWdFacMpQDescInputOf C) : Prop := letI := S.a; letI := S.b; wideCoequalizer.π S.f ≫ wideCoequalizer.desc S.k S.h = S.k
end WideFactorizationMaps

section
variable {X : Type} [TopologicalSpace X]
structure JBHomotopyChainOf (X : Type) [TopologicalSpace X] where
  f : ContinuousMap X X
  g : ContinuousMap X X
  h : ContinuousMap X X
  u : ContinuousMap X X
  v : ContinuousMap X X
  hf : f = u
  hh : h = v
  F : ContinuousMap.Homotopy f g
  G : ContinuousMap.Homotopy g h
  t : unitInterval
  x : X
abbrev JBHomotopyReverseOf (z : JBHomotopyChainOf X) : Prop :=
  (z.F.trans z.G).symm = z.G.symm.trans z.F.symm
noncomputable abbrev JBHomotopyCastOf (z : JBHomotopyChainOf X) : X :=
  (z.F.trans z.G).cast z.hf z.hh (z.t, z.x)
noncomputable abbrev JBHomotopyTransOf (z : JBHomotopyChainOf X) : X :=
  z.F.trans z.G (z.t, z.x)
abbrev JBHomotopyStationaryOf (z : JBHomotopyChainOf X) : Prop :=
  ContinuousMap.Homotopy.refl z.f (z.t, z.x) = z.f z.x
structure JBHomotopyWithChainOf (X : Type) [TopologicalSpace X] where
  f : ContinuousMap X X
  g : ContinuousMap X X
  h : ContinuousMap X X
  u : ContinuousMap X X
  v : ContinuousMap X X
  hf : f = u
  hh : h = v
  P : ContinuousMap X X → Prop
  hp : P f
  F : ContinuousMap.HomotopyWith f g P
  G : ContinuousMap.HomotopyWith g h P
  t : unitInterval
  x : X
abbrev JBHomotopyWithReverseOf (z : JBHomotopyWithChainOf X) : Prop :=
  (z.F.trans z.G).symm = z.G.symm.trans z.F.symm
noncomputable abbrev JBHomotopyWithCastOf (z : JBHomotopyWithChainOf X) : X :=
  (z.F.trans z.G).cast z.hf z.hh (z.t, z.x)
noncomputable abbrev JBHomotopyWithTransOf (z : JBHomotopyWithChainOf X) : X :=
  z.F.trans z.G (z.t, z.x)
abbrev JBHomotopyWithStationaryOf (z : JBHomotopyWithChainOf X) : Prop :=
  ContinuousMap.HomotopyWith.refl z.f z.hp (z.t, z.x) = z.f z.x
structure JBHomotopyRelChainOf (X : Type) [TopologicalSpace X] where
  f : ContinuousMap X X
  g : ContinuousMap X X
  h : ContinuousMap X X
  u : ContinuousMap X X
  v : ContinuousMap X X
  hf : f = u
  hh : h = v
  S : Set X
  F : ContinuousMap.HomotopyRel f g S
  G : ContinuousMap.HomotopyRel g h S
  t : unitInterval
  x : X
abbrev JBHomotopyRelReverseOf (z : JBHomotopyRelChainOf X) : Prop :=
  (z.F.trans z.G).symm = z.G.symm.trans z.F.symm
noncomputable abbrev JBHomotopyRelCastOf (z : JBHomotopyRelChainOf X) : X :=
  (z.F.trans z.G).cast z.hf z.hh (z.t, z.x)
noncomputable abbrev JBHomotopyRelTransOf (z : JBHomotopyRelChainOf X) : X :=
  z.F.trans z.G (z.t, z.x)
abbrev JBHomotopyRelStationaryOf (z : JBHomotopyRelChainOf X) : Prop :=
  ContinuousMap.HomotopyRel.refl z.f z.S (z.t, z.x) = z.f z.x
abbrev JBHomotopyProductOf (z : JBHomotopyChainOf X) : Prop :=
  z.F.prodMk z.G (z.t, z.x) = z.F.prodMap z.G (z.t, (z.x, z.x))
abbrev JBHomotopyComposeOf (z : JBHomotopyChainOf X) : Prop :=
  z.G.comp z.F (z.t, z.x) = z.G (z.t, z.F (z.t, z.x))
abbrev JBHomotopyPrecomposeOf (z : JBHomotopyChainOf X) : Prop :=
  z.G.compContinuousMap z.f (z.t, z.x) = z.G (z.t, z.f z.x)
abbrev JBHomotopyPostcomposeOf (z : JBHomotopyRelChainOf X) : Prop :=
  z.F.compContinuousMap z.h (z.t, z.x) = z.h (z.F (z.t, z.x))
structure JBHomotopyFamilyOf (X : Type) [TopologicalSpace X] where
  ι : Type
  f : ι → ContinuousMap X X
  g : ι → ContinuousMap X X
  F : ∀ i, ContinuousMap.Homotopy (f i) (g i)
  t : unitInterval
  x : X
abbrev JBHomotopyFamilyDiagOf (z : JBHomotopyFamilyOf X) : Prop :=
  ContinuousMap.Homotopy.pi (Y := fun _ : z.ι => X) z.F (z.t, z.x) =
    ContinuousMap.Homotopy.piMap (X := fun _ : z.ι => X) (Y := fun _ : z.ι => X) z.F
      (z.t, fun _ => z.x)
end
section
open scoped ENNReal
structure JBProductMetricOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  p : ℝ≥0∞
  [hp : Fact (1 ≤ p)]
  x : WithLp p (E × E)
  y : E
  f : E ≃ₗᵢ[ℝ] E
  g : E ≃ₗᵢ[ℝ] E
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBProductFstContOf (z : JBProductMetricOf E) : E :=
  WithLp.fstL z.p ℝ E E z.x
noncomputable abbrev JBProductFstLinOf (z : JBProductMetricOf E) : E :=
  WithLp.fstₗ z.p ℝ E E z.x
noncomputable abbrev JBProductSndContOf (z : JBProductMetricOf E) : E :=
  WithLp.sndL z.p ℝ E E z.x
noncomputable abbrev JBProductSndLinOf (z : JBProductMetricOf E) : E :=
  WithLp.sndₗ z.p ℝ E E z.x
abbrev JBProductRebuildOf (z : JBProductMetricOf E) : Prop :=
  WithLp.idemFst z.x + WithLp.idemSnd z.x = z.x
abbrev JBProductUniformOf (z : JBProductMetricOf E) : Prop :=
  WithLp.uniformEquivProd z.p E E z.x = WithLp.homeomorphProd z.p E E z.x
abbrev JBProductForgetOf (z : JBProductMetricOf E) : Prop :=
  WithLp.prodContinuousLinearEquiv z.p ℝ E E z.x = WithLp.homeomorphProd z.p E E z.x
abbrev JBProductMaximumOf (z : JBProductMetricOf E) : Prop :=
  WithLp.prodEquivₗᵢ (𝕜 := ℝ) (WithLp.toLp ∞ z.x.ofLp) = z.x.ofLp
abbrev JBProductSwitchOf (z : JBProductMetricOf E) : Prop :=
  let _ := z.hp
  LinearIsometryEquiv.withLpProdComm z.p ℝ E E z.x = IsometryEquiv.withLpProdComm z.p E E z.x
abbrev JBProductAssocOf (z : JBProductMetricOf E) : Prop :=
  let _ := z.hp
  LinearIsometryEquiv.withLpProdAssoc z.p ℝ E E E (WithLp.toLp z.p (z.x, z.y)) =
    IsometryEquiv.withLpProdAssoc z.p E E E (WithLp.toLp z.p (z.x, z.y))
abbrev JBProductCongruentOf (z : JBProductMetricOf E) : Prop :=
  let _ := z.hp
  z.f.withLpProdCongr z.p z.g z.x = z.f.toIsometryEquiv.withLpProdCongr z.p z.g.toIsometryEquiv z.x
abbrev JBProductMapOf (z : JBProductMetricOf E) : Prop :=
  let _ := z.hp
  z.f.toLinearIsometry.withLpProdMap z.p z.g.toLinearIsometry z.x = z.f.withLpProdCongr z.p z.g z.x
abbrev JBProductUniqueRightOf (z : JBProductMetricOf E) : Prop :=
  let _ := z.hp
  let x := WithLp.toLp z.p (z.y, (0 : Fin 0 → ℝ))
  LinearIsometryEquiv.withLpProdUnique z.p ℝ E (Fin 0 → ℝ) x =
    IsometryEquiv.withLpProdUnique z.p E (Fin 0 → ℝ) x
abbrev JBProductUniqueLeftOf (z : JBProductMetricOf E) : Prop :=
  let _ := z.hp
  let x := WithLp.toLp z.p ((0 : Fin 0 → ℝ), z.y)
  LinearIsometryEquiv.withLpUniqueProd z.p ℝ (Fin 0 → ℝ) E x =
    IsometryEquiv.withLpUniqueProd z.p (Fin 0 → ℝ) E x
end
section
open scoped ENNReal
structure JBSequenceCoordinateOf where
  ι : Type
  [d : DecidableEq ι]
  i : ι
  p : ℝ≥0∞
  [hp : Fact (1 ≤ p)]
  q : ℝ≥0∞
  h : p ≤ q
  x : lp (fun _ : ι => ℝ) p
  t : ℝ
noncomputable abbrev JBSequenceEvalOf (z : JBSequenceCoordinateOf) : ℝ :=
  let _ := z.hp
  lp.evalCLM ℝ (fun _ : z.ι => ℝ) z.p z.i z.x
noncomputable abbrev JBSequenceEvalLinearOf (z : JBSequenceCoordinateOf) : ℝ :=
  lp.evalₗ (𝕜 := ℝ) (fun _ : z.ι => ℝ) z.p z.i z.x
noncomputable abbrev JBSequenceEvalAddOf (z : JBSequenceCoordinateOf) : ℝ :=
  lp.coeFnAddMonoidHom (fun _ : z.ι => ℝ) z.p z.x z.i
noncomputable abbrev JBSequenceEvalLargerOf (z : JBSequenceCoordinateOf) : ℝ :=
  lp.linearMapOfLE ℝ (fun _ : z.ι => ℝ) z.h z.x z.i
abbrev JBSequenceNormOf (z : JBSequenceCoordinateOf) : Prop :=
  ‖lp.toNorm z.x‖ = ‖z.x‖
abbrev JBSequenceSubmoduleOf (z : JBSequenceCoordinateOf) : Prop :=
  (lpSubmodule ℝ (fun _ : z.ι => ℝ) z.p).toAddSubgroup = lp (fun _ : z.ι => ℝ) z.p
abbrev JBSequenceInfinityOf (z : JBSequenceCoordinateOf) : Prop :=
  (lpInftySubalgebra ℝ (fun _ : z.ι => ℝ)).toSubring = lpInftySubring (fun _ : z.ι => ℝ)
abbrev JBSequenceSingleAddOf (z : JBSequenceCoordinateOf) : Prop :=
  let _ := z.d
  let _ := z.hp
  lp.singleContinuousAddMonoidHom (fun _ : z.ι => ℝ) z.p z.i z.t =
    lp.singleAddMonoidHom (E := fun _ : z.ι => ℝ) z.p z.i z.t
abbrev JBSequenceSingleLinearOf (z : JBSequenceCoordinateOf) : Prop :=
  let _ := z.d
  let _ := z.hp
  lp.singleContinuousLinearMap ℝ (fun _ : z.ι => ℝ) z.p z.i z.t =
    lp.lsingle (𝕜 := ℝ) (E := fun _ : z.ι => ℝ) z.p z.i z.t
abbrev JBSequenceSingleBasisOf (z : JBSequenceCoordinateOf) : Prop :=
  let _ := z.d
  lp.zeroBasis (𝕜 := ℝ) z.i = lp.single (E := fun _ : z.ι => ℝ) 0 z.i 1
abbrev JBSequenceSingleSumOf (z : JBSequenceCoordinateOf) : Prop :=
  let _ := z.d
  lp.tsumCLM (𝕜 := ℝ) (α := z.ι) (E := ℝ) (lp.single (E := fun _ : z.ι => ℝ) 1 z.i z.t) = z.t
end
section
open scoped Manifold ContDiff
open CategoryTheory
structure JBGermComparisonOf where
  U : TopologicalSpace.Opens (TopCat.of ℝ)
  x : ℝ
  h : x ∈ U
  f : (smoothSheafCommRing 𝓘(ℝ) 𝓘(ℝ) ℝ ℝ).presheaf.obj (Opposite.op U)
noncomputable abbrev JBGermRingValueOf (z : JBGermComparisonOf) : ℝ :=
  smoothSheafCommRing.eval 𝓘(ℝ) 𝓘(ℝ) ℝ ℝ z.x
    ((smoothSheafCommRing 𝓘(ℝ) 𝓘(ℝ) ℝ ℝ).presheaf.germ z.U z.x z.h z.f)
noncomputable abbrev JBGermRingSectionOf (z : JBGermComparisonOf) : ℝ :=
  smoothSheafCommRing.evalAt 𝓘(ℝ) 𝓘(ℝ) ℝ ℝ z.x ⟨z.U, z.h⟩ z.f
noncomputable abbrev JBGermSetSectionOf (z : JBGermComparisonOf) : ℝ :=
  smoothSheaf.evalAt 𝓘(ℝ) 𝓘(ℝ) ℝ (M := ℝ) z.x ⟨z.U, z.h⟩ z.f
noncomputable abbrev JBGermSetValueOf (z : JBGermComparisonOf) : ℝ :=
  smoothSheaf.eval 𝓘(ℝ) 𝓘(ℝ) ℝ z.x
    ((smoothSheaf 𝓘(ℝ) 𝓘(ℝ) ℝ ℝ).presheaf.germ z.U z.x z.h z.f)
noncomputable abbrev JBGermForgetOf (z : JBGermComparisonOf) : ℝ :=
  smoothSheaf.evalHom 𝓘(ℝ) 𝓘(ℝ) ℝ (M := ℝ) z.x
    ((smoothSheafCommRing.forgetStalk 𝓘(ℝ) 𝓘(ℝ) ℝ ℝ z.x).hom
      ((smoothSheafCommRing 𝓘(ℝ) 𝓘(ℝ) ℝ ℝ).presheaf.germ z.U z.x z.h z.f))
abbrev JBGermSurjectOf (z : JBGermComparisonOf) : Prop :=
  Function.Surjective (smoothSheafCommRing.eval 𝓘(ℝ) 𝓘(ℝ) ℝ ℝ z.x)
structure JBSmoothChangeOf where
  U : TopologicalSpace.Opens (TopCat.of ℝ)
  f : ℝ → ℝ
  h : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ f
  g : (smoothPresheafCommRing 𝓘(ℝ) 𝓘(ℝ) ℝ ℝ).obj (Opposite.op U)
abbrev JBSmoothChangeMapsOf (z : JBSmoothChangeOf) : Prop :=
  (z.h.smoothSheafCommRingHom 𝓘(ℝ) ℝ z.f).hom.app (Opposite.op z.U) z.g =
    (z.h.smoothSheafHom 𝓘(ℝ) ℝ z.f).hom.app (Opposite.op z.U) z.g
abbrev JBSmoothChangeRingsOf (z : JBSmoothChangeOf) : Prop :=
  (smoothSheafRing 𝓘(ℝ) 𝓘(ℝ) ℝ ℝ).presheaf.obj (Opposite.op z.U) =
    (smoothPresheafRing 𝓘(ℝ) 𝓘(ℝ) ℝ ℝ).obj (Opposite.op z.U)
end
section
open scoped Manifold ContDiff
structure JBMulLieSectionOf where
  G : Type
  [g : CommGroup G]
  [t : TopologicalSpace G]
  [ch : ChartedSpace ℝ G]
  [l : LieGroup 𝓘(ℝ) ∞ G]
  φ : G →* G
  h : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ φ
  U : TopologicalSpace.Opens (TopCat.of ℝ)
  f : (smoothSheafCommGroup 𝓘(ℝ) 𝓘(ℝ) ℝ G).presheaf.obj (Opposite.op U)
noncomputable abbrev JBMulLieSectionMorphismOf (z : JBMulLieSectionOf) : JBMulLieSectionOf :=
  let _ := z.g
  let _ := z.t
  let _ := z.ch
  let _ := z.l
  let η := smoothSheafCommGroup.compLeft 𝓘(ℝ) 𝓘(ℝ) 𝓘(ℝ) ℝ z.G z.G z.φ z.h
  { z with f := η.hom.app (Opposite.op z.U) z.f }
noncomputable abbrev JBMulLieSectionCompositionOf (z : JBMulLieSectionOf) : JBMulLieSectionOf :=
  let _ := z.g
  let _ := z.t
  let _ := z.ch
  let _ := z.l
  { z with f := ContMDiffMap.compLeftMonoidHom 𝓘(ℝ) z.U z.φ z.h z.f }
abbrev JBMulLieSectionUnderlyingOf (z : JBMulLieSectionOf) : Prop :=
  let _ := z.g
  let _ := z.t
  let _ := z.ch
  let _ := z.l
  (smoothSheafGroup 𝓘(ℝ) 𝓘(ℝ) ℝ z.G).presheaf.obj (Opposite.op z.U) =
    (smoothPresheafGroup 𝓘(ℝ) 𝓘(ℝ) ℝ z.G).obj (Opposite.op z.U)
abbrev JBMulLieSectionAbelianOf (z : JBMulLieSectionOf) : Prop :=
  let _ := z.g
  let _ := z.t
  let _ := z.ch
  let _ := z.l
  (smoothSheafCommGroup 𝓘(ℝ) 𝓘(ℝ) ℝ z.G).presheaf.obj (Opposite.op z.U) =
    (smoothPresheafCommGroup 𝓘(ℝ) 𝓘(ℝ) ℝ z.G).obj (Opposite.op z.U)
structure JBAddLieSectionOf where
  G : Type
  [g : AddCommGroup G]
  [t : TopologicalSpace G]
  [ch : ChartedSpace ℝ G]
  [l : LieAddGroup 𝓘(ℝ) ∞ G]
  φ : G →+ G
  h : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ φ
  U : TopologicalSpace.Opens (TopCat.of ℝ)
  f : (smoothSheafAddCommGroup 𝓘(ℝ) 𝓘(ℝ) ℝ G).presheaf.obj (Opposite.op U)
noncomputable abbrev JBAddLieSectionMorphismOf (z : JBAddLieSectionOf) : JBAddLieSectionOf :=
  let _ := z.g
  let _ := z.t
  let _ := z.ch
  let _ := z.l
  let η := smoothSheafAddCommGroup.compLeft 𝓘(ℝ) 𝓘(ℝ) 𝓘(ℝ) ℝ z.G z.G z.φ z.h
  { z with f := η.hom.app (Opposite.op z.U) z.f }
noncomputable abbrev JBAddLieSectionCompositionOf (z : JBAddLieSectionOf) : JBAddLieSectionOf :=
  let _ := z.g
  let _ := z.t
  let _ := z.ch
  let _ := z.l
  { z with f := ContMDiffMap.compLeftAddMonoidHom 𝓘(ℝ) z.U z.φ z.h z.f }
abbrev JBAddLieSectionUnderlyingOf (z : JBAddLieSectionOf) : Prop :=
  let _ := z.g
  let _ := z.t
  let _ := z.ch
  let _ := z.l
  (smoothSheafAddGroup 𝓘(ℝ) 𝓘(ℝ) ℝ z.G).presheaf.obj (Opposite.op z.U) =
    (smoothPresheafAddGroup 𝓘(ℝ) 𝓘(ℝ) ℝ z.G).obj (Opposite.op z.U)
abbrev JBAddLieSectionAbelianOf (z : JBAddLieSectionOf) : Prop :=
  let _ := z.g
  let _ := z.t
  let _ := z.ch
  let _ := z.l
  (smoothSheafAddCommGroup 𝓘(ℝ) 𝓘(ℝ) ℝ z.G).presheaf.obj (Opposite.op z.U) =
    (smoothPresheafAddCommGroup 𝓘(ℝ) 𝓘(ℝ) ℝ z.G).obj (Opposite.op z.U)
end
section IdentitySliceVertices
open CategoryTheory CategoryTheory.Limits Opposite
open Classical in
noncomputable abbrev JFIdSlVxQLimitOf {C : Type} [Leanify.Types.SmallCategory C] [Limits.HasLimits C] (S : JFFVaCovOf C) : Prop := (Limits.limit.isLimitToOver S.2).lift (limit.toUnder S.2) = 𝟙 _
open Classical in
noncomputable abbrev JFIdSlVxQColimitOf {C : Type} [Leanify.Types.SmallCategory C] [Limits.HasColimits C] (S : JFFVaCovOf C) : Prop := (Limits.colimit.isColimitToOver S.2).desc (colimit.toOver S.2) = 𝟙 _
end IdentitySliceVertices
section LiftedUniversalVertices
open CategoryTheory CategoryTheory.Limits Opposite
structure JFLfUnVxQLimitData (C : Type) [Leanify.Types.SmallCategory C] where
  J : JFCatSmallOf
  F : J ⥤ C
  t : Cone F
  h : IsLimit t
  X : C
  f : X ⟶ t.pt
abbrev JFLfUnVxQLimitInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFLfUnVxQLimitData C
open Classical in
noncomputable abbrev JFLfUnVxQLimitOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLfUnVxQLimitInputOf C) : Prop := (Under.isLimitToUnder S.h).lift S.t.toUnder = 𝟙 _ ∧ (Under.isLimitLiftCone S.t S.f S.h).lift (Under.liftCone S.t S.f) = 𝟙 _
structure JFLfUnVxQColimitData (C : Type) [Leanify.Types.SmallCategory C] where
  J : JFCatSmallOf
  F : J ⥤ C
  t : Cocone F
  h : IsColimit t
  X : C
  f : t.pt ⟶ X
abbrev JFLfUnVxQColimitInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFLfUnVxQColimitData C
open Classical in
noncomputable abbrev JFLfUnVxQColimitOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLfUnVxQColimitInputOf C) : Prop := (Over.isColimitToOver S.h).desc S.t.toOver = 𝟙 _ ∧ (Over.isColimitLiftCocone S.t S.f S.h).desc (Over.liftCocone S.t S.f) = 𝟙 _
end LiftedUniversalVertices
section NonemptyUniversalLifts
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNEmUnLfQLimitData (C : Type) [Leanify.Types.SmallCategory C] where
  J : JFCatSmallOf
  a : Nonempty J
  F : J ⥤ C
  X : C
  s : F ⟶ (Functor.const J).obj X
  t : Cone F
  p : t.pt ⟶ X
  w : ∀ j, t.π.app j ≫ s.app j = p
  h : IsLimit t
abbrev JFNEmUnLfQLimitInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNEmUnLfQLimitData C
open Classical in
noncomputable abbrev JFNEmUnLfQLimitOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNEmUnLfQLimitInputOf C) : Prop := letI := S.a; (Over.isLimitLiftCone S.F S.s S.t S.p S.w S.h).lift (Over.liftCone S.F S.s S.t S.p S.w) = 𝟙 _
structure JFNEmUnLfQColimitData (C : Type) [Leanify.Types.SmallCategory C] where
  J : JFCatSmallOf
  a : Nonempty J
  F : J ⥤ C
  X : C
  s : (Functor.const J).obj X ⟶ F
  t : Cocone F
  p : X ⟶ t.pt
  w : ∀ j, s.app j ≫ t.ι.app j = p
  h : IsColimit t
abbrev JFNEmUnLfQColimitInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNEmUnLfQColimitData C
open Classical in
noncomputable abbrev JFNEmUnLfQColimitOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNEmUnLfQColimitInputOf C) : Prop := letI := S.a; (Under.isColimitLiftCocone S.F S.s S.t S.p S.w S.h).desc (Under.liftCocone S.F S.s S.t S.p S.w) = 𝟙 _
end NonemptyUniversalLifts
section IndInclusionComparisons
open CategoryTheory CategoryTheory.Limits Opposite
structure JFIndIncCpQData (C : Type) [Leanify.Types.SmallCategory C] where
  I : JFCatSmallOf
  h : IsFiltered I
  F : I ⥤ C
  j : I
abbrev JFIndIncCpQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFIndIncCpQData C
open Classical in
noncomputable abbrev JFIndIncCpQYonedaOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFIndIncCpQInputOf C) : Prop := let e := Ind.yonedaCompInclusion (C := C); e.hom.app (S.F.obj S.j) ≫ e.inv.app (S.F.obj S.j) = 𝟙 _
open Classical in
noncomputable abbrev JFIndIncCpQLimitOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFIndIncCpQInputOf C) : Prop := letI := S.h; let e := Ind.limCompInclusion (C := C) (I := S.I); e.hom.app S.F ≫ e.inv.app S.F = 𝟙 _
end IndInclusionComparisons
section ProjectiveLiftEquations
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPrLfEqQPairData (C : Type) [Leanify.Types.SmallCategory C] [Abelian C] where
  X : C
  Y : C
  P : ProjectiveResolution X
  Q : ProjectiveResolution Y
  n : ℕ
  g : P.complex ⟶ Q.complex
  f : X ⟶ Y
  k : P.complex ⟶ Q.complex
  hg : g ≫ Q.π = P.π ≫ (ChainComplex.single₀ C).map f
  hk : k ≫ Q.π = P.π ≫ (ChainComplex.single₀ C).map f
abbrev JFPrLfEqQPairInputOf (C : Type) [Leanify.Types.SmallCategory C] [Abelian C] := JFPrLfEqQPairData C
open Classical in
noncomputable abbrev JFPrLfEqQPairOf {C : Type} [Leanify.Types.SmallCategory C] [Abelian C] (S : JFPrLfEqQPairInputOf C) : Prop := let h := ProjectiveResolution.liftHomotopy S.f S.g S.k S.hg S.hk; S.g.f S.n = dNext S.n h.hom + prevD S.n h.hom + S.k.f S.n
structure JFPrLfEqQZeroData (C : Type) [Leanify.Types.SmallCategory C] [Abelian C] where
  X : C
  Y : C
  P : ProjectiveResolution X
  Q : ProjectiveResolution Y
  n : ℕ
  g : P.complex ⟶ Q.complex
  hg : g ≫ Q.π = 0
abbrev JFPrLfEqQZeroInputOf (C : Type) [Leanify.Types.SmallCategory C] [Abelian C] := JFPrLfEqQZeroData C
open Classical in
noncomputable abbrev JFPrLfEqQZeroOf {C : Type} [Leanify.Types.SmallCategory C] [Abelian C] (S : JFPrLfEqQZeroInputOf C) : Prop := let h := ProjectiveResolution.liftHomotopyZero (P := S.P) (Q := S.Q) S.g S.hg; S.g.f S.n = dNext S.n h.hom + prevD S.n h.hom + (0 : S.P.complex ⟶ S.Q.complex).f S.n
end ProjectiveLiftEquations
section SetMonoidUnitMaps
open CategoryTheory CategoryTheory.Limits Opposite
open Classical in
noncomputable abbrev JFStMnUnQMonOf (S : JFIntMoSQInternalOf) : Prop := monTypeEquivalenceMon.unitIso.hom.app S ≫ monTypeEquivalenceMon.unitIso.inv.app S = 𝟙 _
open Classical in
noncomputable abbrev JFStMnUnQCommOf (S : JFIntCmSQInternalOf) : Prop := commMonTypeEquivalenceCommMon.unitIso.hom.app S ≫ commMonTypeEquivalenceCommMon.unitIso.inv.app S = 𝟙 _
abbrev JFStMnUnQGroupOf := CategoryTheory.CommGrp (Type)
open Classical in
noncomputable abbrev JFStMnUnQGrpOf (S : JFStMnUnQGroupOf) : Prop := commGrpTypeEquivalenceCommGrpForgetCommMon.hom.app S ≫ commGrpTypeEquivalenceCommGrpForgetCommMon.inv.app S = 𝟙 _
end SetMonoidUnitMaps
section ModuleMonoidConversions
open CategoryTheory CategoryTheory.Limits Opposite
abbrev JFMdMnCvQInternalOf (C : Type) [CommRing C] := CategoryTheory.Mon (ModuleCat.{0} C)
open Classical in
noncomputable abbrev JFMdMnCvQUnitOf {C : Type} [CommRing C] (S : JFMdMnCvQInternalOf C) : Prop := let e := (ModuleCat.monModuleEquivalenceAlgebra (R := C)).unitIso; e.hom.app S ≫ e.inv.app S = 𝟙 _
open Classical in
noncomputable abbrev JFMdMnCvQForgetOf {C : Type} [CommRing C] (S : JFMdMnCvQInternalOf C) : Prop := let e := (ModuleCat.monModuleEquivalenceAlgebraForget (R := C)); e.hom.app S ≫ e.inv.app S = 𝟙 _
end ModuleMonoidConversions
section SkeletalEquivalenceMaps
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSkEqMpQData (C : Type) [Leanify.Types.SmallCategory C] [MonoidalCategory C] where
  D : JFCatSmallOf
  [d : MonoidalCategory D]
  E : D ≌ C
  m : E.functor.Monoidal
  a : Skeletal D
  b : Skeletal C
  X : D
abbrev JFSkEqMpQInputOf (C : Type) [Leanify.Types.SmallCategory C] [MonoidalCategory C] := JFSkEqMpQData C
open Classical in
noncomputable abbrev JFSkEqMpQHomOf {C : Type} [Leanify.Types.SmallCategory C] [MonoidalCategory C] (S : JFSkEqMpQInputOf C) : C := letI := S.d; letI := S.m; letI := monoidOfSkeletalMonoidal S.a; letI := monoidOfSkeletalMonoidal S.b; (Skeletal.monoidHom S.E.functor S.a S.b) S.X
open Classical in
noncomputable abbrev JFSkEqMpQEquivOf {C : Type} [Leanify.Types.SmallCategory C] [MonoidalCategory C] (S : JFSkEqMpQInputOf C) : C := letI := S.d; letI := S.m; letI := monoidOfSkeletalMonoidal S.a; letI := monoidOfSkeletalMonoidal S.b; (Skeletal.mulEquiv S.E S.a S.b) S.X
end SkeletalEquivalenceMaps
section PlusSheafificationLifts
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPlShLfQData (C : Type) [Leanify.Types.SmallCategory C] where
  J : GrothendieckTopology C
  P : Cᵒᵖ ⥤ Type
  Q : Cᵒᵖ ⥤ Type
  f : P ⟶ Q
abbrev JFPlShLfQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFPlShLfQData C
open Classical in
noncomputable abbrev JFPlShLfQCompareOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPlShLfQInputOf C) : Prop := S.f ≫ (S.J.toPlusNatTrans (Type)).app S.Q = (S.J.toPlusNatTrans (Type)).app S.P ≫ (S.J.plusFunctor (Type)).map S.f
open Classical in
noncomputable abbrev JFPlShLfQIterateOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPlShLfQInputOf C) : Prop := S.J.plusMap (S.J.toPlus S.P) = S.J.toPlus (S.J.plusObj S.P)
abbrev JFPlShLfQSheafMapOf (C : Type) [Leanify.Types.SmallCategory C] := {S : JFPlShLfQData C // Presheaf.IsSheaf S.J S.Q}
open Classical in
noncomputable abbrev JFPlShLfQPlusOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPlShLfQSheafMapOf C) : Prop := S.1.J.toPlus S.1.P ≫ S.1.J.plusLift S.1.f S.2 = S.1.f
open Classical in
noncomputable abbrev JFPlShLfQSheafOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPlShLfQSheafMapOf C) : Prop := S.1.J.toSheafify S.1.P ≫ S.1.J.sheafifyLift S.1.f S.2 = S.1.f
end PlusSheafificationLifts
section PlusLimitTestLegs
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPlLmTstQDiagramData (C : Type) [Leanify.Types.SmallCategory C] where
  K : JFCatSmallOf
  F : K ⥤ Cᵒᵖ ⥤ Type
  J : GrothendieckTopology C
  X : C
  W : J.Cover X
  E : Cone (F ⋙ J.diagramFunctor (Type) X ⋙ (evaluation (J.Cover X)ᵒᵖ (Type)).obj (op W))
  i : W.Arrow
structure JFPlLmTstQPlusData (C : Type) [Leanify.Types.SmallCategory C] where
  K : JFCatSmallOf
  a : FinCategory K
  F : K ⥤ Cᵒᵖ ⥤ Type
  J : GrothendieckTopology C
  X : C
  S : Cone (F ⋙ J.plusFunctor (Type) ⋙ (evaluation Cᵒᵖ (Type)).obj (op X))
  k : K
abbrev JFPlLmTstQCoverOf (C : Type) [Leanify.Types.SmallCategory C] := JFPlLmTstQDiagramData C
open Classical in
noncomputable abbrev JFPlLmTstQDiagramOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPlLmTstQCoverOf C) : Prop := GrothendieckTopology.liftToDiagramLimitObj (J := S.J) (X := S.X) (W := op S.W) S.F S.E ≫ Multiequalizer.ι (S.W.index (limit S.F)) S.i = GrothendieckTopology.liftToDiagramLimitObjAux (J := S.J) (X := S.X) (W := op S.W) S.F S.E S.i
abbrev JFPlLmTstQFiniteOf (C : Type) [Leanify.Types.SmallCategory C] := JFPlLmTstQPlusData C
open Classical in
noncomputable abbrev JFPlLmTstQPlusOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPlLmTstQFiniteOf C) : Prop := letI := S.a; GrothendieckTopology.liftToPlusObjLimitObj (J := S.J) S.F S.X S.S ≫ (S.J.plusMap (limit.π S.F S.k)).app (op S.X) = S.S.π.app S.k
end PlusLimitTestLegs
section SubobjectVertexComparisons
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSbVxCpQInitialData (C : Type) [Leanify.Types.SmallCategory C] where
  a : HasInitial C
  b : InitialMonoClass C
  X : C
abbrev JFSbVxCpQInitialInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSbVxCpQInitialData C
open Classical in
noncomputable abbrev JFSbVxCpQInitialOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSbVxCpQInitialInputOf C) : Prop := letI := S.a; letI := S.b; let e := Subobject.botCoeIsoInitial (B := S.X); e.hom ≫ e.inv = 𝟙 _
structure JFSbVxCpQZeroData (C : Type) [Leanify.Types.SmallCategory C] where
  a : HasZeroObject C
  X : C
abbrev JFSbVxCpQZeroInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSbVxCpQZeroData C
open Classical in
noncomputable abbrev JFSbVxCpQZeroOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSbVxCpQZeroInputOf C) : Prop := letI := S.a; let e := Subobject.botCoeIsoZero (B := S.X); e.hom ≫ e.inv = 𝟙 _
structure JFSbVxCpQImageData (C : Type) [Leanify.Types.SmallCategory C] where
  a : HasImages C
  X : C
  Y : C
  f : X ⟶ Y
  S : Subobject X
abbrev JFSbVxCpQImageInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSbVxCpQImageData C
open Classical in
noncomputable abbrev JFSbVxCpQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSbVxCpQImageInputOf C) : Prop := letI := S.a; let e := Subobject.existsIsoImage S.f S.S; e.hom ≫ e.inv = 𝟙 _
end SubobjectVertexComparisons
section DiagonalPullbackMaps
open CategoryTheory CategoryTheory.Limits Opposite
structure JFDgPbMpQData (C : Type) [Leanify.Types.SmallCategory C] [HasPullbacks C] where
  X : C
  Y : C
  U : C
  V : C
  W : C
  f : X ⟶ Y
  i : U ⟶ Y
  g : V ⟶ pullback f i
  k : W ⟶ pullback f i
abbrev JFDgPbMpQInputOf (C : Type) [Leanify.Types.SmallCategory C] [Limits.HasPullbacks C] := JFDgPbMpQData C
open Classical in
noncomputable abbrev JFDgPbMpQForwardOf {C : Type} [Leanify.Types.SmallCategory C] [Limits.HasPullbacks C] (S : JFDgPbMpQInputOf C) : Prop := Limits.pullbackDiagonalMapIso.hom S.f S.i S.g S.k ≫ Limits.pullbackDiagonalMapIso.inv S.f S.i S.g S.k = 𝟙 _
open Classical in
noncomputable abbrev JFDgPbMpQReverseOf {C : Type} [Leanify.Types.SmallCategory C] [Limits.HasPullbacks C] (S : JFDgPbMpQInputOf C) : Prop := Limits.pullbackDiagonalMapIso.inv S.f S.i S.g S.k ≫ Limits.pullbackDiagonalMapIso.hom S.f S.i S.g S.k = 𝟙 _
end DiagonalPullbackMaps
section LocalizerArrowComparisons
open CategoryTheory CategoryTheory.Limits Opposite
structure JFLcArCpQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : JFCatSmallOf
  W : MorphismProperty C
  V : MorphismProperty D
  F : LocalizerMorphism W V
  a : F.functor.IsEquivalence
  b : F.IsInduced
  c : V.RespectsIso
  f : Arrow C
abbrev JFLcArCpQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFLcArCpQData C
open Classical in
noncomputable abbrev JFLcArCpQInverseOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLcArCpQInputOf C) : Prop := letI := S.a; letI := S.b; letI := S.c; let e : 𝟭 C ≅ S.F.functor ⋙ S.F.inv.functor := S.F.functor.asEquivalence.unitIso; e.hom.app S.f.left ≫ e.inv.app S.f.left = 𝟙 _
open Classical in
noncomputable abbrev JFLcArCpQArrowOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLcArCpQInputOf C) : Prop := letI := S.a; let e := Arrow.isoOfNatIso S.F.functor.asEquivalence.unitIso S.f; e.hom ≫ e.inv = 𝟙 _
end LocalizerArrowComparisons
section FilteredCoconeCriteria
open CategoryTheory CategoryTheory.Limits Opposite
structure JFFtCcCrQCommonData (C : Type) [Leanify.Types.SmallCategory C] where
  F : C ⥤ Type
  t : Cocone F
  s : ∀ x : t.pt, ∃ i xi, x = t.ι.app i xi
  h : ∀ i j xi xj, t.ι.app i xi = t.ι.app j xj → ∃ (k : C) (f : i ⟶ k) (g : j ⟶ k), F.map f xi = F.map g xj
abbrev JFFtCcCrQCommonInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFFtCcCrQCommonData C
open Classical in
noncomputable abbrev JFFtCcCrQCommonOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFtCcCrQCommonInputOf C) : Prop := (Limits.Types.FilteredColimit.isColimitOf S.F S.t S.s S.h).desc S.t = 𝟙 _
structure JFFtCcCrQSameData (C : Type) [Leanify.Types.SmallCategory C] where
  a : IsFilteredOrEmpty C
  F : C ⥤ Type
  t : Cocone F
  s : ∀ x : t.pt, ∃ i xi, x = t.ι.app i xi
  h : ∀ i x y, t.ι.app i x = t.ι.app i y → ∃ (k : C) (f : i ⟶ k), F.map f x = F.map f y
abbrev JFFtCcCrQSameInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFFtCcCrQSameData C
open Classical in
noncomputable abbrev JFFtCcCrQSameOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFtCcCrQSameInputOf C) : Prop := letI := S.a; (Limits.Types.FilteredColimit.isColimitOf' S.F S.t S.s S.h).desc S.t = 𝟙 _
end FilteredCoconeCriteria
section UncurriedUniversalCones
open CategoryTheory CategoryTheory.Limits Opposite
structure JFUnCuUnQConeData (C : Type) [Leanify.Types.SmallCategory C] where
  J : JFCatSmallOf
  K : JFCatSmallOf
  F : J ⥤ K ⥤ C
  D : DiagramOfCones F
  h : ∀ j, IsLimit (D.obj j)
  t : Cone (Functor.uncurry.obj F)
  p : IsLimit t
abbrev JFUnCuUnQConeInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFUnCuUnQConeData C
open Classical in
noncomputable abbrev JFUnCuUnQConeOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFUnCuUnQConeInputOf C) : Prop := (coneOfConeUncurryIsLimit (D := S.D) S.h S.p).lift (coneOfConeUncurry (D := S.D) S.h S.t) = 𝟙 _
structure JFUnCuUnQCoconeData (C : Type) [Leanify.Types.SmallCategory C] where
  J : JFCatSmallOf
  K : JFCatSmallOf
  F : J ⥤ K ⥤ C
  D : DiagramOfCocones F
  h : ∀ j, IsColimit (D.obj j)
  t : Cocone (Functor.uncurry.obj F)
  p : IsColimit t
abbrev JFUnCuUnQCoconeInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFUnCuUnQCoconeData C
open Classical in
noncomputable abbrev JFUnCuUnQCoconeOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFUnCuUnQCoconeInputOf C) : Prop := (coconeOfCoconeUncurryIsColimit (D := S.D) S.h S.p).desc (coconeOfCoconeUncurry (D := S.D) S.h S.t) = 𝟙 _
end UncurriedUniversalCones
section CofilteredLimitTests
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCfLmTsQData (C : Type) [Leanify.Types.SmallCategory C] where
  J : JFCatSmallOf
  a : IsCofilteredOrEmpty J
  j : J
  F : J ⥤ C
  t : Cone F
  h : IsLimit t
abbrev JFCfLmTsQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCfLmTsQData C
open Classical in
noncomputable abbrev JFCfLmTsQPostOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCfLmTsQInputOf C) : Prop := letI := S.a; (Over.isLimitConePost S.j S.h).lift ((Over.conePost S.F S.j).obj S.t) = 𝟙 _
open Classical in
noncomputable abbrev JFCfLmTsQReflectOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCfLmTsQInputOf C) : Prop := let e := Limits.Cone.isLimitCoyonedaEquiv S.t; e.symm (e S.h) = S.h
end CofilteredLimitTests
section ProductCoconeMaps
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPrCcMpQProd (C : Type) [Leanify.Types.SmallCategory C] where
  α : Type
  I : α → JFCatSmallOf
  F : ∀ i, I i ⥤ C
  t : ∀ i, Cocone (F i)
  u : ∀ i, Cocone (F i)
  e : ∀ i, t i ≅ u i
  a : HasProductsOfShape α C
structure JFPrCcMpQEval (C : Type) [Leanify.Types.SmallCategory C] where
  α : Type
  I : α → JFCatSmallOf
  D : JFCatSmallOf
  X : D
  F : ∀ i, I i ⥤ D ⥤ C
  t : ∀ i, Cocone (F i)
  a : HasProductsOfShape α C
abbrev JFPrCcMpQProductInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFPrCcMpQProd C
open Classical in
noncomputable abbrev JFPrCcMpQProductOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPrCcMpQProductInputOf C) : Prop := letI := S.a; let e := Limits.coconePointwiseProductIso S.F S.e; e.hom ≫ e.inv = 𝟙 _
abbrev JFPrCcMpQEvaluationInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFPrCcMpQEval C
open Classical in
noncomputable abbrev JFPrCcMpQEvaluationOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPrCcMpQEvaluationInputOf C) : Prop := letI := S.a; let e := Limits.evaluationCoconePointwiseProductIso S.F S.X S.t; e.hom ≫ e.inv = 𝟙 _
end ProductCoconeMaps
section PresheafFiberComparisons
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPrFbCpQData (C : Type) [Leanify.Types.SmallCategory C] where
  J : GrothendieckTopology C
  N : JFCatSmallOf
  a : IsCofiltered N
  b : InitiallySmall.{0} N
  p : N ⥤ C
  hp : ∀ ⦃X : C⦄ (R : Sieve X) (_ : R ∈ J X) ⦃U : N⦄ (f : p.obj U ⟶ X),
    ∃ (Y : C) (g : Y ⟶ X) (_ : R g) (V : N) (q : V ⟶ U) (t : p.obj V ⟶ Y),
      t ≫ g = p.map q ≫ f
  P : Cᵒᵖ ⥤ Type
abbrev JFPrFbCpQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFPrFbCpQData C
open Classical in
noncomputable abbrev JFPrFbCpQFiberOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPrFbCpQInputOf C) : Prop := letI := S.a; letI := S.b; (GrothendieckTopology.Point.isColimitPresheafFiberOfIsCofilteredCocone.{0} S.p (J := S.J) S.hp S.P).desc (GrothendieckTopology.Point.presheafFiberOfIsCofilteredCocone.{0} S.p (J := S.J) S.hp S.P) = 𝟙 _
open Classical in
noncomputable abbrev JFPrFbCpQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPrFbCpQInputOf C) : Prop := let e := Presheaf.sheafificationIsoImagePresheaf S.J S.P; e.hom ≫ e.inv = 𝟙 _
end PresheafFiberComparisons
section SetTensorMaps
open CategoryTheory CategoryTheory.Limits Opposite
structure JFStTnMpQData where
  X : Type
  Y : Type
  Z : Type
  f : (MonoidalCategory.tensorLeft X).obj Y ⟶ Z
abbrev JFStTnMpQInputOf := JFStTnMpQData
open Classical in
noncomputable abbrev JFStTnMpQProductOf (S : JFStTnMpQInputOf) : Prop := let e := Limits.Types.binaryProductIsoProd.app S.X; e.hom.app S.Y ≫ e.inv.app S.Y = 𝟙 _
open Classical in
noncomputable abbrev JFStTnMpQCurryOf (S : JFStTnMpQInputOf) : Prop := let e := (CategoryTheory.Types.tensorProductAdjunction S.X).homEquiv S.Y S.Z; e.symm (e S.f) = S.f
end SetTensorMaps
section SetPowerComparisons
open CategoryTheory CategoryTheory.Limits Opposite
structure JFStPwCpQPowerData (C : Type) [Leanify.Types.SmallCategory C] [MonoidalCategory C] where
  F : Type ⥤ C
  h : F.Monoidal
  n : ℕ
  X : Type
structure JFStPwCpQDiagramData (C : Type) [Leanify.Types.SmallCategory C] where
  h : IsConnected C
  F : C ⥤ Type
abbrev JFStPwCpQInputOf (C : Type) [Leanify.Types.SmallCategory C] [MonoidalCategory C] := JFStPwCpQPowerData C
open Classical in
noncomputable abbrev JFStPwCpQPowerOf {C : Type} [Leanify.Types.SmallCategory C] [MonoidalCategory C] (S : JFStPwCpQInputOf C) : Prop := letI := S.h; let e := MonoidalFunctor.mapPi S.F S.n S.X; e.hom ≫ e.inv = 𝟙 _
abbrev JFStPwCpQDiagramOf (C : Type) [Leanify.Types.SmallCategory C] := JFStPwCpQDiagramData C
open Classical in
noncomputable abbrev JFStPwCpQSectionOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFStPwCpQDiagramOf C) : Prop := let e := Limits.Types.limNatIsoSectionsFunctor (J := C); e.hom.app S.F ≫ e.inv.app S.F = 𝟙 _
open Classical in
noncomputable abbrev JFStPwCpQUnitOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFStPwCpQDiagramOf C) : Prop := letI := S.h; (Limits.Types.isColimitPUnitCocone.{0} C).desc (Limits.Types.pUnitCocone.{0} C) = 𝟙 _
end SetPowerComparisons

section
structure JBMultiTensorOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  ι : Type
  x : ι → E
  y : ι → E
  e : ι ≃ ι
  a : ι → E ≃ₗ[ℝ] E
  b : ι → E →ₗ[ℝ] E →ₗ[ℝ] E
  f : MultilinearMap ℝ (fun _ : ι => E) ℝ
  r : ℝ
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBMultiTensorLiftOf (z : JBMultiTensorOf E) : ℝ :=
  PiTensorProduct.lift z.f (PiTensorProduct.tprod ℝ z.x)
noncomputable abbrev JBMultiTensorDirectOf (z : JBMultiTensorOf E) : ℝ :=
  z.f z.x
noncomputable abbrev JBMultiTensorWeightOf (z : JBMultiTensorOf E) : Prop :=
  (PiTensorProduct.tprodCoeff ℝ z.r z.x) = z.r • (PiTensorProduct.tprod ℝ z.x)
noncomputable abbrev JBMultiTensorPresentationOf (z : JBMultiTensorOf E) : Prop :=
  (PiTensorProduct.lifts (PiTensorProduct.tprodCoeff ℝ z.r z.x)).Nonempty
noncomputable abbrev JBMultiTensorAdditiveOf (z : JBMultiTensorOf E) : Prop :=
  PiTensorProduct.liftAux z.f (PiTensorProduct.tprodCoeff ℝ z.r z.x) = z.r • z.f z.x
noncomputable abbrev JBMultiTensorReindexOf (z : JBMultiTensorOf E) : Prop :=
  PiTensorProduct.reindex ℝ (fun _ : z.ι => E) z.e (PiTensorProduct.tprod ℝ z.x) = PiTensorProduct.tprod ℝ (fun j => z.x (z.e.symm j))
noncomputable abbrev JBMultiTensorCongrOf (z : JBMultiTensorOf E) : Prop :=
  PiTensorProduct.congr z.a (PiTensorProduct.tprod ℝ z.x) = PiTensorProduct.tprod ℝ (fun i => z.a i (z.x i))
noncomputable abbrev JBMultiTensorMapOf (z : JBMultiTensorOf E) : Prop :=
  PiTensorProduct.map (fun i => (z.a i).toLinearMap) (PiTensorProduct.tprod ℝ z.x) = PiTensorProduct.tprod ℝ (fun i => z.a i (z.x i))
noncomputable abbrev JBMultiTensorMonoidOf (z : JBMultiTensorOf E) : Prop :=
  PiTensorProduct.mapMonoidHom (fun i => (z.a i).toLinearMap) = PiTensorProduct.map (fun i => (z.a i).toLinearMap)
noncomputable abbrev JBMultiTensorMultilinearOf (z : JBMultiTensorOf E) : Prop :=
  PiTensorProduct.mapMultilinear ℝ (fun _ : z.ι => E) (fun _ : z.ι => E) (fun i => (z.a i).toLinearMap) = PiTensorProduct.map (fun i => (z.a i).toLinearMap)
noncomputable abbrev JBMultiTensorHomOf (z : JBMultiTensorOf E) : Prop :=
  PiTensorProduct.piTensorHomMap (PiTensorProduct.tprod ℝ (fun i => (z.a i).toLinearMap)) (PiTensorProduct.tprod ℝ z.x) = PiTensorProduct.tprod ℝ (fun i => z.a i (z.x i))
noncomputable abbrev JBMultiTensorBilinOf (z : JBMultiTensorOf E) : Prop :=
  PiTensorProduct.map₂ z.b (PiTensorProduct.tprod ℝ z.x) (PiTensorProduct.tprod ℝ z.y) = PiTensorProduct.tprod ℝ (fun i => z.b i (z.x i) (z.y i))
noncomputable abbrev JBMultiTensorHomTwoOf (z : JBMultiTensorOf E) : Prop :=
  PiTensorProduct.piTensorHomMap₂ (PiTensorProduct.tprod ℝ z.b) (PiTensorProduct.tprod ℝ z.x) (PiTensorProduct.tprod ℝ z.y) = PiTensorProduct.tprod ℝ (fun i => z.b i (z.x i) (z.y i))

end
section
open MeasureTheory TopologicalSpace ContDiffMapSupportedIn
structure JBTestCompactOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  K : Compacts ℝ
  L : Compacts ℝ
  h : K ≤ L
  f : ContDiffMapSupportedIn ℝ E ⊤ K
  g : ℝ → E
  hg : ContDiff ℝ ((⊤ : ENat) : WithTop ENat) g
  μ : Measure ℝ
  hi : IntegrableOn g K μ
  B : E →L[ℝ] E →L[ℝ] ℝ
  T : E →L[ℝ] E
  x : ℝ
  n : ℕ
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBTestCompactValueOf (z : JBTestCompactOf E) : E :=
  z.f z.x
noncomputable abbrev JBTestCompactBoundedOf (z : JBTestCompactOf E) : E :=
  toBoundedContinuousFunctionCLM ℝ z.f z.x
noncomputable abbrev JBTestCompactForgetOf (z : JBTestCompactOf E) : Prop :=
  toBoundedContinuousFunctionLM ℝ z.f z.x = z.f z.x
noncomputable abbrev JBTestCompactCopyOf (z : JBTestCompactOf E) : Prop :=
  z.f.copy (ContDiffMapSupportedIn.Simps.coe z.f) rfl = z.f
noncomputable abbrev JBTestCompactSupportOf (z : JBTestCompactOf E) : Prop :=
  ContDiffMapSupportedIn.of_support_subset z.f.contDiff z.f.support_subset = z.f
noncomputable abbrev JBTestCompactLargerOf (z : JBTestCompactOf E) : Prop :=
  ⇑(monoCLM ℝ z.f : ContDiffMapSupportedIn ℝ E ⊤ z.L) = z.f
noncomputable abbrev JBTestCompactFirstOf (z : JBTestCompactOf E) : Prop :=
  fderivCLM ℝ ⊤ ⊤ z.f = fderivLM ℝ ⊤ ⊤ z.f
noncomputable abbrev JBTestCompactHigherOf (z : JBTestCompactOf E) : Prop :=
  structureMapCLM ℝ ⊤ z.n z.f = toBoundedContinuousFunctionLM ℝ (iteratedFDerivLM ℝ ⊤ 0 z.n z.f)
noncomputable abbrev JBTestCompactStructureOf (z : JBTestCompactOf E) : Prop :=
  structureMapCLM ℝ ⊤ z.n z.f = structureMapLM ℝ ⊤ z.n z.f
noncomputable abbrev JBTestCompactPostOf (z : JBTestCompactOf E) : Prop :=
  postcompCLM z.T z.f = postcompLM z.T z.f
noncomputable abbrev JBTestCompactBilinOf (z : JBTestCompactOf E) : Prop :=
  bilinLeftCLM (n := ⊤) z.B z.hg z.f z.x = z.B (z.f z.x) (z.g z.x)
noncomputable abbrev JBTestCompactIntegralOf (z : JBTestCompactOf E) : ℝ :=
  integralAgainstBilinCLM z.B z.μ z.g z.f
noncomputable abbrev JBTestCompactLinearOf (z : JBTestCompactOf E) : ℝ :=
  integralAgainstBilinLM z.B z.μ z.g z.f

end
section
open Filter RestrictedProduct
structure JBRestrictedRingOf (R : Type) [Ring R] where
  ι : Type
  [dec : DecidableEq ι]
  A : ι → Subring R
  x : RestrictedProduct (fun _ : ι => R) (fun i => (A i : Set R)) cofinite
  y : ∀ i, A i
  i : ι
  r : R
  F : Filter ι
  hF : F ≤ cofinite
  f : ι → ι
  hf : Tendsto f cofinite cofinite
  T : ι → R →+* R
  hT : ∀ᶠ j in cofinite, Set.MapsTo (T j) (A (f j)) (A j)
  h : ∀ᶠ j in cofinite, Set.MapsTo (T j) (A j) (A j)
variable {R : Type} [Ring R]
noncomputable abbrev JBRestrictedRingRingOf (z : JBRestrictedRingOf R) : R :=
  evalRingHom (B := z.A) (fun _ : z.ι => R) z.i z.x
noncomputable abbrev JBRestrictedRingMonoidOf (z : JBRestrictedRingOf R) : R :=
  evalMonoidHom (B := z.A) (fun _ : z.ι => R) z.i z.x
noncomputable abbrev JBRestrictedRingAddOf (z : JBRestrictedRingOf R) : R :=
  evalAddMonoidHom (B := z.A) (fun _ : z.ι => R) z.i z.x
noncomputable abbrev JBRestrictedRingCoeOf (z : JBRestrictedRingOf R) : Prop :=
  coeMonoidHom (R := (fun _ : z.ι => R)) (B := z.A) z.x = coeAddMonoidHom (R := (fun _ : z.ι => R)) (B := z.A) z.x
noncomputable abbrev JBRestrictedRingInclusionOf (z : JBRestrictedRingOf R) : Prop :=
  inclusion (fun _ : z.ι => R) (fun i => (z.A i : Set R)) z.hF z.x z.i = z.x z.i
noncomputable abbrev JBRestrictedRingStructureOf (z : JBRestrictedRingOf R) : Prop :=
  structureMap (fun _ : z.ι => R) (fun i => (z.A i : Set R)) Filter.cofinite z.y = RestrictedProduct.mk (fun i => (z.y i).val) (.of_forall fun i => (z.y i).property)
noncomputable abbrev JBRestrictedRingSingleOf (z : JBRestrictedRingOf R) : Prop :=
  let _ := z.dec
  singleAddMonoidHom (G := (fun _ : z.ι => R)) z.A z.i z.r = RestrictedProduct.single (G := (fun _ : z.ι => R)) z.A z.i z.r
noncomputable abbrev JBRestrictedRingMulSingleOf (z : JBRestrictedRingOf R) : Prop :=
  let _ := z.dec
  mulSingleMonoidHom (G := (fun _ : z.ι => R)) z.A z.i z.r = RestrictedProduct.mulSingle (G := (fun _ : z.ι => R)) z.A z.i z.r
noncomputable abbrev JBRestrictedRingMapOf (z : JBRestrictedRingOf R) : Prop :=
  RestrictedProduct.map (G := (fun _ : z.ι => R)) (H := (fun _ : z.ι => R)) (C := (fun i => (z.A i : Set R))) (D := (fun i => (z.A i : Set R))) (fun j => z.T j) z.h z.x z.i = z.T z.i (z.x z.i)
noncomputable abbrev JBRestrictedRingAlongOf (z : JBRestrictedRingOf R) : Prop :=
  mapAlong (fun _ : z.ι => R) (fun _ : z.ι => R) (A₁ := (fun i => (z.A i : Set R))) (A₂ := (fun i => (z.A i : Set R))) z.f z.hf (fun j => z.T j) z.hT z.x = mapAlongRingHom (fun _ : z.ι => R) (fun _ : z.ι => R) (B₁ := z.A) (B₂ := z.A) z.f z.hf z.T z.hT z.x
noncomputable abbrev JBRestrictedRingAlongAddOf (z : JBRestrictedRingOf R) : Prop :=
  mapAlongAddMonoidHom (fun _ : z.ι => R) (fun _ : z.ι => R) (B₁ := z.A) (B₂ := z.A) z.f z.hf (fun j => (z.T j).toAddMonoidHom) z.hT z.x z.i = z.T z.i (z.x (z.f z.i))
noncomputable abbrev JBRestrictedRingAlongMulOf (z : JBRestrictedRingOf R) : Prop :=
  mapAlongMonoidHom (fun _ : z.ι => R) (fun _ : z.ι => R) (B₁ := z.A) (B₂ := z.A) z.f z.hf (fun j => (z.T j).toMonoidHom) z.hT z.x z.i = z.T z.i (z.x (z.f z.i))

end
section
structure JBPathSquareOf (X : Type) [TopologicalSpace X] where
  a : X
  b : X
  c : X
  d : X
  h : d = a
  p : Path a b
  q : Path a b
  u : Path b c
  v : Path b c
  H : Path.Homotopy p q
  G : Path.Homotopy u v
  f : ContinuousMap X X
  g : ContinuousMap unitInterval unitInterval
  g₀ : g 0 = 0
  g₁ : g 1 = 1
  t : unitInterval
variable {X : Type} [TopologicalSpace X]
noncomputable abbrev JBPathSquareStartOf (z : JBPathSquareOf X) : X :=
  Path.Homotopy.eval z.H 0 z.t
noncomputable abbrev JBPathSquarePathOf (z : JBPathSquareOf X) : X :=
  z.p z.t
noncomputable abbrev JBPathSquareVerticalOf (z : JBPathSquareOf X) : Prop :=
  Path.Homotopy.symm (Path.Homotopy.symm z.H) = z.H
noncomputable abbrev JBPathSquareTransOf (z : JBPathSquareOf X) : Prop :=
  Path.Homotopy.eval (Path.Homotopy.trans z.H (Path.Homotopy.symm z.H)) 1 = z.p
noncomputable abbrev JBPathSquareHcompOf (z : JBPathSquareOf X) : Prop :=
  Path.Homotopy.eval (Path.Homotopy.hcomp z.H z.G) 1 = z.q.trans z.v
noncomputable abbrev JBPathSquareReparamOf (z : JBPathSquareOf X) : Prop :=
  Path.Homotopy.eval (Path.Homotopy.reparam z.p z.g z.g.continuous z.g₀ z.g₁) 1 = z.p.reparam z.g z.g.continuous z.g₀ z.g₁
noncomputable abbrev JBPathSquareCastOf (z : JBPathSquareOf X) : Prop :=
  Path.Homotopy.cast z.H (Path.Homotopy.eval_zero z.H).symm (Path.Homotopy.eval_one z.H).symm (z.t,z.t) = z.H (z.t,z.t)
noncomputable abbrev JBPathSquareConstantOf (z : JBPathSquareOf X) : Prop :=
  Path.Homotopy.eval (Path.Homotopy.refl z.p) z.t = z.p
noncomputable abbrev JBPathSquareMapOf (z : JBPathSquareOf X) : Prop :=
  Path.Homotopic.Quotient.map (Path.Homotopic.Quotient.mk z.p) z.f = Path.Homotopic.Quotient.mk (z.q.map z.f.continuous)
noncomputable abbrev JBPathSquareUnitOf (z : JBPathSquareOf X) : Prop :=
  Path.Homotopic.Quotient.mk (Path.refl z.a) = Path.Homotopic.Quotient.refl z.a
noncomputable abbrev JBPathSquareReverseOf (z : JBPathSquareOf X) : Prop :=
  Path.Homotopic.Quotient.symm (Path.Homotopic.Quotient.mk z.p) = Path.Homotopic.Quotient.mk z.q.symm
noncomputable abbrev JBPathSquareConcatOf (z : JBPathSquareOf X) : Prop :=
  Path.Homotopic.Quotient.trans (Path.Homotopic.Quotient.mk z.p) (Path.Homotopic.Quotient.mk z.u) = Path.Homotopic.Quotient.mk (z.q.trans z.v)
noncomputable abbrev JBPathSquareEndpointOf (z : JBPathSquareOf X) : Prop :=
  Path.Homotopic.Quotient.cast (Path.Homotopic.Quotient.mk z.p) z.h rfl = Path.Homotopic.Quotient.mk (z.q.cast z.h rfl)

end
section
structure JBPartialExtensionOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  f : E →ₗ.[ℝ] E
  hf : f.ker = ⊥
  u : f.domain
  x : E
  hx : x ∉ f.domain
  y : E
  T : E →ₗ[ℝ] E
  S : Submodule ℝ E
  v : S
  c : Set (E →ₗ.[ℝ] E)
  hc : DirectedOn (· ≤ ·) c
  hm : f ∈ c
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBPartialExtensionImageOf (z : JBPartialExtensionOf E) : E :=
  z.f.supSpanSingleton z.x z.y z.hx ⟨z.x, Submodule.mem_sup_right <| Submodule.mem_span_singleton_self _⟩
noncomputable abbrev JBPartialExtensionValueOf (z : JBPartialExtensionOf E) : E :=
  z.y
noncomputable abbrev JBPartialExtensionDomainOf (z : JBPartialExtensionOf E) : Prop :=
  (z.f.supSpanSingleton z.x z.y z.hx).domain = z.f.domain ⊔ Submodule.span ℝ {z.x}
noncomputable abbrev JBPartialExtensionRestrictOf (z : JBPartialExtensionOf E) : Prop :=
  z.f.domRestrict z.S ≤ z.f
noncomputable abbrev JBPartialExtensionDirectedOf (z : JBPartialExtensionOf E) : Prop :=
  z.f ≤ LinearPMap.sSup z.c z.hc
noncomputable abbrev JBPartialExtensionInverseOf (z : JBPartialExtensionOf E) : Prop :=
  z.f.inverse.toFun.range = z.f.domain
noncomputable abbrev JBPartialExtensionZeroOf (z : JBPartialExtensionOf E) : Prop :=
  z.f.eqLocus 0 = ⊥
noncomputable abbrev JBPartialExtensionFirstOf (z : JBPartialExtensionOf E) : Prop :=
  LinearPMap.fst z.f.domain z.S ⟨(z.u.val, z.v.val), z.u.property, z.v.property⟩ = z.u.val
noncomputable abbrev JBPartialExtensionSecondOf (z : JBPartialExtensionOf E) : Prop :=
  LinearPMap.snd z.f.domain z.S ⟨(z.u.val, z.v.val), z.u.property, z.v.property⟩ = z.v.val
noncomputable abbrev JBPartialExtensionCoprodOf (z : JBPartialExtensionOf E) : Prop :=
  z.f.coprod (z.T.toPMap z.S) ⟨(z.u.val, z.v.val), z.u.property, z.v.property⟩ = z.f z.u + z.T z.v.val
noncomputable abbrev JBPartialExtensionPostOf (z : JBPartialExtensionOf E) : Prop :=
  z.T.compPMap z.f z.u = z.T (z.f z.u)
noncomputable abbrev JBPartialExtensionCompOf (z : JBPartialExtensionOf E) : Prop :=
  (z.T.toPMap ⊤).comp z.f (fun _ => Submodule.mem_top) z.u = z.T (z.f z.u)
noncomputable abbrev JBPartialExtensionCodOf (z : JBPartialExtensionOf E) : Prop :=
  (z.f.codRestrict z.f.toFun.range (fun u => ⟨u, rfl⟩) z.u).val = z.f z.u

end
section ConicalPullbackTests
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCnPbTsQTest (C : Type) [Leanify.Types.SmallCategory C] where
  V : JFCatSmallOf
  [m : MonoidalCategory V]
  [e : EnrichedOrdinaryCategory V C]
  h : Enriched.HasConicalPullbacks V C
  X : C
  Y : C
  Z : C
  f : X ⟶ Z
  g : Y ⟶ Z
structure JFCnPbTsQWeighted (C : Type) [Leanify.Types.SmallCategory C] where
  J : JFCatSmallOf
  F : J ⥤ C
  W : J ⥤ Type
  h : Functor.HasWeightedLimFlipObj.{0} F
abbrev JFCnPbTsQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCnPbTsQTest C
open Classical in
noncomputable abbrev JFCnPbTsQPullbackOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCnPbTsQInputOf C) : Prop := letI := S.m; letI := S.e; Enriched.HasConicalPullback S.V S.f S.g
abbrev JFCnPbTsQWeightsOf (C : Type) [Leanify.Types.SmallCategory C] := JFCnPbTsQWeighted C
open Classical in
noncomputable abbrev JFCnPbTsQFlipOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCnPbTsQWeightsOf C) : Prop := letI := S.h; let e := Functor.weightedLimFlipObjIso.{0} S.F; e.hom.app (op S.W) ≫ e.inv.app (op S.W) = 𝟙 _
end ConicalPullbackTests
section YonedaExtensionComparisons
open CategoryTheory CategoryTheory.Limits Opposite
structure JFYnExCpQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : JFCatSmallOf
  F : C ⥤ D
  a : uliftYoneda.{0}.HasPointwiseLeftKanExtension F
  L : (Cᵒᵖ ⥤ Type) ⥤ D
  e : F ≅ uliftYoneda.{0} ⋙ L
  b : PreservesColimitsOfSize.{0,0} L
abbrev JFYnExCpQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFYnExCpQData C
open Classical in
noncomputable abbrev JFYnExCpQExtensionOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFYnExCpQInputOf C) : Prop := letI := S.a; let e := Presheaf.isExtensionAlongULiftYoneda.{0} S.F; e.hom ≫ e.inv = 𝟙 _
open Classical in
noncomputable abbrev JFYnExCpQUniqueOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFYnExCpQInputOf C) : Prop := letI := S.a; letI := S.b; let e := Presheaf.uniqueExtensionAlongULiftYoneda.{0} S.L S.e; e.hom ≫ e.inv = 𝟙 _
end YonedaExtensionComparisons
section InternalHomComparisons
open CategoryTheory CategoryTheory.Limits Opposite
open MonoidalCategory
open scoped CategoryTheory.MonoidalClosed
structure JFIHmCpQIdealData (C : Type) [Leanify.Types.SmallCategory C] where
  [a : CartesianMonoidalCategory C]
  [b : MonoidalClosed C]
  D : JFCatSmallOf
  i : D ⥤ C
  r : Reflective i
  e : ExponentialIdeal i
  X : C
structure JFIHmCpQTensorData (C : Type) [Leanify.Types.SmallCategory C] [MonoidalCategory C] where
  [m : MonoidalClosed C]
  J : JFCatSmallOf
  h : ∀ F G : J ⥤ C, Enriched.FunctorCategory.HasFunctorEnrichedHom C F G
  t : ∀ F G : J ⥤ C, Enriched.FunctorCategory.HasEnrichedHom C F G
  F : J ⥤ C
  G : J ⥤ C
  H : J ⥤ C
  f : F ⊗ G ⟶ H
abbrev JFIHmCpQIdealInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFIHmCpQIdealData C
open Classical in
noncomputable abbrev JFIHmCpQIdealOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFIHmCpQIdealInputOf C) : Prop := letI := S.a; letI := S.b; letI := S.r; letI := S.e; let e := exponentialIdealReflective S.i S.X; e.hom ≫ e.inv = 𝟙 _
abbrev JFIHmCpQTensorInputOf (C : Type) [Leanify.Types.SmallCategory C] [MonoidalCategory C] := JFIHmCpQTensorData C
open Classical in
noncomputable abbrev JFIHmCpQAdjOf {C : Type} [Leanify.Types.SmallCategory C] [MonoidalCategory C] (S : JFIHmCpQTensorInputOf C) : Prop := letI := S.m; letI := S.h; letI := S.t; let e := (MonoidalClosed.FunctorCategory.adj S.F).homEquiv S.G S.H; e.symm (e S.f) = S.f
end InternalHomComparisons
section IntegerShiftComposites
open CategoryTheory CategoryTheory.Limits Opposite
structure JFInShCmQData (C : Type) [Leanify.Types.SmallCategory C] [Preadditive C] where
  D : JFCatSmallOf
  E : JFCatSmallOf
  [a : HasShift D ℤ]
  [b : HasShift E ℤ]
  [c : HasShift C ℤ]
  [h : ∀ n : ℤ, (shiftFunctor C n).Additive]
  F : D ⥤ E ⥤ C
  G : D ⥤ E ⥤ C
  H : D ⥤ E ⥤ C
  [p : F.CommShift₂Int]
  [q : G.CommShift₂Int]
  [r : H.CommShift₂Int]
  f : F ⟶ G
  g : G ⟶ H
  u : NatTrans.CommShift₂Int f
  v : NatTrans.CommShift₂Int g
abbrev JFInShCmQInputOf (C : Type) [Leanify.Types.SmallCategory C] [Preadditive C] := JFInShCmQData C
open Classical in
noncomputable abbrev JFInShCmQCommutesOf {C : Type} [Leanify.Types.SmallCategory C] [Preadditive C] (S : JFInShCmQInputOf C) : Prop := letI := S.a; letI := S.b; letI := S.c; letI := S.h; letI := S.p; letI := S.q; letI := S.r; NatTrans.CommShift₂Int (S.f ≫ S.g)
end IntegerShiftComposites

section
structure JBFiniteQuadraticOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  n : ℕ
  b : Module.Basis (Fin n) ℝ E
  i : Fin n
  j : Fin n
  V : Submodule ℝ E
  v : V
  Q : QuadraticForm ℝ E
  B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ
  f : E →ₗ[ℝ] ℝ
  g : E →ₗ[ℝ] ℝ
  e : ℝ ≃ₗ[ℝ] ℝ
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBFiniteQuadraticValueOf (z : JBFiniteQuadraticOf E) : ℝ :=
  z.Q.restrict z.V z.v
noncomputable abbrev JBFiniteQuadraticEvalOf (z : JBFiniteQuadraticOf E) : ℝ :=
  QuadraticMap.evalAddMonoidHom z.v.val z.Q
noncomputable abbrev JBFiniteQuadraticProductOf (z : JBFiniteQuadraticOf E) : Prop :=
  QuadraticMap.linMulLin z.f z.g z.v.val = z.f z.v.val * z.g z.v.val
noncomputable abbrev JBFiniteQuadraticDiagonalOf (z : JBFiniteQuadraticOf E) : Prop :=
  LinearMap.BilinMap.toQuadraticMapLinearMap (S := ℝ) (R := ℝ) (M := E) z.B = LinearMap.BilinMap.toQuadraticMapAddMonoidHom (R := ℝ) (M := E) z.B
noncomputable abbrev JBFiniteQuadraticCopyOf (z : JBFiniteQuadraticOf E) : Prop :=
  z.Q.copy z.Q rfl = z.Q
noncomputable abbrev JBFiniteQuadraticPolarOf (z : JBFiniteQuadraticOf E) : Prop :=
  QuadraticMap.ofPolar z.Q z.Q.toFun_smul z.Q.polar_add_left z.Q.polar_smul_left = z.Q
noncomputable abbrev JBFiniteQuadraticAssociatedOf (z : JBFiniteQuadraticOf E) : Prop :=
  QuadraticMap.associated' z.Q z.v.val z.v.val = z.Q z.v.val
noncomputable abbrev JBFiniteQuadraticDiscrOf (z : JBFiniteQuadraticOf E) : ℝ :=
  z.Q.discr z.b
noncomputable abbrev JBFiniteQuadraticDetOf (z : JBFiniteQuadraticOf E) : ℝ :=
  (z.Q.toMatrix z.b).det
noncomputable abbrev JBFiniteQuadraticMatrixOf (z : JBFiniteQuadraticOf E) : Prop :=
  let w := z.b.equivFun z.v.val
  (z.Q.toMatrix z.b).toQuadraticForm' w = Matrix.toLinearMap₂' ℝ (z.Q.toMatrix z.b) w w
noncomputable abbrev JBFiniteQuadraticBasisOf (z : JBFiniteQuadraticOf E) : Prop :=
  z.Q.basisRepr z.b (z.b.equivFun z.v.val) = z.Q z.v.val
noncomputable abbrev JBFiniteQuadraticProjOf (z : JBFiniteQuadraticOf E) : Prop :=
  let w := z.b.equivFun z.v.val
  QuadraticMap.proj (R := ℝ) z.i z.j w = w z.i * w z.j
noncomputable abbrev JBFiniteQuadraticCongrOf (z : JBFiniteQuadraticOf E) : Prop :=
  z.e.congrQuadraticMap z.Q = z.e.toLinearMap.compQuadraticMap z.Q
noncomputable abbrev JBFiniteQuadraticScalarOf (z : JBFiniteQuadraticOf E) : Prop :=
  (z.e.toLinearMap.restrictScalars ℤ).compQuadraticMap' z.Q = (z.e.toLinearMap.compQuadraticMap z.Q).restrictScalars (S := ℤ)

end
section
open CategoryTheory SimplexCategory.Truncated SimplicialObject.Truncated
open scoped Simplicial
structure JBHoTriangleOf where
  X : SSet.{0}
  f : X ⟶ X
  t : ((SSet.truncation 2).obj X) _⦋2⦌₂
  w : X _⦋0⦌ → ℝ
  x : X _⦋0⦌
  y : X _⦋0⦌
  e : SSet.Edge x y
noncomputable abbrev JBHoTriangleWeightOf (z : JBHoTriangleOf) : ℝ :=
  z.w (SSet.Truncated.ev0₂ z.t)
noncomputable abbrev JBHoTriangleInclusionOf (z : JBHoTriangleOf) : ℝ :=
  z.w (((SSet.truncation 2).obj z.X).map SSet.Truncated.ι0₂.op z.t)
noncomputable abbrev JBHoTriangleMiddleOf (z : JBHoTriangleOf) : Prop :=
  SSet.Truncated.ev1₂ z.t = ((SSet.truncation 2).obj z.X).map SSet.Truncated.ι1₂.op z.t
noncomputable abbrev JBHoTriangleFinalOf (z : JBHoTriangleOf) : Prop :=
  SSet.Truncated.ev2₂ z.t = ((SSet.truncation 2).obj z.X).map SSet.Truncated.ι2₂.op z.t
noncomputable abbrev JBHoTriangleLastOf (z : JBHoTriangleOf) : Prop :=
  SSet.Truncated.Edge.edge (SSet.Truncated.ev12₂ z.t) = ((SSet.truncation 2).obj z.X).map SSet.Truncated.δ0₂.op z.t
noncomputable abbrev JBHoTriangleLongOf (z : JBHoTriangleOf) : Prop :=
  SSet.Truncated.Edge.edge (SSet.Truncated.ev02₂ z.t) = ((SSet.truncation 2).obj z.X).map SSet.Truncated.δ1₂.op z.t
noncomputable abbrev JBHoTriangleFirstOf (z : JBHoTriangleOf) : Prop :=
  SSet.Truncated.Edge.edge (SSet.Truncated.ev01₂ z.t) = ((SSet.truncation 2).obj z.X).map SSet.Truncated.δ2₂.op z.t
noncomputable abbrev JBHoTriangleCompositionOf (z : JBHoTriangleOf) : Prop :=
  (SSet.Truncated.HomotopyCategory.homMk (SSet.Truncated.ev01₂ z.t)) ≫ (SSet.Truncated.HomotopyCategory.homMk (SSet.Truncated.ev12₂ z.t)) = (SSet.Truncated.HomotopyCategory.homMk (SSet.Truncated.ev02₂ z.t))
noncomputable abbrev JBHoTriangleEdgeOf (z : JBHoTriangleOf) : Prop :=
  SSet.Truncated.HomotopyCategory.morphismPropertyHomMk ((SSet.truncation 2).obj z.X) (SSet.Truncated.HomotopyCategory.homMk z.e.toTruncated)
noncomputable abbrev JBHoTriangleQuiverOf (z : JBHoTriangleOf) : Prop :=
  (SSet.oneTruncation₂.map ((SSet.truncation 2).map z.f)).obj z.x = z.f.app _ z.x
noncomputable abbrev JBHoTriangleFunctorOf (z : JBHoTriangleOf) : Prop :=
  (SSet.Truncated.hoFunctor₂.map ((SSet.truncation 2).map z.f)).toFunctor.map (SSet.Truncated.HomotopyCategory.homMk z.e.toTruncated) = SSet.Truncated.HomotopyCategory.homMk (z.e.toTruncated.map ((SSet.truncation 2).map z.f))
noncomputable abbrev JBHoTriangleIdentityOf (z : JBHoTriangleOf) : Prop :=
  SSet.HomotopyCategory.homMk (SSet.Edge.id z.x) = 𝟙 (SSet.HomotopyCategory.mk z.x)
noncomputable abbrev JBHoTriangleRecOf (z : JBHoTriangleOf) : Prop :=
  SSet.HomotopyCategory.rec (X := z.X) (motive := fun _ => ℝ) z.w (SSet.HomotopyCategory.mk z.y) = z.w z.y

end
section CoverShapeProjections
open CategoryTheory CategoryTheory.Limits Opposite
open Classical in
noncomputable abbrev JFCvShPrQCoverFirstOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSiSCoverRelOf C) : S.2.2.2.r.Z ⟶ S.2.1 := S.2.2.2.r.g₁ ≫ (S.2.2.1.shape.fst S.2.2.2).f
open Classical in
noncomputable abbrev JFCvShPrQCoverSecondOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSiSCoverRelOf C) : S.2.2.2.r.Z ⟶ S.2.1 := S.2.2.2.r.g₂ ≫ (S.2.2.1.shape.snd S.2.2.2).f
abbrev JFCvShPrQInputOf (C : Type) [Leanify.Types.SmallCategory C] := Σ (X : C) (E : PreOneHypercover.{0} X), E.I₁'
open Classical in
noncomputable abbrev JFCvShPrQHyperFirstOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCvShPrQInputOf C) : S.2.1.Y S.2.2.2 ⟶ S.1 := S.2.1.p₁ S.2.2.2 ≫ S.2.1.f (S.2.1.multicospanShape.fst S.2.2)
open Classical in
noncomputable abbrev JFCvShPrQHyperSecondOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCvShPrQInputOf C) : S.2.1.Y S.2.2.2 ⟶ S.1 := S.2.1.p₂ S.2.2.2 ≫ S.2.1.f (S.2.1.multicospanShape.snd S.2.2)
end CoverShapeProjections
section SheafRestrictionComparisons
open CategoryTheory CategoryTheory.Limits Opposite
structure JFShRsCpQPushData (C : Type) [Leanify.Types.SmallCategory C] where
  D : JFCatSmallOf
  A : JFCatSmallOf
  J : GrothendieckTopology C
  K : GrothendieckTopology D
  F : C ⥤ D
  h : F.IsContinuous J K
  P : Sheaf K A
structure JFShRsCpQYonedaData (C : Type) [Leanify.Types.SmallCategory C] where
  J : GrothendieckTopology C
  a : J.Subcanonical
  X : C
abbrev JFShRsCpQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFShRsCpQPushData C
open Classical in
noncomputable abbrev JFShRsCpQPushOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFShRsCpQInputOf C) : Prop := letI := S.h; ((S.F.sheafPushforwardContinuous S.A S.J S.K).obj S.P).obj = S.F.op ⋙ S.P.obj
abbrev JFShRsCpQSiteOf (C : Type) [Leanify.Types.SmallCategory C] := JFShRsCpQYonedaData C
open Classical in
noncomputable abbrev JFShRsCpQYonedaOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFShRsCpQSiteOf C) : Prop := letI := S.a; let e : S.J.uliftYoneda.{0} ≅ S.J.yoneda := GrothendieckTopology.uliftYonedaIsoYoneda.{0} S.J; e.hom.app S.X ≫ e.inv.app S.X = 𝟙 _
end SheafRestrictionComparisons
section FullImageDiagrams
open CategoryTheory CategoryTheory.Limits Opposite
structure JFFlImgDgQLiftData (C : Type) [Leanify.Types.SmallCategory C] where
  D : JFCatSmallOf
  F : D ⥤ C
  X : D
  P : ObjectProperty C
  h : ∀ X, P (F.obj X)
structure JFFlImgDgQChainData (C : Type) [Leanify.Types.SmallCategory C] where
  n : ℕ
  F : ComposableArrows C n
  G : ComposableArrows C n
  t : F ⟶ G
  i : ℕ
  h : i ≤ n
abbrev JFFlImgDgQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFFlImgDgQLiftData C
open Classical in
noncomputable abbrev JFFlImgDgQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFlImgDgQInputOf C) : C := S.P.ι.obj ((S.P.lift S.F S.h).obj S.X)
open Classical in
noncomputable abbrev JFFlImgDgQOriginalOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFlImgDgQInputOf C) : C := S.F.obj S.X
abbrev JFFlImgDgQChainOf (C : Type) [Leanify.Types.SmallCategory C] := JFFlImgDgQChainData C
open Classical in
noncomputable abbrev JFFlImgDgQNumberedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFlImgDgQChainOf C) : S.F.obj' S.i S.h ⟶ S.G.obj' S.i S.h := ComposableArrows.app' S.t S.i S.h
open Classical in
noncomputable abbrev JFFlImgDgQComponentOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFlImgDgQChainOf C) : S.F.obj' S.i S.h ⟶ S.G.obj' S.i S.h := S.t.app ⟨S.i,Nat.lt_succ_of_le S.h⟩
end FullImageDiagrams
section SumDiagramRestrictions
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSmDgRsQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : JFCatSmallOf
  E : JFCatSmallOf
  F : D ⥤ C
  G : E ⥤ C
abbrev JFSmDgRsQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSmDgRsQData C
open Classical in
noncomputable abbrev JFSmDgRsQLeftOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSmDgRsQInputOf C) : Prop := CategoryTheory.Sum.inl_ S.D S.E ⋙ S.F.sum' S.G = S.F
open Classical in
noncomputable abbrev JFSmDgRsQRightOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSmDgRsQInputOf C) : Prop := CategoryTheory.Sum.inr_ S.D S.E ⋙ S.F.sum' S.G = S.G
open Classical in
noncomputable abbrev JFSmDgRsQSplitOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSmDgRsQInputOf C) : Prop := let e := (CategoryTheory.Sum.functorEquiv S.D S.E C).counitIso; e.hom.app (S.F,S.G) ≫ e.inv.app (S.F,S.G) = 𝟙 _
open Classical in
noncomputable abbrev JFSmDgRsQJoinOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSmDgRsQInputOf C) : Prop := ∀ X : S.D, (Join.mapPair S.F S.G).obj ((Join.inclLeft S.D S.E).obj X) = (Join.inclLeft C C).obj (S.F.obj X)
end SumDiagramRestrictions
section ExtendedTruncationPaths
open CategoryTheory CategoryTheory.Limits Opposite
structure JFExTrPtQData (C : Type) [Leanify.Types.SmallCategory C] [Preadditive C] where
  [z : HasZeroObject C]
  [s : HasShift C ℤ]
  [a : ∀ n : ℤ, (shiftFunctor C n).Additive]
  [p : Pretriangulated C]
  t : Triangulated.TStructure C
  X : C
  Y : C
  f : X ⟶ Y
  i : EInt
abbrev JFExTrPtQInputOf (C : Type) [Leanify.Types.SmallCategory C] [Preadditive C] := JFExTrPtQData C
open Classical in
noncomputable abbrev JFExTrPtQLowerOf {C : Type} [Leanify.Types.SmallCategory C] [Preadditive C] (S : JFExTrPtQInputOf C) : letI := S.z; letI := S.s; letI := S.a; letI := S.p; (S.t.eTruncLT.obj S.i).obj S.X ⟶ S.Y := letI := S.z; letI := S.s; letI := S.a; letI := S.p; (S.t.eTruncLT.obj S.i).map S.f ≫ (S.t.eTruncLTι S.i).app S.Y
open Classical in
noncomputable abbrev JFExTrPtQLowerOtherOf {C : Type} [Leanify.Types.SmallCategory C] [Preadditive C] (S : JFExTrPtQInputOf C) : letI := S.z; letI := S.s; letI := S.a; letI := S.p; (S.t.eTruncLT.obj S.i).obj S.X ⟶ S.Y := letI := S.z; letI := S.s; letI := S.a; letI := S.p; (S.t.eTruncLTι S.i).app S.X ≫ S.f
open Classical in
noncomputable abbrev JFExTrPtQUpperOf {C : Type} [Leanify.Types.SmallCategory C] [Preadditive C] (S : JFExTrPtQInputOf C) : letI := S.z; letI := S.s; letI := S.a; letI := S.p; S.X ⟶ (S.t.eTruncGE.obj S.i).obj S.Y := letI := S.z; letI := S.s; letI := S.a; letI := S.p; S.f ≫ (S.t.eTruncGEπ S.i).app S.Y
open Classical in
noncomputable abbrev JFExTrPtQUpperOtherOf {C : Type} [Leanify.Types.SmallCategory C] [Preadditive C] (S : JFExTrPtQInputOf C) : letI := S.z; letI := S.s; letI := S.a; letI := S.p; S.X ⟶ (S.t.eTruncGE.obj S.i).obj S.Y := letI := S.z; letI := S.s; letI := S.a; letI := S.p; (S.t.eTruncGEπ S.i).app S.X ≫ (S.t.eTruncGE.obj S.i).map S.f
end ExtendedTruncationPaths
section StructureMapPaths
open CategoryTheory CategoryTheory.Limits Opposite
structure JFStrMpPtQData (C : Type) [Leanify.Types.SmallCategory C] where
  B : C
  X : C
  Y : C
  [a : OverClass X B]
  [b : OverClass Y B]
  f : X ⟶ Y
  h : HomIsOver f B
abbrev JFStrMpPtQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFStrMpPtQData C
open Classical in
noncomputable abbrev JFStrMpPtQCompositeOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFStrMpPtQInputOf C) : S.X ⟶ S.B := S.f ≫ CategoryTheory.over S.Y S.B S.b
open Classical in
noncomputable abbrev JFStrMpPtQSourceOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFStrMpPtQInputOf C) : S.X ⟶ S.B := CategoryTheory.over S.X S.B S.a
open Classical in
noncomputable abbrev JFStrMpPtQSliceOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFStrMpPtQInputOf C) : S.X ⟶ S.Y := letI := S.a; letI := S.b; letI := S.h; (OverClass.asOverHom S.B S.f).left
open Classical in
noncomputable abbrev JFStrMpPtQMarkedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFStrMpPtQInputOf C) : S.X ⟶ S.Y := S.f
end StructureMapPaths
section CospanBaseMaps
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCsBpMpQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : JFCatSmallOf
  E : JFCatSmallOf
  A : JFCatSmallOf
  B : JFCatSmallOf
  U : JFCatSmallOf
  V : JFCatSmallOf
  M : JFCatSmallOf
  N : JFCatSmallOf
  F : A ⥤ D
  G : B ⥤ D
  H : U ⥤ E
  I : V ⥤ E
  L : M ⥤ C
  R : N ⥤ C
  P : CatCospanTransform F G H I
  Q : CatCospanTransform H I L R
  X : D
abbrev JFCsBpMpQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCsBpMpQData C
open Classical in
noncomputable abbrev JFCsBpMpQCompositeOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCsBpMpQInputOf C) : C := (S.P.comp S.Q).base.obj S.X
open Classical in
noncomputable abbrev JFCsBpMpQSuccessiveOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCsBpMpQInputOf C) : C := S.Q.base.obj (S.P.base.obj S.X)
open Classical in
noncomputable abbrev JFCsBpMpQIdentityOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCsBpMpQInputOf C) : C := (CatCospanTransform.id S.L S.R).base.obj (S.Q.base.obj (S.P.base.obj S.X))
end CospanBaseMaps
section StructuredArrowPrecomposition
open CategoryTheory CategoryTheory.Limits Opposite
structure JFStArPrQRightData (C : Type) [Leanify.Types.SmallCategory C] where
  D : JFCatSmallOf
  E : JFCatSmallOf
  F : D ⥤ C
  G : C ⥤ E
  B : E
  X : StructuredArrow B (F ⋙ G)
  Y : StructuredArrow B (F ⋙ G)
  f : X.right ⟶ Y.right
  h : X.hom ≫ (F ⋙ G).map f = Y.hom
abbrev JFStArPrQRightInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFStArPrQRightData C
open Classical in
noncomputable abbrev JFStArPrQRightOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFStArPrQRightInputOf C) : S.F.obj S.X.right ⟶ S.F.obj S.Y.right := ((StructuredArrow.pre S.B S.F S.G).map (StructuredArrow.homMk (f := S.X) (f' := S.Y) S.f S.h)).right
open Classical in
noncomputable abbrev JFStArPrQRightMapOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFStArPrQRightInputOf C) : S.F.obj S.X.right ⟶ S.F.obj S.Y.right := S.F.map (StructuredArrow.homMk (f := S.X) (f' := S.Y) S.f S.h).right
structure JFStArPrQLeftData (C : Type) [Leanify.Types.SmallCategory C] where
  D : JFCatSmallOf
  E : JFCatSmallOf
  F : D ⥤ C
  G : C ⥤ E
  B : E
  X : CostructuredArrow (F ⋙ G) B
  Y : CostructuredArrow (F ⋙ G) B
  f : X.left ⟶ Y.left
  h : (F ⋙ G).map f ≫ Y.hom = X.hom
abbrev JFStArPrQLeftInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFStArPrQLeftData C
open Classical in
noncomputable abbrev JFStArPrQLeftOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFStArPrQLeftInputOf C) : S.F.obj S.X.left ⟶ S.F.obj S.Y.left := ((CostructuredArrow.pre S.F S.G S.B).map (CostructuredArrow.homMk (f := S.X) (f' := S.Y) S.f S.h)).left
open Classical in
noncomputable abbrev JFStArPrQLeftMapOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFStArPrQLeftInputOf C) : S.F.obj S.X.left ⟶ S.F.obj S.Y.left := S.F.map (CostructuredArrow.homMk (f := S.X) (f' := S.Y) S.f S.h).left
end StructuredArrowPrecomposition
section PseudofunctorCompositeTests
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPsFnCpTsQData (C : Type) [Leanify.Types.SmallBicategory C] where
  D : Type
  [a : Leanify.Types.SmallBicategory D]
  F : Pseudofunctor C D
  X : C
  Y : C
  Z : C
  f : X ⟶ Y
  g : Y ⟶ Z
  k : X ⟶ Z
  h : f ≫ g = k
abbrev JFPsFnCpTsQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFPsFnCpTsQData C
open Classical in
noncomputable abbrev JFPsFnCpTsQForwardOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFPsFnCpTsQInputOf C) : Prop := letI := S.a; let e := S.F.mapComp' S.f S.g S.k S.h; e.hom ≫ e.inv = 𝟙 _
open Classical in
noncomputable abbrev JFPsFnCpTsQReverseOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFPsFnCpTsQInputOf C) : Prop := letI := S.a; let e := S.F.mapComp' S.f S.g S.k S.h; e.inv ≫ e.hom = 𝟙 _
end PseudofunctorCompositeTests

section
open CategoryTheory _root_.Topology
structure JBGeneratedSpaceOf (Y : Type) [TopologicalSpace Y] where
  ι : Type
  X : ι → TopCat.{0}
  y : Y
  T : Y → Y
  h : ContinuousGeneratedBy (fun i => (X i : Type)) T
variable {Y : Type} [TopologicalSpace Y]
noncomputable abbrev JBGeneratedSpaceValueOf (z : JBGeneratedSpaceOf Y) : Y :=
  (ContinuousGeneratedByCat.homMk (Y := (TopCat.toContinuousGeneratedByCat (fun i => (z.X i : Type))).obj (TopCat.of Y)) (Z := (TopCat.toContinuousGeneratedByCat (fun i => (z.X i : Type))).obj (TopCat.of Y)) z.T z.h) z.y
noncomputable abbrev JBGeneratedSpaceUnderlyingOf (z : JBGeneratedSpaceOf Y) : Y :=
  z.T z.y
noncomputable abbrev JBGeneratedSpaceRecoveredOf (z : JBGeneratedSpaceOf Y) : Prop :=
  (ContinuousGeneratedByCat.fullyFaithfulToTopCat (fun i => (z.X i : Type))).preimage ((ContinuousGeneratedByCat.toTopCat (fun i => (z.X i : Type))).map (ContinuousGeneratedByCat.homMk (Y := (TopCat.toContinuousGeneratedByCat (fun i => (z.X i : Type))).obj (TopCat.of Y)) (Z := (TopCat.toContinuousGeneratedByCat (fun i => (z.X i : Type))).obj (TopCat.of Y)) z.T z.h)) = (ContinuousGeneratedByCat.homMk (Y := (TopCat.toContinuousGeneratedByCat (fun i => (z.X i : Type))).obj (TopCat.of Y)) (Z := (TopCat.toContinuousGeneratedByCat (fun i => (z.X i : Type))).obj (TopCat.of Y)) z.T z.h)
noncomputable abbrev JBGeneratedSpaceUnitOf (z : JBGeneratedSpaceOf Y) : Prop :=
  (ContinuousGeneratedByCat.adj (X := (fun i => (z.X i : Type)))).unit.app ((TopCat.toContinuousGeneratedByCat (fun i => (z.X i : Type))).obj (TopCat.of Y)) = (ContinuousGeneratedByCat.adjUnitIso (X := (fun i => (z.X i : Type)))).hom.app ((TopCat.toContinuousGeneratedByCat (fun i => (z.X i : Type))).obj (TopCat.of Y))
noncomputable abbrev JBGeneratedSpaceCounitOf (z : JBGeneratedSpaceOf Y) : Prop :=
  (ContinuousGeneratedByCat.adj (X := (fun i => (z.X i : Type)))).counit.app (TopCat.of Y) = (ContinuousGeneratedByCat.adjCounit (X := (fun i => (z.X i : Type)))).app (TopCat.of Y)
noncomputable abbrev JBGeneratedSpaceObjectOf (z : JBGeneratedSpaceOf Y) : Prop :=
  (TopCat.toGeneratedByTopCat (X := (fun i => (z.X i : Type)))).obj (TopCat.of Y) = GeneratedByTopCat.of (X := (fun i => (z.X i : Type))) (WithGeneratedByTopology (fun i => (z.X i : Type)) Y)
noncomputable abbrev JBGeneratedSpaceUnitGenOf (z : JBGeneratedSpaceOf Y) : Prop :=
  (GeneratedByTopCat.adj (X := (fun i => (z.X i : Type)))).unit.app ((TopCat.toGeneratedByTopCat (X := (fun i => (z.X i : Type)))).obj (TopCat.of Y)) = (GeneratedByTopCat.adjUnitIso (X := (fun i => (z.X i : Type)))).hom.app ((TopCat.toGeneratedByTopCat (X := (fun i => (z.X i : Type)))).obj (TopCat.of Y))
noncomputable abbrev JBGeneratedSpaceCounitGenOf (z : JBGeneratedSpaceOf Y) : Prop :=
  (GeneratedByTopCat.adj (X := (fun i => (z.X i : Type)))).counit.app (TopCat.of Y) = (GeneratedByTopCat.adjCounit (X := (fun i => (z.X i : Type)))).app (TopCat.of Y)
noncomputable abbrev JBGeneratedSpaceInclusionOf (z : JBGeneratedSpaceOf Y) : Prop :=
  (GeneratedByTopCat.fullyFaithfulToTopCat (fun i => (z.X i : Type))).preimage ((GeneratedByTopCat.toTopCat (X := (fun i => (z.X i : Type)))).map (𝟙 ((TopCat.toGeneratedByTopCat (X := (fun i => (z.X i : Type)))).obj (TopCat.of Y)))) = 𝟙 ((TopCat.toGeneratedByTopCat (X := (fun i => (z.X i : Type)))).obj (TopCat.of Y))
noncomputable abbrev JBGeneratedSpaceForwardOf (z : JBGeneratedSpaceOf Y) : Prop :=
  (ContinuousGeneratedByCat.equivalence (X := (fun i => (z.X i : Type)))).functor.obj ((TopCat.toGeneratedByTopCat (X := (fun i => (z.X i : Type)))).obj (TopCat.of Y)) = (ContinuousGeneratedByCat.fromGeneratedByTopCat (X := (fun i => (z.X i : Type)))).obj ((TopCat.toGeneratedByTopCat (X := (fun i => (z.X i : Type)))).obj (TopCat.of Y))
noncomputable abbrev JBGeneratedSpaceReturnOf (z : JBGeneratedSpaceOf Y) : Prop :=
  (ContinuousGeneratedByCat.equivalence (X := (fun i => (z.X i : Type)))).inverse.obj ((TopCat.toContinuousGeneratedByCat (fun i => (z.X i : Type))).obj (TopCat.of Y)) = (TopCat.toGeneratedByTopCat (X := (fun i => (z.X i : Type)))).obj (TopCat.of Y)
noncomputable abbrev JBGeneratedSpaceIsoOf (z : JBGeneratedSpaceOf Y) : Prop :=
  (ContinuousGeneratedByCat.equivalenceFunctorIso (X := (fun i => (z.X i : Type)))).hom.app ((TopCat.toGeneratedByTopCat (X := (fun i => (z.X i : Type)))).obj (TopCat.of Y)) ≫ (ContinuousGeneratedByCat.equivalenceFunctorIso (X := (fun i => (z.X i : Type)))).inv.app ((TopCat.toGeneratedByTopCat (X := (fun i => (z.X i : Type)))).obj (TopCat.of Y)) = 𝟙 _
noncomputable abbrev JBGeneratedSpaceEquivUnitOf (z : JBGeneratedSpaceOf Y) : Prop :=
  (ContinuousGeneratedByCat.equivalence (X := (fun i => (z.X i : Type)))).unit.app ((TopCat.toGeneratedByTopCat (X := (fun i => (z.X i : Type)))).obj (TopCat.of Y)) = (ContinuousGeneratedByCat.equivalenceUnitIso (X := (fun i => (z.X i : Type)))).hom.app ((TopCat.toGeneratedByTopCat (X := (fun i => (z.X i : Type)))).obj (TopCat.of Y))
noncomputable abbrev JBGeneratedSpaceEquivCounitOf (z : JBGeneratedSpaceOf Y) : Prop :=
  (ContinuousGeneratedByCat.equivalence (X := (fun i => (z.X i : Type)))).counit.app ((TopCat.toContinuousGeneratedByCat (fun i => (z.X i : Type))).obj (TopCat.of Y)) = (ContinuousGeneratedByCat.equivalenceCounitIso (X := (fun i => (z.X i : Type)))).hom.app ((TopCat.toContinuousGeneratedByCat (fun i => (z.X i : Type))).obj (TopCat.of Y))

end
section
open CategoryTheory TopologicalSpace Opposite StalkSkyscraperPresheafAdjunctionAuxs
open scoped Classical
structure JBSkyComparisonOf (X : Type) [TopologicalSpace X] where
  p : X
  q : X
  y : X
  hq : Specializes p q
  hy : ¬ Specializes p y
  U : Opens X
  hU : p ∉ U
  a : ℝ
  f : ℝ ⟶ ℝ
variable {X : Type} [TopologicalSpace X]
noncomputable abbrev JBSkyComparisonValueOf (z : JBSkyComparisonOf X) : ℝ :=
  ((skyscraperPresheafStalkOfSpecializes (X := TopCat.of X) z.p ℝ z.hq).inv ≫ (skyscraperPresheafStalkOfSpecializes (X := TopCat.of X) z.p ℝ z.hq).hom) z.a
noncomputable abbrev JBSkyComparisonScalarOf (z : JBSkyComparisonOf X) : ℝ :=
  z.a
noncomputable abbrev JBSkyComparisonStalkOf (z : JBSkyComparisonOf X) : Prop :=
  (skyscraperPresheafStalkOfNotSpecializes (X := TopCat.of X) z.p ℝ z.hy).hom ≫ (skyscraperPresheafStalkOfNotSpecializes (X := TopCat.of X) z.p ℝ z.hy).inv = 𝟙 _
noncomputable abbrev JBSkyComparisonTerminalOf (z : JBSkyComparisonOf X) : Prop :=
  let t := skyscraperPresheafStalkOfNotSpecializesIsTerminal (X := TopCat.of X) z.p ℝ z.hy
  t.from ((skyscraperPresheaf (X := TopCat.of X) z.p ℝ).stalk z.y) = 𝟙 _
noncomputable abbrev JBSkyComparisonOpenOf (z : JBSkyComparisonOf X) : Prop :=
  let t := isTerminalSkyscraperSheafObjObjOfNotMem (X := TopCat.of X) (p₀ := z.p) (A := ℝ) (U := op z.U) z.hU
  t.from ((skyscraperSheaf (X := TopCat.of X) z.p ℝ).obj.obj (op z.U)) = 𝟙 _
noncomputable abbrev JBSkyComparisonMapOf (z : JBSkyComparisonOf X) : Prop :=
  (skyscraperPresheafFunctor (C := Type) (X := TopCat.of X) z.p).map z.f = SkyscraperPresheafFunctor.map' (X := TopCat.of X) z.p z.f
noncomputable abbrev JBSkyComparisonForgetOf (z : JBSkyComparisonOf X) : Prop :=
  ((skyscraperSheafFunctor (C := Type) (X := TopCat.of X) z.p).obj ℝ).obj = (skyscraperPresheaf (X := TopCat.of X) z.p ℝ)
noncomputable abbrev JBSkyComparisonRecoverOf (z : JBSkyComparisonOf X) : Prop :=
  toSkyscraperPresheaf (X := TopCat.of X) z.p (fromStalk (X := TopCat.of X) z.p ((skyscraperPresheafFunctor (C := Type) (X := TopCat.of X) z.p).map z.f)) = (skyscraperPresheafFunctor (C := Type) (X := TopCat.of X) z.p).map z.f
noncomputable abbrev JBSkyComparisonUnitOf (z : JBSkyComparisonOf X) : Prop :=
  (skyscraperPresheafStalkAdjunction (C := Type) (X := TopCat.of X) z.p).unit.app (skyscraperPresheaf (X := TopCat.of X) z.p ℝ) = (StalkSkyscraperPresheafAdjunctionAuxs.unit (C := Type) (X := TopCat.of X) z.p).app (skyscraperPresheaf (X := TopCat.of X) z.p ℝ)
noncomputable abbrev JBSkyComparisonCounitOf (z : JBSkyComparisonOf X) : Prop :=
  (skyscraperPresheafStalkAdjunction (C := Type) (X := TopCat.of X) z.p).counit.app ℝ = (skyscraperPresheafStalkOfSpecializes (X := TopCat.of X) z.p ℝ specializes_rfl).hom
noncomputable abbrev JBSkyComparisonSheafOf (z : JBSkyComparisonOf X) : Prop :=
  (stalkSkyscraperSheafAdjunction (C := Type) (X := TopCat.of X) z.p).counit.app ℝ = (StalkSkyscraperPresheafAdjunctionAuxs.counit (C := Type) (X := TopCat.of X) z.p).app ℝ
noncomputable abbrev JBSkyComparisonFactorOf (z : JBSkyComparisonOf X) : Prop :=
  (skyscraperSheafForgetAdjunction (C := Type) (X := TopCat.of X) z.p).unit.app (skyscraperPresheaf (X := TopCat.of X) z.p ℝ) = (skyscraperPresheafStalkAdjunction (C := Type) (X := TopCat.of X) z.p).unit.app (skyscraperPresheaf (X := TopCat.of X) z.p ℝ)

end
section
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
structure JBOpenForkOf where
  X : TopCat.{0}
  ι : Type
  U : ι → Opens X
  F : TopCat.Sheaf (Type 0) X
  G : TopCat.Presheaf (Type 0) X
  e : F.obj ≅ G
  s : F.obj.obj (op (iSup U))
  w : F.obj.obj (op (iSup U)) → ℝ
  l : IsLimit (TopCat.Presheaf.SheafConditionEqualizerProducts.fork F.obj U)
noncomputable abbrev JBOpenForkTransportOf (z : JBOpenForkOf) : ℝ :=
  z.w ((z.e.hom.app (op (iSup z.U)) ≫ z.e.inv.app (op (iSup z.U))) z.s)
noncomputable abbrev JBOpenForkWeightOf (z : JBOpenForkOf) : ℝ :=
  z.w z.s
noncomputable abbrev JBOpenForkOverlapOf (z : JBOpenForkOf) : Prop :=
  TopCat.Presheaf.SheafConditionEqualizerProducts.res z.F.obj z.U ≫ TopCat.Presheaf.SheafConditionEqualizerProducts.leftRes z.F.obj z.U = TopCat.Presheaf.SheafConditionEqualizerProducts.res z.F.obj z.U ≫ TopCat.Presheaf.SheafConditionEqualizerProducts.rightRes z.F.obj z.U
noncomputable abbrev JBOpenForkRestrictionOf (z : JBOpenForkOf) : Prop :=
  (TopCat.Presheaf.SheafConditionEqualizerProducts.fork z.F.obj z.U).ι = TopCat.Presheaf.SheafConditionEqualizerProducts.res z.F.obj z.U
noncomputable abbrev JBOpenForkSheafOf (z : JBOpenForkOf) : Prop :=
  TopCat.Presheaf.IsSheafEqualizerProducts z.F.obj
noncomputable abbrev JBOpenForkConversionOf (z : JBOpenForkOf) : Prop :=
  TopCat.Presheaf.SheafConditionPairwiseIntersections.isLimitSheafConditionForkOfIsLimitMapCone z.F.obj z.U (TopCat.Presheaf.SheafConditionPairwiseIntersections.isLimitMapConeOfIsLimitSheafConditionFork z.F.obj z.U z.l) = z.l
noncomputable abbrev JBOpenForkProductOf (z : JBOpenForkOf) : Prop :=
  (TopCat.Presheaf.SheafConditionEqualizerProducts.piOpens.isoOfIso z.U z.e).hom ≫ (TopCat.Presheaf.SheafConditionEqualizerProducts.piOpens.isoOfIso z.U z.e).inv = 𝟙 _
noncomputable abbrev JBOpenForkOverlapProductOf (z : JBOpenForkOf) : Prop :=
  (TopCat.Presheaf.SheafConditionEqualizerProducts.piInters.isoOfIso z.U z.e).hom ≫ (TopCat.Presheaf.SheafConditionEqualizerProducts.piInters.isoOfIso z.U z.e).inv = 𝟙 _
noncomputable abbrev JBOpenForkDiagramOf (z : JBOpenForkOf) : Prop :=
  (TopCat.Presheaf.SheafConditionEqualizerProducts.diagram.isoOfIso z.U z.e).hom ≫ (TopCat.Presheaf.SheafConditionEqualizerProducts.diagram.isoOfIso z.U z.e).inv = 𝟙 _
noncomputable abbrev JBOpenForkForkOf (z : JBOpenForkOf) : Prop :=
  (TopCat.Presheaf.SheafConditionEqualizerProducts.fork.isoOfIso z.U z.e).hom ≫ (TopCat.Presheaf.SheafConditionEqualizerProducts.fork.isoOfIso z.U z.e).inv = 𝟙 _
noncomputable abbrev JBOpenForkUnitOf (z : JBOpenForkOf) : Prop :=
  (TopCat.Presheaf.SheafConditionPairwiseIntersections.coneEquiv z.F.obj z.U).unit.app (z.F.obj.mapCone (CategoryTheory.Pairwise.cocone z.U).op) = (TopCat.Presheaf.SheafConditionPairwiseIntersections.coneEquivUnitIsoApp z.F.obj z.U (z.F.obj.mapCone (CategoryTheory.Pairwise.cocone z.U).op)).hom
noncomputable abbrev JBOpenForkCounitOf (z : JBOpenForkOf) : Prop :=
  (TopCat.Presheaf.SheafConditionPairwiseIntersections.coneEquiv z.F.obj z.U).counit.app (TopCat.Presheaf.SheafConditionEqualizerProducts.fork z.F.obj z.U) = (TopCat.Presheaf.SheafConditionPairwiseIntersections.coneEquivCounitIso z.F.obj z.U).hom.app (TopCat.Presheaf.SheafConditionEqualizerProducts.fork z.F.obj z.U)
noncomputable abbrev JBOpenForkForwardOf (z : JBOpenForkOf) : Prop :=
  (TopCat.Presheaf.SheafConditionPairwiseIntersections.coneEquiv z.F.obj z.U).functor.obj (z.F.obj.mapCone (CategoryTheory.Pairwise.cocone z.U).op) = TopCat.Presheaf.SheafConditionPairwiseIntersections.coneEquivFunctorObj z.F.obj z.U (z.F.obj.mapCone (CategoryTheory.Pairwise.cocone z.U).op)
noncomputable abbrev JBOpenForkBackOf (z : JBOpenForkOf) : Prop :=
  (TopCat.Presheaf.SheafConditionPairwiseIntersections.coneEquiv z.F.obj z.U).inverse.obj (TopCat.Presheaf.SheafConditionEqualizerProducts.fork z.F.obj z.U) = TopCat.Presheaf.SheafConditionPairwiseIntersections.coneEquivInverseObj z.F.obj z.U (TopCat.Presheaf.SheafConditionEqualizerProducts.fork z.F.obj z.U)

end
section FormalVerticalComposition
open CategoryTheory CategoryTheory.Limits Opposite
structure JFVrFrCQData (C : Type) [Leanify.Types.SmallQuiver C] where
  a : FreeBicategory C
  b : FreeBicategory C
  X : a ⟶ b
  Y : a ⟶ b
  Z : a ⟶ b
  W : a ⟶ b
  f : FreeBicategory.Hom₂ X Y
  g : FreeBicategory.Hom₂ Y Z
  h : FreeBicategory.Hom₂ Z W
abbrev JFVrFrCQInputOf (C : Type) [Leanify.Types.SmallQuiver C] := JFVrFrCQData C
open Classical in
noncomputable abbrev JFVrFrCQAssocOf {C : Type} [Leanify.Types.SmallQuiver C] (S : JFVrFrCQInputOf C) : Prop := FreeBicategory.Rel ((S.f.vcomp S.g).vcomp S.h) (S.f.vcomp (S.g.vcomp S.h))
open Classical in
noncomputable abbrev JFVrFrCQLeftOf {C : Type} [Leanify.Types.SmallQuiver C] (S : JFVrFrCQInputOf C) : Prop := FreeBicategory.Rel ((FreeBicategory.Hom₂.id _).vcomp (S.f.vcomp (S.g.vcomp S.h))) (S.f.vcomp (S.g.vcomp S.h))
open Classical in
noncomputable abbrev JFVrFrCQRightOf {C : Type} [Leanify.Types.SmallQuiver C] (S : JFVrFrCQInputOf C) : Prop := FreeBicategory.Rel ((S.f.vcomp (S.g.vcomp S.h)).vcomp (FreeBicategory.Hom₂.id _)) (S.f.vcomp (S.g.vcomp S.h))
end FormalVerticalComposition
section FormalMonoidalComposition
open CategoryTheory CategoryTheory.Limits Opposite
structure JFMnFrCQData where
  C : Type
  X : FreeMonoidalCategory C
  Y : FreeMonoidalCategory C
  Z : FreeMonoidalCategory C
  W : FreeMonoidalCategory C
  f : FreeMonoidalCategory.Hom X Y
  g : FreeMonoidalCategory.Hom Y Z
  h : FreeMonoidalCategory.Hom Z W
abbrev JFMnFrCQInputOf := JFMnFrCQData
open Classical in
noncomputable abbrev JFMnFrCQAssocOf (S : JFMnFrCQInputOf) : Prop := FreeMonoidalCategory.HomEquiv ((S.f.comp S.g).comp S.h) (S.f.comp (S.g.comp S.h))
open Classical in
noncomputable abbrev JFMnFrCQLeftOf (S : JFMnFrCQInputOf) : Prop := FreeMonoidalCategory.HomEquiv ((FreeMonoidalCategory.Hom.id _).comp (S.f.comp (S.g.comp S.h))) (S.f.comp (S.g.comp S.h))
open Classical in
noncomputable abbrev JFMnFrCQRightOf (S : JFMnFrCQInputOf) : Prop := FreeMonoidalCategory.HomEquiv ((S.f.comp (S.g.comp S.h)).comp (FreeMonoidalCategory.Hom.id _)) (S.f.comp (S.g.comp S.h))
end FormalMonoidalComposition
section GrothendieckFiberArrows
open CategoryTheory CategoryTheory.Limits Opposite
structure JFGroFiAQData (C : Type) [Leanify.Types.SmallCategory C] where
  F : C ⥤ Cat.{0,0}
  i : C
  X : F.obj i
  Y : F.obj i
  f : X ⟶ Y
abbrev JFGroFiAQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFGroFiAQData C
open Classical in
noncomputable abbrev JFGroFiAQBaseOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFGroFiAQInputOf C) : C := S.i
open Classical in
noncomputable abbrev JFGroFiAQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFGroFiAQInputOf C) : S.i ⟶ S.i := ((Grothendieck.ι S.F S.i).map S.f).base
open Classical in
noncomputable abbrev JFGroFiAQSourceOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFGroFiAQInputOf C) : S.i ⟶ S.i := 𝟙 S.i
end GrothendieckFiberArrows
section StructuredArrowBaseChange
open CategoryTheory CategoryTheory.Limits Opposite
structure JFStrBCtQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  E : Type
  [e : Leanify.Types.SmallCategory E]
  B : Type
  [b : Leanify.Types.SmallCategory B]
  F : E ⥤ C
  G : D ⥤ B
  R : E ⥤ D
  U : C ⥤ B
  X : D
  Y : B
  a : Y ⟶ G.obj X
  t : R ⋙ G ⟶ F ⋙ U
  S : StructuredArrow X R
abbrev JFStrBCtQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFStrBCtQData C
open Classical in
noncomputable abbrev JFStrBCtQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFStrBCtQInputOf C) : C := letI := S.d; letI := S.e; letI := S.b; ((StructuredArrow.map₂ S.a S.t).obj S.S).right
open Classical in
noncomputable abbrev JFStrBCtQDirectOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFStrBCtQInputOf C) : C := letI := S.d; letI := S.e; letI := S.b; S.F.obj S.S.right
end StructuredArrowBaseChange
section CostructuredArrowBaseChange
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCosBCtQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  E : Type
  [e : Leanify.Types.SmallCategory E]
  B : Type
  [b : Leanify.Types.SmallCategory B]
  F : E ⥤ C
  G : D ⥤ B
  R : E ⥤ D
  U : C ⥤ B
  X : D
  Y : B
  a : G.obj X ⟶ Y
  t : F ⋙ U ⟶ R ⋙ G
  S : CostructuredArrow R X
abbrev JFCosBCtQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCosBCtQData C
open Classical in
noncomputable abbrev JFCosBCtQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCosBCtQInputOf C) : C := letI := S.d; letI := S.e; letI := S.b; ((CostructuredArrow.map₂ S.t S.a).obj S.S).left
open Classical in
noncomputable abbrev JFCosBCtQDirectOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCosBCtQInputOf C) : C := letI := S.d; letI := S.e; letI := S.b; S.F.obj S.S.left
end CostructuredArrowBaseChange
section BifunctorShiftInterchange
open CategoryTheory CategoryTheory.Limits Opposite
structure JFShBiItQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Cat.{0,0}
  E : Cat.{0,0}
  M : AddCommMonCat.{0}
  [s : HasShift D M]
  [t : HasShift E M]
  [u : HasShift C M]
  G : D ⥤ E ⥤ C
  h : CommShift₂Setup C M
  X : D
  Y : E
  m : M
  n : M
abbrev JFShBiItQInputOf (C : Type) [Leanify.Types.SmallCategory C] := Σ W : JFShBiItQData C, letI := W.s; letI := W.t; letI := W.u; W.G.CommShift₂ W.h
open Classical in
noncomputable abbrev JFShBiItQFirstOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFShBiItQInputOf C) : Prop := letI := S.1.s; letI := S.1.t; letI := S.1.u; letI := S.2; let i := (S.1.G.flip.obj S.1.Y).commShiftIso S.1.m; i.hom ≫ i.inv = 𝟙 _
open Classical in
noncomputable abbrev JFShBiItQSecondOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFShBiItQInputOf C) : Prop := letI := S.1.s; letI := S.1.t; letI := S.1.u; letI := S.2; let i := (S.1.G.obj S.1.X).commShiftIso S.1.n; i.hom ≫ i.inv = 𝟙 _
end BifunctorShiftInterchange

section
open MeasureTheory
structure JBSpanningRealOf where
  μ : Measure ℝ
  [h : IsLocallyFiniteMeasure μ]
  ν : Measure ℝ
  hν : ν ≤ μ
  k : ℕ
  n : ℕ
noncomputable abbrev JBSpanningRealMassOf (z : JBSpanningRealOf) : ENNReal :=
  let _ := z.h
  z.μ ((Real.finiteSpanningSetsInIooRat z.μ).set z.k)
noncomputable abbrev JBSpanningRealExplicitOf (z : JBSpanningRealOf) : ENNReal :=
  z.μ (Set.Ioo (-(z.k + 1 : ℝ)) (z.k + 1))
noncomputable abbrev JBSpanningRealCompactOf (z : JBSpanningRealOf) : Prop :=
  let _ := z.h
  (⋃ j, z.μ.finiteSpanningSetsInCompact.set j) = Set.univ
noncomputable abbrev JBSpanningRealOpenOf (z : JBSpanningRealOf) : Prop :=
  let _ := z.h
  z.μ (z.μ.finiteSpanningSetsInOpen.set z.k) < ⊤
noncomputable abbrev JBSpanningRealSecondOf (z : JBSpanningRealOf) : Prop :=
  let _ := z.h
  (⋃ j, z.μ.finiteSpanningSetsInOpen'.set j) = Set.univ
noncomputable abbrev JBSpanningRealMeasurableOf (z : JBSpanningRealOf) : Prop :=
  let _ := z.h
  (z.μ.finiteSpanningSetsInOpen.mono (D := {s | MeasurableSet s}) (fun _ h => IsOpen.measurableSet h)).set z.k = z.μ.finiteSpanningSetsInOpen.set z.k
noncomputable abbrev JBSpanningRealDominatedOf (z : JBSpanningRealOf) : Prop :=
  let _ := z.h
  (Measure.FiniteSpanningSetsIn.ofLE z.hν z.μ.toFiniteSpanningSetsIn).set z.k = z.μ.toFiniteSpanningSetsIn.set z.k
noncomputable abbrev JBSpanningRealDisjointOf (z : JBSpanningRealOf) : Prop :=
  let _ := z.h
  (⋃ j, z.μ.toFiniteSpanningSetsIn.disjointed.set j) = Set.univ
noncomputable abbrev JBSpanningRealRectangleOf (z : JBSpanningRealOf) : Prop :=
  let _ := z.h
  (⋃ j, (z.μ.toFiniteSpanningSetsIn.prod (Measure.FiniteSpanningSetsIn.ofLE z.hν z.μ.toFiniteSpanningSetsIn)).set j) = Set.univ
noncomputable abbrev JBSpanningRealPowerOf (z : JBSpanningRealOf) : Prop :=
  let _ := z.h
  (⋃ j, (Measure.FiniteSpanningSetsIn.pi (μ := fun _ : Fin z.n => z.μ) (C := fun _ => {K | IsCompact K}) (fun _ => z.μ.finiteSpanningSetsInCompact)).set j) = Set.univ
noncomputable abbrev JBSpanningRealRayOf (z : JBSpanningRealOf) : Prop :=
  Measure.volumeIoiPow z.n ((Measure.finiteSpanningSetsIn_volumeIoiPow_range_Iio z.n).set z.k) < ⊤

end
section
structure JBAffineMotionOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  T : E ≃ᵃⁱ[ℝ] E
  L : E ≃ₗᵢ[ℝ] E
  p : E
  v : E
  A : AffineSubspace ℝ E
  u : A
  D : AffineSubspace ℝ E
  hD : D = ⊤
  x : D
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBAffineMotionMetricOf (z : JBAffineMotionOf E) : E :=
  z.T.toIsometryEquiv z.p
noncomputable abbrev JBAffineMotionTopologicalOf (z : JBAffineMotionOf E) : E :=
  z.T.toHomeomorph z.p
noncomputable abbrev JBAffineMotionContinuousOf (z : JBAffineMotionOf E) : Prop :=
  z.T.toContinuousAffineEquiv z.p = z.T z.p
noncomputable abbrev JBAffineMotionComposeOf (z : JBAffineMotionOf E) : Prop :=
  (z.T.trans z.L.toAffineIsometryEquiv) z.p = z.L (z.T z.p)
noncomputable abbrev JBAffineMotionVectorOf (z : JBAffineMotionOf E) : Prop :=
  z.T (AffineIsometryEquiv.constVAdd ℝ E z.v z.p) = AffineIsometryEquiv.vaddConst ℝ (z.T z.p) (z.T.linearIsometryEquiv z.v)
noncomputable abbrev JBAffineMotionSubtractOf (z : JBAffineMotionOf E) : Prop :=
  z.T.linearIsometryEquiv (AffineIsometryEquiv.constVSub ℝ z.p z.v) = AffineIsometryEquiv.constVSub ℝ (z.T z.p) (z.T z.v)
noncomputable abbrev JBAffineMotionRebuildOf (z : JBAffineMotionOf E) : Prop :=
  AffineIsometryEquiv.mk' z.T z.T.linearIsometryEquiv z.p (fun q => by rw [z.T.map_vsub, vsub_vadd]) z.v = z.T z.v
noncomputable abbrev JBAffineMotionWholeOf (z : JBAffineMotionOf E) : Prop :=
  let _ : Nonempty z.D := ⟨z.x⟩
  AffineIsometryEquiv.ofTop z.D z.hD z.x = z.x.val
noncomputable abbrev JBAffineMotionEqualOf (z : JBAffineMotionOf E) : Prop :=
  let _ : Nonempty z.D := ⟨z.x⟩
  (AffineIsometryEquiv.ofEq z.D ⊤ z.hD z.x).val = z.x.val
noncomputable abbrev JBAffineMotionRestrictedOf (z : JBAffineMotionOf E) : Prop :=
  let _ : Nonempty z.A := ⟨z.u⟩
  (z.A.equivMapOfInjective z.T.toAffineIsometry.toAffineMap z.T.injective z.u).val = z.T z.u.val
noncomputable abbrev JBAffineMotionSubspaceOf (z : JBAffineMotionOf E) : Prop :=
  let _ : Nonempty z.A := ⟨z.u⟩
  (AffineSubspace.isometryEquivMap z.T.toAffineIsometry z.A z.u).val = z.T z.u.val

end
section GeneratingSquareFamilies
open CategoryTheory CategoryTheory.Limits Opposite
open Classical in
noncomputable abbrev JFGnSqFmQSourceOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPDnSquareOf C) : C := SmallObject.functorObjSrcFamily S.2.2.2.1 S.2.2.2.2.2.2.1 S.2.2.2.2.2.2.2
open Classical in
noncomputable abbrev JFGnSqFmQSelectedSourceOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPDnSquareOf C) : C := S.2.1 S.2.2.2.2.2.2.2.i
open Classical in
noncomputable abbrev JFGnSqFmQTargetOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPDnSquareOf C) : C := SmallObject.functorObjTgtFamily S.2.2.2.1 S.2.2.2.2.2.2.1 S.2.2.2.2.2.2.2
open Classical in
noncomputable abbrev JFGnSqFmQSelectedTargetOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPDnSquareOf C) : C := S.2.2.1 S.2.2.2.2.2.2.2.i
open Classical in
noncomputable abbrev JFGnSqFmQLeftOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPDnSquareOf C) : SmallObject.functorObjSrcFamily S.2.2.2.1 S.2.2.2.2.2.2.1 S.2.2.2.2.2.2.2 ⟶ SmallObject.functorObjTgtFamily S.2.2.2.1 S.2.2.2.2.2.2.1 S.2.2.2.2.2.2.2 := SmallObject.functorObjLeftFamily S.2.2.2.1 S.2.2.2.2.2.2.1 S.2.2.2.2.2.2.2
open Classical in
noncomputable abbrev JFGnSqFmQMapOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPDnSquareOf C) : S.2.1 S.2.2.2.2.2.2.2.i ⟶ S.2.2.1 S.2.2.2.2.2.2.2.i := S.2.2.2.1 S.2.2.2.2.2.2.2.i
end GeneratingSquareFamilies
section ChainComplexCondition
open CategoryTheory CategoryTheory.Limits Opposite
open Classical in
noncomputable abbrev JFChnCxQComplexOf {C : Type} [Leanify.Types.SmallCategory C] [HasZeroMorphisms C] (S : JDChainOf C) : Prop := S.2.IsComplex
end ChainComplexCondition
section ChainPrepending
open CategoryTheory CategoryTheory.Limits Opposite
abbrev JFChnPrepQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JDChainOf C × C
open Classical in
noncomputable abbrev JFChnPrepQHeadOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFChnPrepQInputOf C) : C := ComposableArrows.Precomp.obj S.1.2 S.2 0
open Classical in
noncomputable abbrev JFChnPrepQNextOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFChnPrepQInputOf C) : C := ComposableArrows.Precomp.obj S.1.2 S.2 1
open Classical in
noncomputable abbrev JFChnPrepQInsertedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFChnPrepQInputOf C) : C := S.2
open Classical in
noncomputable abbrev JFChnPrepQOriginalOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFChnPrepQInputOf C) : C := S.1.2.left
end ChainPrepending
section RestrictedCommaForget
open CategoryTheory CategoryTheory.Limits Opposite
structure JFRsCmFgQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Cat.{0,0}
  B : Cat.{0,0}
  L : A ⥤ C
  R : B ⥤ C
  P : MorphismProperty C
  Q : MorphismProperty A
  W : MorphismProperty B
  [q : Q.IsMultiplicative]
  [w : W.IsMultiplicative]
  X : P.Comma L R Q W
  Y : P.Comma L R Q W
  f : MorphismProperty.Comma.Hom X Y
abbrev JFRsCmFgQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFRsCmFgQData C
open Classical in
noncomputable abbrev JFRsCmFgQUnderlyingOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFRsCmFgQInputOf C) : S.L.obj S.X.left ⟶ S.R.obj S.Y.right := S.L.map S.f.hom.left ≫ S.Y.hom
open Classical in
noncomputable abbrev JFRsCmFgQForgetOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFRsCmFgQInputOf C) : S.L.obj S.X.left ⟶ S.R.obj S.Y.right := letI := S.q; letI := S.w; S.X.hom ≫ S.R.map ((MorphismProperty.Comma.forget S.L S.R S.P S.Q S.W).map S.f).right
end RestrictedCommaForget
section RestrictedCommaLeft
open CategoryTheory CategoryTheory.Limits Opposite
structure JFRsCmLfQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Cat.{0,0}
  B : Cat.{0,0}
  L : A ⥤ C
  R : B ⥤ C
  P : MorphismProperty C
  Q : MorphismProperty A
  W : MorphismProperty B
  [q : Q.IsMultiplicative]
  [w : W.IsMultiplicative]
  H : A ⥤ C
  e : H ⟶ L
  h : ∀ X : P.Comma L R Q W, P (e.app X.left ≫ X.hom)
  X : P.Comma L R Q W
abbrev JFRsCmLfQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFRsCmLfQData C
open Classical in
noncomputable abbrev JFRsCmLfQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFRsCmLfQInputOf C) : S.H.obj S.X.left ⟶ S.R.obj S.X.right := letI := S.q; letI := S.w; ((MorphismProperty.Comma.mapLeft S.R S.e S.h).obj S.X).hom
open Classical in
noncomputable abbrev JFRsCmLfQDirectOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFRsCmLfQInputOf C) : S.H.obj S.X.left ⟶ S.R.obj S.X.right := S.e.app S.X.left ≫ S.X.hom
end RestrictedCommaLeft
section RestrictedCommaRight
open CategoryTheory CategoryTheory.Limits Opposite
structure JFRsCmRtQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Cat.{0,0}
  B : Cat.{0,0}
  L : A ⥤ C
  R : B ⥤ C
  P : MorphismProperty C
  Q : MorphismProperty A
  W : MorphismProperty B
  [q : Q.IsMultiplicative]
  [w : W.IsMultiplicative]
  H : B ⥤ C
  e : R ⟶ H
  h : ∀ X : P.Comma L R Q W, P (X.hom ≫ e.app X.right)
  X : P.Comma L R Q W
abbrev JFRsCmRtQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFRsCmRtQData C
open Classical in
noncomputable abbrev JFRsCmRtQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFRsCmRtQInputOf C) : S.L.obj S.X.left ⟶ S.H.obj S.X.right := letI := S.q; letI := S.w; ((MorphismProperty.Comma.mapRight S.L S.e S.h).obj S.X).hom
open Classical in
noncomputable abbrev JFRsCmRtQDirectOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFRsCmRtQInputOf C) : S.L.obj S.X.left ⟶ S.H.obj S.X.right := S.X.hom ≫ S.e.app S.X.right
end RestrictedCommaRight
section RestrictedOverTransport
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSlRsOfQData (C : Type) [Leanify.Types.SmallCategory C] where
  P : MorphismProperty C
  Q : MorphismProperty C
  [p : P.IsStableUnderComposition]
  [q : Q.IsMultiplicative]
  X : C
  Y : C
  f : X ⟶ Y
  h : P f
  Z : P.Over Q X
abbrev JFSlRsOfQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSlRsOfQData C
open Classical in
noncomputable abbrev JFSlRsOfQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSlRsOfQInputOf C) : S.Z.left ⟶ S.Y := letI := S.p; letI := S.q; ((MorphismProperty.Over.forget S.P S.Q S.Y).obj ((MorphismProperty.Over.map S.Q S.h).obj S.Z)).hom
open Classical in
noncomputable abbrev JFSlRsOfQDirectOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSlRsOfQInputOf C) : S.Z.left ⟶ S.Y := S.Z.hom ≫ S.f
end RestrictedOverTransport
section RestrictedUnderTransport
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCsRsOfQData (C : Type) [Leanify.Types.SmallCategory C] where
  P : MorphismProperty C
  Q : MorphismProperty C
  [p : P.IsStableUnderComposition]
  [q : Q.IsMultiplicative]
  X : C
  Y : C
  f : X ⟶ Y
  h : P f
  Z : P.Under Q Y
abbrev JFCsRsOfQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCsRsOfQData C
open Classical in
noncomputable abbrev JFCsRsOfQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCsRsOfQInputOf C) : S.X ⟶ S.Z.right := letI := S.p; letI := S.q; ((MorphismProperty.Under.forget S.P S.Q S.X).obj ((MorphismProperty.Under.map S.Q S.h).obj S.Z)).hom
open Classical in
noncomputable abbrev JFCsRsOfQDirectOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCsRsOfQInputOf C) : S.X ⟶ S.Z.right := S.f ≫ S.Z.hom
end RestrictedUnderTransport
section CospanSquareWhiskering
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCsSqWhQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Cat.{0,0}
  B : Cat.{0,0}
  D : Cat.{0,0}
  E : Cat.{0,0}
  H : Cat.{0,0}
  I : Cat.{0,0}
  J : Cat.{0,0}
  F : A ⥤ B
  G : D ⥤ B
  L : C ⥤ E
  R : H ⥤ E
  T : CatCospanTransform F G L R
  Q : CategoricalPullback.CatCommSqOver F G J
  U : I ⥤ J
  X : I
abbrev JFCsSqWhQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCsSqWhQData C
open Classical in
noncomputable abbrev JFCsSqWhQFirstOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCsSqWhQInputOf C) : C := (((CategoricalPullback.CatCommSqOver.transform S.I).obj S.T).obj (((CategoricalPullback.CatCommSqOver.precompose S.F S.G).obj S.U).obj S.Q)).fst.obj S.X
open Classical in
noncomputable abbrev JFCsSqWhQOtherOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCsSqWhQInputOf C) : C := (((CategoricalPullback.CatCommSqOver.precompose S.L S.R).obj S.U).obj (((CategoricalPullback.CatCommSqOver.transform S.J).obj S.T).obj S.Q)).fst.obj S.X
open Classical in
noncomputable abbrev JFCsSqWhQDirectOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCsSqWhQInputOf C) : C := S.T.left.obj (S.Q.fst.obj (S.U.obj S.X))
end CospanSquareWhiskering
section ShiftedArrowFunctoriality
open CategoryTheory CategoryTheory.Limits Opposite
structure JFShArFnQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Cat.{0,0}
  M : AddMonCat.{0}
  [s : HasShift D M]
  [t : HasShift C M]
  F : D ⥤ C
  [h : F.CommShift M]
  a : M
  b : M
  c : M
  e : b + a = c
  X : D
  Y : D
  Z : D
  f : ShiftedHom X Y a
  g : ShiftedHom Y Z b
abbrev JFShArFnQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFShArFnQData C
open Classical in
noncomputable abbrev JFShArFnQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFShArFnQInputOf C) : letI := S.t; ShiftedHom (S.F.obj S.X) (S.F.obj S.Z) S.c := letI := S.s; letI := S.t; letI := S.h; (S.f.comp S.g S.e).map S.F
open Classical in
noncomputable abbrev JFShArFnQDirectOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFShArFnQInputOf C) : letI := S.t; ShiftedHom (S.F.obj S.X) (S.F.obj S.Z) S.c := letI := S.s; letI := S.t; letI := S.h; (S.f.map S.F).comp (S.g.map S.F) S.e
end ShiftedArrowFunctoriality
section InjectiveDegreeComparison
open CategoryTheory CategoryTheory.Limits Opposite
abbrev JFInCchXQInputOf (C : Type) [Leanify.Types.SmallCategory C] [Preadditive C] [HasZeroObject C] := JFHInjectiveResolutionOf C × ℕ
open Classical in
noncomputable abbrev JFInCchXQExtensionOf {C : Type} [Leanify.Types.SmallCategory C] [Preadditive C] [HasZeroObject C] (S : JFInCchXQInputOf C) : C := S.1.2.cochainComplex.X (S.2 : ℤ)
open Classical in
noncomputable abbrev JFInCchXQOriginalOf {C : Type} [Leanify.Types.SmallCategory C] [Preadditive C] [HasZeroObject C] (S : JFInCchXQInputOf C) : C := S.1.2.cocomplex.X S.2
open Classical in
noncomputable abbrev JFInCchXQForwardOf {C : Type} [Leanify.Types.SmallCategory C] [Preadditive C] [HasZeroObject C] (S : JFInCchXQInputOf C) : S.1.2.cochainComplex.X (S.2 : ℤ) ⟶ S.1.2.cocomplex.X S.2 := (S.1.2.cochainComplexXIso (S.2 : ℤ) S.2 rfl).hom
open Classical in
noncomputable abbrev JFInCchXQBackOf {C : Type} [Leanify.Types.SmallCategory C] [Preadditive C] [HasZeroObject C] (S : JFInCchXQInputOf C) : S.1.2.cocomplex.X S.2 ⟶ S.1.2.cochainComplex.X (S.2 : ℤ) := (S.1.2.cochainComplexXIso (S.2 : ℤ) S.2 rfl).inv
end InjectiveDegreeComparison
section ProjectiveDegreeComparison
open CategoryTheory CategoryTheory.Limits Opposite
abbrev JFPrCchXQInputOf (C : Type) [Leanify.Types.SmallCategory C] [Preadditive C] [HasZeroObject C] := JFHProjectiveResolutionOf C × ℕ
open Classical in
noncomputable abbrev JFPrCchXQExtensionOf {C : Type} [Leanify.Types.SmallCategory C] [Preadditive C] [HasZeroObject C] (S : JFPrCchXQInputOf C) : C := S.1.2.cochainComplex.X (-(S.2 : ℤ))
open Classical in
noncomputable abbrev JFPrCchXQOriginalOf {C : Type} [Leanify.Types.SmallCategory C] [Preadditive C] [HasZeroObject C] (S : JFPrCchXQInputOf C) : C := S.1.2.complex.X S.2
open Classical in
noncomputable abbrev JFPrCchXQForwardOf {C : Type} [Leanify.Types.SmallCategory C] [Preadditive C] [HasZeroObject C] (S : JFPrCchXQInputOf C) : S.1.2.cochainComplex.X (-(S.2 : ℤ)) ⟶ S.1.2.complex.X S.2 := (S.1.2.cochainComplexXIso (-(S.2 : ℤ)) S.2 rfl).hom
open Classical in
noncomputable abbrev JFPrCchXQBackOf {C : Type} [Leanify.Types.SmallCategory C] [Preadditive C] [HasZeroObject C] (S : JFPrCchXQInputOf C) : S.1.2.complex.X S.2 ⟶ S.1.2.cochainComplex.X (-(S.2 : ℤ)) := (S.1.2.cochainComplexXIso (-(S.2 : ℤ)) S.2 rfl).inv
end ProjectiveDegreeComparison
section InducedArrowReconstruction
open CategoryTheory CategoryTheory.Limits Opposite
open Classical in
noncomputable abbrev JFInArRcQReconstructOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCCzInducedOf C) : JFCCzInducedOf C := ⟨S.1, S.2.1, S.2.2.1, S.2.2.2.1, InducedCategory.homMk (X := S.2.2.1) (Y := S.2.2.2.1) S.2.2.2.2.hom⟩
open Classical in
noncomputable abbrev JFInArRcQExtractOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCCzInducedOf C) : S.2.1 S.2.2.1 ⟶ S.2.1 S.2.2.2.1 := S.2.2.2.2.hom
end InducedArrowReconstruction
section MonicSliceInclusions
open CategoryTheory CategoryTheory.Limits Opposite
abbrev JFMonSlInQInputOf (C : Type) [Leanify.Types.SmallCategory C] := Σ X : C, MonoOver X
open Classical in
noncomputable abbrev JFMonSlInQUnderlyingOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFMonSlInQInputOf C) : S.2.obj.left ⟶ S.1 := S.2.arrow
open Classical in
noncomputable abbrev JFMonSlInQForgetOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFMonSlInQInputOf C) : S.2.obj.left ⟶ S.1 := ((MonoOver.forget S.1).obj S.2).hom
end MonicSliceInclusions
section ReflectionIndexArrows
open CategoryTheory CategoryTheory.Limits Opposite
open Classical in
noncomputable abbrev JFRfIxArQSourceOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCRnReflectionOf C) : C := S.2.2.obj₁
open Classical in
noncomputable abbrev JFRfIxArQTargetOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCRnReflectionOf C) : C := S.2.2.obj₂
open Classical in
noncomputable abbrev JFRfIxArQArrowOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCRnReflectionOf C) : S.2.2.obj₁ ⟶ S.2.2.obj₂ := S.2.2.1.1.hom
open Classical in
noncomputable abbrev JFRfIxArQAdmissibleOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCRnReflectionOf C) : Prop := S.1 (S.2.2.1.1.hom : S.2.2.obj₁ ⟶ S.2.2.obj₂)
end ReflectionIndexArrows
section DialecticaTensorComponents
open CategoryTheory CategoryTheory.Limits Opposite
abbrev JFDiTsCpQInputOf (C : Type) [Leanify.Types.SmallCategory C] [HasFiniteProducts C] [HasPullbacks C] := Dial C × Dial C
open Classical in
noncomputable abbrev JFDiTsCpQSourceOf {C : Type} [Leanify.Types.SmallCategory C] [HasFiniteProducts C] [HasPullbacks C] (S : JFDiTsCpQInputOf C) : C := (Dial.tensorObjImpl S.1 S.2).src
open Classical in
noncomputable abbrev JFDiTsCpQSourceProductOf {C : Type} [Leanify.Types.SmallCategory C] [HasFiniteProducts C] [HasPullbacks C] (S : JFDiTsCpQInputOf C) : C := S.1.src ⨯ S.2.src
open Classical in
noncomputable abbrev JFDiTsCpQTargetOf {C : Type} [Leanify.Types.SmallCategory C] [HasFiniteProducts C] [HasPullbacks C] (S : JFDiTsCpQInputOf C) : C := (Dial.tensorObjImpl S.1 S.2).tgt
open Classical in
noncomputable abbrev JFDiTsCpQTargetProductOf {C : Type} [Leanify.Types.SmallCategory C] [HasFiniteProducts C] [HasPullbacks C] (S : JFDiTsCpQInputOf C) : C := S.1.tgt ⨯ S.2.tgt
end DialecticaTensorComponents
section RelativeBimoduleTensors
open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.MonoidalCategory
structure JFBiTsCoQData (C : Type) [Leanify.Types.SmallCategory C] [MonoidalCategory C] where
  [h : HasCoequalizers C]
  [l : ∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [r : ∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
  A : Mon C
  B : Mon C
  D : Mon C
  P : Bimod A B
  Q : Bimod B D
abbrev JFBiTsCoQInputOf (C : Type) [Leanify.Types.SmallCategory C] [MonoidalCategory C] := JFBiTsCoQData C
open Classical in
noncomputable abbrev JFBiTsCoQTensorOf {C : Type} [Leanify.Types.SmallCategory C] [MonoidalCategory C] (S : JFBiTsCoQInputOf C) : C := letI := S.h; letI := S.l; letI := S.r; (Bimod.tensorBimod S.P S.Q).X
open Classical in
noncomputable abbrev JFBiTsCoQQuotientOf {C : Type} [Leanify.Types.SmallCategory C] [MonoidalCategory C] (S : JFBiTsCoQInputOf C) : C := letI := S.h; Bimod.TensorBimod.X S.P S.Q
end RelativeBimoduleTensors
section HypercoverIndexTransport
open CategoryTheory CategoryTheory.Limits Opposite
structure JFHyIxTpQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  E : PreOneHypercover.{0} X
  i : E.I₀
  j : E.I₀
  p : E.I₀
  q : E.I₀
  h : i = p
  g : j = q
  k : E.I₁ i j
abbrev JFHyIxTpQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFHyIxTpQData C
open Classical in
noncomputable abbrev JFHyIxTpQOriginalOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFHyIxTpQInputOf C) : C := S.E.Y S.k
open Classical in
noncomputable abbrev JFHyIxTpQChangedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFHyIxTpQInputOf C) : C := S.E.Y (S.E.congrIndexOneOfEq S.h S.g S.k)
open Classical in
noncomputable abbrev JFHyIxTpQInverseOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFHyIxTpQInputOf C) : S.E.Y (S.E.congrIndexOneOfEq S.h S.g S.k) ⟶ S.E.Y S.k := (S.E.congrIndexOneOfEqIso S.h S.g S.k).hom
end HypercoverIndexTransport
section HypercoverOverlapSieves
open CategoryTheory CategoryTheory.Limits Opposite
structure JFHyOvSvQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  E : PreOneHypercover.{0} X
  i : E.I₀
  j : E.I₀
  k : E.I₁ i j
abbrev JFHyOvSvQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFHyOvSvQData C
open Classical in
noncomputable abbrev JFHyOvSvQIdentityOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFHyOvSvQInputOf C) : Prop := S.E.sieve₁ (S.E.p₁ S.k) (S.E.p₂ S.k) (𝟙 _)
open Classical in
noncomputable abbrev JFHyOvSvQCommutingOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFHyOvSvQInputOf C) : Prop := S.E.p₁ S.k ≫ S.E.f S.i = S.E.p₂ S.k ≫ S.E.f S.j
end HypercoverOverlapSieves
section CanonicalHypercoverOverlap
open CategoryTheory CategoryTheory.Limits Opposite
structure JFHyCanOvQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  E : PreZeroHypercover.{0} X
  [h : E.HasPullbacks]
  i : E.I₀
  j : E.I₀
abbrev JFHyCanOvQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFHyCanOvQData C
open Classical in
noncomputable abbrev JFHyCanOvQOverlapOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFHyCanOvQInputOf C) : C := (letI := S.h; S.E.toPreOneHypercover.Y (i₁ := S.i) (i₂ := S.j) PUnit.unit)
open Classical in
noncomputable abbrev JFHyCanOvQLeftOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFHyCanOvQInputOf C) : (letI := S.h; S.E.toPreOneHypercover.Y (i₁ := S.i) (i₂ := S.j) PUnit.unit) ⟶ S.X := letI := S.h; S.E.toPreOneHypercover.p₁ (i₁ := S.i) (i₂ := S.j) PUnit.unit ≫ S.E.f S.i
open Classical in
noncomputable abbrev JFHyCanOvQRightOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFHyCanOvQInputOf C) : (letI := S.h; S.E.toPreOneHypercover.Y (i₁ := S.i) (i₂ := S.j) PUnit.unit) ⟶ S.X := letI := S.h; S.E.toPreOneHypercover.p₂ (i₁ := S.i) (i₂ := S.j) PUnit.unit ≫ S.E.f S.j
end CanonicalHypercoverOverlap
section PresieveDiagramArrows
open CategoryTheory CategoryTheory.Limits Opposite
abbrev JFPrSvDgQInputOf (C : Type) [Leanify.Types.SmallCategory C] := Σ (X : C) (P : Presieve X), P.category
open Classical in
noncomputable abbrev JFPrSvDgQObjectOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPrSvDgQInputOf C) : C := S.2.1.diagram.obj S.2.2
open Classical in
noncomputable abbrev JFPrSvDgQLegOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPrSvDgQInputOf C) : S.2.1.diagram.obj S.2.2 ⟶ S.1 := S.2.1.cocone.ι.app S.2.2
open Classical in
noncomputable abbrev JFPrSvDgQArrowOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPrSvDgQInputOf C) : S.2.1.diagram.obj S.2.2 ⟶ S.1 := S.2.2.obj.hom
end PresieveDiagramArrows

section
structure JBQuadMotionOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  Q : QuadraticForm ℝ E
  D : QuadraticForm ℝ E
  f : Q.IsometryEquiv D
  x : E
  y : E
  b : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E
  hb : (QuadraticMap.associated Q).IsOrthoᵢ b
  i : Fin (Module.finrank ℝ E)
  w : Fin (Module.finrank ℝ E) → ℝ
  u : Fin (Module.finrank ℝ E) → ℝˣ
  h : ∀ j, w j * (u j : ℝ) ^ 2 = Q (b j)
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBQuadMotionLeftOf (z : JBQuadMotionOf E) : E :=
  (QuadraticMap.Isometry.inl z.Q z.D z.x).1
noncomputable abbrev JBQuadMotionLeftProjOf (z : JBQuadMotionOf E) : E :=
  QuadraticMap.Isometry.fst E z.Q (z.x,z.y)
noncomputable abbrev JBQuadMotionRightOf (z : JBQuadMotionOf E) : E :=
  (QuadraticMap.Isometry.inr z.Q z.D z.y).2
noncomputable abbrev JBQuadMotionRightProjOf (z : JBQuadMotionOf E) : E :=
  QuadraticMap.Isometry.snd E z.D (z.x,z.y)
noncomputable abbrev JBQuadMotionTransOf (z : JBQuadMotionOf E) : Prop :=
  ((QuadraticMap.IsometryEquiv.refl z.Q).trans z.f) z.x = z.f z.x
noncomputable abbrev JBQuadMotionProductOf (z : JBQuadMotionOf E) : Prop :=
  (z.f.prod z.f.symm) (z.x,z.y) = (z.f z.x,z.f.symm z.y)
noncomputable abbrev JBQuadMotionExchangeOf (z : JBQuadMotionOf E) : Prop :=
  QuadraticMap.IsometryEquiv.prodComm z.Q z.D (z.x,z.y) = (z.y,z.x)
noncomputable abbrev JBQuadMotionMiddleOf (z : JBQuadMotionOf E) : Prop :=
  QuadraticMap.IsometryEquiv.prodProdProdComm z.Q z.D z.Q z.D ((z.x,z.y),(z.x,z.y)) = ((z.x,z.x),(z.y,z.y))
noncomputable abbrev JBQuadMotionSingleOf (z : JBQuadMotionOf E) : Prop :=
  QuadraticMap.Isometry.single (Mᵢ := (fun _ : Fin (Module.finrank ℝ E) => E)) (fun _ => z.Q) z.i z.x = Pi.single z.i z.x
noncomputable abbrev JBQuadMotionProjectionOf (z : JBQuadMotionOf E) : Prop :=
  QuadraticMap.Isometry.proj (Mᵢ := (fun _ : Fin (Module.finrank ℝ E) => E)) z.i z.Q (fun _ => z.x) = z.x
noncomputable abbrev JBQuadMotionFamilyOf (z : JBQuadMotionOf E) : Prop :=
  QuadraticMap.IsometryEquiv.pi (Mᵢ := (fun _ : Fin (Module.finrank ℝ E) => E)) (Nᵢ := (fun _ : Fin (Module.finrank ℝ E) => E)) (fun _ => z.f) (fun _ => z.x) = (fun _ => z.f z.x)
noncomputable abbrev JBQuadMotionOrthogonalOf (z : JBQuadMotionOf E) : Prop :=
  z.Q.isometryEquivWeightedSumSquares z.b z.hb z.x = z.Q.isometryEquivBasisRepr z.b z.x
noncomputable abbrev JBQuadMotionScaleOf (z : JBQuadMotionOf E) : Prop :=
  QuadraticForm.isometryEquivWeightedSumSquaresWeightedSumSquares (R := ℝ) (w := (fun j => z.Q (z.b j))) (w' := z.w) z.u z.h (z.b.equivFun z.x) = z.u • (z.b.equivFun z.x)
noncomputable abbrev JBQuadMotionCongruenceOf (z : JBQuadMotionOf E) : Prop :=
  QuadraticForm.weightedSumSquaresCongr (R := ℝ) (funext z.h) (z.b.equivFun z.x) = (z.b.equivFun z.x)

end
section
open CategoryTheory TopologicalSpace
structure JBOpenImageOf where
  X : TopCat.{0}
  Y : TopCat.{0}
  Z : TopCat.{0}
  f : X ⟶ Y
  hf : IsOpenMap f
  h : Topology.IsInducing f
  g : Y ⟶ Z
  ι : Type
  U : ι → Opens X
  i : ι
  V : Opens Y
  W : Opens Z
  w : Opens X → ℝ
noncomputable abbrev JBOpenImageFrameOf (z : JBOpenImageOf) : ℝ :=
  z.w (z.f.frameHom z.V)
noncomputable abbrev JBOpenImageFunctorOf (z : JBOpenImageOf) : ℝ :=
  z.w ((Opens.map z.f).obj z.V)
noncomputable abbrev JBOpenImageIntersectionOf (z : JBOpenImageOf) : Prop :=
  Opens.infLELeft (z.U z.i) (iSup z.U) ≫ (Opens.leSupr z.U z.i) = Opens.infLERight (z.U z.i) (iSup z.U)
noncomputable abbrev JBOpenImageEmptyOf (z : JBOpenImageOf) : Prop :=
  Opens.botLE (z.U z.i) ≫ (Opens.leSupr z.U z.i) = Opens.botLE (iSup z.U)
noncomputable abbrev JBOpenImageEntireOf (z : JBOpenImageOf) : Prop :=
  (Opens.leSupr z.U z.i) ≫ Opens.leTop (iSup z.U) = Opens.leTop (z.U z.i)
noncomputable abbrev JBOpenImagePreimageOf (z : JBOpenImageOf) : Prop :=
  (Opens.leSupr z.U z.i) ≫ Opens.leMapTop z.f (iSup z.U) = Opens.leMapTop z.f (z.U z.i)
noncomputable abbrev JBOpenImageHomeoOf (z : JBOpenImageOf) : Prop :=
  (Opens.inclusionTopIso z.X).inv ≫ (Opens.inclusionTopIso z.X).hom = 𝟙 _
noncomputable abbrev JBOpenImageIdentityOf (z : JBOpenImageOf) : Prop :=
  (Opens.mapId z.X).hom.app (z.U z.i) ≫ (Opens.mapId z.X).inv.app (z.U z.i) = 𝟙 _
noncomputable abbrev JBOpenImageCompositeOf (z : JBOpenImageOf) : Prop :=
  (Opens.mapComp z.f z.g).hom.app z.W ≫ (Opens.mapComp z.f z.g).inv.app z.W = 𝟙 _
noncomputable abbrev JBOpenImageEqualityOf (z : JBOpenImageOf) : Prop :=
  let e := Opens.mapIso (z.f ≫ 𝟙 z.Y) z.f (Category.comp_id _)
  e.hom.app z.V ≫ e.inv.app z.V = 𝟙 _
noncomputable abbrev JBOpenImageImageOf (z : JBOpenImageOf) : Prop :=
  z.hf.functor.map (Opens.leSupr z.U z.i) = IsOpenMap.functorMap (f := z.f) (U := (z.U z.i)) (V := (iSup z.U)) (z.hf _ (z.U z.i).isOpen) (z.hf _ (iSup z.U).isOpen) (le_iSup _ _)
noncomputable abbrev JBOpenImageInducedOf (z : JBOpenImageOf) : Prop :=
  (Opens.map z.f).obj (z.h.functorObj (z.U z.i)) = (z.U z.i)
noncomputable abbrev JBOpenImageLeftOf (z : JBOpenImageOf) : Prop :=
  (z.hf.adjunction.homEquiv (z.U z.i) (z.hf.functor.obj (iSup z.U))).symm ((z.hf.adjunction.homEquiv (z.U z.i) (z.hf.functor.obj (iSup z.U))) (z.hf.functor.map (Opens.leSupr z.U z.i))) = z.hf.functor.map (Opens.leSupr z.U z.i)
noncomputable abbrev JBOpenImageRightOf (z : JBOpenImageOf) : Prop :=
  z.h.adjunction.counit.app (z.U z.i) = homOfLE (z.h.map_functorObj (z.U z.i)).le

end
section
open CategoryTheory TopologicalSpace Opposite
structure JBPresheafTransportOf where
  X : TopCat.{0}
  Y : TopCat.{0}
  H : X ≅ Y
  f : X ⟶ Y
  hf : IsOpenMap f
  F : X.Presheaf (Type 0)
  G : Y.Presheaf (Type 0)
  a : (TopCat.Presheaf.pushforward (Type 0) H.hom).obj F ⟶ G
  V : Opens X
  U : Opens X
  h : U ≤ V
  s : F.obj (op V)
  w : F.obj (op U) → ℝ
noncomputable abbrev JBPresheafTransportRestrictionOf (z : JBPresheafTransportOf) : ℝ :=
  z.w (TopCat.Presheaf.restrict (F := z.F) (V := z.V) (U := z.U) z.s (homOfLE z.h))
noncomputable abbrev JBPresheafTransportSmallerOf (z : JBPresheafTransportOf) : ℝ :=
  z.w (TopCat.Presheaf.restrictOpen (F := z.F) (V := z.V) z.s z.U z.h)
noncomputable abbrev JBPresheafTransportIdentityOf (z : JBPresheafTransportOf) : Prop :=
  (TopCat.Presheaf.Pushforward.id z.F).hom ≫ (TopCat.Presheaf.Pushforward.id z.F).inv = 𝟙 _
noncomputable abbrev JBPresheafTransportCompositionOf (z : JBPresheafTransportOf) : Prop :=
  (TopCat.Presheaf.Pushforward.comp z.f z.H.inv z.F).hom ≫ (TopCat.Presheaf.Pushforward.comp z.f z.H.inv z.F).inv = 𝟙 _
noncomputable abbrev JBPresheafTransportTransportOf (z : JBPresheafTransportOf) : Prop :=
  let i := TopCat.Presheaf.pushforwardEq (Category.comp_id z.f) z.F
  i.hom ≫ i.inv = 𝟙 _
noncomputable abbrev JBPresheafTransportCorrespondenceOf (z : JBPresheafTransportOf) : Prop :=
  TopCat.Presheaf.pushforwardToOfIso z.H.symm (TopCat.Presheaf.toPushforwardOfIso z.H z.a) = z.a
noncomputable abbrev JBPresheafTransportUnitOf (z : JBPresheafTransportOf) : Prop :=
  (TopCat.Presheaf.presheafEquivOfIso (Type 0) z.H).unitIso.hom.app z.F ≫ (TopCat.Presheaf.presheafEquivOfIso (Type 0) z.H).unitIso.inv.app z.F = 𝟙 _
noncomputable abbrev JBPresheafTransportSectionOf (z : JBPresheafTransportOf) : Prop :=
  (TopCat.Presheaf.pullbackObjObjOfImageOpen z.f z.G z.U (z.hf _ z.U.isOpen)).hom ≫ (TopCat.Presheaf.pullbackObjObjOfImageOpen z.f z.G z.U (z.hf _ z.U.isOpen)).inv = 𝟙 _
noncomputable abbrev JBPresheafTransportObjectOf (z : JBPresheafTransportOf) : Prop :=
  (z.hf.pullbackObjIso z.G).hom.app (op z.U) = (TopCat.Presheaf.pullbackObjObjOfImageOpen z.f z.G z.U (z.hf _ z.U.isOpen)).hom
noncomputable abbrev JBPresheafTransportFunctorOf (z : JBPresheafTransportOf) : Prop :=
  (z.hf.pullbackIso (C := Type 0)).hom.app z.G = (z.hf.pullbackObjIso z.G).hom
noncomputable abbrev JBPresheafTransportForwardOf (z : JBPresheafTransportOf) : Prop :=
  let i := TopCat.Presheaf.pullbackHomIsoPushforwardInv (Type 0) z.H
  i.hom.app z.G ≫ i.inv.app z.G = 𝟙 _
noncomputable abbrev JBPresheafTransportBackwardOf (z : JBPresheafTransportOf) : Prop :=
  let i := TopCat.Presheaf.pullbackInvIsoPushforwardHom (Type 0) z.H
  i.hom.app z.F ≫ i.inv.app z.F = 𝟙 _
noncomputable abbrev JBPresheafTransportAdjunctionOf (z : JBPresheafTransportOf) : Prop :=
  (TopCat.Presheaf.pullback (Type 0) z.f).map ((TopCat.Presheaf.pullbackPushforwardAdjunction (Type 0) z.f).unit.app z.G) ≫ (TopCat.Presheaf.pullbackPushforwardAdjunction (Type 0) z.f).counit.app ((TopCat.Presheaf.pullback (Type 0) z.f).obj z.G) = 𝟙 _

end
section
open scoped ENNReal
structure JBNormedPowerLpOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  p : ℝ≥0∞
  [hp : Fact (1 ≤ p)]
  n : ℕ
  i : Fin n
  x : PiLp p (fun _ : Fin n => E)
  y : PiLp p (fun _ : Fin n ⊕ Fin n => E)
  a : PiLp p (fun _ : Σ _ : Fin n, Fin n => E)
  e : Fin n ≃ Fin n
  L : Fin n → E ≃ₗᵢ[ℝ] E
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBNormedPowerLpProjectionOf (z : JBNormedPowerLpOf E) : E :=
  PiLp.proj (𝕜 := ℝ) z.p (fun _ : Fin z.n => E) z.i z.x
noncomputable abbrev JBNormedPowerLpLinearOf (z : JBNormedPowerLpOf E) : E :=
  PiLp.projₗ (𝕜 := ℝ) z.p (fun _ : Fin z.n => E) z.i z.x
noncomputable abbrev JBNormedPowerLpUniformOf (z : JBNormedPowerLpOf E) : Prop :=
  PiLp.uniformEquiv z.p (fun _ : Fin z.n => E) z.x = PiLp.homeomorph z.p (fun _ : Fin z.n => E) z.x
noncomputable abbrev JBNormedPowerLpContinuousOf (z : JBNormedPowerLpOf E) : Prop :=
  PiLp.continuousLinearEquiv z.p ℝ (fun _ : Fin z.n => E) z.x = PiLp.homeomorph z.p (fun _ : Fin z.n => E) z.x
noncomputable abbrev JBNormedPowerLpMaxOf (z : JBNormedPowerLpOf E) : Prop :=
  PiLp.equivₗᵢ (𝕜 := ℝ) (β := (fun _ : Fin z.n => E)) (WithLp.toLp ∞ z.x.ofLp) = z.x.ofLp
noncomputable abbrev JBNormedPowerLpSingleOf (z : JBNormedPowerLpOf E) : Prop :=
  PiLp.basisFun z.p ℝ (Fin z.n) z.i = PiLp.single z.p z.i 1
noncomputable abbrev JBNormedPowerLpUniqueOf (z : JBNormedPowerLpOf E) : Prop :=
  PiLp.equivOfUnique z.p ℝ (fun _ : Unit => E) (WithLp.toLp z.p (fun _ => z.x z.i)) = z.x z.i
noncomputable abbrev JBNormedPowerLpPermuteOf (z : JBNormedPowerLpOf E) : Prop :=
  let _ := z.hp
  LinearIsometryEquiv.piLpCongrLeft z.p ℝ E z.e z.x = Equiv.piCongrLeft' (fun _ : Fin z.n => E) z.e z.x
noncomputable abbrev JBNormedPowerLpFamilyOf (z : JBNormedPowerLpOf E) : Prop :=
  let _ := z.hp
  LinearIsometryEquiv.piLpCongrRight z.p z.L z.x z.i = z.L z.i (z.x z.i)
noncomputable abbrev JBNormedPowerLpCurryOf (z : JBNormedPowerLpOf E) : Prop :=
  let _ := z.hp
  LinearIsometryEquiv.piLpCurry ℝ z.p (κ := fun _ : Fin z.n => Fin z.n) (fun _ _ => E) z.a z.i z.i = z.a ⟨z.i,z.i⟩
noncomputable abbrev JBNormedPowerLpLeftOf (z : JBNormedPowerLpOf E) : Prop :=
  let _ := z.hp
  (PiLp.sumPiLpEquivProdLpPiLp (𝕜 := ℝ) (p := z.p) (α := fun _ : Fin z.n ⊕ Fin z.n => E) z.y).ofLp.1 z.i = z.y (.inl z.i)
noncomputable abbrev JBNormedPowerLpRightOf (z : JBNormedPowerLpOf E) : Prop :=
  let _ := z.hp
  (PiLp.sumPiLpEquivProdLpPiLp (𝕜 := ℝ) (p := z.p) (α := fun _ : Fin z.n ⊕ Fin z.n => E) z.y).ofLp.2 z.i = z.y (.inr z.i)

end
section
structure JBStarMatrixTrialOf (A : Type) [CStarAlgebra A] where
  n : ℕ
  M : Matrix (Fin n) (Fin n) A
  e : Fin n ≃ Fin n
  i : Fin n
  j : Fin n
  f : A →⋆ₙₐ[ℂ] A
variable {A : Type} [CStarAlgebra A]
noncomputable abbrev JBStarMatrixTrialEntryOf (z : JBStarMatrixTrialOf A) : A :=
  CStarMatrix.ofMatrixL z.M z.i z.j
noncomputable abbrev JBStarMatrixTrialUnderlyingOf (z : JBStarMatrixTrialOf A) : A :=
  CStarMatrix.ofMatrixₗ (R := ℂ) z.M z.i z.j
noncomputable abbrev JBStarMatrixTrialTransposeOf (z : JBStarMatrixTrialOf A) : Prop :=
  CStarMatrix.transpose (CStarMatrix.ofMatrix z.M) z.i z.j = z.M z.j z.i
noncomputable abbrev JBStarMatrixTrialRingOf (z : JBStarMatrixTrialOf A) : Prop :=
  CStarMatrix.ofMatrixRingEquiv z.M = (CStarMatrix.ofMatrix z.M)
noncomputable abbrev JBStarMatrixTrialStarOf (z : JBStarMatrixTrialOf A) : Prop :=
  CStarMatrix.ofMatrixStarAlgEquiv z.M = (CStarMatrix.ofMatrix z.M)
noncomputable abbrev JBStarMatrixTrialOneOf (z : JBStarMatrixTrialOf A) : Prop :=
  CStarMatrix.toOneByOne Unit ℂ A (z.M z.i z.j) () () = z.M z.i z.j
noncomputable abbrev JBStarMatrixTrialReindexOf (z : JBStarMatrixTrialOf A) : Prop :=
  CStarMatrix.reindexₐ ℂ A z.e (CStarMatrix.ofMatrix z.M) = CStarMatrix.reindexₗ ℂ A z.e z.e (CStarMatrix.ofMatrix z.M)
noncomputable abbrev JBStarMatrixTrialScalarOf (z : JBStarMatrixTrialOf A) : Prop :=
  CStarMatrix.mapₙₐ z.f (CStarMatrix.ofMatrix z.M) = CStarMatrix.mapₗ (z.f : A →ₗ[ℂ] A) (CStarMatrix.ofMatrix z.M)
noncomputable abbrev JBStarMatrixTrialImageOf (z : JBStarMatrixTrialOf A) : Prop :=
  CStarMatrix.mapₙₐ z.f (CStarMatrix.ofMatrix z.M) z.i z.j = z.f (z.M z.i z.j)
noncomputable abbrev JBStarMatrixTrialOperatorOf (z : JBStarMatrixTrialOf A) : Prop :=
  (CStarMatrix.toCLMNonUnitalAlgHom (CStarMatrix.ofMatrix z.M)).unop = CStarMatrix.toCLM (CStarMatrix.ofMatrix z.M)

end
section
structure JBOrderedBlocksOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  n : ℕ
  c : OrderedFinpartition n
  j : Fin n
  v : Fin n → E
  p : ∀ i, ContinuousMultilinearMap ℝ (fun _ : Fin (c.partSize i) => E) E
  f : ContinuousMultilinearMap ℝ (fun _ : Fin c.length => E) E
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBOrderedBlocksCompositeOf (z : JBOrderedBlocksOf E) : E :=
  z.c.compAlongOrderedFinpartition z.f z.p z.v
noncomputable abbrev JBOrderedBlocksOuterOf (z : JBOrderedBlocksOf E) : E :=
  z.f (z.c.applyOrderedFinpartition z.p z.v)
noncomputable abbrev JBOrderedBlocksLinearOf (z : JBOrderedBlocksOf E) : Prop :=
  z.c.compAlongOrderedFinpartitionₗ z.f z.p = z.c.compAlongOrderedFinpartition z.f z.p
noncomputable abbrev JBOrderedBlocksContinuousOf (z : JBOrderedBlocksOf E) : Prop :=
  z.c.compAlongOrderedFinpartitionL ℝ E E E z.f z.p = z.c.compAlongOrderedFinpartition z.f z.p
noncomputable abbrev JBOrderedBlocksBoundOf (z : JBOrderedBlocksOf E) : Prop :=
  ‖z.c.compAlongOrderedFinpartition z.f z.p‖ ≤ ‖z.f‖ * ∏ i, ‖z.p i‖
noncomputable abbrev JBOrderedBlocksNormOf (z : JBOrderedBlocksOf E) : Prop :=
  ‖z.c.compAlongOrderedFinpartitionL ℝ E E E z.f‖ ≤ ‖z.f‖
noncomputable abbrev JBOrderedBlocksRecoverOf (z : JBOrderedBlocksOf E) : Prop :=
  z.c.emb (z.c.index z.j) (z.c.invEmbedding z.j) = z.j
noncomputable abbrev JBOrderedBlocksSigmaOf (z : JBOrderedBlocksOf E) : Prop :=
  z.c.equivSigma.symm z.j = ⟨(z.c.index z.j), z.c.invEmbedding z.j⟩
noncomputable abbrev JBOrderedBlocksAtomicOf (z : JBOrderedBlocksOf E) : Prop :=
  (OrderedFinpartition.atomic z.n).length = z.n
noncomputable abbrev JBOrderedBlocksCodeOf (z : JBOrderedBlocksOf E) : Prop :=
  ∀ d : OrderedFinpartition z.n, OrderedFinpartition.embSigma z.n d = OrderedFinpartition.embSigma z.n z.c → d = z.c
noncomputable abbrev JBOrderedBlocksLeftOf (z : JBOrderedBlocksOf E) : Prop :=
  (OrderedFinpartition.extendEquiv z.n).symm z.c.extendLeft = ⟨z.c, none⟩
noncomputable abbrev JBOrderedBlocksMiddleOf (z : JBOrderedBlocksOf E) : Prop :=
  (OrderedFinpartition.extendEquiv z.n).symm (z.c.extendMiddle (z.c.index z.j)) = ⟨z.c, some (z.c.index z.j)⟩

end
section
structure JBWeakOpPairOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  S : E →WOT[ℝ] E
  T : E →WOT[ℝ] E
  x : E
  y : StrongDual ℝ E
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBWeakOpPairCoordinateOf (z : JBWeakOpPairOf E) : ℝ :=
  ContinuousLinearMapWOT.inducingFn (RingHom.id ℝ) E E z.S (z.x,z.y)
noncomputable abbrev JBWeakOpPairPairingOf (z : JBWeakOpPairOf E) : ℝ :=
  z.y (z.S z.x)
noncomputable abbrev JBWeakOpPairMapOf (z : JBWeakOpPairOf E) : E :=
  ContinuousLinearMapWOT.equiv z.S z.x
noncomputable abbrev JBWeakOpPairAddOf (z : JBWeakOpPairOf E) : E :=
  ContinuousLinearMapWOT.addEquiv z.S z.x
noncomputable abbrev JBWeakOpPairLinearOf (z : JBWeakOpPairOf E) : Prop :=
  ContinuousLinearMapWOT.linearEquiv ℝ z.S = ContinuousLinearMapWOT.addEquiv z.S
noncomputable abbrev JBWeakOpPairAlgebraOf (z : JBWeakOpPairOf E) : Prop :=
  ContinuousLinearMapWOT.algEquiv ℝ z.S = ContinuousLinearMapWOT.ringEquiv z.S
noncomputable abbrev JBWeakOpPairIdentityOf (z : JBWeakOpPairOf E) : Prop :=
  ContinuousLinearMapWOT.id ℝ E z.x = z.x
noncomputable abbrev JBWeakOpPairRoundOf (z : JBWeakOpPairOf E) : Prop :=
  ContinuousLinearMap.WOTofCLM z.S.toCLM = z.S
noncomputable abbrev JBWeakOpPairPreOf (z : JBWeakOpPairOf E) : Prop :=
  ContinuousLinearMapWOT.precompCLM z.S z.T z.x = z.T (z.S z.x)
noncomputable abbrev JBWeakOpPairPostOf (z : JBWeakOpPairOf E) : Prop :=
  ContinuousLinearMapWOT.postcompCLM z.T z.S = ContinuousLinearMapWOT.precompCLM z.S z.T

end
section ComparisonCoalgebraCarriers
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCmCoCaQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Cat.{0,0}
  L : D ⥤ C
  R : C ⥤ D
  h : L ⊣ R
  X : D
abbrev JFCmCoCaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCmCoCaQData C
open Classical in
noncomputable abbrev JFCmCoCaQCarrierOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCmCoCaQInputOf C) : C := ((Comonad.comparison S.h).obj S.X).A
open Classical in
noncomputable abbrev JFCmCoCaQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCmCoCaQInputOf C) : C := S.L.obj S.X
open Classical in
noncomputable abbrev JFCmCoCaQMapOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCmCoCaQInputOf C) : S.L.obj S.X ⟶ S.L.obj (S.R.obj (S.L.obj S.X)) := ((Comonad.comparison S.h).obj S.X).a
open Classical in
noncomputable abbrev JFCmCoCaQUnitOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCmCoCaQInputOf C) : S.L.obj S.X ⟶ S.L.obj (S.R.obj (S.L.obj S.X)) := S.L.map (S.h.unit.app S.X)
end ComparisonCoalgebraCarriers
section ParametrizedTransposes
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPrmTrQData (C : Type) [Leanify.Types.SmallCategory C] where
  I : Cat.{0,0}
  D : Cat.{0,0}
  F : I ⥤ D ⥤ C
  G : Iᵒᵖ ⥤ C ⥤ D
  a : ParametrizedAdjunction F G
  i : I
  X : D
  Y : C
  f : (F.obj i).obj X ⟶ Y
abbrev JFPrmTrQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFPrmTrQData C
open Classical in
noncomputable abbrev JFPrmTrQOriginalOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPrmTrQInputOf C) : (S.F.obj S.i).obj S.X ⟶ S.Y := S.f
open Classical in
noncomputable abbrev JFPrmTrQRecoveredOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPrmTrQInputOf C) : (S.F.obj S.i).obj S.X ⟶ S.Y := let e := S.a.homEquiv (X₁ := S.i) (X₂ := S.X) (X₃ := S.Y); e.symm (e S.f)
end ParametrizedTransposes
section GrothendieckColimitFibers
open CategoryTheory CategoryTheory.Limits Opposite
structure JFGrClFiQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Cat.{0,0}
  F : D ⥤ Cat.{0,0}
  G : Grothendieck F ⥤ C
  X : D
  [h : ∀ {Y Z : D} (f : Y ⟶ Z), HasColimit ((F.map f).toFunctor ⋙ Grothendieck.ι F Z ⋙ G)]
abbrev JFGrClFiQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFGrClFiQData C
open Classical in
noncomputable abbrev JFGrClFiQValueOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFGrClFiQInputOf C) : C := letI : ∀ {Y Z : S.D} (f : Y ⟶ Z), HasColimit ((S.F.map f).toFunctor ⋙ Grothendieck.ι S.F Z ⋙ S.G) := @JFGrClFiQData.h _ _ S; (fiberwiseColimit S.G).obj S.X
open Classical in
noncomputable abbrev JFGrClFiQRestrictedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFGrClFiQInputOf C) : C := letI : ∀ {Y Z : S.D} (f : Y ⟶ Z), HasColimit ((S.F.map f).toFunctor ⋙ Grothendieck.ι S.F Z ⋙ S.G) := @JFGrClFiQData.h _ _ S; letI := hasColimit_ι_comp S.G S.X; colimit (Grothendieck.ι S.F S.X ⋙ S.G)
end GrothendieckColimitFibers
section FormalPowerComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFFmPwCpQData (C : Type) [Leanify.Types.SmallCategory C] where
  U : FormalCoproduct.{0} C
  I : Type
  [h : HasProductsOfShape I C]
  j : I → U.I
  i : I
abbrev JFFmPwCpQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFFmPwCpQData C
open Classical in
noncomputable abbrev JFFmPwCpQComponentOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFmPwCpQInputOf C) : C := (letI := S.h; (S.U.power S.I).obj S.j)
open Classical in
noncomputable abbrev JFFmPwCpQProductOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFmPwCpQInputOf C) : C := letI := S.h; ∏ᶜ (S.U.obj ∘ S.j)
open Classical in
noncomputable abbrev JFFmPwCpQMapOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFmPwCpQInputOf C) : (letI := S.h; (S.U.power S.I).obj S.j) ⟶ S.U.obj (S.j S.i) := letI := S.h; (S.U.powerπ S.i).φ S.j
open Classical in
noncomputable abbrev JFFmPwCpQProjectionOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFmPwCpQInputOf C) : (letI := S.h; (S.U.power S.I).obj S.j) ⟶ S.U.obj (S.j S.i) := letI := S.h; Pi.π (S.U.obj ∘ S.j) S.i
end FormalPowerComponents
section FormalCofanComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFFmCfCpQData (C : Type) [Leanify.Types.SmallCategory C] where
  I : Type
  F : I → FormalCoproduct.{0} C
  i : I
  j : (F i).I
abbrev JFFmCfCpQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFFmCfCpQData C
open Classical in
noncomputable abbrev JFFmCfCpQComponentOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFmCfCpQInputOf C) : C := (FormalCoproduct.cofan S.I S.F).pt.obj ⟨S.i, S.j⟩
open Classical in
noncomputable abbrev JFFmCfCpQMarkedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFmCfCpQInputOf C) : C := (S.F S.i).obj S.j
open Classical in
noncomputable abbrev JFFmCfCpQMapOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFmCfCpQInputOf C) : (S.F S.i).obj S.j ⟶ (FormalCoproduct.cofan S.I S.F).pt.obj ⟨S.i, S.j⟩ := ((FormalCoproduct.cofan S.I S.F).inj S.i).φ S.j
open Classical in
noncomputable abbrev JFFmCfCpQIdentityOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFmCfCpQInputOf C) : (S.F S.i).obj S.j ⟶ (S.F S.i).obj S.j := 𝟙 ((S.F S.i).obj S.j)
end FormalCofanComponents
section UnderlyingObjectRecovery
open CategoryTheory CategoryTheory.Limits Opposite
open Classical in
noncomputable abbrev JFUgObRcQRestoreOf {C : Type} [Leanify.Types.SmallCategory C] [MonoidalCategory C] (S : JFEnObjectOf C) : JFEnObjectOf C := ⟨S.1, ForgetEnrichment.of C (ForgetEnrichment.to C S.2)⟩
end UnderlyingObjectRecovery
section CategorySumReassociation
open CategoryTheory CategoryTheory.Limits Opposite
abbrev JFSmAsRcQInputOf (C : Type) [Leanify.Types.SmallCategory C] := Σ A B : Cat.{0,0}, (C ⊕ A) ⊕ B
open Classical in
noncomputable abbrev JFSmAsRcQRestoreOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSmAsRcQInputOf C) : JFSmAsRcQInputOf C := ⟨S.1, S.2.1, (CategoryTheory.sum.inverseAssociator C S.1 S.2.1).obj ((CategoryTheory.sum.associator C S.1 S.2.1).obj S.2.2)⟩
end CategorySumReassociation
section LeftExtensionWhiskerMaps
open CategoryTheory CategoryTheory.Limits Opposite
structure JFLfExWhQData (C : Type) [Leanify.Types.SmallBicategory C] where
  A : C
  B : C
  D : C
  E : C
  f : A ⟶ B
  g : A ⟶ D
  T : Bicategory.LeftExtension f g
  h : D ⟶ E
abbrev JFLfExWhQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFLfExWhQData C
open Classical in
noncomputable abbrev JFLfExWhQCompositeOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFLfExWhQInputOf C) : Prop := (S.T.whisker S.h).extension = S.T.extension ≫ S.h
end LeftExtensionWhiskerMaps
section LeftLiftWhiskerMaps
open CategoryTheory CategoryTheory.Limits Opposite
structure JFLfLiWhQData (C : Type) [Leanify.Types.SmallBicategory C] where
  A : C
  B : C
  D : C
  E : C
  f : B ⟶ A
  g : D ⟶ A
  T : Bicategory.LeftLift f g
  h : E ⟶ D
abbrev JFLfLiWhQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFLfLiWhQData C
open Classical in
noncomputable abbrev JFLfLiWhQCompositeOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFLfLiWhQInputOf C) : Prop := (S.T.whisker S.h).lift = S.h ≫ S.T.lift
end LeftLiftWhiskerMaps
section BicategoryYonedaValues
open CategoryTheory CategoryTheory.Limits Opposite
abbrev JFBiYnVlQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := C × C
open Classical in
noncomputable abbrev JFBiYnVlQValueOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFBiYnVlQInputOf C) : JFCatSmallOf := (Bicategory.yoneda₀ S.1).obj (op S.2)
open Classical in
noncomputable abbrev JFBiYnVlQHomOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFBiYnVlQInputOf C) : JFCatSmallOf := Cat.of (S.2 ⟶ S.1)
end BicategoryYonedaValues
section LocalizedUnitComparisons
open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.MonoidalCategory
structure JFLcUnCpQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Cat.{0,0}
  [m : MonoidalCategory D]
  W : MorphismProperty D
  [w : W.IsMonoidal]
  L : D ⥤ C
  [l : L.IsLocalization W]
  U : C
  e : L.obj (𝟙_ D) ≅ U
abbrev JFLcUnCpQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFLcUnCpQData C
open Classical in
noncomputable abbrev JFLcUnCpQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLcUnCpQInputOf C) : C := (letI := S.m; letI := S.w; letI := S.l; (Localization.Monoidal.toMonoidalCategory S.L S.W S.e).obj (𝟙_ S.D))
open Classical in
noncomputable abbrev JFLcUnCpQChoiceOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLcUnCpQInputOf C) : C := S.U
open Classical in
noncomputable abbrev JFLcUnCpQComparisonOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLcUnCpQInputOf C) : (letI := S.m; letI := S.w; letI := S.l; (Localization.Monoidal.toMonoidalCategory S.L S.W S.e).obj (𝟙_ S.D)) ⟶ S.U := letI := S.m; letI := S.w; letI := S.l; (Localization.Monoidal.ε' S.L S.W S.e).hom
end LocalizedUnitComparisons
section LeftFractionDenominators
open CategoryTheory CategoryTheory.Limits Opposite
structure JFLfFrDnQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Cat.{0,0}
  W : MorphismProperty D
  L : D ⥤ C
  h : W.IsInvertedBy L
  X : D
  Y : D
  p : W.LeftFraction X Y
abbrev JFLfFrDnQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFLfFrDnQData C
open Classical in
noncomputable abbrev JFLfFrDnQValueOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLfFrDnQInputOf C) : S.L.obj S.X ⟶ S.L.obj S.Y := S.p.map S.L S.h
open Classical in
noncomputable abbrev JFLfFrDnQClearedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLfFrDnQInputOf C) : S.L.obj S.X ⟶ S.L.obj S.p.Y' := S.p.map S.L S.h ≫ S.L.map S.p.s
open Classical in
noncomputable abbrev JFLfFrDnQNumeratorOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLfFrDnQInputOf C) : S.L.obj S.X ⟶ S.L.obj S.p.Y' := S.L.map S.p.f
end LeftFractionDenominators
section RightFractionDenominators
open CategoryTheory CategoryTheory.Limits Opposite
structure JFRtFrDnQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Cat.{0,0}
  W : MorphismProperty D
  L : D ⥤ C
  h : W.IsInvertedBy L
  X : D
  Y : D
  p : W.RightFraction X Y
abbrev JFRtFrDnQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFRtFrDnQData C
open Classical in
noncomputable abbrev JFRtFrDnQValueOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFRtFrDnQInputOf C) : S.L.obj S.X ⟶ S.L.obj S.Y := S.p.map S.L S.h
open Classical in
noncomputable abbrev JFRtFrDnQClearedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFRtFrDnQInputOf C) : S.L.obj S.p.X' ⟶ S.L.obj S.Y := S.L.map S.p.s ≫ S.p.map S.L S.h
open Classical in
noncomputable abbrev JFRtFrDnQNumeratorOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFRtFrDnQInputOf C) : S.L.obj S.p.X' ⟶ S.L.obj S.Y := S.L.map S.p.f
end RightFractionDenominators
section CanonicalLeftFractions
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCnLfFrQData (C : Type) [Leanify.Types.SmallCategory C] where
  W : MorphismProperty C
  [h : W.HasLeftCalculusOfFractions]
  X : C
  Y : C
  f : X ⟶ Y
abbrev JFCnLfFrQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCnLfFrQData C
open Classical in
noncomputable abbrev JFCnLfFrQCanonicalOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCnLfFrQInputOf C) : Prop := letI := S.h; (MorphismProperty.LeftFraction.Localization.Q S.W).map S.f = MorphismProperty.LeftFraction.Localization.homMk (MorphismProperty.LeftFraction.ofHom S.W S.f)
end CanonicalLeftFractions
section SaturatedOverlapPaths
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSatOvPaQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  E : PreZeroHypercover.{0} X
  i : E.I₀
  j : E.I₀
  r : E.Relation i j
abbrev JFSatOvPaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSatOvPaQData C
open Classical in
noncomputable abbrev JFSatOvPaQObjectOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSatOvPaQInputOf C) : C := S.E.saturate.Y (i₁ := S.i) (i₂ := S.j) S.r
open Classical in
noncomputable abbrev JFSatOvPaQLeftOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSatOvPaQInputOf C) : S.E.saturate.Y (i₁ := S.i) (i₂ := S.j) S.r ⟶ S.X := S.E.saturate.p₁ (i₁ := S.i) (i₂ := S.j) S.r ≫ S.E.f S.i
open Classical in
noncomputable abbrev JFSatOvPaQRightOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSatOvPaQInputOf C) : S.E.saturate.Y (i₁ := S.i) (i₂ := S.j) S.r ⟶ S.X := S.E.saturate.p₂ (i₁ := S.i) (i₂ := S.j) S.r ≫ S.E.f S.j
end SaturatedOverlapPaths
section YonedaCollectionProjection
open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.OverPresheafAux
abbrev JFYnClPrQInputOf (C : Type) [Leanify.Types.SmallCategory C] := Σ (A : Cᵒᵖ ⥤ Type) (F : (CostructuredArrow yoneda A)ᵒᵖ ⥤ Type) (X : C), (yonedaCollectionPresheaf A F).obj (op X)
open Classical in
noncomputable abbrev JFYnClPrQProjectOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFYnClPrQInputOf C) : Prop := (yonedaCollectionPresheafToA S.2.1).app (op S.2.2.1) S.2.2.2 = S.2.2.2.1
end YonedaCollectionProjection
section RestrictedYonedaSections
open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.OverPresheafAux
abbrev JFRsYnScQInputOf (C : Type) [Leanify.Types.SmallCategory C] := Σ (A F : Cᵒᵖ ⥤ Type) (e : F ⟶ A) (X : CostructuredArrow yoneda A), (restrictedYonedaObj e).obj (op X)
open Classical in
noncomputable abbrev JFRsYnScQFiberOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFRsYnScQInputOf C) : Prop := S.2.2.1.app (op S.2.2.2.1.left) (OverArrows.val S.2.2.2.2) = yonedaEquiv S.2.2.2.1.hom
end RestrictedYonedaSections
section DescentObjectComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFDsObCpQData (C : Type) [Leanify.Types.SmallCategory C] where
  F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{0,0}
  I : Type
  X : I → C
  B : C
  f : ∀ i, X i ⟶ B
  M : F.obj (.mk (op B))
  j : I
abbrev JFDsObCpQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFDsObCpQData C
open Classical in
noncomputable abbrev JFDsObCpQRestrictionOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFDsObCpQInputOf C) : Prop := ((S.F.toDescentData S.f).obj S.M).obj S.j = (S.F.map (S.f S.j).op.toLoc).toFunctor.obj S.M
end DescentObjectComponents

section
open MeasureTheory TopologicalSpace
structure JBOpenTestOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  K : Compacts ℝ
  U : Opens ℝ
  V : Opens ℝ
  hK : (K : Set ℝ) ⊆ U
  h : U ≤ V
  f : ContDiffMapSupportedIn ℝ E ⊤ K
  g : ℝ → E
  μ : Measure ℝ
  hi : LocallyIntegrableOn g U μ
  B : E →L[ℝ] E →L[ℝ] ℝ
  T : E →L[ℝ] E
  x : ℝ
  v : ℝ
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBOpenTestMapOf (z : JBOpenTestOf E) : TestFunction z.U E ⊤ :=
  TestFunction.ofSupportedInCLM ℝ (Ω := z.U) (K := z.K) z.hK z.f
noncomputable abbrev JBOpenTestValueOf (z : JBOpenTestOf E) : E :=
  (JBOpenTestMapOf z) z.x
noncomputable abbrev JBOpenTestOriginalOf (z : JBOpenTestOf E) : E :=
  z.f z.x
noncomputable abbrev JBOpenTestBoundedOf (z : JBOpenTestOf E) : Prop :=
  TestFunction.toBoundedContinuousFunctionCLM ℝ (JBOpenTestMapOf z) z.x = z.f z.x
noncomputable abbrev JBOpenTestEnlargedOf (z : JBOpenTestOf E) : Prop :=
  ⇑(TestFunction.monoCLM ℝ (JBOpenTestMapOf z) : TestFunction z.V E ⊤) = (JBOpenTestMapOf z)
noncomputable abbrev JBOpenTestPostOf (z : JBOpenTestOf E) : Prop :=
  TestFunction.postcompCLM z.T (JBOpenTestMapOf z) z.x = z.T (z.f z.x)
noncomputable abbrev JBOpenTestDerivativeOf (z : JBOpenTestOf E) : Prop :=
  ⇑(TestFunction.fderivCLM ℝ ⊤ ⊤ (JBOpenTestMapOf z)) = fderiv ℝ (JBOpenTestMapOf z)
noncomputable abbrev JBOpenTestLineOf (z : JBOpenTestOf E) : Prop :=
  (TestFunction.lineDerivCLM ℝ z.v (JBOpenTestMapOf z) : TestFunction z.U E ⊤) z.x = lineDeriv ℝ (JBOpenTestMapOf z) z.x z.v
noncomputable abbrev JBOpenTestIntegralOf (z : JBOpenTestOf E) : ℝ :=
  TestFunction.integralAgainstBilinCLM z.B z.μ z.g (JBOpenTestMapOf z)
noncomputable abbrev JBOpenTestDirectOf (z : JBOpenTestOf E) : ℝ :=
  ∫ x, z.B (z.f x) (z.g x) ∂z.μ

end
section
open scoped ENNReal
structure JBDiscretePowerOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  p : ℝ≥0∞
  [hp : Fact (1 ≤ p)]
  n : ℕ
  i : Fin n
  j : ℕ
  f : lp (fun _ : Fin n => E) p
  g : lp (fun _ : ℕ => E) ∞
  h : lp (fun _ : ℕ => ℝ) ∞
  T : (Fin n → E) ≃ₗ[ℝ] (Fin n → E)
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBDiscretePowerFiniteOf (z : JBDiscretePowerOf E) : E :=
  (Equiv.lpPiLp z.f) z.i
noncomputable abbrev JBDiscretePowerAddOf (z : JBDiscretePowerOf E) : E :=
  AddEquiv.lpPiLp z.f z.i
noncomputable abbrev JBDiscretePowerLinearOf (z : JBDiscretePowerOf E) : Prop :=
  let _ := z.hp
  lpPiLpₗᵢ (fun _ : Fin z.n => E) ℝ z.f = AddEquiv.lpPiLp z.f
noncomputable abbrev JBDiscretePowerNormOf (z : JBDiscretePowerOf E) : Prop :=
  ‖(Equiv.lpPiLp z.f)‖ = ‖z.f‖
noncomputable abbrev JBDiscretePowerBoundedOf (z : JBDiscretePowerOf E) : E :=
  lpBCFₗᵢ E ℝ z.g z.j
noncomputable abbrev JBDiscretePowerDiscreteOf (z : JBDiscretePowerOf E) : E :=
  AddEquiv.lpBCF z.g z.j
noncomputable abbrev JBDiscretePowerAlgebraOf (z : JBDiscretePowerOf E) : Prop :=
  AlgEquiv.lpBCF ℕ ℝ z.h = RingEquiv.lpBCF z.h
noncomputable abbrev JBDiscretePowerForgetOf (z : JBDiscretePowerOf E) : Prop :=
  WithLp.linearEquiv z.p ℝ (Fin z.n → E) (Equiv.lpPiLp z.f) = WithLp.addEquiv z.p (Fin z.n → E) (Equiv.lpPiLp z.f)
noncomputable abbrev JBDiscretePowerMapOf (z : JBDiscretePowerOf E) : Prop :=
  LinearMap.withLpMap z.p z.T.toLinearMap (Equiv.lpPiLp z.f) = WithLp.map z.p z.T (Equiv.lpPiLp z.f)
noncomputable abbrev JBDiscretePowerCongrOf (z : JBDiscretePowerOf E) : Prop :=
  LinearEquiv.withLpCongr z.p z.T (Equiv.lpPiLp z.f) = WithLp.congr z.p z.T.toEquiv (Equiv.lpPiLp z.f)

end
end Leanify.Types
