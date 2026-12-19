import Leanify.Library.TypesModel.Base
import Leanify.Library.TypesModel.Part03

namespace Leanify.Types
variable {α β : Type}

section ColimitShortComplexDiagrams
open CategoryTheory CategoryTheory.Limits Opposite
structure JFColScDZData (C : Type) [Leanify.Types.SmallCategory C] [Limits.HasZeroMorphisms C] where
  J : JFCatSmallOf
  S : ShortComplex (J ⥤ C)
  A : Cocone S.X₁
  h : IsColimit A
  B : Cocone S.X₂
  D : Cocone S.X₃
  f : A.pt ⟶ B.pt
  g : B.pt ⟶ D.pt
  hf : ∀ j, A.ι.app j ≫ f = S.f.app j ≫ B.ι.app j
  hg : ∀ j, B.ι.app j ≫ g = S.g.app j ≫ D.ι.app j
abbrev JFColScDZInputOf (C : Type) [Leanify.Types.SmallCategory C] [Limits.HasZeroMorphisms C] := JFColScDZData C
open Classical in
noncomputable abbrev JFColScDZComplexOf {C : Type} [Leanify.Types.SmallCategory C] [Limits.HasZeroMorphisms C] (S : JFColScDZInputOf C) : JEShortComplexOf C := colim.mapShortComplex S.S S.h S.B S.D S.f S.g S.hf S.hg
open Classical in
noncomputable abbrev JFColScDZFirstOf {C : Type} [Leanify.Types.SmallCategory C] [Limits.HasZeroMorphisms C] (S : JFColScDZInputOf C) : C := S.A.pt
open Classical in
noncomputable abbrev JFColScDZLastOf {C : Type} [Leanify.Types.SmallCategory C] [Limits.HasZeroMorphisms C] (S : JFColScDZInputOf C) : C := S.D.pt
end ColimitShortComplexDiagrams
section PushoutProductTargets
open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.MonoidalCategory
structure JFPpTgVQLeftData (C : Type) [Leanify.Types.SmallCategory C] [MonoidalCategory C] where
  [p : HasPushouts C]
  X : Arrow C
  Y : Arrow C
  W : C
  [h0 : PreservesColimit (span (X.hom ▷ Y.left) (X.left ◁ Y.hom)) (tensorLeft W)]
abbrev JFPpTgVQLeftInputOf (C : Type) [Leanify.Types.SmallCategory C] [MonoidalCategory C] := JFPpTgVQLeftData C
open Classical in
noncomputable abbrev JFPpTgVQLeftOf {C : Type} [Leanify.Types.SmallCategory C] [MonoidalCategory C] (S : JFPpTgVQLeftInputOf C) : (S.W ⊗ (S.X.right ⊗ S.Y.right)) ⟶ ((S.W ⊗ S.X.right) ⊗ S.Y.right) := letI := S.p; letI := S.h0; (MonoidalCategory.Arrow.PushoutProduct.whiskerLeftIso S.X S.Y (W := S.W)).hom.right
open Classical in
noncomputable abbrev JFPpTgVQLeftTargetOf {C : Type} [Leanify.Types.SmallCategory C] [MonoidalCategory C] (S : JFPpTgVQLeftInputOf C) : (S.W ⊗ (S.X.right ⊗ S.Y.right)) ⟶ ((S.W ⊗ S.X.right) ⊗ S.Y.right) := (α_ S.W S.X.right S.Y.right).inv
structure JFPpTgVQRightData (C : Type) [Leanify.Types.SmallCategory C] [MonoidalCategory C] where
  [p : HasPushouts C]
  X : Arrow C
  Y : Arrow C
  W : C
  [h0 : PreservesColimit (span (X.hom ▷ Y.left) (X.left ◁ Y.hom)) (tensorRight W)]
abbrev JFPpTgVQRightInputOf (C : Type) [Leanify.Types.SmallCategory C] [MonoidalCategory C] := JFPpTgVQRightData C
open Classical in
noncomputable abbrev JFPpTgVQRightOf {C : Type} [Leanify.Types.SmallCategory C] [MonoidalCategory C] (S : JFPpTgVQRightInputOf C) : ((S.X.right ⊗ S.Y.right) ⊗ S.W) ⟶ (S.X.right ⊗ (S.Y.right ⊗ S.W)) := letI := S.p; letI := S.h0; (MonoidalCategory.Arrow.PushoutProduct.whiskerRightIso S.X S.Y (W := S.W)).hom.right
open Classical in
noncomputable abbrev JFPpTgVQRightTargetOf {C : Type} [Leanify.Types.SmallCategory C] [MonoidalCategory C] (S : JFPpTgVQRightInputOf C) : ((S.X.right ⊗ S.Y.right) ⊗ S.W) ⟶ (S.X.right ⊗ (S.Y.right ⊗ S.W)) := (α_ S.X.right S.Y.right S.W).hom
structure JFPpTgVQAssocData (C : Type) [Leanify.Types.SmallCategory C] [MonoidalCategory C] where
  [p : HasPushouts C]
  X : Arrow C
  Y : Arrow C
  Z : Arrow C
  [h0 : PreservesColimit (span (X.hom ▷ Y.left) (X.left ◁ Y.hom)) (tensorRight Z.left)]
  [h1 : PreservesColimit (span (X.hom ▷ Y.left) (X.left ◁ Y.hom)) (tensorRight Z.right)]
  [h2 : PreservesColimit (span (Y.hom ▷ Z.left) (Y.left ◁ Z.hom)) (tensorLeft X.left)]
  [h3 : PreservesColimit (span (Y.hom ▷ Z.left) (Y.left ◁ Z.hom)) (tensorLeft X.right)]
abbrev JFPpTgVQAssocInputOf (C : Type) [Leanify.Types.SmallCategory C] [MonoidalCategory C] := JFPpTgVQAssocData C
open Classical in
noncomputable abbrev JFPpTgVQAssocOf {C : Type} [Leanify.Types.SmallCategory C] [MonoidalCategory C] (S : JFPpTgVQAssocInputOf C) : ((S.X.right ⊗ S.Y.right) ⊗ S.Z.right) ⟶ (S.X.right ⊗ (S.Y.right ⊗ S.Z.right)) := letI := S.p; letI := S.h0; letI := S.h1; letI := S.h2; letI := S.h3; (MonoidalCategory.Arrow.PushoutProduct.associator S.X S.Y S.Z).hom.right
open Classical in
noncomputable abbrev JFPpTgVQAssocTargetOf {C : Type} [Leanify.Types.SmallCategory C] [MonoidalCategory C] (S : JFPpTgVQAssocInputOf C) : ((S.X.right ⊗ S.Y.right) ⊗ S.Z.right) ⟶ (S.X.right ⊗ (S.Y.right ⊗ S.Z.right)) := (α_ S.X.right S.Y.right S.Z.right).hom
end PushoutProductTargets
section OppositeContractibleComparisons
open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.Pretriangulated CategoryTheory.Pretriangulated.Opposite
open Classical in
noncomputable abbrev JFOpCnTrQFirstOf {C : Type} [Leanify.Types.SmallCategory C] [Preadditive C] [HasZeroObject C] [Leanify.Types.PretriangulatedCat C] (S : C) : S ⟶ S := (Pretriangulated.Opposite.contractibleTriangleIso (op S)).hom.hom₁.unop
open Classical in
noncomputable abbrev JFOpCnTrQSecondOf {C : Type} [Leanify.Types.SmallCategory C] [Preadditive C] [HasZeroObject C] [Leanify.Types.PretriangulatedCat C] (S : C) : S ⟶ S := (Pretriangulated.Opposite.contractibleTriangleIso (op S)).hom.hom₂.unop
open Classical in
noncomputable abbrev JFOpCnTrQIdentityOf {C : Type} [Leanify.Types.SmallCategory C] [Preadditive C] [HasZeroObject C] [Leanify.Types.PretriangulatedCat C] (S : C) : S ⟶ S := 𝟙 S
end OppositeContractibleComparisons
section BicategoryKanUnitFactors
open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.Bicategory
structure JFBiKUfQExtensionData (C : Type) [Leanify.Types.SmallBicategory C] where
  X : C
  Y : C
  Z : C
  f : X ⟶ Y
  g : X ⟶ Z
  has : HasLeftKanExtension f g
  s : LeftExtension f g
abbrev JFBiKUfQExtensionInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFBiKUfQExtensionData C
open Classical in
noncomputable abbrev JFBiKUfQExtensionOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFBiKUfQExtensionInputOf C) : Prop := letI := S.has; lanUnit S.f S.g ≫ S.f ◁ lanDesc S.s = S.s.unit
structure JFBiKUfQLiftData (C : Type) [Leanify.Types.SmallBicategory C] where
  X : C
  Y : C
  Z : C
  f : Y ⟶ X
  g : Z ⟶ X
  has : HasLeftKanLift f g
  s : LeftLift f g
abbrev JFBiKUfQLiftInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFBiKUfQLiftData C
open Classical in
noncomputable abbrev JFBiKUfQLiftOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFBiKUfQLiftInputOf C) : Prop := letI := S.has; lanLiftUnit S.f S.g ≫ lanLiftDesc S.s ▷ S.f = S.s.unit
end BicategoryKanUnitFactors
section SubsetFunctorValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSsFtXQData (C : Type) where
  A : Set C
  B : Set C
  h : A ⊆ B
  x : A
abbrev JFSsFtXQInputOf (C : Type) := JFSsFtXQData C
open Classical in
noncomputable abbrev JFSsFtXQValueOf {C : Type} (S : JFSsFtXQInputOf C) : C := S.x.val
open Classical in
noncomputable abbrev JFSsFtXQImageOf {C : Type} (S : JFSsFtXQInputOf C) : C := ((Set.functorToTypes.map (homOfLE (show S.A ≤ S.B from S.h))) S.x : S.B).val
end SubsetFunctorValues
section ChosenDiagonalFactors
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSqLfZGData (C : Type) [Leanify.Types.SmallCategory C] where
  A : C
  B : C
  X : C
  Y : C
  f : A ⟶ X
  g : B ⟶ Y
  i : A ⟶ B
  p : X ⟶ Y
  sq : CommSq f i p g
  has : sq.HasLift
abbrev JFSqLfZGInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSqLfZGData C
open Classical in
noncomputable abbrev JFSqLfZGDiagonalOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSqLfZGInputOf C) : S.B ⟶ S.X := letI := S.has; S.sq.lift
open Classical in
noncomputable abbrev JFSqLfZGUpperOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSqLfZGInputOf C) : S.A ⟶ S.X := letI := S.has; S.i ≫ S.sq.lift
open Classical in
noncomputable abbrev JFSqLfZGTopOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSqLfZGInputOf C) : S.A ⟶ S.X := S.f
open Classical in
noncomputable abbrev JFSqLfZGLowerOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSqLfZGInputOf C) : S.B ⟶ S.Y := letI := S.has; S.sq.lift ≫ S.p
open Classical in
noncomputable abbrev JFSqLfZGBottomOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSqLfZGInputOf C) : S.B ⟶ S.Y := S.g
end ChosenDiagonalFactors
section BicategoryZigzagInverses
open CategoryTheory CategoryTheory.Limits Opposite
structure JFBiZZiQData (C : Type) [Leanify.Types.SmallBicategory C] where
  A : C
  B : C
  f : A ⟶ B
  g : B ⟶ A
  η : 𝟙 A ≅ f ≫ g
  ε : g ≫ f ≅ 𝟙 B
abbrev JFBiZZiQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFBiZZiQData C
open Classical in
noncomputable abbrev JFBiZZiQLeftOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFBiZZiQInputOf C) : Prop := (Bicategory.leftZigzagIso S.η S.ε).inv = Bicategory.rightZigzag S.ε.inv S.η.inv
open Classical in
noncomputable abbrev JFBiZZiQRightOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFBiZZiQInputOf C) : Prop := (Bicategory.rightZigzagIso S.η S.ε).inv = Bicategory.leftZigzag S.ε.inv S.η.inv
end BicategoryZigzagInverses
section AdjointIdentityMates
open CategoryTheory CategoryTheory.Limits Opposite
structure JFAdjIMtQData (C : Type) [Leanify.Types.SmallCategory C] where
  F : C ⥤ C
  G : C ⥤ C
  adj : F ⊣ G
  e : G ≅ 𝟭 C
  X : C
abbrev JFAdjIMtQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFAdjIMtQData C
open Classical in
noncomputable abbrev JFAdjIMtQMateOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFAdjIMtQInputOf C) : S.X ⟶ S.G.obj S.X := (conjugateEquiv .id S.adj (S.adj.leftAdjointIdIso S.e).hom).app S.X
open Classical in
noncomputable abbrev JFAdjIMtQInverseOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFAdjIMtQInputOf C) : S.X ⟶ S.G.obj S.X := S.e.inv.app S.X
end AdjointIdentityMates
section EssentialImageDiagramLifts
open CategoryTheory CategoryTheory.Limits Opposite
structure JFEsImDLQData (C : Type) [Leanify.Types.SmallCategory C] where
  J : JFCatSmallOf
  D : JFCatSmallOf
  G : J ⥤ C
  F : D ⥤ C
  full : F.Full
  faithful : F.Faithful
  h : ∀ j, F.essImage (G.obj j)
  j : J
abbrev JFEsImDLQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFEsImDLQData C
open Classical in
noncomputable abbrev JFEsImDLQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFEsImDLQInputOf C) : C := letI := S.full; letI := S.faithful; S.F.obj ((Functor.essImage.liftFunctor S.G S.F S.h).obj S.j)
open Classical in
noncomputable abbrev JFEsImDLQOriginalOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFEsImDLQInputOf C) : C := S.G.obj S.j
open Classical in
noncomputable abbrev JFEsImDLQForwardOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFEsImDLQInputOf C) : letI := S.full; letI := S.faithful; S.F.obj ((Functor.essImage.liftFunctor S.G S.F S.h).obj S.j) ⟶ S.G.obj S.j := letI := S.full; letI := S.faithful; (Functor.essImage.liftFunctorCompIso S.G S.F S.h).hom.app S.j
open Classical in
noncomputable abbrev JFEsImDLQInverseOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFEsImDLQInputOf C) : letI := S.full; letI := S.faithful; S.G.obj S.j ⟶ S.F.obj ((Functor.essImage.liftFunctor S.G S.F S.h).obj S.j) := letI := S.full; letI := S.faithful; (Functor.essImage.liftFunctorCompIso S.G S.F S.h).inv.app S.j
end EssentialImageDiagramLifts
section SubfunctorEqualizerLifts
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSuEqLQData (C : Type) [Leanify.Types.SmallCategory C] where
  F : C ⥤ Type
  G : C ⥤ Type
  H : C ⥤ Type
  A : Subfunctor F
  f : A.toFunctor ⟶ G
  g : A.toFunctor ⟶ G
  φ : H ⟶ A.toFunctor
  w : φ ≫ f = φ ≫ g
abbrev JFSuEqLQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSuEqLQData C
open Classical in
noncomputable abbrev JFSuEqLQLiftOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSuEqLQInputOf C) : Prop := Subfunctor.equalizer.lift S.f S.g S.φ S.w ≫ Subfunctor.equalizer.ι S.f S.g = S.φ
open Classical in
noncomputable abbrev JFSuEqLQAmbientOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSuEqLQInputOf C) : Prop := Subfunctor.equalizer.lift S.f S.g S.φ S.w ≫ (Subfunctor.equalizer S.f S.g).ι = S.φ ≫ S.A.ι
end SubfunctorEqualizerLifts

section
open scoped NNReal
structure JBMinimumNetOf (X : Type) [MetricSpace X] where
  A : Set X
  r : ℝ≥0
  finite : Metric.coveringNumber r A ≠ ⊤
structure JBMaximumPackingOf (X : Type) [MetricSpace X] where
  A : Set X
  r : ℝ≥0
  finite : Metric.packingNumber r A ≠ ⊤
variable {X : Type} [MetricSpace X]
noncomputable abbrev JBMinimumCentersOf (z : JBMinimumNetOf X) : Set X := Metric.minimalCover z.r z.A
noncomputable abbrev JBMinimumUnderlyingOf (z : JBMinimumNetOf X) : Set X := Metric.minimalCover z.r z.A ∩ z.A
abbrev JBMinimumCoversOf (z : JBMinimumNetOf X) : Prop :=
  Metric.IsCover z.r z.A (Metric.minimalCover z.r z.A)
noncomputable abbrev JBMaximumCentersOf (z : JBMaximumPackingOf X) : Set X := Metric.maximalSeparatedSet z.r z.A
noncomputable abbrev JBMaximumUnderlyingOf (z : JBMaximumPackingOf X) : Set X := Metric.maximalSeparatedSet z.r z.A ∩ z.A
abbrev JBMaximumCoversOf (z : JBMaximumPackingOf X) : Prop :=
  Metric.IsCover z.r z.A (Metric.maximalSeparatedSet z.r z.A)
abbrev JBMaximumSeparatedOf (z : JBMaximumPackingOf X) : Prop :=
  Metric.IsSeparated z.r (Metric.maximalSeparatedSet z.r z.A)
end
section
structure JBClopenCutOf (X : Type) [TopologicalSpace X] where
  U : Set X
  h : IsClopen U
  f : LocallyConstant X ℝ
  x : X
structure JBBoundedPartsOf (X : Type) [TopologicalSpace X] where
  f : BoundedContinuousFunction X ℝ
  x : X
variable {X : Type} [TopologicalSpace X]
abbrev JBClopenInsideOf (z : JBClopenCutOf X) : Prop := z.x ∈ z.U
abbrev JBClopenOneOf (z : JBClopenCutOf X) : Prop := LocallyConstant.charFn ℝ z.h z.x = 1
abbrev JBClopenAdditiveOf (z : JBClopenCutOf X) : Prop :=
  z.f.indicator z.h z.x = z.U.indicator z.f z.x
abbrev JBClopenMultiplicativeOf (z : JBClopenCutOf X) : Prop :=
  z.f.mulIndicator z.h z.x = z.U.mulIndicator z.f z.x
noncomputable abbrev JBBoundedDifferenceOf (z : JBBoundedPartsOf X) : ℝ :=
  (z.f.nnrealPart z.x : ℝ) - ((-z.f).nnrealPart z.x : ℝ)
noncomputable abbrev JBBoundedSumOf (z : JBBoundedPartsOf X) : ℝ :=
  (z.f.nnrealPart z.x : ℝ) + ((-z.f).nnrealPart z.x : ℝ)
noncomputable abbrev JBBoundedOriginalOf (z : JBBoundedPartsOf X) : ℝ := z.f z.x
noncomputable abbrev JBBoundedMagnitudeOf (z : JBBoundedPartsOf X) : ℝ := |z.f z.x|
end
section
open scoped CStarAlgebra ComplexStarModule
variable (A : Type) [CStarAlgebra A]
structure JBLittleUnitaryOf where
  u : unitary A
  h : ‖(u - 1 : A)‖ < 2
structure JBSelfContractionOf where
  a : selfAdjoint A
  h : ‖a‖ ≤ 1
variable {A}
abbrev JBUnitaryChartSourceOf (z : JBLittleUnitaryOf A) : Prop :=
  z.u ∈ (Unitary.openPartialHomeomorph (A := A)).source
noncomputable abbrev JBRecoveredUnitaryOf (z : JBLittleUnitaryOf A) : A :=
  selfAdjoint.expUnitary (Unitary.argSelfAdjoint z.u)
noncomputable abbrev JBLittleUnitaryValueOf (z : JBLittleUnitaryOf A) : A := z.u
noncomputable abbrev JBContractivePartOf (z : JBSelfContractionOf A) : A :=
  let _ := CStarAlgebra.spectralOrder (A := A)
  let _ := CStarAlgebra.spectralOrderedRing (A := A)
  (ℜ (selfAdjoint.unitarySelfAddISMul z.a z.h : A) : selfAdjoint A)
noncomputable abbrev JBContractiveInputOf (z : JBSelfContractionOf A) : A := z.a
end
section
open scoped InnerProductSpace
structure JBUnitaryActionOf (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] where
  u : unitary (E →L[ℝ] E)
  t : E →L[ℝ] E
  x : E
structure JBCoercivePairOf (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] where
  b : E →L[ℝ] E →L[ℝ] ℝ
  h : IsCoercive b
  x : E
  y : E
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
abbrev JBUnitaryActionAgreesOf (z : JBUnitaryActionOf E) : Prop :=
  Unitary.linearIsometryEquiv z.u z.x = z.u.val z.x
abbrev JBUnitaryConjAgreesOf (z : JBUnitaryActionOf E) : Prop :=
  let e := Unitary.linearIsometryEquiv z.u
  e.conjStarAlgEquiv z.t z.x = e (z.t (e.symm z.x))
noncomputable abbrev JBCoerciveInnerOf (z : JBCoercivePairOf E) : ℝ :=
  ⟪z.h.continuousLinearEquivOfBilin z.x, z.y⟫_ℝ
noncomputable abbrev JBCoercivePairingOf (z : JBCoercivePairOf E) : ℝ :=
  z.b z.x z.y
end
section
open MeasureTheory
structure JBCylinderTestOf (X : Type) [MeasurableSpace X] where
  I : Finset ℕ
  S : Set (I → X)
  h : MeasurableSet S
  x : ℕ → X
structure JBProductEventOf (X : Type) [MeasurableSpace X] where
  μ : ℕ → Measure X
  [prob : ∀ i, IsProbabilityMeasure (μ i)]
  I : Finset ℕ
  S : Set (I → X)
  h : MeasurableSet S
attribute [local instance] JBProductEventOf.prob
variable {X : Type} [MeasurableSpace X]
abbrev JBCylinderMemberOf (z : JBCylinderTestOf X) : Prop :=
  z.x ∈ cylinder (α := fun _ : ℕ => X) z.I z.S
abbrev JBCylinderRestrictOf (z : JBCylinderTestOf X) : Prop :=
  (fun i : z.I => z.x i) ∈ z.S
abbrev JBProductProjectiveOf (z : JBProductEventOf X) : Prop :=
  IsProjectiveMeasureFamily (α := fun _ : ℕ => X)
    (fun I : Finset ℕ => Measure.pi (fun i : I => z.μ i))
noncomputable abbrev JBCylinderProbabilityOf (z : JBProductEventOf X) : ℝ :=
  (Measure.infinitePiNat (X := fun _ : ℕ => X) z.μ
    (cylinder (α := fun _ : ℕ => X) z.I z.S)).toReal
noncomputable abbrev JBFiniteProbabilityOf (z : JBProductEventOf X) : ℝ :=
  (Measure.pi (fun i : z.I => z.μ i) z.S).toReal
end
section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
structure JBBlockIntegralOf (X : Type) [MeasurableSpace X] where
  μ : ℕ → Measure X
  [sf : ∀ i, SigmaFinite (μ i)]
  s : Finset ℕ
  t : Finset ℕ
  disj : Disjoint s t
  f : (ℕ → X) → ℝ≥0∞
  meas : Measurable f
  x : ℕ → X
structure JBBlockKernelOf (X : Type) [MeasurableSpace X] where
  κ : (n : ℕ) → Kernel (Finset.Iic n → X) X
  [mkernel : ∀ i, IsMarkovKernel (κ i)]
  a : ℕ
  b : ℕ
  c : ℕ
  ab : a ≤ b
  bc : b ≤ c
  f : (ℕ → X) → ℝ≥0∞
  meas : Measurable f
  x : ℕ → X
variable {X : Type} [MeasurableSpace X]
noncomputable abbrev JBUnionMarginalOf (z : JBBlockIntegralOf X) : ℝ≥0∞ :=
  lmarginal (X := fun _ : ℕ => X) z.μ (z.s ∪ z.t) z.f z.x
noncomputable abbrev JBSuccessiveMarginalOf (z : JBBlockIntegralOf X) : ℝ≥0∞ :=
  lmarginal (X := fun _ : ℕ => X) z.μ z.s
    (lmarginal (X := fun _ : ℕ => X) z.μ z.t z.f) z.x
abbrev JBEmptyMarginalOf (z : JBBlockIntegralOf X) : Prop :=
  lmarginal (X := fun _ : ℕ => X) z.μ ∅ z.f = z.f
noncomputable abbrev JBLongTrajectoryOf (z : JBBlockKernelOf X) : ℝ≥0∞ :=
  Kernel.lmarginalPartialTraj (X := fun _ : ℕ => X) z.κ z.a z.c z.f z.x
noncomputable abbrev JBSplitTrajectoryOf (z : JBBlockKernelOf X) : ℝ≥0∞ :=
  Kernel.lmarginalPartialTraj (X := fun _ : ℕ => X) z.κ z.a z.b
    (Kernel.lmarginalPartialTraj (X := fun _ : ℕ => X) z.κ z.b z.c z.f) z.x
end
section
structure JBWeakTestOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ
structure JBEvaluatedDualOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  f : E →L[ℝ] ℝ
  x : E
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
abbrev JBWeakTopologyOf (z : JBWeakTestOf E) : Prop := z.B.IsWeak
abbrev JBWeakSlicesOf (z : JBWeakTestOf E) : Prop := (inferInstance : TopologicalSpace E) = TopologicalSpace.induced (fun x y => z.B x y) Pi.topologicalSpace
abbrev JBContinuousPerfectOf (z : JBWeakTestOf E) : Prop := z.B.IsContPerfPair
abbrev JBFlippedPerfectOf (z : JBWeakTestOf E) : Prop := z.B.flip.IsContPerfPair
noncomputable abbrev JBDualTopValueOf (z : JBEvaluatedDualOf E) : ℝ := topDualPairing ℝ E z.f z.x
noncomputable abbrev JBDualDirectValueOf (z : JBEvaluatedDualOf E) : ℝ := z.f z.x
end
section
structure JBSplitRightOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  f : E →L[ℝ] E
  g : E →L[ℝ] E
  h : Function.RightInverse g f
  x : E
structure JBTopComplementOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  S : Submodule ℝ E
  T : Submodule ℝ E
  h : Submodule.IsTopCompl S T
  f : S →L[ℝ] E
  g : T →L[ℝ] E
structure JBDenseSubspaceOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  S : Submodule ℝ E
  h : DenseRange S.subtypeL
  u : IsUniformInducing S.subtypeL
  f : S →L[ℝ] ℝ
  x : S
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBSplitProjectionOf (z : JBSplitRightOf E) : E :=
  z.f.projKerOfRightInverse z.g z.h z.x
noncomputable abbrev JBSplitResidualOf (z : JBSplitRightOf E) : E :=
  z.x - z.g (z.f z.x)
abbrev JBTopLeftOf (z : JBTopComplementOf E) : Prop :=
  ∀ x : z.S, ContinuousLinearMap.ofIsTopCompl z.h z.f z.g x = z.f x
abbrev JBTopRightOf (z : JBTopComplementOf E) : Prop :=
  ∀ x : z.T, ContinuousLinearMap.ofIsTopCompl z.h z.f z.g x = z.g x
noncomputable abbrev JBDenseExtendedOf (z : JBDenseSubspaceOf E) : ℝ :=
  z.f.extend z.S.subtypeL (z.S.subtypeL z.x)
noncomputable abbrev JBDenseOriginalOf (z : JBDenseSubspaceOf E) : ℝ :=
  z.f z.x
end
section
structure JBDenseScalarOf (X : Type) [TopologicalSpace X] where
  S : Set X
  h : Dense S
  g : ContinuousMap X ℝ
  x : X
structure JBBoundedFillOf (X : Type) [TopologicalSpace X] where
  i : X ↪ ℕ
  f : BoundedContinuousFunction X ℝ
  g : BoundedContinuousFunction ℕ ℝ
structure JBRingDenseOf (R : Type) [NormedRing R] where
  S : Subring R
  h : DenseRange S.subtype
  u : IsUniformInducing S.subtype
  f : S →+* ℝ
  hf : UniformContinuous f
  x : S
variable {X : Type} [TopologicalSpace X] {R : Type} [NormedRing R]
noncomputable abbrev JBDenseRecoveryOf (z : JBDenseScalarOf X) : ℝ :=
  z.h.extend (fun y : z.S => z.g y) z.x
noncomputable abbrev JBDenseDirectOf (z : JBDenseScalarOf X) : ℝ := z.g z.x
abbrev JBBoundedFillAgreesOf (z : JBBoundedFillOf X) : Prop :=
  ∀ x, BoundedContinuousFunction.extend z.i z.f z.g (z.i x) = z.f x
abbrev JBBoundedFillOutsideOf (z : JBBoundedFillOf X) : Prop :=
  ∀ n ∉ Set.range z.i, BoundedContinuousFunction.extend z.i z.f z.g n = z.g n
noncomputable abbrev JBRingDenseExtensionOf (z : JBRingDenseOf R) : ℝ :=
  IsDenseInducing.extendRingHom z.u z.h z.hf (z.S.subtype z.x)
noncomputable abbrev JBRingDenseValueOf (z : JBRingDenseOf R) : ℝ := z.f z.x
end
section FunctorSectionCones
open CategoryTheory CategoryTheory.Limits Opposite
abbrev JFFnScCZInputOf (C : Type) [Leanify.Types.SmallCategory C] := Σ F : C ⥤ Type, F.sections × C
abbrev JFFnScCZElementOf (C : Type) [Leanify.Types.SmallCategory C] := Σ (F : C ⥤ Type) (X : C), F.obj X
open Classical in
noncomputable abbrev JFFnScCZConeOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFnScCZInputOf C) : JFFnScCZElementOf C := ⟨S.1,S.2.2,(Limits.Types.coneOfSection (F := S.1) S.2.1.property).π.app S.2.2 PUnit.unit⟩
open Classical in
noncomputable abbrev JFFnScCZLimitOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFnScCZInputOf C) : JFFnScCZElementOf C := ⟨S.1,S.2.2,(Limits.Types.limitCone S.1).π.app S.2.2 S.2.1⟩
open Classical in
noncomputable abbrev JFFnScCZOriginalOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFnScCZInputOf C) : JFFnScCZElementOf C := ⟨S.1,S.2.2,S.2.1.val S.2.2⟩
end FunctorSectionCones
section IndexedProductReversals
open CategoryTheory CategoryTheory.Limits Opposite
structure JFIxPrRvQProductData (C : Type) [Leanify.Types.SmallCategory C] where
  I : Type
  J : Type
  e : I ≃ J
  F : J → C
  i : I
  h : HasProduct F
  r : HasProduct (F ∘ e)
abbrev JFIxPrRvQProductInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFIxPrRvQProductData C
open Classical in
noncomputable abbrev JFIxPrRvQProductMapOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFIxPrRvQProductInputOf C) : letI := S.h; letI := S.r; piObj S.F ⟶ S.F (S.e S.i) := letI := S.h; letI := S.r; (Pi.reindex S.e S.F).inv ≫ Pi.π (S.F ∘ S.e) S.i
open Classical in
noncomputable abbrev JFIxPrRvQProductLegOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFIxPrRvQProductInputOf C) : letI := S.h; letI := S.r; piObj S.F ⟶ S.F (S.e S.i) := letI := S.h; letI := S.r; Pi.π S.F (S.e S.i)
structure JFIxPrRvQCoproductData (C : Type) [Leanify.Types.SmallCategory C] where
  I : Type
  J : Type
  e : I ≃ J
  F : J → C
  i : I
  h : HasCoproduct F
  r : HasCoproduct (F ∘ e)
abbrev JFIxPrRvQCoproductInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFIxPrRvQCoproductData C
open Classical in
noncomputable abbrev JFIxPrRvQCoproductMapOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFIxPrRvQCoproductInputOf C) : letI := S.h; letI := S.r; S.F (S.e S.i) ⟶ sigmaObj S.F := letI := S.h; letI := S.r; Sigma.ι (S.F ∘ S.e) S.i ≫ (Sigma.reindex S.e S.F).hom
open Classical in
noncomputable abbrev JFIxPrRvQCoproductLegOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFIxPrRvQCoproductInputOf C) : letI := S.h; letI := S.r; S.F (S.e S.i) ⟶ sigmaObj S.F := letI := S.h; letI := S.r; Sigma.ι S.F (S.e S.i)
end IndexedProductReversals
section BiproductComparisonInclusions
open CategoryTheory CategoryTheory.Limits Opposite
structure JFBpInZQDirectData (C : Type) [Leanify.Types.SmallCategory C] [Limits.HasZeroMorphisms C] where
  I : Type
  F : I → C
  G : I → C
  p : ∀ i, F i ≅ G i
  a : HasBiproduct F
  b : HasBiproduct G
  i : I
abbrev JFBpInZQDirectInputOf (C : Type) [Leanify.Types.SmallCategory C] [Limits.HasZeroMorphisms C] := JFBpInZQDirectData C
open Classical in
noncomputable abbrev JFBpInZQDirectOf {C : Type} [Leanify.Types.SmallCategory C] [Limits.HasZeroMorphisms C] (S : JFBpInZQDirectInputOf C) : letI := S.a; letI := S.b; S.F S.i ⟶ biproduct S.G := letI := S.a; letI := S.b; biproduct.ι S.F S.i ≫ (biproduct.mapIso S.p).hom
open Classical in
noncomputable abbrev JFBpInZQDirectLegOf {C : Type} [Leanify.Types.SmallCategory C] [Limits.HasZeroMorphisms C] (S : JFBpInZQDirectInputOf C) : letI := S.a; letI := S.b; S.F S.i ⟶ biproduct S.G := letI := S.a; letI := S.b; (S.p S.i).hom ≫ biproduct.ι S.G S.i
structure JFBpInZQChangedData (C : Type) [Leanify.Types.SmallCategory C] [Limits.HasZeroMorphisms C] where
  I : Type
  F : I → C
  J : Type
  G : J → C
  e : I ≃ J
  p : ∀ i, G (e i) ≅ F i
  a : HasBiproduct F
  b : HasBiproduct G
  i : I
abbrev JFBpInZQChangedInputOf (C : Type) [Leanify.Types.SmallCategory C] [Limits.HasZeroMorphisms C] := JFBpInZQChangedData C
open Classical in
noncomputable abbrev JFBpInZQChangedOf {C : Type} [Leanify.Types.SmallCategory C] [Limits.HasZeroMorphisms C] (S : JFBpInZQChangedInputOf C) : letI := S.a; letI := S.b; S.F S.i ⟶ biproduct S.G := letI := S.a; letI := S.b; biproduct.ι S.F S.i ≫ (biproduct.whiskerEquiv S.e S.p).hom
open Classical in
noncomputable abbrev JFBpInZQChangedLegOf {C : Type} [Leanify.Types.SmallCategory C] [Limits.HasZeroMorphisms C] (S : JFBpInZQChangedInputOf C) : letI := S.a; letI := S.b; S.F S.i ⟶ biproduct S.G := letI := S.a; letI := S.b; (S.p S.i).inv ≫ biproduct.ι S.G (S.e S.i)
end BiproductComparisonInclusions
section ImageSubobjectSquares
open CategoryTheory CategoryTheory.Limits Opposite
structure JFImSSqXData (C : Type) [Leanify.Types.SmallCategory C] where
  W : C
  X : C
  Y : C
  Z : C
  f : W ⟶ X
  g : Y ⟶ Z
  [a : HasImage f]
  [b : HasImage g]
  sq : Arrow.mk f ⟶ Arrow.mk g
  [h : HasImageMap sq]
abbrev JFImSSqXInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFImSSqXData C
open Classical in
noncomputable abbrev JFImSSqXImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFImSSqXInputOf C) : letI := S.a; letI := S.b; letI := S.h; (imageSubobject S.f : C) ⟶ (imageSubobject S.g : C) := letI := S.a; letI := S.b; letI := S.h; imageSubobjectMap S.sq
open Classical in
noncomputable abbrev JFImSSqXTopOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFImSSqXInputOf C) : letI := S.a; letI := S.b; letI := S.h; (imageSubobject S.f : C) ⟶ S.Z := letI := S.a; letI := S.b; letI := S.h; imageSubobjectMap S.sq ≫ (imageSubobject S.g).arrow
open Classical in
noncomputable abbrev JFImSSqXBottomOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFImSSqXInputOf C) : letI := S.a; letI := S.b; letI := S.h; (imageSubobject S.f : C) ⟶ S.Z := letI := S.a; letI := S.b; letI := S.h; (imageSubobject S.f).arrow ≫ S.sq.right
end ImageSubobjectSquares
section ConstantCoproductComparisons
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCoCpMkQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : JFCatSmallOf
  F : D ⥤ C
  X : D
  I : Type
  i : I
  a : HasCoproducts.{0} D
  b : HasCoproducts.{0} C
  h : ∀ (T : Type), PreservesColimitsOfShape (Discrete T) F
abbrev JFCoCpMkQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCoCpMkQData C
open Classical in
noncomputable abbrev JFCoCpMkQForwardOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCoCpMkQInputOf C) : letI := S.a; letI := S.b; letI := S.h; S.F.obj S.X ⟶ sigmaObj (fun _ : S.I => S.F.obj S.X) := letI := S.a; letI := S.b; letI := S.h; S.F.map (Sigma.ι (fun _ : S.I => S.X) S.i) ≫ (sigmaConstObjCompIso S.F S.X).hom.app S.I
open Classical in
noncomputable abbrev JFCoCpMkQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCoCpMkQInputOf C) : letI := S.a; letI := S.b; letI := S.h; S.F.obj S.X ⟶ sigmaObj (fun _ : S.I => S.F.obj S.X) := letI := S.a; letI := S.b; letI := S.h; Sigma.ι (fun _ : S.I => S.F.obj S.X) S.i
open Classical in
noncomputable abbrev JFCoCpMkQBackwardOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCoCpMkQInputOf C) : letI := S.a; letI := S.b; letI := S.h; S.F.obj S.X ⟶ S.F.obj (sigmaObj (fun _ : S.I => S.X)) := letI := S.a; letI := S.b; letI := S.h; Sigma.ι (fun _ : S.I => S.F.obj S.X) S.i ≫ (sigmaConstObjCompIso S.F S.X).inv.app S.I
open Classical in
noncomputable abbrev JFCoCpMkQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCoCpMkQInputOf C) : letI := S.a; letI := S.b; letI := S.h; S.F.obj S.X ⟶ S.F.obj (sigmaObj (fun _ : S.I => S.X)) := letI := S.a; letI := S.b; letI := S.h; S.F.map (Sigma.ι (fun _ : S.I => S.X) S.i)
end ConstantCoproductComparisons
section BifunctorLimitComparisons
open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.Functor
structure JFBfLcUZLimitData (C : Type) [Leanify.Types.SmallCategory C] where
  I : JFCatSmallOf
  J : JFCatSmallOf
  D : JFCatSmallOf
  E : JFCatSmallOf
  F : I ⥤ D
  H : J ⥤ E
  G : D ⥤ E ⥤ C
  a : HasLimit F
  b : HasLimit H
  p : PreservesLimit₂ F H G
abbrev JFBfLcUZLimitInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFBfLcUZLimitData C
open Classical in
noncomputable abbrev JFBfLcUZLimitOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFBfLcUZLimitInputOf C) : letI := S.a; letI := S.b; letI := S.p; limit (uncurry.obj (whiskeringLeft₂ C |>.obj S.F |>.obj S.H |>.obj S.G)) ⟶ (S.G.obj (limit S.F)).obj (limit S.H) := letI := S.a; letI := S.b; letI := S.p; (PreservesLimit₂.isoLimitUncurryWhiskeringLeft₂ S.F S.H S.G).hom
open Classical in
noncomputable abbrev JFBfLcUZLimitPointOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFBfLcUZLimitInputOf C) : letI := S.a; letI := S.b; letI := S.p; limit (uncurry.obj (whiskeringLeft₂ C |>.obj S.F |>.obj S.H |>.obj S.G)) ⟶ (S.G.obj (limit S.F)).obj (limit S.H) := letI := S.a; letI := S.b; letI := S.p; (PreservesLimit₂.isoObjConePointsOfIsLimit S.G (limit.isLimit S.F) (limit.isLimit S.H) (limit.isLimit (uncurry.obj (whiskeringLeft₂ C |>.obj S.F |>.obj S.H |>.obj S.G)))).inv
structure JFBfLcUZColimitData (C : Type) [Leanify.Types.SmallCategory C] where
  I : JFCatSmallOf
  J : JFCatSmallOf
  D : JFCatSmallOf
  E : JFCatSmallOf
  F : I ⥤ D
  H : J ⥤ E
  G : D ⥤ E ⥤ C
  a : HasColimit F
  b : HasColimit H
  p : PreservesColimit₂ F H G
abbrev JFBfLcUZColimitInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFBfLcUZColimitData C
open Classical in
noncomputable abbrev JFBfLcUZColimitOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFBfLcUZColimitInputOf C) : letI := S.a; letI := S.b; letI := S.p; colimit (uncurry.obj (whiskeringLeft₂ C |>.obj S.F |>.obj S.H |>.obj S.G)) ⟶ (S.G.obj (colimit S.F)).obj (colimit S.H) := letI := S.a; letI := S.b; letI := S.p; (PreservesColimit₂.isoColimitUncurryWhiskeringLeft₂ S.F S.H S.G).hom
open Classical in
noncomputable abbrev JFBfLcUZColimitPointOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFBfLcUZColimitInputOf C) : letI := S.a; letI := S.b; letI := S.p; colimit (uncurry.obj (whiskeringLeft₂ C |>.obj S.F |>.obj S.H |>.obj S.G)) ⟶ (S.G.obj (colimit S.F)).obj (colimit S.H) := letI := S.a; letI := S.b; letI := S.p; (PreservesColimit₂.isoObjCoconePointsOfIsColimit S.G (colimit.isColimit S.F) (colimit.isColimit S.H) (colimit.isColimit (uncurry.obj (whiskeringLeft₂ C |>.obj S.F |>.obj S.H |>.obj S.G)))).inv
end BifunctorLimitComparisons
section SubgroupoidInclusions
open CategoryTheory CategoryTheory.Limits Opposite
abbrev JFSubGpIncQInputOf (C : Type) [Leanify.Types.SmallGroupoid C] := Σ A : Subgroupoid C, {B : Subgroupoid C // A ≤ B}
open Classical in
noncomputable abbrev JFSubGpIncQObjectOf {C : Type} [Leanify.Types.SmallGroupoid C] (S : JFSubGpIncQInputOf C) : Prop := Function.Injective (Subgroupoid.inclusion S.2.property).obj
open Classical in
noncomputable abbrev JFSubGpIncQArrowOf {C : Type} [Leanify.Types.SmallGroupoid C] (S : JFSubGpIncQInputOf C) : Prop := ∀ X Y : S.1.objs, Function.Injective fun f : X ⟶ Y => (Subgroupoid.inclusion S.2.property).map f
end SubgroupoidInclusions
section ResolutionHomotopyComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFRsHtCZProjectiveData (C : Type) [Leanify.Types.SmallCategory C] [Abelian C] where
  Y : C
  Z : C
  P : ProjectiveResolution Y
  Q : ProjectiveResolution Z
  f : P.complex ⟶ Q.complex
  comm : f ≫ Q.π = 0
abbrev JFRsHtCZProjectiveInputOf (C : Type) [Leanify.Types.SmallCategory C] [Abelian C] := JFRsHtCZProjectiveData C
open Classical in
noncomputable abbrev JFRsHtCZProjectiveOf {C : Type} [Leanify.Types.SmallCategory C] [Abelian C] (S : JFRsHtCZProjectiveInputOf C) : S.P.complex.X 0 ⟶ S.Q.complex.X 1 := ProjectiveResolution.liftHomotopyZeroZero S.f S.comm
open Classical in
noncomputable abbrev JFRsHtCZProjectiveCompositeOf {C : Type} [Leanify.Types.SmallCategory C] [Abelian C] (S : JFRsHtCZProjectiveInputOf C) : S.P.complex.X 0 ⟶ S.Q.complex.X 0 := ProjectiveResolution.liftHomotopyZeroZero S.f S.comm ≫ S.Q.complex.d 1 0
open Classical in
noncomputable abbrev JFRsHtCZProjectiveZeroOf {C : Type} [Leanify.Types.SmallCategory C] [Abelian C] (S : JFRsHtCZProjectiveInputOf C) : S.P.complex.X 0 ⟶ S.Q.complex.X 0 := S.f.f 0
structure JFRsHtCZInjectiveData (C : Type) [Leanify.Types.SmallCategory C] [Abelian C] where
  Y : C
  Z : C
  P : InjectiveResolution Y
  Q : InjectiveResolution Z
  f : P.cocomplex ⟶ Q.cocomplex
  comm : P.ι ≫ f = 0
abbrev JFRsHtCZInjectiveInputOf (C : Type) [Leanify.Types.SmallCategory C] [Abelian C] := JFRsHtCZInjectiveData C
open Classical in
noncomputable abbrev JFRsHtCZInjectiveOf {C : Type} [Leanify.Types.SmallCategory C] [Abelian C] (S : JFRsHtCZInjectiveInputOf C) : S.P.cocomplex.X 1 ⟶ S.Q.cocomplex.X 0 := InjectiveResolution.descHomotopyZeroZero S.f S.comm
open Classical in
noncomputable abbrev JFRsHtCZInjectiveCompositeOf {C : Type} [Leanify.Types.SmallCategory C] [Abelian C] (S : JFRsHtCZInjectiveInputOf C) : S.P.cocomplex.X 0 ⟶ S.Q.cocomplex.X 0 := S.P.cocomplex.d 0 1 ≫ InjectiveResolution.descHomotopyZeroZero S.f S.comm
open Classical in
noncomputable abbrev JFRsHtCZInjectiveZeroOf {C : Type} [Leanify.Types.SmallCategory C] [Abelian C] (S : JFRsHtCZInjectiveInputOf C) : S.P.cocomplex.X 0 ⟶ S.Q.cocomplex.X 0 := S.f.f 0
end ResolutionHomotopyComponents
section ResolutionHomotopyValues
open CategoryTheory CategoryTheory.Limits Opposite
abbrev JFRsHmVlQProjectiveInputOf (C : Type) [Leanify.Types.SmallCategory C] [Abelian C] := PLift (HasProjectiveResolutions C) × C
abbrev JFRsHmVlQProjectiveValueOf (C : Type) [Leanify.Types.SmallCategory C] [Abelian C] := HomotopyCategory C (ComplexShape.down ℕ)
open Classical in
noncomputable abbrev JFRsHmVlQProjectiveOf {C : Type} [Leanify.Types.SmallCategory C] [Abelian C] (S : JFRsHmVlQProjectiveInputOf C) : JFRsHmVlQProjectiveValueOf C := letI := S.1.down; (projectiveResolutions C).obj S.2
open Classical in
noncomputable abbrev JFRsHmVlQProjectiveQuotientOf {C : Type} [Leanify.Types.SmallCategory C] [Abelian C] (S : JFRsHmVlQProjectiveInputOf C) : JFRsHmVlQProjectiveValueOf C := letI := S.1.down; (HomotopyCategory.quotient _ _).obj (projectiveResolution S.2).complex
abbrev JFRsHmVlQInjectiveInputOf (C : Type) [Leanify.Types.SmallCategory C] [Abelian C] := PLift (HasInjectiveResolutions C) × C
abbrev JFRsHmVlQInjectiveValueOf (C : Type) [Leanify.Types.SmallCategory C] [Abelian C] := HomotopyCategory C (ComplexShape.up ℕ)
open Classical in
noncomputable abbrev JFRsHmVlQInjectiveOf {C : Type} [Leanify.Types.SmallCategory C] [Abelian C] (S : JFRsHmVlQInjectiveInputOf C) : JFRsHmVlQInjectiveValueOf C := letI := S.1.down; (injectiveResolutions C).obj S.2
open Classical in
noncomputable abbrev JFRsHmVlQInjectiveQuotientOf {C : Type} [Leanify.Types.SmallCategory C] [Abelian C] (S : JFRsHmVlQInjectiveInputOf C) : JFRsHmVlQInjectiveValueOf C := letI := S.1.down; (HomotopyCategory.quotient _ _).obj (injectiveResolution S.2).cocomplex
end ResolutionHomotopyValues
section DenseSiteExtensions
open CategoryTheory CategoryTheory.Limits Opposite
structure JFDnSExtQMapData (C : Type) [Leanify.Types.SmallCategory C] where
  D : JFCatSmallOf
  K : GrothendieckTopology C
  G : D ⥤ C
  d : G.IsCoverDense K
  l : G.IsLocallyFull K
  A : JFCatSmallOf
  F : Cᵒᵖ ⥤ A
  H : Sheaf K A
  α : G.op ⋙ F ⟶ G.op ⋙ H.obj
structure JFDnSExtQIsoData (C : Type) [Leanify.Types.SmallCategory C] where
  D : JFCatSmallOf
  K : GrothendieckTopology C
  G : D ⥤ C
  d : G.IsCoverDense K
  l : G.IsLocallyFull K
  F : Sheaf K (Type 0)
  H : Sheaf K (Type 0)
  e : G.op ⋙ F.obj ≅ G.op ⋙ H.obj
abbrev JFDnSExtQMapInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFDnSExtQMapData C
abbrev JFDnSExtQIsoInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFDnSExtQIsoData C
open Classical in
noncomputable abbrev JFDnSExtQRecoveryOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFDnSExtQMapInputOf C) : Prop := letI := S.d; letI := S.l; Functor.whiskerLeft S.G.op (Functor.IsCoverDense.sheafHom S.α) = S.α
open Classical in
noncomputable abbrev JFDnSExtQForwardOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFDnSExtQIsoInputOf C) : Prop := letI := S.d; letI := S.l; (Functor.IsCoverDense.Types.presheafIso S.e).hom ≫ (Functor.IsCoverDense.Types.presheafIso S.e).inv = 𝟙 _
open Classical in
noncomputable abbrev JFDnSExtQInverseOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFDnSExtQIsoInputOf C) : Prop := letI := S.d; letI := S.l; (Functor.IsCoverDense.Types.presheafIso S.e).inv ≫ (Functor.IsCoverDense.Types.presheafIso S.e).hom = 𝟙 _
end DenseSiteExtensions
section CofilteredPointTransitions
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCofPtZQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : JFCatSmallOf
  N : JFCatSmallOf
  J : GrothendieckTopology D
  p : N ⥤ D
  cof : IsCofiltered N
  col : HasColimitsOfSize.{0,0} C
  hp : ∀ ⦃X : D⦄ (R : Sieve X) (_ : R ∈ J X) ⦃U : N⦄ (g : p.obj U ⟶ X),
    ∃ (Y : D) (h : Y ⟶ X) (_ : R h) (V : N) (q : V ⟶ U) (a : p.obj V ⟶ Y),
      a ≫ h = p.map q ≫ g
  P : Dᵒᵖ ⥤ C
  U : N
  V : N
  f : V ⟶ U
abbrev JFCofPtZQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCofPtZQData C
open Classical in
noncomputable abbrev JFCofPtZQDirectOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCofPtZQInputOf C) : letI : InitiallySmall.{0} S.N := ⟨S.N, inferInstance, 𝟭 S.N, inferInstance⟩; letI := S.cof; letI := S.col; S.P.obj (op (S.p.obj S.U)) ⟶ (GrothendieckTopology.Point.ofIsCofiltered.{0} S.p S.hp).presheafFiber.obj S.P := letI : InitiallySmall.{0} S.N := ⟨S.N, inferInstance, 𝟭 S.N, inferInstance⟩; letI := S.cof; letI := S.col; GrothendieckTopology.Point.toPresheafFiberOfIsCofiltered.{0} S.p S.hp S.U S.P
open Classical in
noncomputable abbrev JFCofPtZQTransitionOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCofPtZQInputOf C) : letI : InitiallySmall.{0} S.N := ⟨S.N, inferInstance, 𝟭 S.N, inferInstance⟩; letI := S.cof; letI := S.col; S.P.obj (op (S.p.obj S.U)) ⟶ (GrothendieckTopology.Point.ofIsCofiltered.{0} S.p S.hp).presheafFiber.obj S.P := letI : InitiallySmall.{0} S.N := ⟨S.N, inferInstance, 𝟭 S.N, inferInstance⟩; letI := S.cof; letI := S.col; S.P.map (S.p.map S.f).op ≫ GrothendieckTopology.Point.toPresheafFiberOfIsCofiltered.{0} S.p S.hp S.V S.P
end CofilteredPointTransitions
section PresheafChangeValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPsChVZMapData (C : Type) [Leanify.Types.SmallCategory C] where
  D : JFCatSmallOf
  F : D ⥤ C
  X : AlgebraicGeometry.PresheafedSpace.{0} D
  U : TopologicalSpace.Opens X.carrier
structure JFPsChVZSheafData (C : Type) [Leanify.Types.SmallCategory C] where
  D : JFCatSmallOf
  J : GrothendieckTopology D
  s : HasWeakSheafify J C
  P : Dᵒᵖ ⥤ C
  X : D
abbrev JFPsChVZInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFPsChVZMapData C
abbrev JFPsChVZSiteOf (C : Type) [Leanify.Types.SmallCategory C] := JFPsChVZSheafData C
open Classical in
noncomputable abbrev JFPsChVZMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPsChVZInputOf C) : C := (S.F.mapPresheaf.obj S.X).presheaf.obj (op S.U)
open Classical in
noncomputable abbrev JFPsChVZValueOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPsChVZInputOf C) : C := S.F.obj (S.X.presheaf.obj (op S.U))
open Classical in
noncomputable abbrev JFPsChVZFunctorOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPsChVZSiteOf C) : C := letI := S.s; ((sheafification S.J C).obj S.P).obj (op S.X)
open Classical in
noncomputable abbrev JFPsChVZSheafifiedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPsChVZSiteOf C) : C := letI := S.s; (sheafify S.J S.P).obj (op S.X)
end PresheafChangeValues
section ReversedCurryingBijections
open CategoryTheory CategoryTheory.Limits Opposite
abbrev JFRvCrByQCurriedOf (C : Type) [Leanify.Types.SmallCategory C] := Σ (D E : JFCatSmallOf), E ⥤ D ⥤ C
abbrev JFRvCrByQProductOf (C : Type) [Leanify.Types.SmallCategory C] := Σ (D E : JFCatSmallOf), D × E ⥤ C
open Classical in
noncomputable abbrev JFRvCrByQBundleOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFRvCrByQCurriedOf C) : JFRvCrByQProductOf C := ⟨S.1,S.2.1,Functor.curryingFlipEquiv S.2.2⟩
open Classical in
noncomputable abbrev JFRvCrByQReverseOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFRvCrByQProductOf C) : JFRvCrByQCurriedOf C := ⟨S.1,S.2.1,Functor.curryingFlipEquiv.symm S.2.2⟩
end ReversedCurryingBijections
section ConstantFamilyActions
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCnFaAQProductData (C : Type) [Leanify.Types.SmallCategory C] where
  I : Type
  X : C
  Y : C
  f : X ⟶ Y
  h : HasProducts.{0} C
abbrev JFCnFaAQProductInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCnFaAQProductData C
open Classical in
noncomputable abbrev JFCnFaAQProductOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCnFaAQProductInputOf C) : letI := S.h; piObj (fun _ : S.I => S.X) ⟶ piObj (fun _ : S.I => S.Y) := letI := S.h; (Limits.piFunctor.{0}.map S.f).app (op S.I)
open Classical in
noncomputable abbrev JFCnFaAQProductMapOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCnFaAQProductInputOf C) : letI := S.h; piObj (fun _ : S.I => S.X) ⟶ piObj (fun _ : S.I => S.Y) := letI := S.h; Limits.Pi.map (f := fun _ : S.I => S.X) (g := fun _ : S.I => S.Y) (fun _ : S.I => S.f)
structure JFCnFaAQCoproductData (C : Type) [Leanify.Types.SmallCategory C] where
  I : Type
  X : C
  Y : C
  f : X ⟶ Y
  h : HasCoproducts.{0} C
abbrev JFCnFaAQCoproductInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCnFaAQCoproductData C
open Classical in
noncomputable abbrev JFCnFaAQCoproductOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCnFaAQCoproductInputOf C) : letI := S.h; sigmaObj (fun _ : S.I => S.X) ⟶ sigmaObj (fun _ : S.I => S.Y) := letI := S.h; (Limits.sigmaFunctor.{0}.map S.f).app S.I
open Classical in
noncomputable abbrev JFCnFaAQCoproductMapOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCnFaAQCoproductInputOf C) : letI := S.h; sigmaObj (fun _ : S.I => S.X) ⟶ sigmaObj (fun _ : S.I => S.Y) := letI := S.h; Limits.Sigma.map (g := fun _ : S.I => S.X) (f := fun _ : S.I => S.Y) (fun _ : S.I => S.f)
end ConstantFamilyActions
section IteratedLimitComponents
open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.Functor
structure JFItLimCZInputData (C : Type) [Leanify.Types.SmallCategory C] where
  I : JFCatSmallOf
  J : JFCatSmallOf
  F : I ⥤ J ⥤ C
  a : HasLimitsOfShape I C
  b : HasLimitsOfShape J C
  i : I
  j : J
abbrev JFItLimCZInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFItLimCZInputData C
structure JFItLimCZProductData (C : Type) [Leanify.Types.SmallCategory C] where
  I : JFCatSmallOf
  J : JFCatSmallOf
  F : I × J ⥤ C
  a : HasLimitsOfShape I C
  b : HasLimitsOfShape J C
  i : I
  j : J
abbrev JFItLimCZProductOf (C : Type) [Leanify.Types.SmallCategory C] := JFItLimCZProductData C
open Classical in
noncomputable abbrev JFItLimCZFlipOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFItLimCZInputOf C) : letI := S.a; letI := S.b; limit (S.F.flip ⋙ lim) ⟶ (S.F.obj S.i).obj S.j := letI := S.a; letI := S.b; (limitFlipCompLimIsoLimitCompLim S.F).hom ≫ limit.π _ S.i ≫ limit.π _ S.j
open Classical in
noncomputable abbrev JFItLimCZFlipLegOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFItLimCZInputOf C) : letI := S.a; letI := S.b; limit (S.F.flip ⋙ lim) ⟶ (S.F.obj S.i).obj S.j := letI := S.a; letI := S.b; limit.π (S.F.flip ⋙ lim) S.j ≫ limit.π _ S.i
open Classical in
noncomputable abbrev JFItLimCZUncurryOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFItLimCZInputOf C) : letI := S.a; letI := S.b; limit (uncurry.obj S.F) ⟶ (S.F.obj S.i).obj S.j := letI := S.a; letI := S.b; (limitUncurryIsoLimitCompLim S.F).hom ≫ limit.π _ S.i ≫ limit.π _ S.j
open Classical in
noncomputable abbrev JFItLimCZUncurryLegOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFItLimCZInputOf C) : letI := S.a; letI := S.b; limit (uncurry.obj S.F) ⟶ (S.F.obj S.i).obj S.j := letI := S.a; letI := S.b; limit.π (uncurry.obj S.F) (S.i,S.j)
open Classical in
noncomputable abbrev JFItLimCZCurryOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFItLimCZProductOf C) : letI := S.a; letI := S.b; limit S.F ⟶ ((curry.obj S.F).obj S.i).obj S.j := letI := S.a; letI := S.b; (limitIsoLimitCurryCompLim S.F).hom ≫ limit.π _ S.i ≫ limit.π _ S.j
open Classical in
noncomputable abbrev JFItLimCZCurryLegOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFItLimCZProductOf C) : letI := S.a; letI := S.b; limit S.F ⟶ ((curry.obj S.F).obj S.i).obj S.j := letI := S.a; letI := S.b; limit.π S.F (S.i,S.j)
end IteratedLimitComponents
section IteratedColimitComponents
open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.Functor
structure JFItColCZInputData (C : Type) [Leanify.Types.SmallCategory C] where
  I : JFCatSmallOf
  J : JFCatSmallOf
  F : I ⥤ J ⥤ C
  a : HasColimitsOfShape I C
  b : HasColimitsOfShape J C
  i : I
  j : J
abbrev JFItColCZInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFItColCZInputData C
structure JFItColCZProductData (C : Type) [Leanify.Types.SmallCategory C] where
  I : JFCatSmallOf
  J : JFCatSmallOf
  F : I × J ⥤ C
  a : HasColimitsOfShape I C
  b : HasColimitsOfShape J C
  i : I
  j : J
abbrev JFItColCZProductOf (C : Type) [Leanify.Types.SmallCategory C] := JFItColCZProductData C
open Classical in
noncomputable abbrev JFItColCZFlipOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFItColCZInputOf C) : letI := S.a; letI := S.b; (S.F.obj S.i).obj S.j ⟶ colimit (S.F ⋙ colim) := letI := S.a; letI := S.b; colimit.ι (S.F.flip.obj S.j) S.i ≫ colimit.ι (S.F.flip ⋙ colim) S.j ≫ (colimitFlipCompColimIsoColimitCompColim S.F).hom
open Classical in
noncomputable abbrev JFItColCZFlipLegOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFItColCZInputOf C) : letI := S.a; letI := S.b; (S.F.obj S.i).obj S.j ⟶ colimit (S.F ⋙ colim) := letI := S.a; letI := S.b; colimit.ι (S.F.obj S.i) S.j ≫ colimit.ι (S.F ⋙ colim) S.i
open Classical in
noncomputable abbrev JFItColCZUncurryOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFItColCZInputOf C) : letI := S.a; letI := S.b; (S.F.obj S.i).obj S.j ⟶ colimit (S.F ⋙ colim) := letI := S.a; letI := S.b; colimit.ι (uncurry.obj S.F) (S.i,S.j) ≫ (colimitUncurryIsoColimitCompColim S.F).hom
open Classical in
noncomputable abbrev JFItColCZUncurryLegOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFItColCZInputOf C) : letI := S.a; letI := S.b; (S.F.obj S.i).obj S.j ⟶ colimit (S.F ⋙ colim) := letI := S.a; letI := S.b; colimit.ι (S.F.obj S.i) S.j ≫ colimit.ι (S.F ⋙ colim) S.i
open Classical in
noncomputable abbrev JFItColCZCurryOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFItColCZProductOf C) : letI := S.a; letI := S.b; ((curry.obj S.F).obj S.i).obj S.j ⟶ colimit ((curry.obj S.F) ⋙ colim) := letI := S.a; letI := S.b; colimit.ι S.F (S.i,S.j) ≫ (colimitIsoColimitCurryCompColim S.F).hom
open Classical in
noncomputable abbrev JFItColCZCurryLegOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFItColCZProductOf C) : letI := S.a; letI := S.b; ((curry.obj S.F).obj S.i).obj S.j ⟶ colimit ((curry.obj S.F) ⋙ colim) := letI := S.a; letI := S.b; colimit.ι ((curry.obj S.F).obj S.i) S.j ≫ colimit.ι ((curry.obj S.F) ⋙ colim) S.i
end IteratedColimitComponents
section SliceAdjunctionComparisons
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSlAdCuQPullbackData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  Y : C
  Z : C
  f : X ⟶ Y
  g : Y ⟶ Z
  [a : ChosenPullbacksAlong f]
  [b : ChosenPullbacksAlong g]
  [c : ChosenPullbacksAlong (f ≫ g)]
abbrev JFSlAdCuQPullbackInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSlAdCuQPullbackData C
open Classical in
noncomputable abbrev JFSlAdCuQPullbackOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSlAdCuQPullbackInputOf C) : Prop := letI := S.a; letI := S.b; letI := S.c; (ChosenPullbacksAlong.mapPullbackAdj (S.f ≫ S.g)).unit ≫ Functor.whiskerLeft (Over.map (S.f ≫ S.g)) (ChosenPullbacksAlong.pullbackComp S.f S.g).hom = (ChosenPullbacksAlong.comp S.f S.g).mapPullbackAdj.unit
structure JFSlAdCuQPushforwardData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  Y : C
  Z : C
  f : X ⟶ Y
  g : Y ⟶ Z
  [a : ChosenPullbacksAlong f]
  [b : ChosenPullbacksAlong g]
  [c : ChosenPullbacksAlong (f ≫ g)]
  [d : ExponentiableMorphism f]
  [e : ExponentiableMorphism g]
  [h : ExponentiableMorphism (f ≫ g)]
abbrev JFSlAdCuQPushforwardInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSlAdCuQPushforwardData C
open Classical in
noncomputable abbrev JFSlAdCuQPushforwardOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSlAdCuQPushforwardInputOf C) : Prop := letI := S.a; letI := S.b; letI := S.c; letI := S.d; letI := S.e; letI := S.h; (ExponentiableMorphism.pullbackPushforwardAdj (S.f ≫ S.g)).unit ≫ Functor.whiskerLeft (ChosenPullbacksAlong.pullback (S.f ≫ S.g)) (ExponentiableMorphism.pushforwardComp S.f S.g).hom = (ExponentiableMorphism.comp S.f S.g).pullbackPushforwardAdj.unit
structure JFSlAdCuQIdentityData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  [a : ChosenPullbacksAlong (𝟙 X)]
  [d : ExponentiableMorphism (𝟙 X)]
abbrev JFSlAdCuQIdentityInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSlAdCuQIdentityData C
open Classical in
noncomputable abbrev JFSlAdCuQIdentityOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSlAdCuQIdentityInputOf C) : Prop := letI := S.a; letI := S.d; (ExponentiableMorphism.pullbackPushforwardAdj (𝟙 S.X)).unit ≫ Functor.whiskerLeft (ChosenPullbacksAlong.pullback (𝟙 S.X)) (ExponentiableMorphism.pushforwardId S.X).hom = (ExponentiableMorphism.id S.X).pullbackPushforwardAdj.unit
end SliceAdjunctionComparisons

section
structure JBProfiniteProjectionOf where
  I : Type
  X : I → Profinite.{0}
  C : Set (∀ i, X i)
  J : I → Prop
  K : I → Prop
  h : ∀ i, J i → K i
structure JBProfiniteFactorsOf where
  I : Type
  G : I → ProfiniteGrp.{0}
structure JBProfiniteAddFactorsOf where
  I : Type
  G : I → ProfiniteAddGrp.{0}
abbrev JBProfiniteProjectionSurjectiveOf (z : JBProfiniteProjectionOf) : Prop :=
  Function.Surjective (Profinite.IndexFunctor.π_app z.C z.J)
abbrev JBProfiniteConsistentOf (z : JBProfiniteProjectionOf) : Prop :=
  Profinite.IndexFunctor.map z.C z.h ∘ Profinite.IndexFunctor.π_app z.C z.K =
    Profinite.IndexFunctor.π_app z.C z.J
noncomputable abbrev JBProductUnderlyingOf (z : JBProfiniteFactorsOf) : JBProfiniteOf :=
  (ProfiniteGrp.pi z.G).toProfinite
noncomputable abbrev JBUnderlyingProductOf (z : JBProfiniteFactorsOf) : JBProfiniteOf :=
  Profinite.pi (fun i => (z.G i).toProfinite)
noncomputable abbrev JBAddProductUnderlyingOf (z : JBProfiniteAddFactorsOf) : JBProfiniteOf :=
  (ProfiniteAddGrp.pi z.G).toProfinite
noncomputable abbrev JBAddUnderlyingProductOf (z : JBProfiniteAddFactorsOf) : JBProfiniteOf :=
  Profinite.pi (fun i => (z.G i).toProfinite)
end
section
open CategoryTheory
structure JBStoneanCompactLiftOf where
  Z : Stonean.{0}
  X : CompHaus.{0}
  Y : CompHaus.{0}
  e : Z.compHaus ⟶ Y
  f : X ⟶ Y
  [epi : Epi f]
structure JBStoneanProfiniteLiftOf where
  Z : Stonean.{0}
  X : Profinite.{0}
  Y : Profinite.{0}
  e : Stonean.toProfinite.obj Z ⟶ Y
  f : X ⟶ Y
  [epi : Epi f]
structure JBReciprocalIndexOf where
  n : ℕ
attribute [local instance] JBStoneanCompactLiftOf.epi JBStoneanProfiniteLiftOf.epi
abbrev JBStoneanCompactFactorsOf (z : JBStoneanCompactLiftOf) : Prop :=
  CompHaus.lift (Z := z.Z) z.e z.f ≫ z.f = z.e
abbrev JBStoneanProfiniteFactorsOf (z : JBStoneanProfiniteLiftOf) : Prop :=
  Profinite.lift (Z := z.Z) z.e z.f ≫ z.f = z.e
noncomputable abbrev JBReciprocalEmbeddingOf (z : JBReciprocalIndexOf) : ℝ :=
  LightProfinite.natUnionInftyEmbedding (OnePoint.some z.n)
noncomputable abbrev JBReciprocalValueOf (z : JBReciprocalIndexOf) : ℝ :=
  1 / (z.n + 1 : ℝ)
end
section
open scoped NNReal
structure JBValuedIntegerOf where
  K : Type
  [field : Field K]
  Γ : Type
  [ord : LinearOrderedCommGroupWithZero Γ]
  [v : Valued K Γ]
  x : Valued.integer K
structure JBUltrametricPointOf (K : Type) [NormedField K] where
  [ultra : IsUltrametricDist K]
  x : K
attribute [local instance] JBValuedIntegerOf.field JBValuedIntegerOf.ord
  JBValuedIntegerOf.v
abbrev JBValuedMaximalOf (z : JBValuedIntegerOf) : Prop :=
  z.x ∈ Valued.maximalIdeal z.K
abbrev JBValuedNonunitOf (z : JBValuedIntegerOf) : Prop :=
  ¬ IsUnit z.x
abbrev JBValuedExtendedOf (z : JBValuedIntegerOf) : Prop :=
  Valued.extensionValuation ((z.x : z.K) : UniformSpace.Completion z.K) = z.v.v (z.x : z.K)
abbrev JBValuedStrictOf (z : JBValuedIntegerOf) : Prop :=
  StrictMono (WithVal.valueGroupEquiv z.v.v)
variable {K : Type} [NormedField K]
noncomputable abbrev JBUltraValuationOf (z : JBUltrametricPointOf K) : ℝ :=
  let _ := z.ultra
  (NormedField.valuation z.x : ℝ≥0)
noncomputable abbrev JBUltraNormOf (z : JBUltrametricPointOf K) : ℝ := ‖z.x‖
end
section
structure JBReflectionInputOf (R : Type) [CommRing R] where
  M : Type
  [add : AddCommGroup M]
  [modu : Module R M]
  B : M →ₗ[R] M →ₗ[R] R
  x : M
  y : M
  h : LinearMap.IsReflective B x
attribute [local instance] JBReflectionInputOf.add JBReflectionInputOf.modu
variable {R : Type} [CommRing R]
noncomputable abbrev JBCorootScaledOf (z : JBReflectionInputOf R) : R :=
  z.B z.x z.x * LinearMap.IsReflective.coroot z.B z.h z.y
noncomputable abbrev JBTwicePairedOf (z : JBReflectionInputOf R) : R :=
  2 * z.B z.x z.y
abbrev JBReflectiveRegularOf (z : JBReflectionInputOf R) : Prop :=
  IsRegular (z.B z.x z.x)
abbrev JBReflectiveInvolutiveOf (z : JBReflectionInputOf R) : Prop :=
  Function.Involutive (Module.reflection (LinearMap.IsReflective.coroot_apply_self z.B z.h))
abbrev JBReflectiveNegatedOf (z : JBReflectionInputOf R) : Prop :=
  Module.reflection (LinearMap.IsReflective.coroot_apply_self z.B z.h) z.x = -z.x
end
section
structure JBCorootSampleOf (R : Type) [CommRing R] where
  n : ℕ
  M : ModuleCat.{0} R
  N : ModuleCat.{0} R
  P : RootPairing (Fin n) R M N
  i : Fin n
  x : N
  y : N
structure JBGTwoSampleOf where
  n : ℕ
  M : ModuleCat.{0} ℝ
  N : ModuleCat.{0} ℝ
  P : RootPairing (Fin n) ℝ M N
  [cryst : P.IsCrystallographic]
  [red : P.IsReduced]
  [irr : P.IsIrreducible]
attribute [local instance] JBGTwoSampleOf.cryst JBGTwoSampleOf.red JBGTwoSampleOf.irr
variable {R : Type} [CommRing R]
noncomputable abbrev JBCorootFormOf (z : JBCorootSampleOf R) : R :=
  z.P.CorootForm z.x z.y
noncomputable abbrev JBCorootSumOf (z : JBCorootSampleOf R) : R :=
  ∑ i, z.P.root' i z.x * z.P.root' i z.y
abbrev JBCorootInvariantOf (z : JBCorootSampleOf R) : Prop :=
  z.P.corootSpan R ∈ Module.End.invtSubmodule (z.P.coreflection z.i)
abbrev JBGTwoTypeOf (z : JBGTwoSampleOf) : Prop := z.P.IsG2
abbrev JBGTwoExcludedOf (z : JBGTwoSampleOf) : Prop := z.P.IsNotG2
abbrev JBGTwoNegativeOf (z : JBGTwoSampleOf) : Prop := ∃ i j, z.P.pairingIn ℤ i j = -3
abbrev JBGTwoSmallOf (z : JBGTwoSampleOf) : Prop :=
  ∀ i j, z.P.pairingIn ℤ i j ∈ ({-2, -1, 0, 1, 2} : Set ℤ)
end
section
structure JBWedgeIndexOf (R : Type) [CommRing R] where
  M : ModuleCat.{0} R
  n : ℕ
  k : ℕ
  b : Module.Basis (Fin n) R M
  s : Set.powersetCard (Fin n) k
structure JBGradedVectorOf (R : Type) [CommRing R] where
  M : ModuleCat.{0} R
  x : M
  t : TensorAlgebra R M
variable {R : Type} [CommRing R]
noncomputable abbrev JBWedgeDiagonalOf (z : JBWedgeIndexOf R) : R :=
  exteriorPower.ιMultiDual R z.k z.b z.s (exteriorPower.ιMulti_family R z.k z.b z.s)
noncomputable abbrev JBWedgeDetOf (z : JBWedgeIndexOf R) : R :=
  (Matrix.of fun i j : Fin z.k =>
    z.b.coord (Set.powersetCard.ofFinEmbEquiv.symm z.s j)
      (z.b (Set.powersetCard.ofFinEmbEquiv.symm z.s i))).det
abbrev JBWedgeIncludedOf (z : JBWedgeIndexOf R) : Prop :=
  (exteriorPower.ιMulti_family R z.k z.b z.s : ExteriorAlgebra R z.M) =
    ExteriorAlgebra.ιMulti_family R z.k z.b z.s
abbrev JBGradedSquareOf (z : JBGradedVectorOf R) : Prop :=
  ExteriorAlgebra.GradedAlgebra.ι R z.M z.x * ExteriorAlgebra.GradedAlgebra.ι R z.M z.x = 0
abbrev JBGradedLinearOf (z : JBGradedVectorOf R) : Prop :=
  TensorAlgebra.GradedAlgebra.ι R z.M (-z.x) = -TensorAlgebra.GradedAlgebra.ι R z.M z.x
abbrev JBGradedReturnOf (z : JBGradedVectorOf R) : Prop :=
  TensorAlgebra.ofDirectSum (TensorAlgebra.toDirectSum z.t) = z.t
end
section
open scoped TensorProduct DirectSum
structure JBAlternatingJoinOf (R : Type) [CommRing R] where
  M : ModuleCat.{0} R
  n : ℕ
  k : ℕ
  a : AlternatingMap R M R (Fin n)
  b : AlternatingMap R M R (Fin k)
  x : Fin n ⊕ Fin k → M
structure JBGradedScalarsOf (R : Type) [CommRing R] where
  x : (⨁ _ : ℕ, R) ⊗[R] (⨁ _ : ℕ, R)
  y : (⨁ _ : ℕ, R) ⊗[R] (⨁ _ : ℕ, R)
variable {R : Type} [CommRing R]
noncomputable abbrev JBJoinedWedgeOf (z : JBAlternatingJoinOf R) : R :=
  TensorProduct.lid R R (AlternatingMap.domCoprod z.a z.b z.x)
noncomputable abbrev JBTensorJoinedWedgeOf (z : JBAlternatingJoinOf R) : R :=
  TensorProduct.lid R R (AlternatingMap.domCoprod' (z.a ⊗ₜ[R] z.b) z.x)
abbrev JBGradedScalarActionOf (z : JBGradedScalarsOf R) : Prop :=
  TensorProduct.gradedMul R (fun _ : ℕ => R) (fun _ : ℕ => R) 1 z.x = z.x
abbrev JBGradedScalarCommOf (z : JBGradedScalarsOf R) : Prop :=
  let m := TensorProduct.gradedMul R (fun _ : ℕ => R) (fun _ : ℕ => R)
  let c := TensorProduct.gradedComm R (fun _ : ℕ => R) (fun _ : ℕ => R)
  c (m z.x z.y) = m (c z.x) (c z.y)
end
section
open scoped TensorProduct
structure JBSymmetricLiftOf (R : Type) [CommRing R] where
  M : ModuleCat.{0} R
  A : Type
  [ring : CommRing A]
  [alg : Algebra R A]
  i : M →ₗ[R] A
  h : IsSymmetricAlgebra i
  f : M →ₗ[R] R
  x : M
structure JBCliffordExtensionOf (R : Type) [CommRing R] where
  inv : Invertible (2 : R)
  M : ModuleCat.{0} R
  A : Type
  [ring : CommRing A]
  [alg : Algebra R A]
  Q : QuadraticForm R M
  x : A ⊗[R] CliffordAlgebra Q
structure JBQuadraticFamilyOf (R : Type) [CommRing R] where
  M : ModuleCat.{0} R
  n : ℕ
  Q : Fin n → QuadraticForm R M
  x : Fin n → M
attribute [local instance] JBSymmetricLiftOf.ring JBSymmetricLiftOf.alg
  JBCliffordExtensionOf.ring JBCliffordExtensionOf.alg
variable {R : Type} [CommRing R]
noncomputable abbrev JBSymmetricLiftedValueOf (z : JBSymmetricLiftOf R) : R :=
  z.h.lift z.f (z.i z.x)
noncomputable abbrev JBSymmetricLinearValueOf (z : JBSymmetricLiftOf R) : R :=
  z.f z.x
abbrev JBCliffordReturnsOf (z : JBCliffordExtensionOf R) : Prop :=
  let _ := z.inv
  CliffordAlgebra.toBaseChange z.A z.Q (CliffordAlgebra.ofBaseChange z.A z.Q z.x) = z.x
noncomputable abbrev JBQuadraticPiOf (z : JBQuadraticFamilyOf R) : R :=
  QuadraticMap.pi (Mᵢ := fun _ : Fin z.n => z.M) z.Q z.x
noncomputable abbrev JBQuadraticTotalOf (z : JBQuadraticFamilyOf R) : R :=
  ∑ i, z.Q i (z.x i)
end
section
structure JBMatrixRelationOf (R : Type) [Ring R] where
  n : ℕ
  A : Matrix (Fin n) (Fin n) R
  B : Matrix (Fin n) (Fin n) R
  I : TwoSidedIdeal R
  c : RingCon R
structure JBModuleRelationOf (R : Type) [Ring R] where
  M : ModuleCat.{0} R
  N : ModuleCat.{0} R
  L : Submodule R (M × N)
structure JBKernelRangeOf (R : Type) [Ring R] where
  M : ModuleCat.{0} R
  N : ModuleCat.{0} R
  f : M →ₗ[R] N
  C : Submodule R M
  h : IsCompl C (LinearMap.ker f)
structure JBSkewScalarOf (R : Type) [Ring R] where
  e : R ≃ₗ[R] R
  d : R ≃ₗ[R] R
  f : R →ₗ[R] R
  x : R
  y : R
variable {R : Type} [Ring R]
abbrev JBMatrixIdealOf (z : JBMatrixRelationOf R) : Prop :=
  z.A ∈ z.I.matrix (Fin z.n)
abbrev JBEntryIdealOf (z : JBMatrixRelationOf R) : Prop :=
  ∀ i j, z.A i j ∈ z.I
abbrev JBMatrixCongruentOf (z : JBMatrixRelationOf R) : Prop :=
  z.c.matrix (Fin z.n) z.A z.B
abbrev JBEntryCongruentOf (z : JBMatrixRelationOf R) : Prop :=
  ∀ i j, z.c (z.A i j) (z.B i j)
abbrev JBGoursatProductOf (z : JBModuleRelationOf R) : Prop :=
  z.L.goursatFst.prod z.L.goursatSnd ≤ z.L
abbrev JBKernelComplementOf (z : JBKernelRangeOf R) : Prop :=
  ∀ x : z.C, (LinearMap.kerComplementEquivRange z.f z.h x : z.N) = z.f x
noncomputable abbrev JBSkewSecondOf (z : JBSkewScalarOf R) : R :=
  (z.e.skewProd z.d z.f (z.x,z.y)).2
noncomputable abbrev JBSkewTotalOf (z : JBSkewScalarOf R) : R :=
  z.d z.y + z.f z.x
end
section ChosenEndLifts
open CategoryTheory CategoryTheory.Limits Opposite
structure JFChEnLZEndData (C : Type) [Leanify.Types.SmallCategory C] where
  J : JFCatSmallOf
  F : Jᵒᵖ ⥤ J ⥤ C
  ch : ChosenEndsOfShape J C
  X : C
  j : J
  f : ∀ i, X ⟶ (F.obj (op i)).obj i
  h : ∀ ⦃i j : J⦄ (g : i ⟶ j), f i ≫ (F.obj (op i)).map g = f j ≫ (F.map g.op).app j
abbrev JFChEnLZEndInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFChEnLZEndData C
open Classical in
noncomputable abbrev JFChEnLZEndOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFChEnLZEndInputOf C) : letI := S.ch; S.X ⟶ chosenEnd S.F := letI := S.ch; chosenEnd.lift S.f S.h
open Classical in
noncomputable abbrev JFChEnLZEndMapOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFChEnLZEndInputOf C) : S.X ⟶ (S.F.obj (op S.j)).obj S.j := letI := S.ch; chosenEnd.lift S.f S.h ≫ chosenEnd.π S.F S.j
open Classical in
noncomputable abbrev JFChEnLZEndLegOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFChEnLZEndInputOf C) : S.X ⟶ (S.F.obj (op S.j)).obj S.j := S.f S.j
structure JFChEnLZCoendData (C : Type) [Leanify.Types.SmallCategory C] where
  J : JFCatSmallOf
  F : Jᵒᵖ ⥤ J ⥤ C
  ch : ChosenCoendsOfShape J C
  X : C
  j : J
  f : ∀ i, (F.obj (op i)).obj i ⟶ X
  h : ∀ ⦃i j : J⦄ (g : i ⟶ j), (F.map g.op).app i ≫ f i = (F.obj (op j)).map g ≫ f j
abbrev JFChEnLZCoendInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFChEnLZCoendData C
open Classical in
noncomputable abbrev JFChEnLZCoendOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFChEnLZCoendInputOf C) : letI := S.ch; chosenCoend S.F ⟶ S.X := letI := S.ch; chosenCoend.desc S.f S.h
open Classical in
noncomputable abbrev JFChEnLZCoendMapOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFChEnLZCoendInputOf C) : (S.F.obj (op S.j)).obj S.j ⟶ S.X := letI := S.ch; chosenCoend.ι S.F S.j ≫ chosenCoend.desc S.f S.h
open Classical in
noncomputable abbrev JFChEnLZCoendLegOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFChEnLZCoendInputOf C) : (S.F.obj (op S.j)).obj S.j ⟶ S.X := S.f S.j
end ChosenEndLifts
section DiscreteFamilyComparisons
open CategoryTheory CategoryTheory.Limits Opposite
abbrev JFDiFmCpQProductInputOf (C : Type) [Leanify.Types.SmallCategory C] := Σ I : Type, PLift (HasProductsOfShape I C) × (I → C)
open Classical in
noncomputable abbrev JFDiFmCpQProductOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFDiFmCpQProductInputOf C) : letI := S.2.1.down; piObj S.2.2 ⟶ piObj S.2.2 := letI := S.2.1.down; (piEquivalenceFunctorDiscreteCompLim (C := C) S.1).hom.app S.2.2
open Classical in
noncomputable abbrev JFDiFmCpQProductIdentityOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFDiFmCpQProductInputOf C) : letI := S.2.1.down; piObj S.2.2 ⟶ piObj S.2.2 := letI := S.2.1.down; 𝟙 (piObj S.2.2)
abbrev JFDiFmCpQCoproductInputOf (C : Type) [Leanify.Types.SmallCategory C] := Σ I : Type, PLift (HasCoproductsOfShape I C) × (I → C)
open Classical in
noncomputable abbrev JFDiFmCpQCoproductOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFDiFmCpQCoproductInputOf C) : letI := S.2.1.down; sigmaObj S.2.2 ⟶ sigmaObj S.2.2 := letI := S.2.1.down; (piEquivalenceFunctorDiscreteCompColim (C := C) S.1).hom.app S.2.2
open Classical in
noncomputable abbrev JFDiFmCpQCoproductIdentityOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFDiFmCpQCoproductInputOf C) : letI := S.2.1.down; sigmaObj S.2.2 ⟶ sigmaObj S.2.2 := letI := S.2.1.down; 𝟙 (sigmaObj S.2.2)
end DiscreteFamilyComparisons
section InvertibleTensorActions
open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.MonoidalCategory
attribute [local instance] CategoryTheory.endofunctorMonoidalCategory
structure JFIvTnAcQData (C : Type) [Leanify.Types.SmallCategory C] where
  M : JFCatSmallOf
  [m : MonoidalCategory M]
  F : M ⥤ (C ⥤ C)
  [a : F.Monoidal]
  x : M
  y : M
  u : x ⊗ y ≅ 𝟙_ M
  v : y ⊗ x ≅ 𝟙_ M
  h : u.hom ▷ x ≫ (λ_ x).hom = (α_ x y x).hom ≫ x ◁ v.hom ≫ (ρ_ x).hom
  X : C
abbrev JFIvTnAcQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFIvTnAcQData C
open Classical in
noncomputable abbrev JFIvTnAcQUnitOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFIvTnAcQInputOf C) : S.X ⟶ (S.F.obj S.y).obj ((S.F.obj S.x).obj S.X) := letI := S.m; letI := S.a; (equivOfTensorIsoUnit S.F S.x S.y S.u S.v S.h).unitIso.hom.app S.X
open Classical in
noncomputable abbrev JFIvTnAcQForwardOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFIvTnAcQInputOf C) : S.X ⟶ (S.F.obj S.y).obj ((S.F.obj S.x).obj S.X) := letI := S.m; letI := S.a; (unitOfTensorIsoUnit S.F S.x S.y S.u).inv.app S.X
open Classical in
noncomputable abbrev JFIvTnAcQCounitOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFIvTnAcQInputOf C) : (S.F.obj S.x).obj ((S.F.obj S.y).obj S.X) ⟶ S.X := letI := S.m; letI := S.a; (equivOfTensorIsoUnit S.F S.x S.y S.u S.v S.h).counitIso.hom.app S.X
open Classical in
noncomputable abbrev JFIvTnAcQReverseOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFIvTnAcQInputOf C) : (S.F.obj S.x).obj ((S.F.obj S.y).obj S.X) ⟶ S.X := letI := S.m; letI := S.a; (unitOfTensorIsoUnit S.F S.y S.x S.v).hom.app S.X
end InvertibleTensorActions
section PostcompositionLimitComparisons
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPtLcWZLimitData (C : Type) [Leanify.Types.SmallCategory C] where
  J : JFCatSmallOf
  K : JFCatSmallOf
  D : JFCatSmallOf
  F : D ⥤ C
  G : J ⥤ K ⥤ D
  j : J
  X : K
  has : HasLimitsOfShape J D
  pr : PreservesLimitsOfShape J F
abbrev JFPtLcWZLimitInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFPtLcWZLimitData C
open Classical in
noncomputable abbrev JFPtLcWZLimitMapOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPtLcWZLimitInputOf C) : letI := S.has; letI := S.pr; (limit (S.G ⋙ (Functor.whiskeringRight _ _ _).obj S.F)).obj S.X ⟶ S.F.obj ((S.G.obj S.j).obj S.X) := letI := S.has; letI := S.pr; (limitCompWhiskeringRightIsoLimitComp S.F S.G).hom.app S.X ≫ S.F.map ((limit.π S.G S.j).app S.X)
open Classical in
noncomputable abbrev JFPtLcWZLimitLegOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPtLcWZLimitInputOf C) : letI := S.has; letI := S.pr; (limit (S.G ⋙ (Functor.whiskeringRight _ _ _).obj S.F)).obj S.X ⟶ S.F.obj ((S.G.obj S.j).obj S.X) := letI := S.has; letI := S.pr; (limit.π (S.G ⋙ (Functor.whiskeringRight _ _ _).obj S.F) S.j).app S.X
structure JFPtLcWZColimitData (C : Type) [Leanify.Types.SmallCategory C] where
  J : JFCatSmallOf
  K : JFCatSmallOf
  D : JFCatSmallOf
  F : D ⥤ C
  G : J ⥤ K ⥤ D
  j : J
  X : K
  has : HasColimitsOfShape J D
  pr : PreservesColimitsOfShape J F
abbrev JFPtLcWZColimitInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFPtLcWZColimitData C
open Classical in
noncomputable abbrev JFPtLcWZColimitMapOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPtLcWZColimitInputOf C) : letI := S.has; letI := S.pr; S.F.obj ((S.G.obj S.j).obj S.X) ⟶ S.F.obj ((colimit S.G).obj S.X) := letI := S.has; letI := S.pr; (colimit.ι (S.G ⋙ (Functor.whiskeringRight _ _ _).obj S.F) S.j).app S.X ≫ (colimitCompWhiskeringRightIsoColimitComp S.F S.G).hom.app S.X
open Classical in
noncomputable abbrev JFPtLcWZColimitLegOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPtLcWZColimitInputOf C) : letI := S.has; letI := S.pr; S.F.obj ((S.G.obj S.j).obj S.X) ⟶ S.F.obj ((colimit S.G).obj S.X) := letI := S.has; letI := S.pr; S.F.map ((colimit.ι S.G S.j).app S.X)
end PostcompositionLimitComparisons
section KernelSubobjectLifts
open CategoryTheory CategoryTheory.Limits Opposite
structure JFKrSbLfQData (C : Type) [Leanify.Types.SmallCategory C] [Limits.HasZeroMorphisms C] where
  W : C
  X : C
  Y : C
  f : X ⟶ Y
  g : W ⟶ X
  h : g ≫ f = 0
  a : HasKernel f
abbrev JFKrSbLfQInputOf (C : Type) [Leanify.Types.SmallCategory C] [Limits.HasZeroMorphisms C] := JFKrSbLfQData C
open Classical in
noncomputable abbrev JFKrSbLfQFactorOf {C : Type} [Leanify.Types.SmallCategory C] [Limits.HasZeroMorphisms C] (S : JFKrSbLfQInputOf C) : letI := S.a; S.W ⟶ (kernelSubobject S.f : C) := letI := S.a; factorThruKernelSubobject S.f S.g S.h
open Classical in
noncomputable abbrev JFKrSbLfQCompositeOf {C : Type} [Leanify.Types.SmallCategory C] [Limits.HasZeroMorphisms C] (S : JFKrSbLfQInputOf C) : S.W ⟶ S.X := letI := S.a; factorThruKernelSubobject S.f S.g S.h ≫ (kernelSubobject S.f).arrow
open Classical in
noncomputable abbrev JFKrSbLfQOriginalOf {C : Type} [Leanify.Types.SmallCategory C] [Limits.HasZeroMorphisms C] (S : JFKrSbLfQInputOf C) : S.W ⟶ S.X := S.g
open Classical in
noncomputable abbrev JFKrSbLfQTransportOf {C : Type} [Leanify.Types.SmallCategory C] [Limits.HasZeroMorphisms C] (S : JFKrSbLfQInputOf C) : letI := S.a; S.W ⟶ kernel S.f := letI := S.a; factorThruKernelSubobject S.f S.g S.h ≫ (kernelSubobjectIso S.f).hom
open Classical in
noncomputable abbrev JFKrSbLfQLiftOf {C : Type} [Leanify.Types.SmallCategory C] [Limits.HasZeroMorphisms C] (S : JFKrSbLfQInputOf C) : letI := S.a; S.W ⟶ kernel S.f := letI := S.a; kernel.lift S.f S.g S.h
end KernelSubobjectLifts
section ReflexiveCoequalizerLegs
open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.Limits.WalkingReflexivePair
structure JFRfCoeLZData (C : Type) [Leanify.Types.SmallCategory C] where
  A : C
  B : C
  f : A ⟶ B
  g : A ⟶ B
  r : IsReflexivePair f g
  h : HasCoequalizer f g
abbrev JFRfCoeLZInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFRfCoeLZData C
open Classical in
noncomputable abbrev JFRfCoeLZForwardOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFRfCoeLZInputOf C) : letI := S.r; letI := S.h; S.B ⟶ coequalizer S.f S.g := letI := S.r; letI := S.h; colimit.ι (ofIsReflexivePair S.f S.g) WalkingReflexivePair.zero ≫ (colimitOfIsReflexivePairIsoCoequalizer (f := S.f) (g := S.g)).hom
open Classical in
noncomputable abbrev JFRfCoeLZQuotientOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFRfCoeLZInputOf C) : letI := S.r; letI := S.h; S.B ⟶ coequalizer S.f S.g := letI := S.r; letI := S.h; coequalizer.π S.f S.g
open Classical in
noncomputable abbrev JFRfCoeLZInverseOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFRfCoeLZInputOf C) : letI := S.r; letI := S.h; S.B ⟶ colimit (ofIsReflexivePair S.f S.g) := letI := S.r; letI := S.h; coequalizer.π S.f S.g ≫ (colimitOfIsReflexivePairIsoCoequalizer (f := S.f) (g := S.g)).inv
open Classical in
noncomputable abbrev JFRfCoeLZLegOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFRfCoeLZInputOf C) : letI := S.r; letI := S.h; S.B ⟶ colimit (ofIsReflexivePair S.f S.g) := letI := S.r; letI := S.h; colimit.ι (ofIsReflexivePair S.f S.g) WalkingReflexivePair.zero
end ReflexiveCoequalizerLegs
section ClosedFunctorComparisons
open CategoryTheory CategoryTheory.Limits Opposite
structure JFClFnCmpQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : JFCatSmallOf
  [a : CartesianMonoidalCategory D]
  [b : CartesianMonoidalCategory C]
  [u : MonoidalClosed D]
  [v : MonoidalClosed C]
  F : D ⥤ C
  [p : PreservesLimitsOfShape (Discrete WalkingPair) F]
abbrev JFClFnCmpQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFClFnCmpQData C
open Classical in
noncomputable abbrev JFClFnCmpQClosedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFClFnCmpQInputOf C) : Prop := letI := S.a; letI := S.b; letI := S.u; letI := S.v; letI := S.p; MonoidalClosedFunctor S.F
open Classical in
noncomputable abbrev JFClFnCmpQNaturalOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFClFnCmpQInputOf C) : Prop := letI := S.a; letI := S.b; letI := S.u; letI := S.v; letI := S.p; ∀ X : S.D, IsIso (expComparison S.F X).natTrans
open Classical in
noncomputable abbrev JFClFnCmpQIsoOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFClFnCmpQInputOf C) : Prop := letI := S.a; letI := S.b; letI := S.u; letI := S.v; letI := S.p; ∀ X Y : S.D, IsIso ((expComparison S.F X).natTrans.app Y)
end ClosedFunctorComparisons
section TensoringComparisons
open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.MonoidalCategory
structure JFTnsCpQData (C : Type) [Leanify.Types.SmallCategory C] [MonoidalCategory C] where
  D : JFCatSmallOf
  [m : MonoidalCategory D]
  F : D ⥤ C
  [a : F.Monoidal]
  X : D
  Y : D
abbrev JFTnsCpQInputOf (C : Type) [Leanify.Types.SmallCategory C] [MonoidalCategory C] := JFTnsCpQData C
open Classical in
noncomputable abbrev JFTnsCpQLeftOf {C : Type} [Leanify.Types.SmallCategory C] [MonoidalCategory C] (S : JFTnsCpQInputOf C) : letI := S.m; letI := S.a; (S.F.obj S.X ⊗ S.F.obj S.Y) ⟶ S.F.obj (S.X ⊗ S.Y) := letI := S.m; letI := S.a; (Functor.Monoidal.commTensorLeft S.F S.X).hom.app S.Y
open Classical in
noncomputable abbrev JFTnsCpQRightOf {C : Type} [Leanify.Types.SmallCategory C] [MonoidalCategory C] (S : JFTnsCpQInputOf C) : letI := S.m; letI := S.a; (S.F.obj S.X ⊗ S.F.obj S.Y) ⟶ S.F.obj (S.X ⊗ S.Y) := letI := S.m; letI := S.a; (Functor.Monoidal.commTensorRight S.F S.Y).hom.app S.X
open Classical in
noncomputable abbrev JFTnsCpQComponentOf {C : Type} [Leanify.Types.SmallCategory C] [MonoidalCategory C] (S : JFTnsCpQInputOf C) : letI := S.m; letI := S.a; (S.F.obj S.X ⊗ S.F.obj S.Y) ⟶ S.F.obj (S.X ⊗ S.Y) := letI := S.m; letI := S.a; (Functor.Monoidal.μIso S.F S.X S.Y).hom
end TensoringComparisons
section PresheafFiniteImages
open CategoryTheory CategoryTheory.Limits Opposite
open Classical in
noncomputable abbrev JFPfFgIzQSourceOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPrCharQDiagramOf C) : Prop := PresheafIsFinite S.1
open Classical in
noncomputable abbrev JFPfFgIzQTargetOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPrCharQDiagramOf C) : Prop := PresheafIsFinite S.2.1
open Classical in
noncomputable abbrev JFPfFgIzQRangeOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPrCharQDiagramOf C) : Prop := (Subfunctor.range S.2.2).IsFinite
open Classical in
noncomputable abbrev JFPfFgIzQEpiOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPrCharQDiagramOf C) : Prop := Epi S.2.2
end PresheafFiniteImages
section ResolutionInitialDifferentials
open CategoryTheory CategoryTheory.Limits Opposite
open Classical in
noncomputable abbrev JFRsInDfQProjectiveOf {C : Type} [Leanify.Types.SmallCategory C] [Abelian C] [EnoughProjectives C] (S : C) : (ProjectiveResolution.ofComplex S).X 1 ⟶ (ProjectiveResolution.ofComplex S).X 0 := (ProjectiveResolution.ofComplex S).d 1 0
open Classical in
noncomputable abbrev JFRsInDfQProjectiveMapOf {C : Type} [Leanify.Types.SmallCategory C] [Abelian C] [EnoughProjectives C] (S : C) : (ProjectiveResolution.ofComplex S).X 1 ⟶ (ProjectiveResolution.ofComplex S).X 0 := Projective.d (Projective.π S)
open Classical in
noncomputable abbrev JFRsInDfQInjectiveOf {C : Type} [Leanify.Types.SmallCategory C] [Abelian C] [EnoughInjectives C] (S : C) : (InjectiveResolution.ofCocomplex S).X 0 ⟶ (InjectiveResolution.ofCocomplex S).X 1 := (InjectiveResolution.ofCocomplex S).d 0 1
open Classical in
noncomputable abbrev JFRsInDfQInjectiveMapOf {C : Type} [Leanify.Types.SmallCategory C] [Abelian C] [EnoughInjectives C] (S : C) : (InjectiveResolution.ofCocomplex S).X 0 ⟶ (InjectiveResolution.ofCocomplex S).X 1 := Injective.d (Injective.ι S)
end ResolutionInitialDifferentials
section HigherTensorVanishing
open CategoryTheory CategoryTheory.Limits Opposite
structure JFHiTvZQData (C : Type) [Leanify.Types.SmallCategory C] [Abelian C] where
  [m : MonoidalCategory C]
  [a : MonoidalPreadditive C]
  [p : HasProjectiveResolutions C]
  X : C
  Y : C
  n : ℕ
abbrev JFHiTvZQInputOf (C : Type) [Leanify.Types.SmallCategory C] [Abelian C] := JFHiTvZQData C
open Classical in
noncomputable abbrev JFHiTvZQLeftOf {C : Type} [Leanify.Types.SmallCategory C] [Abelian C] (S : JFHiTvZQInputOf C) : Prop := Projective S.X
open Classical in
noncomputable abbrev JFHiTvZQFirstOf {C : Type} [Leanify.Types.SmallCategory C] [Abelian C] (S : JFHiTvZQInputOf C) : Prop := letI := S.m; letI := S.a; letI := S.p; IsZero (((Tor' C (S.n + 1)).obj S.X).obj S.Y)
open Classical in
noncomputable abbrev JFHiTvZQRightOf {C : Type} [Leanify.Types.SmallCategory C] [Abelian C] (S : JFHiTvZQInputOf C) : Prop := Projective S.Y
open Classical in
noncomputable abbrev JFHiTvZQSecondOf {C : Type} [Leanify.Types.SmallCategory C] [Abelian C] (S : JFHiTvZQInputOf C) : Prop := letI := S.m; letI := S.a; letI := S.p; IsZero (((Tor C (S.n + 1)).obj S.X).obj S.Y)
end HigherTensorVanishing
section ReflectedArrowFactors
open CategoryTheory CategoryTheory.Limits Opposite
structure JFRfArFQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : JFCatSmallOf
  i : D ⥤ C
  r : Reflective i
  X : C
  Y : C
  h : i.essImage Y
  f : X ⟶ Y
abbrev JFRfArFQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFRfArFQData C
open Classical in
noncomputable abbrev JFRfArFQLiftOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFRfArFQInputOf C) : letI := S.r; S.i.obj ((reflector S.i).obj S.X) ⟶ S.Y := letI := S.r; unitCompPartialBijective S.X S.h S.f
open Classical in
noncomputable abbrev JFRfArFQCompositeOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFRfArFQInputOf C) : S.X ⟶ S.Y := letI := S.r; (reflectorAdjunction S.i).unit.app S.X ≫ unitCompPartialBijective S.X S.h S.f
open Classical in
noncomputable abbrev JFRfArFQOriginalOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFRfArFQInputOf C) : S.X ⟶ S.Y := S.f
end ReflectedArrowFactors
section SliceCoproductSides
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSlCpSiQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  f : Over X
  g : Over X
  h : HasBinaryCoproducts C
abbrev JFSlCpSiQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSlCpSiQData C
open Classical in
noncomputable abbrev JFSlCpSiQCoproductOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSlCpSiQInputOf C) : letI := S.h; (S.f.left ⨿ S.g.left) ⟶ S.X := letI := S.h; ((Over.coprodObj S.f).obj S.g).hom
open Classical in
noncomputable abbrev JFSlCpSiQFirstMapOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSlCpSiQInputOf C) : S.f.left ⟶ S.X := letI := S.h; coprod.inl ≫ ((Over.coprodObj S.f).obj S.g).hom
open Classical in
noncomputable abbrev JFSlCpSiQFirstOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSlCpSiQInputOf C) : S.f.left ⟶ S.X := S.f.hom
open Classical in
noncomputable abbrev JFSlCpSiQSecondMapOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSlCpSiQInputOf C) : S.g.left ⟶ S.X := letI := S.h; coprod.inr ≫ ((Over.coprodObj S.f).obj S.g).hom
open Classical in
noncomputable abbrev JFSlCpSiQSecondOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSlCpSiQInputOf C) : S.g.left ⟶ S.X := S.g.hom
end SliceCoproductSides
section PointwiseProductEvaluation
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPwPEvQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Type
  I : A → JFCatSmallOf
  D : JFCatSmallOf
  F : ∀ i, I i ⥤ D ⥤ C
  X : D
  k : ∀ i, I i
  h : HasLimitsOfShape (Discrete A) C
abbrev JFPwPEvQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFPwPEvQData C
open Classical in
noncomputable abbrev JFPwPEvQComparisonOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPwPEvQInputOf C) : letI := S.h; ((pointwiseProduct S.F).obj S.k).obj S.X ⟶ piObj (fun i => ((S.F i).obj (S.k i)).obj S.X) := letI := S.h; (pointwiseProductCompEvaluation S.F S.X).hom.app S.k
open Classical in
noncomputable abbrev JFPwPEvQObjectOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPwPEvQInputOf C) : letI := S.h; ((pointwiseProduct S.F).obj S.k).obj S.X ⟶ piObj (fun i => ((S.F i).obj (S.k i)).obj S.X) := letI := S.h; (piObjIso (fun i => (S.F i).obj (S.k i)) S.X).hom
end PointwiseProductEvaluation

section
structure JBQuotientBasesOf (K : Type) [Field K] where
  M : ModuleCat.{0} K
  S : Submodule K M
  I : Type
  J : Type
  b : Module.Basis I K S
  c : Module.Basis J K (M ⧸ S)
structure JBExtendFamilyOf (K : Type) [Field K] where
  M : ModuleCat.{0} K
  I : Type
  v : I → M
  h : LinearIndependent K v
structure JBScaledBasisOf (K : Type) [Field K] where
  M : ModuleCat.{0} K
  n : ℕ
  b : Module.Basis (Fin n) K M
  w : Fin n → Kˣ
  i : Fin n
  j : Fin n
variable {K : Type} [Field K]
abbrev JBQuotientLeftOf (z : JBQuotientBasesOf K) : Prop :=
  ∀ i, z.b.sumQuot z.c (Sum.inl i) = (z.b i : z.M)
abbrev JBQuotientRightOf (z : JBQuotientBasesOf K) : Prop :=
  ∀ j, z.S.mkQ (z.b.sumQuot z.c (Sum.inr j)) = z.c j
abbrev JBExtendedIndependentOf (z : JBExtendFamilyOf K) : Prop :=
  LinearIndependent K (Module.Basis.sumExtend z.h)
abbrev JBScaledActionOf (z : JBScaledBasisOf K) : Prop :=
  z.b.groupSMul z.w z.i = z.w z.i • z.b z.i
noncomputable abbrev JBScaledMatrixOf (z : JBScaledBasisOf K) : K :=
  z.b.toMatrixEquiv (z.b.groupSMul z.w) z.i z.j
noncomputable abbrev JBScaledCoordinateOf (z : JBScaledBasisOf K) : K :=
  z.b.repr (z.b.groupSMul z.w z.j) z.i
end
section
structure JBCurryComparisonOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  n : ℕ
  f : ContinuousMultilinearMap ℝ (fun _ : Fin (n+1) => E) ℝ
  v : Fin n → E
  x : E
structure JBMultiComposeOf (R : Type) [CommRing R] where
  n : ℕ
  k : Fin n → ℕ
  f : MultilinearMap R (fun _ : Fin n => R) R
  g : (i : Fin n) → MultilinearMap R (fun _ : Fin (k i) => R) R
  x : (Σ i, Fin (k i)) → R
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {R : Type} [CommRing R]
noncomputable abbrev JBCurryContinuousOf (z : JBCurryComparisonOf E) : ℝ :=
  continuousMultilinearCurryRightEquiv' ℝ z.n E ℝ z.f z.v z.x
noncomputable abbrev JBCurryAlgebraicOf (z : JBCurryComparisonOf E) : ℝ :=
  multilinearCurryRightEquiv ℝ (fun _ : Fin (z.n+1) => E) ℝ z.f.toMultilinearMap z.v z.x
abbrev JBCurryAlternatingOf (z : JBCurryComparisonOf E) : Prop :=
  (ContinuousMultilinearMap.alternatization z.f).toAlternatingMap =
    MultilinearMap.alternatization z.f.toMultilinearMap
noncomputable abbrev JBComposedBlocksOf (z : JBMultiComposeOf R) : R :=
  z.f.compMultilinearMap (N := fun i (_ : Fin (z.k i)) => R) z.g z.x
noncomputable abbrev JBNestedBlocksOf (z : JBMultiComposeOf R) : R :=
  z.f (fun i => z.g i (fun j => z.x ⟨i,j⟩))
end
section
open scoped Classical
structure JBMultiSummandOf (R : Type) [CommRing R] where
  n : ℕ
  k : ℕ
  p : Fin n → Fin k
  x : Fin n → R
  f : (Fin n → Fin k) → MultilinearMap R (fun _ : Fin n => R) R
structure JBMultiCoordinatesOf (R : Type) [CommRing R] where
  n : ℕ
  k : ℕ
  l : ℕ
  M : ModuleCat.{0} R
  N : ModuleCat.{0} R
  b : Fin n → Module.Basis (Fin k) R M
  c : Module.Basis (Fin l) R N
  p : Fin n → Fin k
  j : Fin l
  x : Fin n → M
  r : R
variable {R : Type} [CommRing R]
noncomputable abbrev JBMultiSummandValueOf (z : JBMultiSummandOf R) : R :=
  MultilinearMap.fromDirectSumEquiv (R := R) (M' := R) (M := fun _ : Fin z.n => fun _ : Fin z.k => R)
    z.f (fun i => DirectSum.lof R _ (fun _ : Fin z.k => R) (z.p i) (z.x i))
noncomputable abbrev JBMultiChosenValueOf (z : JBMultiSummandOf R) : R := z.f z.p z.x
abbrev JBPiBasisSingleOf (z : JBMultiCoordinatesOf R) : Prop :=
  ∀ i : Fin z.n, Pi.basis (Ms := fun _ : Fin z.n => z.M) (ιs := fun _ => Fin z.k)
    z.b ⟨i,z.p i⟩ = Pi.single i (z.b i (z.p i))
abbrev JBMultiBasisEvalOf (z : JBMultiCoordinatesOf R) : Prop :=
  Basis.multilinearMap (M := fun _ : Fin z.n => z.M) (κ := fun _ => Fin z.k)
    z.b z.c (z.p,z.j) z.x = (∏ i, (z.b i).repr (z.x i) (z.p i)) • z.c z.j
abbrev JBMultiFreeEvalOf (z : JBMultiCoordinatesOf R) : Prop :=
  MultilinearMap.freeFinsuppEquiv (κ := fun _ : Fin z.n => Fin z.k)
    (Finsupp.single (z.p,z.j) z.r) (fun i => (z.b i).repr (z.x i)) =
    z.r • Finsupp.single z.j (∏ i, (z.b i).repr (z.x i) (z.p i))
end
section
open scoped TensorProduct
structure JBDualTupleOf (K : Type) [Field K] where
  n : ℕ
  x : Fin n → K
  y : Fin n → K
  B : LinearMap.BilinForm K (Fin n → K)
  h : B.Nondegenerate
structure JBDualScalarTestOf (K : Type) [Field K] where
  n : ℕ
  x : Fin n → K
  f : Module.Dual K (Fin n → K)
  A : Type
  [ring : CommRing A]
  [alg : Algebra K A]
  a : A
  g : Module.Dual A A
  j : (Fin n → K) →ₗ[K] (Fin n → A)
  h : IsBaseChange A j
attribute [local instance] JBDualScalarTestOf.ring JBDualScalarTestOf.alg
variable {K : Type} [Field K]
noncomputable abbrev JBTupleDualOf (z : JBDualTupleOf K) : K :=
  dotProductEquiv K (Fin z.n) z.x z.y
noncomputable abbrev JBTupleDotOf (z : JBDualTupleOf K) : K := dotProduct z.x z.y
abbrev JBTupleFormDualOf (z : JBDualTupleOf K) : Prop :=
  z.B.toDual z.h z.x z.y = z.B z.x z.y
abbrev JBTupleCoevaluationOf (z : JBDualTupleOf K) : Prop :=
  coevaluation K (Fin z.n → K) 1 =
    let b := Module.Basis.ofVectorSpace K (Fin z.n → K)
    ∑ i, b i ⊗ₜ[K] b.coord i
abbrev JBDualScalarExtendOf (z : JBDualScalarTestOf K) : Prop :=
  Module.Dual.baseChange z.A z.f (z.a ⊗ₜ[K] z.x) = z.f z.x • z.a
abbrev JBDualScalarTransportOf (z : JBDualScalarTestOf K) : Prop :=
  z.h.toDualBaseChange (z.a ⊗ₜ[K] z.f) (z.j z.x) = z.a * algebraMap K z.A (z.f z.x)
abbrev JBDualScalarTensorOf (z : JBDualScalarTestOf K) : Prop :=
  TensorProduct.AlgebraTensorModule.dualDistrib K z.A z.A (Fin z.n → K)
    (z.g ⊗ₜ[K] z.f) (z.a ⊗ₜ[K] z.x) = z.f z.x • z.g z.a
end
section
structure JBSmithLatticeOf where
  n : ℕ
  b : Module.Basis (Fin n) ℤ (Fin n → ℤ)
  S : Submodule ℤ (Fin n → ℤ)
  h : Module.finrank ℤ S = Module.finrank ℤ (Fin n → ℤ)
  x : (Fin n → ℤ) ⧸ S
structure JBSmithOrderOf where
  n : ℕ
  A : Type
  [ring : CommRing A]
  [dom : IsDomain A]
  b : Module.Basis (Fin n) ℤ A
  I : Ideal A
  h : I ≠ ⊥
  x : A ⧸ I
structure JBPrincipalPairOf (R : Type) [CommRing R] where
  I : Ideal R
  h : I.IsPrincipal
  J : Ideal R
attribute [local instance] JBSmithOrderOf.ring JBSmithOrderOf.dom
abbrev JBSmithLatticeReturnsOf (z : JBSmithLatticeOf) : Prop :=
  let e := Submodule.quotientEquivDirectSum ℤ z.b (N := z.S) z.h
  e.symm (e z.x) = z.x
abbrev JBSmithOrderReturnsOf (z : JBSmithOrderOf) : Prop :=
  let e := Ideal.quotientEquivDirectSum ℤ z.b (I := z.I) z.h
  e.symm (e z.x) = z.x
variable {R : Type} [CommRing R]
noncomputable abbrev JBPrincipalSelectedOf (z : JBPrincipalPairOf R) : Set R :=
  let _ := z.h
  Submodule.span R ({Submodule.IsPrincipal.generator z.I} : Set R)
abbrev JBPrincipalSetOf (z : JBPrincipalPairOf R) : Set R := z.I
abbrev JBPrincipalQuotientOf (z : JBPrincipalPairOf R) : Prop :=
  Submodule.comap z.I.subtype (z.I ⊓ z.J) ≤ LinearMap.ker (LinearMap.subToSupQuotient z.I z.J)
end
section
structure JBScalarStabilizerOf (K : Type) [Field K] where
  n : ℕ
  A : Matrix.SpecialLinearGroup (Fin n) K
  S : Submodule K (Fin n → K)
structure JBUnitaryColumnOf where
  n : ℕ
  A : Matrix.unitaryGroup (Fin n) ℂ
  v : Fin n → ℂ
  i : Fin n
structure JBIndependentDropOf (K : Type) [Field K] where
  V : ModuleCat.{0} K
  n : ℕ
  x : Fin (n + 1) → V
  h : LinearIndependent K x
structure JBAffineInclusionOf (K : Type) [Field K] where
  V : ModuleCat.{0} K
  S : AffineSubspace K V
  x : S
variable {K : Type} [Field K]
abbrev JBScalarStabilizesOf (z : JBScalarStabilizerOf K) : Prop :=
  z.A ∈ Matrix.SpecialLinearGroup.lineStab z.S
abbrev JBScalarDisplacementOf (z : JBScalarStabilizerOf K) : Prop :=
  ∀ x : Fin z.n → K, z.A • x - x ∈ z.S
noncomputable abbrev JBUnitaryColumnValueOf (z : JBUnitaryColumnOf) : ℂ :=
  (Matrix.UnitaryGroup.toLin' z.A z.v z.i)
noncomputable abbrev JBUnitaryRowValueOf (z : JBUnitaryColumnOf) : ℂ :=
  (Matrix.mulVec z.A.val z.v z.i)
abbrev JBIndependentHeadOf (z : JBIndependentDropOf K) : Prop :=
  (equiv_linearIndependent (K := K) (V := z.V) z.n ⟨z.x,z.h⟩).2.val = z.x 0
abbrev JBAffineUnchangedOf (z : JBAffineInclusionOf K) : Prop :=
  let _ : Nonempty z.S := ⟨z.x⟩
  z.S.subtype z.x = (z.x : z.V)
end
section
open scoped TensorProduct
structure JBSplitBasisOf (R : Type) [CommRing R] where
  K : ModuleCat.{0} R
  M : ModuleCat.{0} R
  P : ModuleCat.{0} R
  f : K →ₗ[R] M
  g : M →ₗ[R] P
  s : M →ₗ[R] K
  hs : s.comp f = LinearMap.id
  hfg : Function.Exact f g
  hg : Function.Surjective g
  I : Type
  J : Type
  L : Type
  v : Module.Basis I R M
  a : J → I
  b : L → I
  ha : Function.Injective a
  hsa : ∀ i, s (v (a i)) = 0
  hlib : LinearIndependent R (s ∘ v ∘ b)
  hab : Codisjoint (Set.range a) (Set.range b)
structure JBAdditiveBasisOf where
  n : ℕ
  b : Module.Basis (Fin n) ℝ (Fin n → ℝ)
  G : AddSubgroup (Fin n → ℝ)
  h : G = AddSubgroup.closure (Set.range b)
  x : G
  i : Fin n
structure JBDisjointProductOf (R : Type) [CommRing R] where
  A : Type
  [ring : Ring A]
  [alg : Algebra R A]
  S : Submodule R A
  T : Submodule R A
  h : S.LinearDisjoint T
  x : S
  y : T
attribute [local instance] JBDisjointProductOf.ring JBDisjointProductOf.alg
variable {R : Type} [CommRing R]
abbrev JBSplitBasisImageOf (z : JBSplitBasisOf R) : Prop :=
  ∀ i, Module.Basis.ofSplitExact z.hs z.hfg z.hg z.v z.ha z.hsa z.hlib z.hab i = z.g (z.v (z.a i))
noncomputable abbrev JBAdditiveBasisCoeffOf (z : JBAdditiveBasisOf) : ℝ :=
  ((z.b.addSubgroupOfClosure z.G z.h).repr z.x z.i : ℤ)
noncomputable abbrev JBAdditiveAmbientCoeffOf (z : JBAdditiveBasisOf) : ℝ :=
  z.b.repr z.x z.i
abbrev JBDisjointProductEvalOf (z : JBDisjointProductOf R) : Prop :=
  (z.h.mulMap (z.x ⊗ₜ[R] z.y) : z.A) = (z.x : z.A) * z.y
open LinearAlgebra.FreeProduct
structure JBFreeProductRelationOf (R : Type) [CommRing R] where
  n : ℕ
  A : Fin n → Type
  [ring : ∀ i, Ring (A i)]
  [alg : ∀ i, Algebra R (A i)]
  x : PowerAlgebra R A
  y : PowerAlgebra R A
abbrev JBFreePowerRelationOf (z : JBFreeProductRelationOf R) : Prop :=
  let _ := z.ring
  let _ := z.alg
  LinearAlgebra.FreeProduct.rel' R z.A z.x z.y
abbrev JBFreeTensorRelationOf (z : JBFreeProductRelationOf R) : Prop :=
  let _ := z.ring
  let _ := z.alg
  LinearAlgebra.FreeProduct.rel R z.A (TensorAlgebra.ofDirectSum z.x) (TensorAlgebra.ofDirectSum z.y)
end
/-- Finite module basis. -/
noncomputable abbrev FiniteModuleFrame (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] : Type 1 :=
  Σ I : Type, Fintype I × Module.Basis I R M
/-- Finite basis of the dual. -/
noncomputable abbrev FiniteDualFrame (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] : Type 1 :=
  Σ I : Type, Fintype I × Module.Basis I R (Module.Dual R M)
/-- Finite family of linear functionals. -/
noncomputable abbrev FiniteDualFamily (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] : Type 1 :=
  Σ I : Type, Fintype I × (I → Module.Dual R M)
/-- Module bilinear form. -/
noncomputable abbrev ModulePairingForm (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] : Type :=
  LinearMap.BilinForm R M
/-- Finite pairing matrix. -/
noncomputable abbrev FinitePairingMatrix (R : Type) [CommRing R] : Type 1 :=
  Σ I : Type, Fintype I × Matrix I I R
noncomputable abbrev CanonicalModuleDualBasis {M R : Type} [CommRing R] [AddCommGroup M] [Module R M] (x : FiniteModuleFrame R M) : FiniteDualFrame R M := letI := x.2.1; letI := Classical.typeDecidableEq x.1; ⟨x.1,x.2.1,Module.Basis.dualBasis x.2.2⟩
noncomputable abbrev ModuleFrameCoordinates {M R : Type} [CommRing R] [AddCommGroup M] [Module R M] (x : FiniteModuleFrame R M) : FiniteDualFamily R M := ⟨x.1,x.2.1,x.2.2.coord⟩
noncomputable abbrev ModuleFrameFunctionals {M R : Type} [CommRing R] [AddCommGroup M] [Module R M] (x : FiniteDualFrame R M) : FiniteDualFamily R M := ⟨x.1,x.2.1,⇑x.2.2⟩
noncomputable abbrev CanonicalModulePairingMatrix {M R : Type} [CommRing R] [AddCommGroup M] [Module R M] (y : ModulePairingForm R M) (x : FiniteModuleFrame R M) : FinitePairingMatrix R := letI := x.2.1; letI := Classical.typeDecidableEq x.1; ⟨x.1,x.2.1,LinearMap.BilinForm.toMatrix x.2.2 y⟩
noncomputable abbrev ModuleFramePairings {M R : Type} [CommRing R] [AddCommGroup M] [Module R M] (y : ModulePairingForm R M) (x : FiniteModuleFrame R M) : FinitePairingMatrix R := letI := x.2.1; letI := Classical.typeDecidableEq x.1; ⟨x.1,x.2.1,Matrix.of (fun i j => y (x.2.2 i) (x.2.2 j))⟩
/-- Bundled submodule. -/
noncomputable abbrev ProjectionSummand (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] : Type :=
  Submodule R M
/-- Submodule valued linear map. -/
noncomputable abbrev SubmoduleValuedMap (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] : Type :=
  Σ U : Submodule R M, M →ₗ[R] U
noncomputable abbrev LinearSummandComplement {M R : Type} [CommRing R] [AddCommGroup M] [Module R M] (U W : ProjectionSummand R M) : Prop := IsCompl U W
noncomputable abbrev ComplementaryProjectionOnto {M R : Type} [CommRing R] [AddCommGroup M] [Module R M] (U W : ProjectionSummand R M) : SubmoduleValuedMap R M := open Classical in ⟨U, if h : IsCompl U W then Submodule.projectionOnto U W h else 0⟩
noncomputable abbrev ComplementaryProjectionKernel {M R : Type} [CommRing R] [AddCommGroup M] [Module R M] (x : SubmoduleValuedMap R M) : ProjectionSummand R M := LinearMap.ker x.2
section
open CategoryTheory
/-- A filtered diagram of commutative groups. -/
structure AbelianGroupFilteredComparisonData where
  J : Type
  [j : SmallCategory J]
  [i : IsFiltered J]
  F : J ⥤ CommGrpCat.{0}
/-- Filtered diagram of commutative groups. -/
noncomputable abbrev AbelianGroupFilteredComparisonInput : Type 1 :=
  AbelianGroupFilteredComparisonData
/-- Underlying object of the commutative group colimit. -/
noncomputable abbrev AbelianGroupFilteredComparisonOutput : Type 1 :=
  GrpCat.{0}
noncomputable abbrev AbelianGroupFilteredComparisonVia (x : AbelianGroupFilteredComparisonInput) : AbelianGroupFilteredComparisonOutput := letI := x.j; letI := x.i; (forget₂ CommGrpCat.{0} GrpCat.{0}).obj (CommGrpCat.FilteredColimits.colimit.{0,0} x.F)
noncomputable abbrev AbelianGroupFilteredComparisonDirect (x : AbelianGroupFilteredComparisonInput) : AbelianGroupFilteredComparisonOutput := letI := x.j; letI := x.i; CommGrpCat.FilteredColimits.G.{0,0} x.F
/-- A filtered diagram of commutative additive groups. -/
structure AbelianAddGroupFilteredComparisonData where
  J : Type
  [j : SmallCategory J]
  [i : IsFiltered J]
  F : J ⥤ AddCommGrpCat.{0}
/-- Filtered diagram of commutative additive groups. -/
noncomputable abbrev AbelianAddGroupFilteredComparisonInput : Type 1 :=
  AbelianAddGroupFilteredComparisonData
/-- Underlying object of the commutative additive group colimit. -/
noncomputable abbrev AbelianAddGroupFilteredComparisonOutput : Type 1 :=
  AddGrpCat.{0}
noncomputable abbrev AbelianAddGroupFilteredComparisonVia (x : AbelianAddGroupFilteredComparisonInput) : AbelianAddGroupFilteredComparisonOutput := letI := x.j; letI := x.i; (forget₂ AddCommGrpCat.{0} AddGrpCat.{0}).obj (AddCommGrpCat.FilteredColimits.colimit.{0,0} x.F)
noncomputable abbrev AbelianAddGroupFilteredComparisonDirect (x : AbelianAddGroupFilteredComparisonInput) : AbelianAddGroupFilteredComparisonOutput := letI := x.j; letI := x.i; AddCommGrpCat.FilteredColimits.G.{0,0} x.F
end
section
open CategoryTheory
/-- A filtered diagram of commutative monoids. -/
structure AbelianMonoidFilteredComparisonData where
  J : Type
  [j : SmallCategory J]
  [i : IsFiltered J]
  F : J ⥤ CommMonCat.{0}
/-- Filtered diagram of commutative monoids. -/
noncomputable abbrev AbelianMonoidFilteredComparisonInput : Type 1 :=
  AbelianMonoidFilteredComparisonData
/-- Underlying object of the commutative monoid colimit. -/
noncomputable abbrev AbelianMonoidFilteredComparisonOutput : Type 1 :=
  MonCat.{0}
noncomputable abbrev AbelianMonoidFilteredComparisonVia (x : AbelianMonoidFilteredComparisonInput) : AbelianMonoidFilteredComparisonOutput := letI := x.j; letI := x.i; (forget₂ CommMonCat.{0} MonCat.{0}).obj (CommMonCat.FilteredColimits.colimit.{0,0} x.F)
noncomputable abbrev AbelianMonoidFilteredComparisonDirect (x : AbelianMonoidFilteredComparisonInput) : AbelianMonoidFilteredComparisonOutput := letI := x.j; letI := x.i; CommMonCat.FilteredColimits.M.{0,0} x.F
/-- A filtered diagram of commutative additive monoids. -/
structure AbelianAddMonoidFilteredComparisonData where
  J : Type
  [j : SmallCategory J]
  [i : IsFiltered J]
  F : J ⥤ AddCommMonCat.{0}
/-- Filtered diagram of commutative additive monoids. -/
noncomputable abbrev AbelianAddMonoidFilteredComparisonInput : Type 1 :=
  AbelianAddMonoidFilteredComparisonData
/-- Underlying object of the commutative additive monoid colimit. -/
noncomputable abbrev AbelianAddMonoidFilteredComparisonOutput : Type 1 :=
  AddMonCat.{0}
noncomputable abbrev AbelianAddMonoidFilteredComparisonVia (x : AbelianAddMonoidFilteredComparisonInput) : AbelianAddMonoidFilteredComparisonOutput := letI := x.j; letI := x.i; (forget₂ AddCommMonCat.{0} AddMonCat.{0}).obj (AddCommMonCat.FilteredColimits.colimit.{0,0} x.F)
noncomputable abbrev AbelianAddMonoidFilteredComparisonDirect (x : AbelianAddMonoidFilteredComparisonInput) : AbelianAddMonoidFilteredComparisonOutput := letI := x.j; letI := x.i; AddCommMonCat.FilteredColimits.M.{0,0} x.F
/-- A filtered diagram of commutative rings. -/
structure CommutativeRingFilteredComparisonData where
  J : Type
  [j : SmallCategory J]
  [i : IsFiltered J]
  F : J ⥤ CommRingCat.{0}
/-- Filtered diagram of commutative rings. -/
noncomputable abbrev CommutativeRingFilteredComparisonInput : Type 1 :=
  CommutativeRingFilteredComparisonData
/-- Underlying object of the commutative ring colimit. -/
noncomputable abbrev CommutativeRingFilteredComparisonOutput : Type 1 :=
  RingCat.{0}
noncomputable abbrev CommutativeRingFilteredComparisonVia (x : CommutativeRingFilteredComparisonInput) : CommutativeRingFilteredComparisonOutput := letI := x.j; letI := x.i; (forget₂ CommRingCat.{0} RingCat.{0}).obj (CommRingCat.FilteredColimits.colimit.{0,0} x.F)
noncomputable abbrev CommutativeRingFilteredComparisonDirect (x : CommutativeRingFilteredComparisonInput) : CommutativeRingFilteredComparisonOutput := letI := x.j; letI := x.i; CommRingCat.FilteredColimits.R.{0,0} x.F
end
section
open CategoryTheory
/-- A filtered diagram of monoids, a cocone and a marked index. -/
structure MulFilteredMonoidLegData where
  J : Type
  [j : SmallCategory J]
  [i : IsFiltered J]
  F : J ⥤ MonCat.{0}
  t : Limits.Cocone F
  v : J
/-- Marked cocone on a filtered diagram of multiplicative monoids. -/
noncomputable abbrev MulFilteredMonoidLegInput : Type 1 :=
  MulFilteredMonoidLegData
/-- Leg of the filtered multiplicative cocone. -/
noncomputable abbrev MulFilteredMonoidLegOutput : Type 1 :=
  Σ x : MulFilteredMonoidLegData, letI := x.j; letI := x.i; x.F.obj x.v ⟶ x.t.pt
noncomputable abbrev MulFilteredMonoidLegVia (x : MulFilteredMonoidLegInput) : MulFilteredMonoidLegOutput := letI := x.j; letI := x.i; ⟨x, (MonCat.FilteredColimits.colimitCocone.{0,0} x.F).ι.app x.v ≫ (MonCat.FilteredColimits.colimitCoconeIsColimit.{0,0} x.F).desc x.t⟩
noncomputable abbrev MulFilteredMonoidLegDirect (x : MulFilteredMonoidLegInput) : MulFilteredMonoidLegOutput := letI := x.j; letI := x.i; ⟨x,x.t.ι.app x.v⟩
/-- A filtered diagram of monoids, a cocone and a marked index. -/
structure AddFilteredMonoidLegData where
  J : Type
  [j : SmallCategory J]
  [i : IsFiltered J]
  F : J ⥤ AddMonCat.{0}
  t : Limits.Cocone F
  v : J
/-- Marked cocone on a filtered diagram of additive monoids. -/
noncomputable abbrev AddFilteredMonoidLegInput : Type 1 :=
  AddFilteredMonoidLegData
/-- Leg of the filtered additive cocone. -/
noncomputable abbrev AddFilteredMonoidLegOutput : Type 1 :=
  Σ x : AddFilteredMonoidLegData, letI := x.j; letI := x.i; x.F.obj x.v ⟶ x.t.pt
noncomputable abbrev AddFilteredMonoidLegVia (x : AddFilteredMonoidLegInput) : AddFilteredMonoidLegOutput := letI := x.j; letI := x.i; ⟨x, (AddMonCat.FilteredColimits.colimitCocone.{0,0} x.F).ι.app x.v ≫ (AddMonCat.FilteredColimits.colimitCoconeIsColimit.{0,0} x.F).desc x.t⟩
noncomputable abbrev AddFilteredMonoidLegDirect (x : AddFilteredMonoidLegInput) : AddFilteredMonoidLegOutput := letI := x.j; letI := x.i; ⟨x,x.t.ι.app x.v⟩
end
section
open CategoryTheory
/-- Two composable morphisms and a marked point. -/
structure AddMonCatHomCompositeData where
  X : AddMonCat.{0}
  Y : AddMonCat.{0}
  Z : AddMonCat.{0}
  f : X ⟶ Y
  g : Y ⟶ Z
  v : X.carrier
/-- Marked pair of composable additive monoid morphisms. -/
noncomputable abbrev AddMonCatHomCompositeInput : Type 1 :=
  AddMonCatHomCompositeData
/-- Value of a composite additive monoid morphism. -/
noncomputable abbrev AddMonCatHomCompositeOutput : Type 1 :=
  Σ x : AddMonCatHomCompositeData, x.Z.carrier
noncomputable abbrev AddMonCatHomCompositeVia (x : AddMonCatHomCompositeInput) : AddMonCatHomCompositeOutput := ⟨x,(AddMonCat.Hom.Simps.hom x.X x.Z (x.f ≫ x.g)) x.v⟩
noncomputable abbrev AddMonCatHomCompositeDirect (x : AddMonCatHomCompositeInput) : AddMonCatHomCompositeOutput := ⟨x,(AddMonCat.Hom.Simps.hom x.Y x.Z x.g) ((AddMonCat.Hom.Simps.hom x.X x.Y x.f) x.v)⟩
/-- Two composable morphisms and a marked point. -/
structure AddCommMonCatHomCompositeData where
  X : AddCommMonCat.{0}
  Y : AddCommMonCat.{0}
  Z : AddCommMonCat.{0}
  f : X ⟶ Y
  g : Y ⟶ Z
  v : X.carrier
/-- Marked pair of composable commutative additive monoid morphisms. -/
noncomputable abbrev AddCommMonCatHomCompositeInput : Type 1 :=
  AddCommMonCatHomCompositeData
/-- Value of a composite commutative additive monoid morphism. -/
noncomputable abbrev AddCommMonCatHomCompositeOutput : Type 1 :=
  Σ x : AddCommMonCatHomCompositeData, x.Z.carrier
noncomputable abbrev AddCommMonCatHomCompositeVia (x : AddCommMonCatHomCompositeInput) : AddCommMonCatHomCompositeOutput := ⟨x,(AddCommMonCat.Hom.Simps.hom x.X x.Z (x.f ≫ x.g)) x.v⟩
noncomputable abbrev AddCommMonCatHomCompositeDirect (x : AddCommMonCatHomCompositeInput) : AddCommMonCatHomCompositeOutput := ⟨x,(AddCommMonCat.Hom.Simps.hom x.Y x.Z x.g) ((AddCommMonCat.Hom.Simps.hom x.X x.Y x.f) x.v)⟩
/-- Two composable morphisms and a marked point. -/
structure CommMonCatHomCompositeData where
  X : CommMonCat.{0}
  Y : CommMonCat.{0}
  Z : CommMonCat.{0}
  f : X ⟶ Y
  g : Y ⟶ Z
  v : X.carrier
/-- Marked pair of composable commutative monoid morphisms. -/
noncomputable abbrev CommMonCatHomCompositeInput : Type 1 :=
  CommMonCatHomCompositeData
/-- Value of a composite commutative monoid morphism. -/
noncomputable abbrev CommMonCatHomCompositeOutput : Type 1 :=
  Σ x : CommMonCatHomCompositeData, x.Z.carrier
noncomputable abbrev CommMonCatHomCompositeVia (x : CommMonCatHomCompositeInput) : CommMonCatHomCompositeOutput := ⟨x,(CommMonCat.Hom.Simps.hom x.X x.Z (x.f ≫ x.g)) x.v⟩
noncomputable abbrev CommMonCatHomCompositeDirect (x : CommMonCatHomCompositeInput) : CommMonCatHomCompositeOutput := ⟨x,(CommMonCat.Hom.Simps.hom x.Y x.Z x.g) ((CommMonCat.Hom.Simps.hom x.X x.Y x.f) x.v)⟩
/-- Two composable morphisms and a marked point. -/
structure CommGrpCatHomCompositeData where
  X : CommGrpCat.{0}
  Y : CommGrpCat.{0}
  Z : CommGrpCat.{0}
  f : X ⟶ Y
  g : Y ⟶ Z
  v : X.carrier
/-- Marked pair of composable commutative group morphisms. -/
noncomputable abbrev CommGrpCatHomCompositeInput : Type 1 :=
  CommGrpCatHomCompositeData
/-- Value of a composite commutative group morphism. -/
noncomputable abbrev CommGrpCatHomCompositeOutput : Type 1 :=
  Σ x : CommGrpCatHomCompositeData, x.Z.carrier
noncomputable abbrev CommGrpCatHomCompositeVia (x : CommGrpCatHomCompositeInput) : CommGrpCatHomCompositeOutput := ⟨x,(CommGrpCat.Hom.Simps.hom x.X x.Z (x.f ≫ x.g)) x.v⟩
noncomputable abbrev CommGrpCatHomCompositeDirect (x : CommGrpCatHomCompositeInput) : CommGrpCatHomCompositeOutput := ⟨x,(CommGrpCat.Hom.Simps.hom x.Y x.Z x.g) ((CommGrpCat.Hom.Simps.hom x.X x.Y x.f) x.v)⟩
end
section
open CategoryTheory
/-- Two composable morphisms and a marked point. -/
structure MagmaCatHomCompositeData where
  X : MagmaCat.{0}
  Y : MagmaCat.{0}
  Z : MagmaCat.{0}
  f : X ⟶ Y
  g : Y ⟶ Z
  v : X.carrier
/-- Marked pair of composable magma morphisms. -/
noncomputable abbrev MagmaCatHomCompositeInput : Type 1 :=
  MagmaCatHomCompositeData
/-- Value of a composite magma morphism. -/
noncomputable abbrev MagmaCatHomCompositeOutput : Type 1 :=
  Σ x : MagmaCatHomCompositeData, x.Z.carrier
noncomputable abbrev MagmaCatHomCompositeVia (x : MagmaCatHomCompositeInput) : MagmaCatHomCompositeOutput := ⟨x,(MagmaCat.Hom.Simps.hom x.X x.Z (x.f ≫ x.g)) x.v⟩
noncomputable abbrev MagmaCatHomCompositeDirect (x : MagmaCatHomCompositeInput) : MagmaCatHomCompositeOutput := ⟨x,(MagmaCat.Hom.Simps.hom x.Y x.Z x.g) ((MagmaCat.Hom.Simps.hom x.X x.Y x.f) x.v)⟩
/-- Two composable morphisms and a marked point. -/
structure SemigrpHomCompositeData where
  X : Semigrp.{0}
  Y : Semigrp.{0}
  Z : Semigrp.{0}
  f : X ⟶ Y
  g : Y ⟶ Z
  v : X.carrier
/-- Marked pair of composable semigroup morphisms. -/
noncomputable abbrev SemigrpHomCompositeInput : Type 1 :=
  SemigrpHomCompositeData
/-- Value of a composite semigroup morphism. -/
noncomputable abbrev SemigrpHomCompositeOutput : Type 1 :=
  Σ x : SemigrpHomCompositeData, x.Z.carrier
noncomputable abbrev SemigrpHomCompositeVia (x : SemigrpHomCompositeInput) : SemigrpHomCompositeOutput := ⟨x,(Semigrp.Hom.Simps.hom x.X x.Z (x.f ≫ x.g)) x.v⟩
noncomputable abbrev SemigrpHomCompositeDirect (x : SemigrpHomCompositeInput) : SemigrpHomCompositeOutput := ⟨x,(Semigrp.Hom.Simps.hom x.Y x.Z x.g) ((Semigrp.Hom.Simps.hom x.X x.Y x.f) x.v)⟩
/-- Two composable morphisms and a marked point. -/
structure SemiRingCatHomCompositeData where
  X : SemiRingCat.{0}
  Y : SemiRingCat.{0}
  Z : SemiRingCat.{0}
  f : X ⟶ Y
  g : Y ⟶ Z
  v : X.carrier
/-- Marked pair of composable semiring morphisms. -/
noncomputable abbrev SemiRingCatHomCompositeInput : Type 1 :=
  SemiRingCatHomCompositeData
/-- Value of a composite semiring morphism. -/
noncomputable abbrev SemiRingCatHomCompositeOutput : Type 1 :=
  Σ x : SemiRingCatHomCompositeData, x.Z.carrier
noncomputable abbrev SemiRingCatHomCompositeVia (x : SemiRingCatHomCompositeInput) : SemiRingCatHomCompositeOutput := ⟨x,(SemiRingCat.Hom.Simps.hom x.X x.Z (x.f ≫ x.g)) x.v⟩
noncomputable abbrev SemiRingCatHomCompositeDirect (x : SemiRingCatHomCompositeInput) : SemiRingCatHomCompositeOutput := ⟨x,(SemiRingCat.Hom.Simps.hom x.Y x.Z x.g) ((SemiRingCat.Hom.Simps.hom x.X x.Y x.f) x.v)⟩
/-- Two composable morphisms and a marked point. -/
structure CommSemiRingCatHomCompositeData where
  X : CommSemiRingCat.{0}
  Y : CommSemiRingCat.{0}
  Z : CommSemiRingCat.{0}
  f : X ⟶ Y
  g : Y ⟶ Z
  v : X.carrier
/-- Marked pair of composable commutative semiring morphisms. -/
noncomputable abbrev CommSemiRingCatHomCompositeInput : Type 1 :=
  CommSemiRingCatHomCompositeData
/-- Value of a composite commutative semiring morphism. -/
noncomputable abbrev CommSemiRingCatHomCompositeOutput : Type 1 :=
  Σ x : CommSemiRingCatHomCompositeData, x.Z.carrier
noncomputable abbrev CommSemiRingCatHomCompositeVia (x : CommSemiRingCatHomCompositeInput) : CommSemiRingCatHomCompositeOutput := ⟨x,(CommSemiRingCat.Hom.Simps.hom x.X x.Z (x.f ≫ x.g)) x.v⟩
noncomputable abbrev CommSemiRingCatHomCompositeDirect (x : CommSemiRingCatHomCompositeInput) : CommSemiRingCatHomCompositeOutput := ⟨x,(CommSemiRingCat.Hom.Simps.hom x.Y x.Z x.g) ((CommSemiRingCat.Hom.Simps.hom x.X x.Y x.f) x.v)⟩
end
section
open CategoryTheory
/-- Two composable morphisms and a marked point. -/
structure AlgCatHomCompositeData where
  R : Type
  [r : CommRing R]
  X : AlgCat.{0} R
  Y : AlgCat.{0} R
  Z : AlgCat.{0} R
  f : X ⟶ Y
  g : Y ⟶ Z
  v : X.carrier
/-- Marked pair of composable algebra morphisms. -/
noncomputable abbrev AlgCatHomCompositeInput : Type 1 :=
  AlgCatHomCompositeData
/-- Value of a composite algebra morphism. -/
noncomputable abbrev AlgCatHomCompositeOutput : Type 1 :=
  Σ x : AlgCatHomCompositeData, letI := x.r; x.Z.carrier
noncomputable abbrev AlgCatHomCompositeVia (x : AlgCatHomCompositeInput) : AlgCatHomCompositeOutput := letI := x.r; ⟨x,(AlgCat.Hom.Simps.hom x.X x.Z (x.f ≫ x.g)) x.v⟩
noncomputable abbrev AlgCatHomCompositeDirect (x : AlgCatHomCompositeInput) : AlgCatHomCompositeOutput := letI := x.r; ⟨x,(AlgCat.Hom.Simps.hom x.Y x.Z x.g) ((AlgCat.Hom.Simps.hom x.X x.Y x.f) x.v)⟩
/-- Two composable morphisms and a marked point. -/
structure CommAlgCatHomCompositeData where
  R : Type
  [r : CommRing R]
  X : CommAlgCat.{0} R
  Y : CommAlgCat.{0} R
  Z : CommAlgCat.{0} R
  f : X ⟶ Y
  g : Y ⟶ Z
  v : X.carrier
/-- Marked pair of composable commutative algebra morphisms. -/
noncomputable abbrev CommAlgCatHomCompositeInput : Type 1 :=
  CommAlgCatHomCompositeData
/-- Value of a composite commutative algebra morphism. -/
noncomputable abbrev CommAlgCatHomCompositeOutput : Type 1 :=
  Σ x : CommAlgCatHomCompositeData, letI := x.r; x.Z.carrier
noncomputable abbrev CommAlgCatHomCompositeVia (x : CommAlgCatHomCompositeInput) : CommAlgCatHomCompositeOutput := letI := x.r; ⟨x,(CommAlgCat.Hom.Simps.hom x.X x.Z (x.f ≫ x.g)) x.v⟩
noncomputable abbrev CommAlgCatHomCompositeDirect (x : CommAlgCatHomCompositeInput) : CommAlgCatHomCompositeOutput := letI := x.r; ⟨x,(CommAlgCat.Hom.Simps.hom x.Y x.Z x.g) ((CommAlgCat.Hom.Simps.hom x.X x.Y x.f) x.v)⟩
/-- Two composable morphisms and a marked point. -/
structure CommBialgCatHomCompositeData where
  R : Type
  [r : CommRing R]
  X : CommBialgCat.{0} R
  Y : CommBialgCat.{0} R
  Z : CommBialgCat.{0} R
  f : X ⟶ Y
  g : Y ⟶ Z
  v : X.carrier
/-- Marked pair of composable commutative bialgebra morphisms. -/
noncomputable abbrev CommBialgCatHomCompositeInput : Type 1 :=
  CommBialgCatHomCompositeData
/-- Value of a composite commutative bialgebra morphism. -/
noncomputable abbrev CommBialgCatHomCompositeOutput : Type 1 :=
  Σ x : CommBialgCatHomCompositeData, letI := x.r; x.Z.carrier
noncomputable abbrev CommBialgCatHomCompositeVia (x : CommBialgCatHomCompositeInput) : CommBialgCatHomCompositeOutput := letI := x.r; ⟨x,(CommBialgCat.Hom.Simps.hom x.X x.Z (x.f ≫ x.g)) x.v⟩
noncomputable abbrev CommBialgCatHomCompositeDirect (x : CommBialgCatHomCompositeInput) : CommBialgCatHomCompositeOutput := letI := x.r; ⟨x,(CommBialgCat.Hom.Simps.hom x.Y x.Z x.g) ((CommBialgCat.Hom.Simps.hom x.X x.Y x.f) x.v)⟩
end
section
open CategoryTheory
/-- Two composable morphisms and a marked point. -/
structure SemimoduleCatHomCompositeData where
  R : Type
  [r : Semiring R]
  X : SemimoduleCat.{0} R
  Y : SemimoduleCat.{0} R
  Z : SemimoduleCat.{0} R
  f : X ⟶ Y
  g : Y ⟶ Z
  v : X.carrier
/-- Marked pair of composable semimodule morphisms. -/
noncomputable abbrev SemimoduleCatHomCompositeInput : Type 1 :=
  SemimoduleCatHomCompositeData
/-- Value of a composite semimodule morphism. -/
noncomputable abbrev SemimoduleCatHomCompositeOutput : Type 1 :=
  Σ x : SemimoduleCatHomCompositeData, letI := x.r; x.Z.carrier
noncomputable abbrev SemimoduleCatHomCompositeVia (x : SemimoduleCatHomCompositeInput) : SemimoduleCatHomCompositeOutput := letI := x.r; ⟨x,(SemimoduleCat.Hom.Simps.hom x.X x.Z (x.f ≫ x.g)) x.v⟩
noncomputable abbrev SemimoduleCatHomCompositeDirect (x : SemimoduleCatHomCompositeInput) : SemimoduleCatHomCompositeOutput := letI := x.r; ⟨x,(SemimoduleCat.Hom.Simps.hom x.Y x.Z x.g) ((SemimoduleCat.Hom.Simps.hom x.X x.Y x.f) x.v)⟩
/-- Two composable morphisms and a marked point. -/
structure TopModuleCatHomCompositeData where
  R : Type
  [r : Ring R]
  [t : TopologicalSpace R]
  X : TopModuleCat.{0} R
  Y : TopModuleCat.{0} R
  Z : TopModuleCat.{0} R
  f : X ⟶ Y
  g : Y ⟶ Z
  v : X.carrier
/-- Marked pair of composable topological module morphisms. -/
noncomputable abbrev TopModuleCatHomCompositeInput : Type 1 :=
  TopModuleCatHomCompositeData
/-- Value of a composite topological module morphism. -/
noncomputable abbrev TopModuleCatHomCompositeOutput : Type 1 :=
  Σ x : TopModuleCatHomCompositeData, letI := x.r; letI := x.t; x.Z.carrier
noncomputable abbrev TopModuleCatHomCompositeVia (x : TopModuleCatHomCompositeInput) : TopModuleCatHomCompositeOutput := letI := x.r; letI := x.t; ⟨x,(TopModuleCat.Hom.Simps.hom x.R x.X x.Z (x.f ≫ x.g)) x.v⟩
noncomputable abbrev TopModuleCatHomCompositeDirect (x : TopModuleCatHomCompositeInput) : TopModuleCatHomCompositeOutput := letI := x.r; letI := x.t; ⟨x,(TopModuleCat.Hom.Simps.hom x.R x.Y x.Z x.g) ((TopModuleCat.Hom.Simps.hom x.R x.X x.Y x.f) x.v)⟩
end
section JBKahlerDifferentialFactorizationsModels
open CategoryTheory CategoryTheory.Limits
/-- a morphism of commutative rings and two elements of the target -/
abbrev JBKahlerUniversalInput : Type _ := Σ A : CommRingCat.{0}, Σ B : CommRingCat.{0}, Σ _ : A ⟶ B, B × B
noncomputable abbrev JBKahlerUniversalInputProperty (x : JBKahlerUniversalInput) : Prop := by
  rcases x with ⟨A,B,f,x,y⟩
  exact let d := (CommRingCat.KaehlerDifferential.D f).d; d (x+y) = d x + d y
/-- a ring morphism, a derivation into a module over its target and an input -/
abbrev JBKahlerDescInput : Type _ := Σ A : CommRingCat.{0}, Σ B : CommRingCat.{0}, Σ f : A ⟶ B, Σ M : ModuleCat.{0} B, M.Derivation f × B
noncomputable abbrev JBKahlerDescInputProperty (x : JBKahlerDescInput) : Prop := by
  rcases x with ⟨A,B,f,M,D,x⟩
  exact D.desc (CommRingCat.KaehlerDifferential.d x) = D.d x
end JBKahlerDifferentialFactorizationsModels
section JBModuleImageFactorizationsModels
open CategoryTheory CategoryTheory.Limits
/-- a linear map with a factorization through a monomorphism -/
abbrev JBModuleImageFactor : Type _ := Σ R : Type, Σ r : Ring R, letI := r; Σ M : ModuleCat.{0} R, Σ N : ModuleCat.{0} R, Σ f : M ⟶ N, MonoFactorisation f
noncomputable abbrev JBModuleImageFactorProperty (x : JBModuleImageFactor) : Prop := by
  rcases x with ⟨R,r,M,N,f,t⟩
  exact ModuleCat.image.lift t ≫ t.m = ModuleCat.image.ι f
/-- a left exact functor into abelian groups on a small preadditive category with finite biproducts -/
abbrev JBLeftExactUnitExplicit : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Preadditive C, letI := a; PLift (HasFiniteBiproducts C) × (C ⥤ₗ AddCommGrpCat.{0})
noncomputable abbrev JBLeftExactUnitExplicitProperty (x : JBLeftExactUnitExplicit) : Prop := by
  rcases x with ⟨C,c,a,⟨b⟩,F⟩
  exact let e := (AddCommGrpCat.leftExactFunctorForgetEquivalence.unitIso (C := C)).app F; e.hom ≫ e.inv = 𝟙 _
end JBModuleImageFactorizationsModels
section JBHomotopyCompositionLawsModels
open CategoryTheory CategoryTheory.Limits
/-- a homotopy of cochain maps and a chosen degree -/
abbrev JBHomotopyComposition : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Preadditive C, letI := a; Σ K : CochainComplex C ℤ, Σ L : CochainComplex C ℤ, Σ f : K ⟶ L, Σ g : K ⟶ L, Homotopy f g × ℤ
noncomputable abbrev JBHomotopyCompositionProperty (x : JBHomotopyComposition) : Prop := by
  rcases x with ⟨C,c,a,K,L,f,g,h,i⟩
  exact (Homotopy.comp h (Homotopy.refl (𝟙 L))).hom i i = 0
/-- a homotopy of cochain maps and two degrees -/
abbrev JBHomotopyOpposite : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Preadditive C, letI := a; Σ K : CochainComplex C ℤ, Σ L : CochainComplex C ℤ, Σ f : K ⟶ L, Σ g : K ⟶ L, Homotopy f g × ℤ × ℤ
noncomputable abbrev JBHomotopyOppositeProperty (x : JBHomotopyOpposite) : Prop := by
  rcases x with ⟨C,c,a,K,L,f,g,h,i,j⟩
  exact h.op.hom i j = (h.hom j i).op
/-- a pair of composable cochain maps and a degree -/
abbrev JBHomologicalCompose : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Preadditive C, letI := a; Σ K : CochainComplex C ℤ, Σ L : CochainComplex C ℤ, (K ⟶ L) × (L ⟶ K) × ℤ
noncomputable abbrev JBHomologicalComposeProperty (x : JBHomologicalCompose) : Prop := by
  rcases x with ⟨C,c,a,K,L,f,g,i⟩
  exact (HomologicalComplex.comp K L K f g).f i = f.f i ≫ g.f i
end JBHomotopyCompositionLawsModels
section JBDerivedInclusionIdentitiesModels
open CategoryTheory CategoryTheory.Limits
/-- an object of the bounded above derived category -/
abbrev JBMinusInclusionIdentity : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Abelian C, letI := a; Σ d : HasDerivedCategory.{0} C, letI := d; DerivedCategory.Minus C
noncomputable abbrev JBMinusInclusionIdentityProperty (x : JBMinusInclusionIdentity) : Prop := by
  rcases x with ⟨C,c,a,d,X⟩
  exact let f := DerivedCategory.Minus.ι (C := C); f.map (𝟙 X) = 𝟙 (f.obj X)
/-- an object of the bounded derived category -/
abbrev JBBoundedInclusionIdentity : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Abelian C, letI := a; Σ d : HasDerivedCategory.{0} C, letI := d; DerivedCategory.Bounded C
noncomputable abbrev JBBoundedInclusionIdentityProperty (x : JBBoundedInclusionIdentity) : Prop := by
  rcases x with ⟨C,c,a,d,X⟩
  exact let f := DerivedCategory.Bounded.ι (C := C); f.map (𝟙 X) = 𝟙 (f.obj X)
/-- a bounded below derived object and a cohomological degree -/
abbrev JBDerivedPlusLowerTest : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Abelian C, letI := a; Σ d : HasDerivedCategory.{0} C, letI := d; DerivedCategory.Plus C × ℤ
noncomputable abbrev JBDerivedPlusLowerTestProperty (x : JBDerivedPlusLowerTest) : Prop := by
  rcases x with ⟨C,c,a,d,X,n⟩
  exact (DerivedCategory.Plus.ι.obj X).IsGE n ↔ DerivedCategory.Plus.TStructure.t.IsGE X n
end JBDerivedInclusionIdentitiesModels
section JBSheafScalarRestrictionIdentitiesModels
open CategoryTheory CategoryTheory.Limits
/-- a map of sheaves of rings and a module over the target -/
abbrev JBSheafScalarRestrictionMap : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ J : GrothendieckTopology C, Σ R : Sheaf J RingCat.{0}, Σ S : Sheaf J RingCat.{0}, (R ⟶ S) × SheafOfModules.{0} S
noncomputable abbrev JBSheafScalarRestrictionMapProperty (x : JBSheafScalarRestrictionMap) : Prop := by
  rcases x with ⟨C,c,J,R,S,f,M⟩
  exact let F := SheafOfModules.restrictScalars.{0} f; F.map (𝟙 M) = 𝟙 (F.obj M)
/-- a submodule of a sheaf of modules -/
abbrev JBSheafSubmoduleInclusionTest : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ J : GrothendieckTopology C, Σ R : Sheaf J RingCat.{0}, Σ M : SheafOfModules.{0} R, M.Submodule
noncomputable abbrev JBSheafSubmoduleInclusionTestProperty (x : JBSheafSubmoduleInclusionTest) : Prop := by
  rcases x with ⟨C,c,J,R,M,N⟩
  exact Mono (SheafOfModules.Submodule.ι N)
end JBSheafScalarRestrictionIdentitiesModels
section JBQuasicoherentCoverPushforwardsModels
open CategoryTheory CategoryTheory.Limits
/-- a continuous and cocontinuous endofunctor on a small site with sheafification and local bijectivity criteria on slices, continuous slice functors, a map of ring sheaves with a unit comparison and colimit preservation on slices, and a module with local presentations -/
abbrev JBQuasicoherentPushforwardCover : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ J : GrothendieckTopology C, Σ R : Sheaf J RingCat.{0}, Σ S : Sheaf J RingCat.{0}, Σ F : C ⥤ C, Σ u : PLift (CategoryTheory.Functor.IsContinuous F J J), letI := u.down; Σ w : PLift (F.IsCocontinuous J J), letI := w.down; Σ a : PLift (∀ X : C, (J.over X).WEqualsLocallyBijective AddCommGrpCat.{0}), letI := a.down; Σ b : PLift (∀ X : C, HasSheafify (J.over X) AddCommGrpCat.{0}), letI := b.down; Σ e : PLift (∀ X : C, (Over.post (X := X) F).IsContinuous (J.over X) (J.over _)), letI := e.down; Σ φ : (S ⟶ (F.sheafPushforwardContinuous RingCat J J).obj R), Σ _ : (SheafOfModules.pushforward φ).obj (SheafOfModules.unit R) ≅ SheafOfModules.unit S, Σ _ : PLift (∀ (X Y : C) (g : F.obj X ⟶ Y), PreservesColimitsOfSize.{0,0} <| SheafOfModules.pushforward.{0} (R := R.over Y) (F := Over.post (X := X) F ⋙ Over.map g) (((Over.forget X).sheafPushforwardContinuous RingCat.{0} (J.over X) J).map φ)), Σ M : SheafOfModules.{0} R, SheafOfModules.QuasicoherentData.{0} M
noncomputable abbrev JBQuasicoherentPushforwardCoverProperty (x : JBQuasicoherentPushforwardCover) : Prop := by
  rcases x with ⟨C,c,J,R,S,F,⟨u⟩,⟨w⟩,⟨a⟩,⟨b⟩,⟨e⟩,φ,η,⟨h⟩,M,P⟩
  exact J.CoversTop (SheafOfModules.QuasicoherentData.pushforward F φ η h P).X
end JBQuasicoherentCoverPushforwardsModels
section
open CategoryTheory
/-- A point on a plane curve and a polynomial to evaluate there. -/
structure PlaneEvaluationData where
  R : Type
  [r : CommRing R]
  x : R
  y : R
  p : Polynomial (Polynomial R)
  h : Polynomial.evalEval x y p = 0
  q : Polynomial (Polynomial R)
/-- Bivariate polynomial at a point on a plane curve. -/
noncomputable abbrev PlaneEvaluationInput : Type 1 :=
  PlaneEvaluationData
/-- Value at the marked plane point. -/
noncomputable abbrev PlaneEvaluationOutput : Type 1 :=
  Σ x : PlaneEvaluationData, x.R
noncomputable abbrev PlaneEvaluationVia (x : PlaneEvaluationInput) : PlaneEvaluationOutput := letI := x.r; ⟨x,AdjoinRoot.evalEval x.h (AdjoinRoot.mk x.p x.q)⟩
noncomputable abbrev PlaneEvaluationDirect (x : PlaneEvaluationInput) : PlaneEvaluationOutput := letI := x.r; ⟨x,Polynomial.evalEval x.x x.y x.q⟩
end
section
open CategoryTheory
/-- A derivation with a polynomial and an evaluation point. -/
structure EvaluatedDerivationData where
  R : Type
  A : Type
  M : Type
  [r : CommSemiring R]
  [a : CommSemiring A]
  [u : Algebra R A]
  [m : AddCommMonoid M]
  [s : Module A M]
  [t : Module R M]
  [i : IsScalarTower R A M]
  d : Derivation R A M
  x : A
  p : Polynomial R
/-- Polynomial evaluation under a derivation. -/
noncomputable abbrev EvaluatedDerivationInput : Type 1 :=
  EvaluatedDerivationData
/-- Value in the evaluation module. -/
noncomputable abbrev EvaluatedDerivationOutput : Type 1 :=
  Σ x : EvaluatedDerivationData, letI := x.r; letI := x.a; letI := x.u; letI := x.m; letI := x.s; letI := x.t; letI := x.i; Module.AEval x.R x.M x.x
noncomputable abbrev EvaluatedDerivationVia (x : EvaluatedDerivationInput) : EvaluatedDerivationOutput := letI := x.r; letI := x.a; letI := x.u; letI := x.m; letI := x.s; letI := x.t; letI := x.i; ⟨x,(Derivation.compAEval x.d x.x) x.p⟩
noncomputable abbrev EvaluatedDerivationProduct (x : EvaluatedDerivationInput) : EvaluatedDerivationOutput := letI := x.r; letI := x.a; letI := x.u; letI := x.m; letI := x.s; letI := x.t; letI := x.i; ⟨x,Polynomial.derivative x.p • Module.AEval.of x.R x.M x.x (x.d x.x)⟩
end
section
open CategoryTheory
/-- A unit of an algebra and two laurent polynomials. -/
structure LaurentLinearPoint where
  R : Type
  A : Type
  [r : CommSemiring R]
  [a : Semiring A]
  [l : Algebra R A]
  v : Aˣ
  p : LaurentPolynomial R
  q : LaurentPolynomial R
/-- Pair of laurent polynomials at a unit. -/
noncomputable abbrev LaurentLinearInput : Type 1 :=
  LaurentLinearPoint
/-- Laurent value in the target algebra. -/
noncomputable abbrev LaurentLinearOutput : Type 1 :=
  Σ x : LaurentLinearPoint, x.A
noncomputable abbrev LaurentLinearVia (x : LaurentLinearInput) : LaurentLinearOutput := letI := x.r; letI := x.a; letI := x.l; ⟨x,(LaurentPolynomial.leval x.R x.v) (x.p + x.q)⟩
noncomputable abbrev LaurentLinearDirect (x : LaurentLinearInput) : LaurentLinearOutput := letI := x.r; letI := x.a; letI := x.l; ⟨x,(LaurentPolynomial.leval x.R x.v) x.p + (LaurentPolynomial.leval x.R x.v) x.q⟩
end
section
open CategoryTheory
/-- A natural number, an integer and a scalar acting in a quotient. -/
structure QuotientScalarData where
  R : Type
  A : Type
  [r : CommSemiring R]
  [a : Ring A]
  [m : Algebra R A]
  u : A → A → Prop
  n : ℕ
  z : ℤ
  c : R
/-- Scaled integer sum in a ring quotient. -/
noncomputable abbrev QuotientScalarInput : Type 1 :=
  QuotientScalarData
/-- Value of the quotient scalar action. -/
noncomputable abbrev QuotientScalarOutput : Type 1 :=
  Σ x : QuotientScalarData, letI := x.a; RingQuot x.u
noncomputable abbrev QuotientScalarVia (x : QuotientScalarInput) : QuotientScalarOutput := letI := x.r; letI := x.a; letI := x.m; ⟨x,RingQuot.smul x.u x.c (RingQuot.natCast x.u x.n + RingQuot.intCast x.u x.z)⟩
noncomputable abbrev QuotientScalarDirect (x : QuotientScalarInput) : QuotientScalarOutput := letI := x.r; letI := x.a; letI := x.m; ⟨x,RingQuot.mkAlgHom x.R x.u (x.c • ((x.n : x.A) + (x.z : x.A)))⟩
end
section
open CategoryTheory
/-- A noncommutative expression in the free algebra and a scalar. -/
structure FreeScalarAssignmentData where
  R : Type
  X : Type
  [r : CommSemiring R]
  t : FreeAlgebra.Pre R X
  u : FreeAlgebra.Pre R X
  f : X → R
/-- Scalar assignment to a free algebra expression. -/
noncomputable abbrev FreeExpressionInput : Type 1 :=
  FreeScalarAssignmentData
/-- Value of the free algebra expression. -/
noncomputable abbrev FreeExpressionOutput : Type 1 :=
  Σ x : FreeScalarAssignmentData, x.R
noncomputable abbrev FreeExpressionRecursive (x : FreeExpressionInput) : FreeExpressionOutput := letI := x.r; ⟨x,FreeAlgebra.liftFun x.R x.X x.f (.mul x.t x.u)⟩
noncomputable abbrev FreeExpressionQuotient (x : FreeExpressionInput) : FreeExpressionOutput := letI := x.r; ⟨x,FreeAlgebra.liftFun x.R x.X x.f x.t * FreeAlgebra.liftFun x.R x.X x.f x.u⟩
end
section
open CategoryTheory
/-- A scalar considered in the algebra of words. -/
structure WordScalarData where
  R : Type
  X : Type
  [r : CommSemiring R]
  c : R
/-- Scalar in a free monoid algebra. -/
noncomputable abbrev WordScalarInput : Type 1 :=
  WordScalarData
/-- Coefficient on the empty word. -/
noncomputable abbrev WordScalarOutput : Type 1 :=
  Σ x : WordScalarData, x.R
noncomputable abbrev WordScalarVia (x : WordScalarInput) : WordScalarOutput := letI := x.r; ⟨x,FreeAlgebra.algebraMapInv ((FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := x.R) (X := x.X)).symm (algebraMap x.R (MonoidAlgebra x.R (FreeMonoid x.X)) x.c))⟩
noncomputable abbrev WordScalarOriginal (x : WordScalarInput) : WordScalarOutput := ⟨x,x.c⟩
end
section
open CategoryTheory
/-- A word and values of its letters in a target structure. -/
structure MulRecursiveMagmaData where
  X : Type
  A : Type
  [m : Mul A]
  f : X → A
  v : FreeMagma X
/-- Word evaluation in a free multiplicative magma. -/
noncomputable abbrev MulRecursiveMagmaInput : Type 1 :=
  MulRecursiveMagmaData
/-- Value of a free multiplicative magma word. -/
noncomputable abbrev MulRecursiveMagmaOutput : Type 1 :=
  Σ x : MulRecursiveMagmaData, x.A
noncomputable abbrev MulRecursiveMagmaMul (x : MulRecursiveMagmaInput) : MulRecursiveMagmaOutput := letI := x.m; ⟨x,FreeMagma.recOnMul (C := fun _ => x.A) x.v x.f (fun _ _ a b => a * b)⟩
noncomputable abbrev MulRecursiveMagmaPure (x : MulRecursiveMagmaInput) : MulRecursiveMagmaOutput := letI := x.m; ⟨x,FreeMagma.recOnPure (C := fun _ => x.A) x.v x.f (fun _ _ a b => a * b)⟩
noncomputable abbrev MulRecursiveMagmaLift (x : MulRecursiveMagmaInput) : MulRecursiveMagmaOutput := letI := x.m; ⟨x,FreeMagma.liftAux x.f x.v⟩
noncomputable abbrev MulRecursiveMagmaHom (x : MulRecursiveMagmaInput) : MulRecursiveMagmaOutput := letI := x.m; ⟨x,FreeMagma.lift x.f x.v⟩
/-- A word and values of its letters in a target structure. -/
structure AddRecursiveMagmaData where
  X : Type
  A : Type
  [m : Add A]
  f : X → A
  v : FreeAddMagma X
/-- Word evaluation in a free additive magma. -/
noncomputable abbrev AddRecursiveMagmaInput : Type 1 :=
  AddRecursiveMagmaData
/-- Value of a free additive magma word. -/
noncomputable abbrev AddRecursiveMagmaOutput : Type 1 :=
  Σ x : AddRecursiveMagmaData, x.A
noncomputable abbrev AddRecursiveMagmaAdd (x : AddRecursiveMagmaInput) : AddRecursiveMagmaOutput := letI := x.m; ⟨x,FreeAddMagma.recOnAdd (C := fun _ => x.A) x.v x.f (fun _ _ a b => a + b)⟩
noncomputable abbrev AddRecursiveMagmaPure (x : AddRecursiveMagmaInput) : AddRecursiveMagmaOutput := letI := x.m; ⟨x,FreeAddMagma.recOnPure (C := fun _ => x.A) x.v x.f (fun _ _ a b => a + b)⟩
noncomputable abbrev AddRecursiveMagmaLift (x : AddRecursiveMagmaInput) : AddRecursiveMagmaOutput := letI := x.m; ⟨x,FreeAddMagma.liftAux x.f x.v⟩
noncomputable abbrev AddRecursiveMagmaHom (x : AddRecursiveMagmaInput) : AddRecursiveMagmaOutput := letI := x.m; ⟨x,FreeAddMagma.lift x.f x.v⟩
end
section
open CategoryTheory
/-- A word and values of its letters in a target structure. -/
structure MulRecursiveSemigroupData where
  X : Type
  A : Type
  [m : Semigroup A]
  f : X → A
  v : FreeSemigroup X
/-- Word evaluation in a free multiplicative semigroup. -/
noncomputable abbrev MulRecursiveSemigroupInput : Type 1 :=
  MulRecursiveSemigroupData
/-- Value of a free multiplicative semigroup word. -/
noncomputable abbrev MulRecursiveSemigroupOutput : Type 1 :=
  Σ x : MulRecursiveSemigroupData, x.A
noncomputable abbrev MulRecursiveSemigroupMul (x : MulRecursiveSemigroupInput) : MulRecursiveSemigroupOutput := letI := x.m; ⟨x,FreeSemigroup.recOnMul (C := fun _ => x.A) x.v x.f (fun _ _ a b => a * b)⟩
noncomputable abbrev MulRecursiveSemigroupPure (x : MulRecursiveSemigroupInput) : MulRecursiveSemigroupOutput := letI := x.m; ⟨x,FreeSemigroup.recOnPure (C := fun _ => x.A) x.v x.f (fun _ _ a b => a * b)⟩
/-- A word and values of its letters in a target structure. -/
structure AddRecursiveSemigroupData where
  X : Type
  A : Type
  [m : AddSemigroup A]
  f : X → A
  v : FreeAddSemigroup X
/-- Word evaluation in a free additive semigroup. -/
noncomputable abbrev AddRecursiveSemigroupInput : Type 1 :=
  AddRecursiveSemigroupData
/-- Value of a free additive semigroup word. -/
noncomputable abbrev AddRecursiveSemigroupOutput : Type 1 :=
  Σ x : AddRecursiveSemigroupData, x.A
noncomputable abbrev AddRecursiveSemigroupAdd (x : AddRecursiveSemigroupInput) : AddRecursiveSemigroupOutput := letI := x.m; ⟨x,FreeAddSemigroup.recOnAdd (C := fun _ => x.A) x.v x.f (fun _ _ a b => a + b)⟩
noncomputable abbrev AddRecursiveSemigroupPure (x : AddRecursiveSemigroupInput) : AddRecursiveSemigroupOutput := letI := x.m; ⟨x,FreeAddSemigroup.recOnPure (C := fun _ => x.A) x.v x.f (fun _ _ a b => a + b)⟩
end
section
open CategoryTheory
/-- A marked element of a boolean algebra. -/
structure BoolRingRecoveryData where
  A : Type
  [m : BooleanAlgebra A]
  v : AsBoolRing A
/-- Marked boolean algebra in its alternative presentation. -/
noncomputable abbrev BoolRingRecoveryInput : Type 1 :=
  BoolRingRecoveryData
/-- Recovered boolean algebra element. -/
noncomputable abbrev BoolRingRecoveryOutput : Type 1 :=
  Σ x : BoolRingRecoveryData, x.A
noncomputable abbrev BoolRingRecoveryVia (x : BoolRingRecoveryInput) : BoolRingRecoveryOutput := ⟨x,AsBoolRing.rec (motive := fun _ => x.A) id x.v⟩
noncomputable abbrev BoolRingRecoveryDirect (x : BoolRingRecoveryInput) : BoolRingRecoveryOutput := ⟨x,toBoolRing.symm x.v⟩
/-- A marked element of a boolean ring. -/
structure BoolAlgRecoveryData where
  A : Type
  [m : BooleanRing A]
  v : AsBoolAlg A
/-- Marked boolean ring in its alternative presentation. -/
noncomputable abbrev BoolAlgRecoveryInput : Type 1 :=
  BoolAlgRecoveryData
/-- Recovered boolean ring element. -/
noncomputable abbrev BoolAlgRecoveryOutput : Type 1 :=
  Σ x : BoolAlgRecoveryData, x.A
noncomputable abbrev BoolAlgRecoveryVia (x : BoolAlgRecoveryInput) : BoolAlgRecoveryOutput := ⟨x,AsBoolAlg.rec (motive := fun _ => x.A) id x.v⟩
noncomputable abbrev BoolAlgRecoveryDirect (x : BoolAlgRecoveryInput) : BoolAlgRecoveryOutput := ⟨x,toBoolAlg.symm x.v⟩
end
section
open CategoryTheory
/-- A linear equivalence intertwining an operator with multiplication by the indeterminate. -/
structure EvaluationLinearData where
  R : Type
  M : Type
  N : Type
  [r : CommSemiring R]
  [m : AddCommMonoid M]
  [n : AddCommMonoid N]
  [a : Module R M]
  [b : Module R N]
  [c : Module (Polynomial R) N]
  [t : IsScalarTower R (Polynomial R) N]
  z : Module.End R M
  e : M ≃ₗ[R] N
  h : ∀ x, e (z • x) = (Polynomial.X : Polynomial R) • e x
/-- Linear equivalence intertwining polynomial actions. -/
noncomputable abbrev EvaluationLinearInput : Type 1 :=
  EvaluationLinearData
/-- Linear map from the evaluation module. -/
noncomputable abbrev EvaluationLinearOutput : Type 1 :=
  Σ x : EvaluationLinearData, letI := x.r; letI := x.m; letI := x.n; letI := x.a; letI := x.b; letI := x.c; letI := x.t; Module.AEval x.R x.M x.z →ₗ[Polynomial x.R] x.N
noncomputable abbrev EvaluationLinearVia (x : EvaluationLinearInput) : EvaluationLinearOutput := letI := x.r; letI := x.m; letI := x.n; letI := x.a; letI := x.b; letI := x.c; letI := x.t; ⟨x,(LinearEquiv.ofAEval x.z x.e x.h).toLinearMap⟩
noncomputable abbrev EvaluationLinearDirect (x : EvaluationLinearInput) : EvaluationLinearOutput := letI := x.r; letI := x.m; letI := x.n; letI := x.a; letI := x.b; letI := x.c; letI := x.t; ⟨x,LinearMap.ofAEval x.z x.e.toLinearMap x.h⟩
end
section
open CategoryTheory
/-- A vector in a submodule preserved by the given operator. -/
structure EvaluationSubmoduleData where
  R : Type
  M : Type
  [r : CommSemiring R]
  [m : AddCommMonoid M]
  [a : Module R M]
  z : Module.End R M
  U : Submodule R M
  h : U ∈ (Algebra.lsmul R R M z).invtSubmodule
  v : U
/-- Marked invariant submodule for polynomial evaluation. -/
noncomputable abbrev EvaluationSubmoduleInput : Type 1 :=
  EvaluationSubmoduleData
/-- Point of the corresponding polynomial submodule. -/
noncomputable abbrev EvaluationSubmoduleOutput : Type 1 :=
  Σ x : EvaluationSubmoduleData, letI := x.r; letI := x.m; letI := x.a; ↥(Module.AEval.mapSubmodule x.R x.M x.z ⟨x.U,x.h⟩)
noncomputable abbrev EvaluationSubmoduleVia (x : EvaluationSubmoduleInput) : EvaluationSubmoduleOutput := letI := x.r; letI := x.m; letI := x.a; ⟨x,Module.AEval.restrict_equiv_mapSubmodule x.z x.U x.h (Module.AEval.of x.R x.U ((Algebra.lsmul x.R x.R x.M x.z).restrict x.h) x.v)⟩
noncomputable abbrev EvaluationSubmoduleDirect (x : EvaluationSubmoduleInput) : EvaluationSubmoduleOutput := letI := x.r; letI := x.m; letI := x.a; ⟨x,Module.AEval.equiv_mapSubmodule x.z x.U x.h x.v⟩
end
section
open CategoryTheory
/-- A polynomial and a vector over a commutative ring. -/
structure PolynomialPureData where
  R : Type
  M : Type
  [r : CommRing R]
  [m : AddCommGroup M]
  [a : Module R M]
  p : Polynomial R
  v : M
/-- Marked polynomial tensor. -/
noncomputable abbrev PolynomialPureInput : Type 1 :=
  PolynomialPureData
/-- Vector polynomial in the coefficient module. -/
noncomputable abbrev PolynomialPureOutput : Type 1 :=
  Σ x : PolynomialPureData, letI := x.r; letI := x.m; letI := x.a; PolynomialModule x.R x.M
noncomputable abbrev PolynomialPureVia (x : PolynomialPureInput) : PolynomialPureOutput := letI := x.r; letI := x.m; letI := x.a; ⟨x,PolynomialModule.polynomialTensorProductLEquivPolynomialModule x.R x.M (TensorProduct.tmul x.R x.p x.v)⟩
noncomputable abbrev PolynomialPureDirect (x : PolynomialPureInput) : PolynomialPureOutput := letI := x.r; letI := x.m; letI := x.a; ⟨x,x.p • PolynomialModule.lsingle x.R 0 x.v⟩
end
section
open CategoryTheory
/-- A solution of the relations of a cokernel presentation and one marked generator. -/
structure PresentedCokernelData where
  R : Type
  M : Type
  N : Type
  I : Type
  [r : Ring R]
  [m : AddCommGroup M]
  [n : AddCommGroup N]
  [a : Module R M]
  [b : Module R N]
  P : Module.Presentation.{0,0} R N
  f : M →ₗ[R] N
  z : I → M
  hz : Submodule.span R (Set.range z) = ⊤
  s : N → (P.G →₀ R)
  hs : ∀ t, P.π (s t) = t
  Y : Type
  [y : AddCommGroup Y]
  [u : Module R Y]
  v : (P.cokernelRelations (Module.Presentation.CokernelData.ofSection P f z s hs)).Solution Y
  g : (P.cokernelRelations (Module.Presentation.CokernelData.ofSection P f z s hs)).G
/-- Marked solution of the relations of a cokernel presentation. -/
noncomputable abbrev PresentedCokernelInput : Type 1 :=
  PresentedCokernelData
/-- Generator value for a cokernel presentation. -/
noncomputable abbrev PresentedCokernelOutput : Type 1 :=
  Σ x : PresentedCokernelData, x.Y
noncomputable abbrev PresentedCokernelVia (x : PresentedCokernelInput) : PresentedCokernelOutput := letI := x.r; letI := x.m; letI := x.n; letI := x.a; letI := x.b; letI := x.y; letI := x.u; ⟨x, (Module.Presentation.cokernelSolution.isPresentationCore x.P (Module.Presentation.CokernelData.ofSection x.P x.f x.z x.s x.hs) x.hz).desc x.v ((x.P.cokernelSolution (Module.Presentation.CokernelData.ofSection x.P x.f x.z x.s x.hs)).var x.g)⟩
noncomputable abbrev PresentedCokernelGiven (x : PresentedCokernelInput) : PresentedCokernelOutput := letI := x.r; letI := x.m; letI := x.n; letI := x.a; letI := x.b; letI := x.y; letI := x.u; ⟨x,x.v.var x.g⟩
end
section
open CategoryTheory
/-- A solution of the relations of a tensor product presentation and one marked generator. -/
structure PresentedTensorData where
  R : Type
  M : Type
  N : Type
  [r : CommRing R]
  [m : AddCommGroup M]
  [n : AddCommGroup N]
  [a : Module R M]
  [b : Module R N]
  P : Module.Presentation.{0,0} R M
  Q : Module.Presentation.{0,0} R N
  Y : Type
  [y : AddCommGroup Y]
  [u : Module R Y]
  v : (P.toRelations.tensor Q.toRelations).Solution Y
  g : (P.toRelations.tensor Q.toRelations).G
/-- Marked solution of the relations of a tensor product presentation. -/
noncomputable abbrev PresentedTensorInput : Type 1 :=
  PresentedTensorData
/-- Generator value for a tensor product presentation. -/
noncomputable abbrev PresentedTensorOutput : Type 1 :=
  Σ x : PresentedTensorData, x.Y
noncomputable abbrev PresentedTensorVia (x : PresentedTensorInput) : PresentedTensorOutput := letI := x.r; letI := x.m; letI := x.n; letI := x.a; letI := x.b; letI := x.y; letI := x.u; ⟨x, (Module.Relations.Solution.isPresentationCoreTensor x.P.toIsPresentation x.Q.toIsPresentation).desc x.v ((x.P.toSolution.tensor x.Q.toSolution).var x.g)⟩
noncomputable abbrev PresentedTensorGiven (x : PresentedTensorInput) : PresentedTensorOutput := letI := x.r; letI := x.m; letI := x.n; letI := x.a; letI := x.b; letI := x.y; letI := x.u; ⟨x,x.v.var x.g⟩
end
section
open CategoryTheory
/-- A solution of the relations of a direct sum presentation and one marked generator. -/
structure PresentedDirectSumData where
  R : Type
  I : Type
  M : I → Type
  [r : Ring R]
  [d : DecidableEq I]
  [m : ∀ i, AddCommGroup (M i)]
  [a : ∀ i, Module R (M i)]
  P : ∀ i, Module.Presentation.{0,0} R (M i)
  Y : Type
  [y : AddCommGroup Y]
  [u : Module R Y]
  v : (Module.Relations.directSum (fun i => (P i).toRelations)).Solution Y
  g : (Module.Relations.directSum (fun i => (P i).toRelations)).G
/-- Marked solution of the relations of a direct sum presentation. -/
noncomputable abbrev PresentedDirectSumInput : Type 1 :=
  PresentedDirectSumData
/-- Generator value for a direct sum presentation. -/
noncomputable abbrev PresentedDirectSumOutput : Type 1 :=
  Σ x : PresentedDirectSumData, x.Y
noncomputable abbrev PresentedDirectSumVia (x : PresentedDirectSumInput) : PresentedDirectSumOutput := letI := x.r; letI := x.d; letI := x.m; letI := x.a; letI := x.y; letI := x.u; ⟨x, (Module.Relations.Solution.IsPresentation.directSum.isRepresentationCore (fun i => (x.P i).toIsPresentation)).desc x.v ((Module.Relations.Solution.directSum (fun i => (x.P i).toSolution)).var x.g)⟩
noncomputable abbrev PresentedDirectSumGiven (x : PresentedDirectSumInput) : PresentedDirectSumOutput := letI := x.r; letI := x.d; letI := x.m; letI := x.a; letI := x.y; letI := x.u; ⟨x,x.v.var x.g⟩
end
section
open CategoryTheory
/-- A solution of the relations of a presentation restricted to small targets and one marked generator. -/
structure PresentedSmallData where
  R : Type
  M : Type
  [r : Ring R]
  [m : AddCommGroup M]
  [a : Module R M]
  P : Module.Relations.{0,0} R
  z : P.Solution M
  H : Module.Relations.Solution.IsPresentationCore.{1} z
  Y : Type
  [y : AddCommGroup Y]
  [u : Module R Y]
  v : (P).Solution Y
  g : (P).G
/-- Marked solution of the relations of a presentation restricted to small targets. -/
noncomputable abbrev PresentedSmallInput : Type 2 :=
  PresentedSmallData
/-- Generator value for a presentation restricted to small targets. -/
noncomputable abbrev PresentedSmallOutput : Type 2 :=
  Σ x : PresentedSmallData, x.Y
noncomputable abbrev PresentedSmallVia (x : PresentedSmallInput) : PresentedSmallOutput := letI := x.r; letI := x.m; letI := x.a; letI := x.y; letI := x.u; ⟨x, (Module.Relations.Solution.IsPresentationCore.down.{1,0} x.H).desc x.v ((x.z).var x.g)⟩
noncomputable abbrev PresentedSmallGiven (x : PresentedSmallInput) : PresentedSmallOutput := letI := x.r; letI := x.m; letI := x.a; letI := x.y; letI := x.u; ⟨x,x.v.var x.g⟩
end
section
open CategoryTheory
/-- A nonempty chain of partial extensions and a new vector, with a Baer target. -/
structure PartialExtensionChain where
  R : Type
  M : Type
  N : Type
  Q : Type
  [r : Ring R]
  [m : AddCommGroup M]
  [n : AddCommGroup N]
  [q : AddCommGroup Q]
  [a : Module R M]
  [b : Module R N]
  [c : Module R Q]
  i : M →ₗ[R] N
  [j : Fact (Function.Injective i)]
  f : M →ₗ[R] Q
  C : Set (Module.Baer.ExtensionOf i f)
  hc : IsChain (· ≤ ·) C
  hn : C.Nonempty
  h : Module.Baer R Q
  y : N
  v : M
/-- Marked chain of partial extensions into a baer module. -/
noncomputable abbrev PartialExtensionInput : Type 1 :=
  PartialExtensionChain
/-- Value of a partial extension. -/
noncomputable abbrev PartialExtensionOutput : Type 1 :=
  Σ x : PartialExtensionChain, x.Q
noncomputable abbrev PartialExtensionSup (x : PartialExtensionInput) : PartialExtensionOutput := letI := x.r; letI := x.m; letI := x.n; letI := x.q; letI := x.a; letI := x.b; letI := x.c; letI := x.j; let e := Module.Baer.ExtensionOf.max x.hc x.hn; ⟨x,e.toLinearPMap ⟨x.i x.v,e.le ⟨x.v,rfl⟩⟩⟩
noncomputable abbrev PartialExtensionAdjoin (x : PartialExtensionInput) : PartialExtensionOutput := letI := x.r; letI := x.m; letI := x.n; letI := x.q; letI := x.a; letI := x.b; letI := x.c; letI := x.j; let e := Module.Baer.extensionOfMaxAdjoin x.i x.f x.h x.y; ⟨x,e.toLinearPMap ⟨x.i x.v,e.le ⟨x.v,rfl⟩⟩⟩
end
section
open CategoryTheory
/-- A monic polynomial of prescribed degree and an evaluation point. -/
structure MonicHornerData where
  R : Type
  [r : CommSemiring R]
  p : Polynomial R
  n : ℕ
  h : p.Monic
  d : p.natDegree = n
  v : R

/-- Horner evaluation with its correctness identity. -/
noncomputable def certifiedHornerValue {R : Type} [CommSemiring R] (x : R) (p : Polynomial R) :
    { y : R // y = Polynomial.eval x p } :=
  Polynomial.recOnHorner (M := fun q => { y : R // y = Polynomial.eval x q }) p
    ⟨0, by simp⟩
    (fun q a _ _ z => ⟨z.val + a, by simp [z.property]⟩)
    (fun q _ z => ⟨z.val * x, by simp [z.property]⟩)
/-- Marked monic polynomial of prescribed degree. -/
noncomputable abbrev MonicHornerInput : Type 1 :=
  MonicHornerData
/-- Evaluation of a marked monic polynomial. -/
noncomputable abbrev MonicHornerOutput : Type 1 :=
  Σ x : MonicHornerData, x.R
noncomputable abbrev MonicHornerVia (x : MonicHornerInput) : MonicHornerOutput := letI := x.r; ⟨x,(certifiedHornerValue x.v (Polynomial.MonicDegreeEq.mk x.p x.h x.d).val).val⟩
noncomputable abbrev MonicHornerDirect (x : MonicHornerInput) : MonicHornerOutput := letI := x.r; ⟨x,Polynomial.eval x.v x.p⟩
end
section
open CategoryTheory
/-- A rack and two elements of the rack. -/
structure RackActionPair where
  R : Type
  [r : Rack R]
  x : R
  y : R
/-- Pair of elements in a rack. -/
noncomputable abbrev RackActionInput : Type 1 :=
  RackActionPair
/-- Value of the rack action. -/
noncomputable abbrev RackActionOutput : Type 1 :=
  Σ x : RackActionPair, x.R
noncomputable abbrev RackActionVia (x : RackActionInput) : RackActionOutput := letI := x.r; ⟨x,Rack.envelAction (Rack.toEnvelGroup x.R x.x) x.y⟩
noncomputable abbrev RackActionDirect (x : RackActionInput) : RackActionOutput := letI := x.r; ⟨x,(show x.R ≃ x.R from Rack.toConj x.R ((ShelfHom.id x.R) x.x)) x.y⟩
end
section
open CategoryTheory
/-- A ratio of two nonzero values of a monoid homomorphism. -/
structure NonzeroRatioData where
  A : Type
  B : Type
  [m : MonoidWithZero A]
  [n : CommGroupWithZero B]
  f : A →*₀ B
  r : A
  s : A
  h : f r ≠ 0
  k : f s ≠ 0
/-- Pair of nonzero values of a monoid homomorphism. -/
noncomputable abbrev NonzeroRatioInput : Type 1 :=
  NonzeroRatioData
/-- Ratio in the value group with zero. -/
noncomputable abbrev NonzeroRatioOutput : Type 1 :=
  Σ x : NonzeroRatioData, letI := x.m; letI := x.n; letI := Classical.typeDecidableEq x.B; MonoidWithZeroHom.ValueGroup₀ x.f
noncomputable abbrev NonzeroRatioVia (x : NonzeroRatioInput) : NonzeroRatioOutput := letI := x.m; letI := x.n; letI := Classical.typeDecidableEq x.B; ⟨x,MonoidWithZeroHom.ValueGroup₀.mk x.f x.r x.s⟩
noncomputable abbrev NonzeroRatioDirect (x : NonzeroRatioInput) : NonzeroRatioOutput := letI := x.m; letI := x.n; letI := Classical.typeDecidableEq x.B; ⟨x,MonoidWithZeroHom.valueGroup.mk x.f x.r x.s x.h x.k⟩
end
section
open CategoryTheory
/-- A nonzero residual and a final continuant with nonzero denominator. -/
structure CorrectedContinuantData where
  K : Type
  [k : Field K]
  [o : LinearOrder K]
  p : GenContFract.Pair K
  q : GenContFract.Pair K
  v : K
  h : v ≠ 0
  d : (GenContFract.nextConts 1 v⁻¹ p q).b ≠ 0
/-- Pair of continuants admitting a nonzero residual correction. -/
noncomputable abbrev CorrectedContinuantInput : Type 1 :=
  CorrectedContinuantData
/-- Value after continuant correction. -/
noncomputable abbrev CorrectedContinuantOutput : Type 1 :=
  Σ x : CorrectedContinuantData, x.K
noncomputable abbrev CorrectedContinuantVia (x : CorrectedContinuantInput) : CorrectedContinuantOutput := letI := x.k; letI := x.o; ⟨x,GenContFract.compExactValue x.p x.q x.v⟩
noncomputable abbrev CorrectedContinuantRatio (x : CorrectedContinuantInput) : CorrectedContinuantOutput := letI := x.k; letI := x.o; let t := GenContFract.nextConts 1 x.v⁻¹ x.p x.q; ⟨x,t.a / t.b⟩
end
section
open CategoryTheory
/-- A map in a class of order-preserving linear maps and an input. -/
structure PositiveClassEvaluationData where
  R : Type
  M : Type
  N : Type
  F : Type
  [r : Semiring R]
  [m : AddCommMonoid M]
  [o : PartialOrder M]
  [n : AddCommMonoid N]
  [p : PartialOrder N]
  [a : Module R M]
  [b : Module R N]
  [u : FunLike F M N]
  [v : LinearMapClass F R M N]
  [w : OrderHomClass F M N]
  f : F
  x : M
/-- Marked member of a class of positive linear maps. -/
noncomputable abbrev PositiveClassInput : Type 1 :=
  PositiveClassEvaluationData
/-- Value of a member of the positive class. -/
noncomputable abbrev PositiveClassOutput : Type 1 :=
  Σ x : PositiveClassEvaluationData, x.N
noncomputable abbrev PositiveClassVia (x : PositiveClassInput) : PositiveClassOutput := letI := x.r; letI := x.m; letI := x.o; letI := x.n; letI := x.p; letI := x.a; letI := x.b; letI := x.u; letI := x.v; letI := x.w; ⟨x,PositiveLinearMap.ofClass (R := x.R) x.f x.x⟩
noncomputable abbrev PositiveClassDirect (x : PositiveClassInput) : PositiveClassOutput := letI := x.r; letI := x.m; letI := x.o; letI := x.n; letI := x.p; letI := x.a; letI := x.b; letI := x.u; letI := x.v; letI := x.w; ⟨x,x.f x.x⟩
end
section
open CategoryTheory
/-- A homomorphism and an input for the induced action. -/
structure MulCompatibleTransportData where
  M : Type
  N : Type
  [m : Monoid M]
  [n : Monoid N]
  f : M →* N
  v : M
  w : N
/-- Marked multiplicative action induced by a homomorphism. -/
noncomputable abbrev MulCompatibleTransportInput : Type 1 :=
  MulCompatibleTransportData
/-- Value of the induced multiplicative action. -/
noncomputable abbrev MulCompatibleTransportOutput : Type 1 :=
  Σ x : MulCompatibleTransportData, x.N
noncomputable abbrev MulCompatibleTransportVia (x : MulCompatibleTransportInput) : MulCompatibleTransportOutput := letI := x.m; letI := x.n; letI := (monoidHomEquivMulActionIsScalarTower x.M x.N x.f).val; ⟨x,x.v • x.w⟩
noncomputable abbrev MulCompatibleTransportDirect (x : MulCompatibleTransportInput) : MulCompatibleTransportOutput := letI := x.m; letI := x.n; ⟨x,x.f x.v * x.w⟩
/-- A homomorphism and an input for the induced action. -/
structure AddCompatibleTransportData where
  M : Type
  N : Type
  [m : AddMonoid M]
  [n : AddMonoid N]
  f : M →+ N
  v : M
  w : N
/-- Marked additive action induced by a homomorphism. -/
noncomputable abbrev AddCompatibleTransportInput : Type 1 :=
  AddCompatibleTransportData
/-- Value of the induced additive action. -/
noncomputable abbrev AddCompatibleTransportOutput : Type 1 :=
  Σ x : AddCompatibleTransportData, x.N
noncomputable abbrev AddCompatibleTransportVia (x : AddCompatibleTransportInput) : AddCompatibleTransportOutput := letI := x.m; letI := x.n; letI := (addMonoidHomEquivAddActionVAddAssocClass x.M x.N x.f).val; ⟨x,x.v +ᵥ x.w⟩
noncomputable abbrev AddCompatibleTransportDirect (x : AddCompatibleTransportInput) : AddCompatibleTransportOutput := letI := x.m; letI := x.n; ⟨x,x.f x.v + x.w⟩
end
section
open CategoryTheory
/-- Two elements of the degree zero component. -/
structure GradeZeroFactors where
  I : Type
  A : I → Type
  [i : AddMonoid I]
  [g : GradedMonoid.GMonoid A]
  v : A 0
  w : A 0
/-- Pair of elements in the degree zero component. -/
noncomputable abbrev GradeZeroFactorInput : Type 1 :=
  GradeZeroFactors
/-- Product in the graded monoid. -/
noncomputable abbrev GradeZeroFactorOutput : Type 1 :=
  Σ x : GradeZeroFactors, GradedMonoid x.A
noncomputable abbrev GradeZeroFactorVia (x : GradeZeroFactorInput) : GradeZeroFactorOutput := letI := x.i; letI := x.g; ⟨x,(GradedMonoid.mkZeroMonoidHom x.A) (x.v * x.w)⟩
noncomputable abbrev GradeZeroFactorDirect (x : GradeZeroFactorInput) : GradeZeroFactorOutput := letI := x.i; letI := x.g; ⟨x,(GradedMonoid.mkZeroMonoidHom x.A) x.v * (GradedMonoid.mkZeroMonoidHom x.A) x.w⟩
end
section
open CategoryTheory
/-- A point of a linearly ordered field with an integer floor operation. -/
structure SimpleFractionPoint where
  K : Type
  [k : Field K]
  [o : LinearOrder K]
  [a : IsStrictOrderedRing K]
  [f : FloorRing K]
  v : K
/-- Point for a simple continued fraction expansion. -/
noncomputable abbrev SimpleFractionInput : Type 1 :=
  SimpleFractionPoint
/-- Head of a simple continued fraction. -/
noncomputable abbrev SimpleFractionOutput : Type 1 :=
  Σ x : SimpleFractionPoint, x.K
noncomputable abbrev SimpleFractionVia (x : SimpleFractionInput) : SimpleFractionOutput := letI := x.k; letI := x.o; letI := x.a; letI := x.f; ⟨x,(SimpContFract.of x.v).val.h⟩
noncomputable abbrev SimpleFractionDirect (x : SimpleFractionInput) : SimpleFractionOutput := letI := x.k; letI := x.o; letI := x.a; letI := x.f; ⟨x,(SimpContFract.ofInteger (Int.floor x.v : x.K)).val.h⟩
end
section
open CategoryTheory
/-- A type with a chosen initial coefficient. -/
structure InitialPairPoint where
  K : Type
  c : K
/-- Chosen initial continued fraction coefficient. -/
noncomputable abbrev InitialPairInput : Type 1 :=
  InitialPairPoint
/-- Initialized continued fraction pair. -/
noncomputable abbrev InitialPairOutput : Type 1 :=
  Σ x : InitialPairPoint, GenContFract.Pair x.K
noncomputable abbrev InitialPairVia (x : InitialPairInput) : InitialPairOutput := letI : Inhabited x.K := ⟨x.c⟩; ⟨x,GenContFract.instInhabitedPair.default (α := x.K)⟩
noncomputable abbrev InitialPairDirect (x : InitialPairInput) : InitialPairOutput := ⟨x,⟨x.c,x.c⟩⟩
end
section
open CategoryTheory
/-- A Euclidean domain with an element at which to compare predecessor sets. -/
structure EuclideanDescentData where
  R : Type
  [r : EuclideanDomain R]
  v : R
/-- Marked point in a euclidean domain. -/
noncomputable abbrev EuclideanDescentInput : Type 1 :=
  EuclideanDescentData
/-- Subset of the marked euclidean domain. -/
noncomputable abbrev EuclideanDescentOutput : Type 1 :=
  Σ x : EuclideanDescentData, Set x.R
noncomputable abbrev EuclideanDescentVia (x : EuclideanDescentInput) : EuclideanDescentOutput := letI := x.r; ⟨x,{ y | (EuclideanDomain.wellFoundedRelation (R := x.R)).rel y x.v }⟩
noncomputable abbrev EuclideanDescentDirect (x : EuclideanDescentInput) : EuclideanDescentOutput := letI := x.r; ⟨x,{ y | EuclideanDomain.r y x.v }⟩
end
section
open CategoryTheory
/-- A point in the source of a multiplicative order isomorphism. -/
structure OrderedMulMarkedInverseData where
  A : Type
  B : Type
  [a : Preorder A]
  [b : Preorder B]
  [m : Mul A]
  [n : Mul B]
  e : OrderMonoidIso A B
  v : A
/-- Marked multiplicative order isomorphism. -/
noncomputable abbrev OrderedMulMarkedInverseInput : Type 1 :=
  OrderedMulMarkedInverseData
/-- Source element for the multiplicative order isomorphism. -/
noncomputable abbrev OrderedMulMarkedInverseOutput : Type 1 :=
  Σ x : OrderedMulMarkedInverseData, x.A
noncomputable abbrev OrderedMulMarkedInverseVia (x : OrderedMulMarkedInverseInput) : OrderedMulMarkedInverseOutput := letI := x.a; letI := x.b; letI := x.m; letI := x.n; ⟨x,OrderMonoidIso.Simps.symm_apply x.e (OrderMonoidIso.Simps.apply x.e x.v)⟩
noncomputable abbrev OrderedMulMarkedInverseDirect (x : OrderedMulMarkedInverseInput) : OrderedMulMarkedInverseOutput := ⟨x,x.v⟩
/-- A point in the source of a additive order isomorphism. -/
structure OrderedAddMarkedInverseData where
  A : Type
  B : Type
  [a : Preorder A]
  [b : Preorder B]
  [m : Add A]
  [n : Add B]
  e : OrderAddMonoidIso A B
  v : A
/-- Marked additive order isomorphism. -/
noncomputable abbrev OrderedAddMarkedInverseInput : Type 1 :=
  OrderedAddMarkedInverseData
/-- Source element for the additive order isomorphism. -/
noncomputable abbrev OrderedAddMarkedInverseOutput : Type 1 :=
  Σ x : OrderedAddMarkedInverseData, x.A
noncomputable abbrev OrderedAddMarkedInverseVia (x : OrderedAddMarkedInverseInput) : OrderedAddMarkedInverseOutput := letI := x.a; letI := x.b; letI := x.m; letI := x.n; ⟨x,OrderAddMonoidIso.Simps.symm_apply x.e (OrderAddMonoidIso.Simps.apply x.e x.v)⟩
noncomputable abbrev OrderedAddMarkedInverseDirect (x : OrderedAddMarkedInverseInput) : OrderedAddMarkedInverseOutput := ⟨x,x.v⟩
end
section
open CategoryTheory
/-- A point in the source of a multiplicative star isomorphism. -/
structure InvolutiveMulMarkedInverseData where
  A : Type
  B : Type
  [a : Mul A]
  [b : Mul B]
  [m : Star A]
  [n : Star B]
  e : StarMulEquiv A B
  v : A
/-- Marked multiplicative star isomorphism. -/
noncomputable abbrev InvolutiveMulMarkedInverseInput : Type 1 :=
  InvolutiveMulMarkedInverseData
/-- Source element for the multiplicative star isomorphism. -/
noncomputable abbrev InvolutiveMulMarkedInverseOutput : Type 1 :=
  Σ x : InvolutiveMulMarkedInverseData, x.A
noncomputable abbrev InvolutiveMulMarkedInverseVia (x : InvolutiveMulMarkedInverseInput) : InvolutiveMulMarkedInverseOutput := letI := x.a; letI := x.b; letI := x.m; letI := x.n; ⟨x,StarMulEquiv.Simps.symm_apply x.e (StarMulEquiv.Simps.apply x.e x.v)⟩
noncomputable abbrev InvolutiveMulMarkedInverseDirect (x : InvolutiveMulMarkedInverseInput) : InvolutiveMulMarkedInverseOutput := ⟨x,x.v⟩
/-- A point in the source of a star ring isomorphism. -/
structure InvolutiveRingMarkedInverseData where
  A : Type
  B : Type
  [a : Ring A]
  [b : Ring B]
  [m : StarRing A]
  [n : StarRing B]
  e : StarRingEquiv A B
  v : A
/-- Marked star ring isomorphism. -/
noncomputable abbrev InvolutiveRingMarkedInverseInput : Type 1 :=
  InvolutiveRingMarkedInverseData
/-- Source element for the star ring isomorphism. -/
noncomputable abbrev InvolutiveRingMarkedInverseOutput : Type 1 :=
  Σ x : InvolutiveRingMarkedInverseData, x.A
noncomputable abbrev InvolutiveRingMarkedInverseVia (x : InvolutiveRingMarkedInverseInput) : InvolutiveRingMarkedInverseOutput := letI := x.a; letI := x.b; letI := x.m; letI := x.n; ⟨x,StarRingEquiv.Simps.symm_apply x.e (StarRingEquiv.Simps.apply x.e x.v)⟩
noncomputable abbrev InvolutiveRingMarkedInverseDirect (x : InvolutiveRingMarkedInverseInput) : InvolutiveRingMarkedInverseOutput := ⟨x,x.v⟩
end
section
open CategoryTheory
/-- A homomorphism of nonunital star rings and a marked argument. -/
structure NonunitalStarPoint where
  A : Type
  B : Type
  [a : NonUnitalRing A]
  [b : NonUnitalRing B]
  [m : StarRing A]
  [n : StarRing B]
  f : NonUnitalStarRingHom A B
  v : A
/-- Marked nonunital star ring homomorphism. -/
noncomputable abbrev NonunitalStarPointInput : Type 1 :=
  NonunitalStarPoint
/-- Element of the target nonunital star ring. -/
noncomputable abbrev NonunitalStarPointOutput : Type 1 :=
  Σ x : NonunitalStarPoint, x.B
noncomputable abbrev NonunitalStarPointVia (x : NonunitalStarPointInput) : NonunitalStarPointOutput := letI := x.a; letI := x.b; letI := x.m; letI := x.n; ⟨x,NonUnitalStarRingHom.Simps.apply x.f (Star.star x.v)⟩
noncomputable abbrev NonunitalStarPointDirect (x : NonunitalStarPointInput) : NonunitalStarPointOutput := letI := x.a; letI := x.b; letI := x.m; letI := x.n; ⟨x,Star.star (x.f x.v)⟩
end
section
open CategoryTheory
/-- A bijection intertwining two translations and a target point. -/
structure TranslationInversePoint where
  A : Type
  B : Type
  [m : Add A]
  [n : Add B]
  a : A
  b : B
  e : AddConstEquiv A B a b
  v : B
/-- Marked equivalence intertwining translations. -/
noncomputable abbrev TranslationInverseInput : Type 1 :=
  TranslationInversePoint
/-- Point in the source of a translation equivalence. -/
noncomputable abbrev TranslationInverseOutput : Type 1 :=
  Σ x : TranslationInversePoint, x.A
noncomputable abbrev TranslationInverseVia (x : TranslationInverseInput) : TranslationInverseOutput := letI := x.m; letI := x.n; ⟨x,AddConstEquiv.Simps.symm_apply x.e (x.v + x.b)⟩
noncomputable abbrev TranslationInverseDirect (x : TranslationInverseInput) : TranslationInverseOutput := letI := x.m; letI := x.n; ⟨x,x.e.symm x.v + x.a⟩
end
section
open CategoryTheory
/-- A subset closed under all operations generating the indicated substructure. -/
structure ClosedCarrierUnitalAlgebraData where
  R : Type
  A : Type
  [r : CommSemiring R]
  [m : Semiring A]
  [a : Algebra R A]
  U : Set A
  h : ((Algebra.adjoin R U : Subalgebra R A) : Set A) ⊆ U
/-- Subset closed under unital subalgebra operations. -/
noncomputable abbrev ClosedCarrierUnitalAlgebraInput : Type 1 :=
  ClosedCarrierUnitalAlgebraData
/-- Generated unital subalgebra structure. -/
noncomputable abbrev ClosedCarrierUnitalAlgebraOutput : Type 1 :=
  Σ x : ClosedCarrierUnitalAlgebraData, letI := x.r; letI := x.m; letI := x.a; Subalgebra x.R x.A
noncomputable abbrev ClosedCarrierUnitalAlgebraChosen (x : ClosedCarrierUnitalAlgebraInput) : ClosedCarrierUnitalAlgebraOutput := letI := x.r; letI := x.m; letI := x.a; ⟨x,(Algebra.gi (R := x.R) (A := x.A)).choice x.U x.h⟩
noncomputable abbrev ClosedCarrierUnitalAlgebraGenerated (x : ClosedCarrierUnitalAlgebraInput) : ClosedCarrierUnitalAlgebraOutput := letI := x.r; letI := x.m; letI := x.a; ⟨x,Algebra.adjoin x.R x.U⟩
end
section
open CategoryTheory
/-- A semiring with a group action, a group element, and a point. -/
structure SemiringOrbitData where
  G : Type
  R : Type
  [g : Group G]
  [r : Semiring R]
  [a : MulSemiringAction G R]
  t : G
  y : R
/-- Marked semiring action by a group. -/
noncomputable abbrev SemiringOrbitInput : Type 1 :=
  SemiringOrbitData
/-- Element of a marked semiring action. -/
noncomputable abbrev SemiringOrbitOutput : Type 1 :=
  Σ x : SemiringOrbitData, x.R
noncomputable abbrev SemiringOrbitAct (x : SemiringOrbitInput) : SemiringOrbitOutput := letI := x.g; letI := x.r; letI := x.a; ⟨x,x.t • x.y⟩
noncomputable abbrev SemiringOrbitAddAut (x : SemiringOrbitInput) : SemiringOrbitOutput := letI := x.g; letI := x.r; letI := x.a; ⟨x,(Multiplicative.toAdd (RingAut.toAddAut x.R (MulSemiringAction.toRingAut x.G x.R x.t))) x.y⟩
noncomputable abbrev SemiringOrbitMulAut (x : SemiringOrbitInput) : SemiringOrbitOutput := letI := x.g; letI := x.r; letI := x.a; ⟨x,(RingAut.toMulAut x.R (MulSemiringAction.toRingAut x.G x.R x.t)) x.y⟩
noncomputable abbrev SemiringOrbitPerm (x : SemiringOrbitInput) : SemiringOrbitOutput := letI := x.g; letI := x.r; letI := x.a; ⟨x,(RingAut.toPerm x.R (MulSemiringAction.toRingAut x.G x.R x.t)) x.y⟩
end
section
open CategoryTheory
/-- A dependent product of rings with one distinguished coordinate. -/
structure DistinguishedRingProduct where
  I : Type
  R : Option I → Type
  [r : ∀ i, Ring (R i)]
  v : ∀ i, R i
/-- Marked product of rings indexed by an option type. -/
noncomputable abbrev DistinguishedRingInput : Type 1 :=
  DistinguishedRingProduct
/-- Split ring tuple. -/
noncomputable abbrev DistinguishedRingOutput : Type 1 :=
  Σ x : DistinguishedRingProduct, x.R none × (∀ i, x.R (some i))
noncomputable abbrev DistinguishedRingSplit (x : DistinguishedRingInput) : DistinguishedRingOutput := letI := x.r; ⟨x,RingEquiv.piOptionEquivProd x.v⟩
noncomputable abbrev DistinguishedRingDirect (x : DistinguishedRingInput) : DistinguishedRingOutput := ⟨x,x.v none,fun i => x.v (some i)⟩
end
section
open CategoryTheory
/-- A polynomial over a subring stable under a monoid action. -/
structure StablePolynomialData where
  M : Type
  R : Type
  [m : Monoid M]
  [r : CommRing R]
  [a : MulSemiringAction M R]
  U : Subring R
  [u : IsInvariantSubring M U]
  p : Polynomial U
/-- Polynomial over an invariant subring. -/
noncomputable abbrev StablePolynomialInput : Type 1 :=
  StablePolynomialData
/-- Polynomial over the ambient action ring. -/
noncomputable abbrev StablePolynomialOutput : Type 1 :=
  Σ x : StablePolynomialData, letI := x.r; Polynomial x.R
noncomputable abbrev StablePolynomialInduced (x : StablePolynomialInput) : StablePolynomialOutput := letI := x.m; letI := x.r; letI := x.a; letI := x.u; ⟨x,MulSemiringActionHom.polynomial (IsInvariantSubring.subtypeHom x.M x.U) x.p⟩
noncomputable abbrev StablePolynomialDirect (x : StablePolynomialInput) : StablePolynomialOutput := letI := x.r; ⟨x,Polynomial.map x.U.subtype x.p⟩
end
section
open CategoryTheory
/-- A subset closed under all operations generating the indicated substructure. -/
structure ClosedCarrierSubringData where
  R : Type
  [m : Ring R]
  U : Set R
  h : ((Subring.closure U : Subring R) : Set R) ⊆ U
/-- Subset closed under subring operations. -/
noncomputable abbrev ClosedCarrierSubringInput : Type 1 :=
  ClosedCarrierSubringData
/-- Generated subring structure. -/
noncomputable abbrev ClosedCarrierSubringOutput : Type 1 :=
  Σ x : ClosedCarrierSubringData, letI := x.m; Subring x.R
noncomputable abbrev ClosedCarrierSubringChosen (x : ClosedCarrierSubringInput) : ClosedCarrierSubringOutput := letI := x.m; ⟨x,(Subring.gi x.R).choice x.U x.h⟩
noncomputable abbrev ClosedCarrierSubringGenerated (x : ClosedCarrierSubringInput) : ClosedCarrierSubringOutput := letI := x.m; ⟨x,Subring.closure x.U⟩
/-- A subset closed under all operations generating the indicated substructure. -/
structure ClosedCarrierSubsemiringData where
  R : Type
  [m : Semiring R]
  U : Set R
  h : ((Subsemiring.closure U : Subsemiring R) : Set R) ⊆ U
/-- Subset closed under subsemiring operations. -/
noncomputable abbrev ClosedCarrierSubsemiringInput : Type 1 :=
  ClosedCarrierSubsemiringData
/-- Generated subsemiring structure. -/
noncomputable abbrev ClosedCarrierSubsemiringOutput : Type 1 :=
  Σ x : ClosedCarrierSubsemiringData, letI := x.m; Subsemiring x.R
noncomputable abbrev ClosedCarrierSubsemiringChosen (x : ClosedCarrierSubsemiringInput) : ClosedCarrierSubsemiringOutput := letI := x.m; ⟨x,(Subsemiring.gi x.R).choice x.U x.h⟩
noncomputable abbrev ClosedCarrierSubsemiringGenerated (x : ClosedCarrierSubsemiringInput) : ClosedCarrierSubsemiringOutput := letI := x.m; ⟨x,Subsemiring.closure x.U⟩
/-- A subset closed under all operations generating the indicated substructure. -/
structure ClosedCarrierSubfieldData where
  R : Type
  [m : Field R]
  U : Set R
  h : ((Subfield.closure U : Subfield R) : Set R) ⊆ U
/-- Subset closed under subfield operations. -/
noncomputable abbrev ClosedCarrierSubfieldInput : Type 1 :=
  ClosedCarrierSubfieldData
/-- Generated subfield structure. -/
noncomputable abbrev ClosedCarrierSubfieldOutput : Type 1 :=
  Σ x : ClosedCarrierSubfieldData, letI := x.m; Subfield x.R
noncomputable abbrev ClosedCarrierSubfieldChosen (x : ClosedCarrierSubfieldInput) : ClosedCarrierSubfieldOutput := letI := x.m; ⟨x,(Subfield.gi x.R).choice x.U x.h⟩
noncomputable abbrev ClosedCarrierSubfieldGenerated (x : ClosedCarrierSubfieldInput) : ClosedCarrierSubfieldOutput := letI := x.m; ⟨x,Subfield.closure x.U⟩
end
section
open CategoryTheory
/-- A subset closed under all operations generating the indicated substructure. -/
structure ClosedCarrierLieSubalgebraData where
  R : Type
  L : Type
  [r : CommRing R]
  [l : LieRing L]
  [a : LieAlgebra R L]
  U : Set L
  h : ((LieSubalgebra.lieSpan R L U : LieSubalgebra R L) : Set L) ⊆ U
/-- Subset closed under lie subalgebra operations. -/
noncomputable abbrev ClosedCarrierLieSubalgebraInput : Type 1 :=
  ClosedCarrierLieSubalgebraData
/-- Generated lie subalgebra structure. -/
noncomputable abbrev ClosedCarrierLieSubalgebraOutput : Type 1 :=
  Σ x : ClosedCarrierLieSubalgebraData, letI := x.r; letI := x.l; letI := x.a; LieSubalgebra x.R x.L
noncomputable abbrev ClosedCarrierLieSubalgebraChosen (x : ClosedCarrierLieSubalgebraInput) : ClosedCarrierLieSubalgebraOutput := letI := x.r; letI := x.l; letI := x.a; ⟨x,(LieSubalgebra.gi x.R x.L).choice x.U x.h⟩
noncomputable abbrev ClosedCarrierLieSubalgebraGenerated (x : ClosedCarrierLieSubalgebraInput) : ClosedCarrierLieSubalgebraOutput := letI := x.r; letI := x.l; letI := x.a; ⟨x,LieSubalgebra.lieSpan x.R x.L x.U⟩
/-- A subset closed under all operations generating the indicated substructure. -/
structure ClosedCarrierLieSubmoduleData where
  R : Type
  L : Type
  M : Type
  [r : CommRing R]
  [l : LieRing L]
  [m : AddCommGroup M]
  [a : Module R M]
  [b : LieRingModule L M]
  U : Set M
  h : ((LieSubmodule.lieSpan R L U : LieSubmodule R L M) : Set M) ⊆ U
/-- Subset closed under lie submodule operations. -/
noncomputable abbrev ClosedCarrierLieSubmoduleInput : Type 1 :=
  ClosedCarrierLieSubmoduleData
/-- Generated lie submodule structure. -/
noncomputable abbrev ClosedCarrierLieSubmoduleOutput : Type 1 :=
  Σ x : ClosedCarrierLieSubmoduleData, letI := x.r; letI := x.l; letI := x.m; letI := x.a; letI := x.b; LieSubmodule x.R x.L x.M
noncomputable abbrev ClosedCarrierLieSubmoduleChosen (x : ClosedCarrierLieSubmoduleInput) : ClosedCarrierLieSubmoduleOutput := letI := x.r; letI := x.l; letI := x.m; letI := x.a; letI := x.b; ⟨x,(LieSubmodule.gi x.R x.L x.M).choice x.U x.h⟩
noncomputable abbrev ClosedCarrierLieSubmoduleGenerated (x : ClosedCarrierLieSubmoduleInput) : ClosedCarrierLieSubmoduleOutput := letI := x.r; letI := x.l; letI := x.m; letI := x.a; letI := x.b; ⟨x,LieSubmodule.lieSpan x.R x.L x.U⟩
/-- A subset closed under all operations generating the indicated substructure. -/
structure ClosedCarrierNonUnitalData where
  R : Type
  A : Type
  [r : CommSemiring R]
  [m : NonUnitalRing A]
  [a : Module R A]
  [b : IsScalarTower R A A]
  [c : SMulCommClass R A A]
  U : Set A
  h : ((NonUnitalAlgebra.adjoin R U : NonUnitalSubalgebra R A) : Set A) ⊆ U
/-- Subset closed under nonunital subalgebra operations. -/
noncomputable abbrev ClosedCarrierNonUnitalInput : Type 1 :=
  ClosedCarrierNonUnitalData
/-- Generated nonunital subalgebra structure. -/
noncomputable abbrev ClosedCarrierNonUnitalOutput : Type 1 :=
  Σ x : ClosedCarrierNonUnitalData, letI := x.r; letI := x.m; letI := x.a; letI := x.b; letI := x.c; NonUnitalSubalgebra x.R x.A
noncomputable abbrev ClosedCarrierNonUnitalChosen (x : ClosedCarrierNonUnitalInput) : ClosedCarrierNonUnitalOutput := letI := x.r; letI := x.m; letI := x.a; letI := x.b; letI := x.c; ⟨x,(NonUnitalAlgebra.gi (R := x.R) (A := x.A)).choice x.U x.h⟩
noncomputable abbrev ClosedCarrierNonUnitalGenerated (x : ClosedCarrierNonUnitalInput) : ClosedCarrierNonUnitalOutput := letI := x.r; letI := x.m; letI := x.a; letI := x.b; letI := x.c; ⟨x,NonUnitalAlgebra.adjoin x.R x.U⟩
end
section
open CategoryTheory
/-- A scalar and an explicit formula for its action in the centroid. -/
structure CentroidScalarFormula where
  R : Type
  A : Type
  [r : CommSemiring R]
  [a : NonUnitalNonAssocSemiring A]
  [m : Module R A]
  [t : IsScalarTower R A A]
  [c : SMulCommClass R A A]
  z : R
  f : A → A
  h : f = ⇑(Module.toCentroidHom (α := A) z)
/-- Formula for a scalar in the centroid. -/
noncomputable abbrev CentroidScalarInput : Type 1 :=
  CentroidScalarFormula
/-- Centroid map of the given algebra. -/
noncomputable abbrev CentroidScalarOutput : Type 1 :=
  Σ x : CentroidScalarFormula, letI := x.a; CentroidHom x.A
noncomputable abbrev CentroidScalarByFormula (x : CentroidScalarInput) : CentroidScalarOutput := letI := x.r; letI := x.a; letI := x.m; letI := x.t; letI := x.c; ⟨x,CentroidHom.copy (Module.toCentroidHom (α := x.A) x.z) x.f x.h⟩
noncomputable abbrev CentroidScalarOriginal (x : CentroidScalarInput) : CentroidScalarOutput := letI := x.r; letI := x.a; letI := x.m; letI := x.t; letI := x.c; ⟨x,(Module.toCentroidHom (α := x.A) x.z)⟩
end
section
open CategoryTheory
/-- A point of a semiring algebra and an element of the intermediate semiring. -/
structure RestrictedScalarEvaluation where
  R : Type
  S : Type
  A : Type
  [r : CommSemiring R]
  [s : CommSemiring S]
  [a : Semiring A]
  [p : Algebra R S]
  [q : Algebra S A]
  z : S
  v : A
/-- Marked restriction of algebra scalars. -/
noncomputable abbrev RestrictedEvaluationInput : Type 1 :=
  RestrictedScalarEvaluation
/-- Value after scalar restriction. -/
noncomputable abbrev RestrictedEvaluationOutput : Type 1 :=
  Σ x : RestrictedScalarEvaluation, x.A
noncomputable abbrev RestrictedEvaluationVia (x : RestrictedEvaluationInput) : RestrictedEvaluationOutput := letI := x.r; letI := x.s; letI := x.a; letI := x.p; letI := x.q; ⟨x,(RestrictScalars.ringEquiv x.R x.S x.A) (RestrictScalars.lsmul x.R x.S x.A x.z ((RestrictScalars.ringEquiv x.R x.S x.A).symm x.v))⟩
noncomputable abbrev RestrictedEvaluationDirect (x : RestrictedEvaluationInput) : RestrictedEvaluationOutput := letI := x.r; letI := x.s; letI := x.a; letI := x.p; letI := x.q; ⟨x,x.z • x.v⟩
end
section
open CategoryTheory
/-- A pair of subsets of a semiring algebra. -/
structure AlgebraSubsetFactors where
  R : Type
  A : Type
  [r : CommSemiring R]
  [a : Semiring A]
  [m : Algebra R A]
  U : SetSemiring A
  V : SetSemiring A
/-- Pair of subsets in a semiring algebra. -/
noncomputable abbrev AlgebraSubsetInput : Type 1 :=
  AlgebraSubsetFactors
/-- Span in a semiring algebra. -/
noncomputable abbrev AlgebraSubsetOutput : Type 1 :=
  Σ x : AlgebraSubsetFactors, letI := x.r; letI := x.a; letI := x.m; Submodule x.R x.A
noncomputable abbrev AlgebraSubsetSpan (x : AlgebraSubsetInput) : AlgebraSubsetOutput := letI := x.r; letI := x.a; letI := x.m; ⟨x,(Submodule.span.ringHom (R := x.R) (A := x.A)) (x.U * x.V)⟩
noncomputable abbrev AlgebraSubsetMultiply (x : AlgebraSubsetInput) : AlgebraSubsetOutput := letI := x.r; letI := x.a; letI := x.m; ⟨x,(Submodule.span.ringHom (R := x.R) (A := x.A)) x.U * (Submodule.span.ringHom (R := x.R) (A := x.A)) x.V⟩
end
section
open CategoryTheory
/-- A submonoid recovered from its units. -/
structure MulUnitCoinsertionData where
  M : Type
  [m : Monoid M]
  U : Submonoid M
  h : U ≤ Subgroup.ofUnits (Submonoid.units U)
/-- Multiplicative submonoid recovered from its units. -/
noncomputable abbrev MulUnitCoinsertionInput : Type 1 :=
  MulUnitCoinsertionData
/-- Multiplicative subgroup of ambient units. -/
noncomputable abbrev MulUnitCoinsertionOutput : Type 1 :=
  Σ x : MulUnitCoinsertionData, letI := x.m; Subgroup (Units x.M)
noncomputable abbrev MulUnitCoinsertionChosen (x : MulUnitCoinsertionInput) : MulUnitCoinsertionOutput := letI := x.m; ⟨x, ofUnits_units_gci.choice x.U x.h⟩
noncomputable abbrev MulUnitCoinsertionUnits (x : MulUnitCoinsertionInput) : MulUnitCoinsertionOutput := letI := x.m; ⟨x, Submonoid.units x.U⟩
/-- A submonoid recovered from its units. -/
structure AddUnitCoinsertionData where
  M : Type
  [m : AddMonoid M]
  U : AddSubmonoid M
  h : U ≤ AddSubgroup.ofAddUnits (AddSubmonoid.addUnits U)
/-- Additive submonoid recovered from its units. -/
noncomputable abbrev AddUnitCoinsertionInput : Type 1 :=
  AddUnitCoinsertionData
/-- Additive subgroup of ambient units. -/
noncomputable abbrev AddUnitCoinsertionOutput : Type 1 :=
  Σ x : AddUnitCoinsertionData, letI := x.m; AddSubgroup (AddUnits x.M)
noncomputable abbrev AddUnitCoinsertionChosen (x : AddUnitCoinsertionInput) : AddUnitCoinsertionOutput := letI := x.m; ⟨x, ofAddUnits_addUnits_gci.choice x.U x.h⟩
noncomputable abbrev AddUnitCoinsertionUnits (x : AddUnitCoinsertionInput) : AddUnitCoinsertionOutput := letI := x.m; ⟨x, AddSubmonoid.addUnits x.U⟩
end
section
open CategoryTheory
/-- A marked point in a commutative monoid. -/
structure MulCommutativeConjugacyData where
  M : Type
  [m : CommMonoid M]
  v : M
/-- Marked commutative multiplicative monoid. -/
noncomputable abbrev MulCommutativeConjugacyInput : Type 1 :=
  MulCommutativeConjugacyData
/-- Multiplicative conjugacy class of a marked monoid. -/
noncomputable abbrev MulCommutativeConjugacyOutput : Type 1 :=
  Σ x : MulCommutativeConjugacyData, letI := x.m; ConjClasses x.M
noncomputable abbrev MulCommutativeConjugacyVia (x : MulCommutativeConjugacyInput) : MulCommutativeConjugacyOutput := letI := x.m; ⟨x, ConjClasses.mkEquiv x.v⟩
noncomputable abbrev MulCommutativeConjugacyClass (x : MulCommutativeConjugacyInput) : MulCommutativeConjugacyOutput := letI := x.m; ⟨x, ConjClasses.mk x.v⟩
/-- A marked point in a commutative monoid. -/
structure AddCommutativeConjugacyData where
  M : Type
  [m : AddCommMonoid M]
  v : M
/-- Marked commutative additive monoid. -/
noncomputable abbrev AddCommutativeConjugacyInput : Type 1 :=
  AddCommutativeConjugacyData
/-- Additive conjugacy class of a marked monoid. -/
noncomputable abbrev AddCommutativeConjugacyOutput : Type 1 :=
  Σ x : AddCommutativeConjugacyData, letI := x.m; AddConjClasses x.M
noncomputable abbrev AddCommutativeConjugacyVia (x : AddCommutativeConjugacyInput) : AddCommutativeConjugacyOutput := letI := x.m; ⟨x, AddConjClasses.mkEquiv x.v⟩
noncomputable abbrev AddCommutativeConjugacyClass (x : AddCommutativeConjugacyInput) : AddCommutativeConjugacyOutput := letI := x.m; ⟨x, AddConjClasses.mk x.v⟩
end
section
open CategoryTheory
/-- A point of a subring of a ring carrying a partial order. -/
structure OrderedSubringPoint where
  R : Type
  [r : Ring R]
  [o : PartialOrder R]
  U : Subring R
  v : U
/-- Marked subring of a ring carrying a partial order. -/
noncomputable abbrev OrderedSubringPointInput : Type 1 :=
  OrderedSubringPoint
/-- Point of the ambient ordered carrier. -/
noncomputable abbrev OrderedSubringPointOutput : Type 1 :=
  Σ x : OrderedSubringPoint, x.R
noncomputable abbrev OrderedSubringPointVia (x : OrderedSubringPointInput) : OrderedSubringPointOutput := letI := x.r; letI := x.o; ⟨x,Subring.orderedSubtype x.U x.v⟩
noncomputable abbrev OrderedSubringPointDirect (x : OrderedSubringPointInput) : OrderedSubringPointOutput := letI := x.r; ⟨x,x.U.subtype x.v⟩
end
section
open CategoryTheory
/-- A marked element of a finitely generated submodule. -/
structure FiniteStagePoint where
  R : Type
  M : Type
  [r : Semiring R]
  [m : AddCommMonoid M]
  [a : Module R M]
  N : {N : Submodule R M // N.FG}
  v : N.1
/-- Point of a finitely generated submodule. -/
noncomputable abbrev FiniteStageInput : Type 1 :=
  FiniteStagePoint
/-- Value in the ambient module. -/
noncomputable abbrev FiniteStageOutput : Type 1 :=
  Σ x : FiniteStagePoint, x.M
noncomputable abbrev FiniteStageVia (x : FiniteStageInput) : FiniteStageOutput := letI := x.r; letI := x.m; letI := x.a; letI := Classical.typeDecidableEq (Submodule x.R x.M); ⟨x,Module.fgSystem.equiv x.R x.M (Module.DirectLimit.of x.R _ _ (Module.fgSystem x.R x.M) x.N x.v)⟩
noncomputable abbrev FiniteStageValue (x : FiniteStageInput) : FiniteStageOutput := ⟨x,x.v.val⟩
end
section
open CategoryTheory
set_option backward.isDefEq.respectTransparency false
/-- A linear map and a change of codomain, with a second scalar action on the source. -/
structure DomainActionTransport where
  R : Type
  S : Type
  M : Type
  N : Type
  P : Type
  [r : Semiring R]
  [s : Semiring S]
  [m : AddCommMonoid M]
  [n : AddCommMonoid N]
  [p : AddCommMonoid P]
  [a : Module R M]
  [b : Module R N]
  [c : Module R P]
  [d : Module S M]
  [e : SMulCommClass R S M]
  f : M →ₗ[R] N
  g : N ≃ₗ[R] P
/-- Change of codomain for a domain action. -/
noncomputable abbrev DomainActionInput : Type 1 :=
  DomainActionTransport
/-- Map to the changed codomain. -/
noncomputable abbrev DomainActionOutput : Type 1 :=
  Σ x : DomainActionTransport, letI := x.r; letI := x.s; letI := x.m; letI := x.n; letI := x.p; letI := x.a; letI := x.b; letI := x.c; letI := x.d; letI := x.e; x.M →ₗ[x.R] x.P
noncomputable abbrev DomainActionVia (x : DomainActionInput) : DomainActionOutput := letI := x.r; letI := x.s; letI := x.m; letI := x.n; letI := x.p; letI := x.a; letI := x.b; letI := x.c; letI := x.d; letI := x.e; ⟨x,(LinearEquiv.domMulActCongrRight (S := x.S) (M₁ := x.M) (σ₁₁' := RingHom.id x.R) (σ₁₂' := RingHom.id x.R) x.g).toLinearMap x.f⟩
noncomputable abbrev DomainActionDirect (x : DomainActionInput) : DomainActionOutput := letI := x.r; letI := x.s; letI := x.m; letI := x.n; letI := x.p; letI := x.a; letI := x.b; letI := x.c; letI := x.d; letI := x.e; ⟨x,x.g.toLinearMap.comp x.f⟩
end
section
open CategoryTheory
/-- A point in a product equipped with the circle operation. -/
structure QuasiProductPiData where
  I : Type
  A : I → Type
  [m : ∀ i, NonUnitalSemiring (A i)]
  v : PreQuasiregular (∀ i, A i)
/-- Point of a circle monoid on an indexed product. -/
noncomputable abbrev QuasiProductPiInput : Type 1 :=
  QuasiProductPiData
/-- Coordinate tuple for the indexed product of circle monoids. -/
noncomputable abbrev QuasiProductPiOutput : Type 1 :=
  Σ x : QuasiProductPiData, (∀ i, PreQuasiregular (x.A i))
noncomputable abbrev QuasiProductPiVia (x : QuasiProductPiInput) : QuasiProductPiOutput := letI := x.m; ⟨x,PreQuasiregular.toPi x.A x.v⟩
noncomputable abbrev QuasiProductPiDirect (x : QuasiProductPiInput) : QuasiProductPiOutput := letI := x.m; ⟨x,fun i => .mk (x.v.val i)⟩
/-- A point in a product equipped with the circle operation. -/
structure QuasiProductProdData where
  A : Type
  B : Type
  [m : NonUnitalSemiring A]
  [n : NonUnitalSemiring B]
  v : PreQuasiregular (A × B)
/-- Point of a circle monoid on a binary product. -/
noncomputable abbrev QuasiProductProdInput : Type 1 :=
  QuasiProductProdData
/-- Coordinate tuple for the binary product of circle monoids. -/
noncomputable abbrev QuasiProductProdOutput : Type 1 :=
  Σ x : QuasiProductProdData, PreQuasiregular x.A × PreQuasiregular x.B
noncomputable abbrev QuasiProductProdVia (x : QuasiProductProdInput) : QuasiProductProdOutput := letI := x.m; letI := x.n; ⟨x,PreQuasiregular.toProd x.A x.B x.v⟩
noncomputable abbrev QuasiProductProdDirect (x : QuasiProductProdInput) : QuasiProductProdOutput := letI := x.m; letI := x.n; ⟨x,⟨.mk x.v.val.1,.mk x.v.val.2⟩⟩
end
section
open CategoryTheory
/-- A homogeneous linear recurrence over a commutative semiring and a solution. -/
structure RecurrenceSolutionData where
  R : Type
  [r : CommSemiring R]
  E : LinearRecurrence R
  u : E.solSpace
/-- Solution of a marked linear recurrence. -/
noncomputable abbrev RecurrenceSolutionInput : Type 1 :=
  RecurrenceSolutionData
/-- Tuple of recurrence coordinates. -/
noncomputable abbrev RecurrenceSolutionOutput : Type 1 :=
  Σ x : RecurrenceSolutionData, letI := x.r; Fin x.E.order → x.R
noncomputable abbrev RecurrenceAdvanceCoordinates (x : RecurrenceSolutionInput) : RecurrenceSolutionOutput := letI := x.r; ⟨x,LinearRecurrence.tupleSucc x.E (⇑((LinearRecurrence.basis x.E).repr x.u))⟩
noncomputable abbrev RecurrenceAdvanceInit (x : RecurrenceSolutionInput) : RecurrenceSolutionOutput := letI := x.r; ⟨x,LinearRecurrence.tupleSucc x.E (LinearRecurrence.toInit x.E x.u)⟩
end
section
open CategoryTheory
/-- Pair of elements in a free abelian group. -/
noncomputable abbrev AbelianCoefficientInput : Type 1 :=
  Σ X : Type, FreeAbelianGroup X × FreeAbelianGroup X
/-- Integer coefficient vector on a generating type. -/
noncomputable abbrev AbelianCoefficientOutput : Type 1 :=
  Σ X : Type, X →₀ ℤ
noncomputable abbrev AbelianCoefficientSum (x : AbelianCoefficientInput) : AbelianCoefficientOutput := ⟨x.1,FreeAbelianGroup.equivFinsupp x.1 (x.2.1 + x.2.2)⟩
noncomputable abbrev AbelianCoefficientAdd (x : AbelianCoefficientInput) : AbelianCoefficientOutput := ⟨x.1,FreeAbelianGroup.equivFinsupp x.1 x.2.1 + FreeAbelianGroup.equivFinsupp x.1 x.2.2⟩
end
section
open CategoryTheory
/-- A function on generators respecting the relations and a chosen generator. -/
structure MulPresentedGeneratorData where
  X : Type
  M : Type
  [m : Monoid M]
  rel : FreeMonoid X → FreeMonoid X → Prop
  f : X → M
  h : ∀ a b, rel a b → FreeMonoid.lift f a = FreeMonoid.lift f b
  v : X
/-- Marked solution of a multiplicative monoid presentation. -/
noncomputable abbrev MulPresentedGeneratorInput : Type 1 :=
  MulPresentedGeneratorData
/-- Generator value in the multiplicative target. -/
noncomputable abbrev MulPresentedGeneratorOutput : Type 1 :=
  Σ x : MulPresentedGeneratorData, x.M
noncomputable abbrev MulPresentedGeneratorLift (x : MulPresentedGeneratorInput) : MulPresentedGeneratorOutput := letI := x.m; ⟨x,PresentedMonoid.lift x.f x.h (PresentedMonoid.of x.rel x.v)⟩
noncomputable abbrev MulPresentedGeneratorGiven (x : MulPresentedGeneratorInput) : MulPresentedGeneratorOutput := ⟨x,x.f x.v⟩
/-- A function on generators respecting the relations and a chosen generator. -/
structure AddPresentedGeneratorData where
  X : Type
  M : Type
  [m : AddMonoid M]
  rel : FreeAddMonoid X → FreeAddMonoid X → Prop
  f : X → M
  h : ∀ a b, rel a b → FreeAddMonoid.lift f a = FreeAddMonoid.lift f b
  v : X
/-- Marked solution of an additive monoid presentation. -/
noncomputable abbrev AddPresentedGeneratorInput : Type 1 :=
  AddPresentedGeneratorData
/-- Generator value in the additive target. -/
noncomputable abbrev AddPresentedGeneratorOutput : Type 1 :=
  Σ x : AddPresentedGeneratorData, x.M
noncomputable abbrev AddPresentedGeneratorLift (x : AddPresentedGeneratorInput) : AddPresentedGeneratorOutput := letI := x.m; ⟨x,PresentedAddMonoid.lift x.f x.h (PresentedAddMonoid.of x.rel x.v)⟩
noncomputable abbrev AddPresentedGeneratorGiven (x : AddPresentedGeneratorInput) : AddPresentedGeneratorOutput := ⟨x,x.f x.v⟩
end
section
open CategoryTheory
/-- A map from a magma into a semiring algebra preserving the binary operation. -/
structure MulMagmaExtensionData where
  R : Type
  A : Type
  M : Type
  [r : CommSemiring R]
  [a : Semiring A]
  [m : Mul M]
  [l : Algebra R A]
  f : M →ₙ* A
/-- Representation of a multiplicative magma in an algebra. -/
noncomputable abbrev MulMagmaExtensionInput : Type 1 :=
  MulMagmaExtensionData
/-- Map from the multiplicative magma. -/
noncomputable abbrev MulMagmaExtensionOutput : Type 1 :=
  Σ x : MulMagmaExtensionData, letI := x.r; letI := x.a; letI := x.m; letI := x.l; x.M →ₙ* x.A
noncomputable abbrev MulMagmaExtensionVia (x : MulMagmaExtensionInput) : MulMagmaExtensionOutput := letI := x.r; letI := x.a; letI := x.m; letI := x.l; ⟨x,(MonoidAlgebra.liftMagma x.R (M := x.M) (A := x.A)).symm ((MonoidAlgebra.liftMagma x.R (M := x.M) (A := x.A)) x.f)⟩
noncomputable abbrev MulMagmaExtensionMap (x : MulMagmaExtensionInput) : MulMagmaExtensionOutput := ⟨x,x.f⟩
/-- A map from a magma into a semiring algebra preserving the binary operation. -/
structure AddMagmaExtensionData where
  R : Type
  A : Type
  M : Type
  [r : CommSemiring R]
  [a : Semiring A]
  [m : Add M]
  [l : Algebra R A]
  f : Multiplicative M →ₙ* A
/-- Representation of an additive magma in an algebra. -/
noncomputable abbrev AddMagmaExtensionInput : Type 1 :=
  AddMagmaExtensionData
/-- Map from the additive magma. -/
noncomputable abbrev AddMagmaExtensionOutput : Type 1 :=
  Σ x : AddMagmaExtensionData, letI := x.r; letI := x.a; letI := x.m; letI := x.l; Multiplicative x.M →ₙ* x.A
noncomputable abbrev AddMagmaExtensionVia (x : AddMagmaExtensionInput) : AddMagmaExtensionOutput := letI := x.r; letI := x.a; letI := x.m; letI := x.l; ⟨x,(AddMonoidAlgebra.liftMagma x.R (M := x.M) (A := x.A)).symm ((AddMonoidAlgebra.liftMagma x.R (M := x.M) (A := x.A)) x.f)⟩
noncomputable abbrev AddMagmaExtensionMap (x : AddMagmaExtensionInput) : AddMagmaExtensionOutput := ⟨x,x.f⟩
end
section
open CategoryTheory
/-- A monoid automorphism and a monomial. -/
structure MulMonomialTransportData where
  R : Type
  M : Type
  [r : CommSemiring R]
  [m : Monoid M]
  e : MulAut M
  v : M
  c : R
/-- Change of index for a multiplicative monoid algebra. -/
noncomputable abbrev MulMonomialTransportInput : Type 1 :=
  MulMonomialTransportData
/-- Element of the multiplicative index algebra. -/
noncomputable abbrev MulMonomialTransportOutput : Type 1 :=
  Σ x : MulMonomialTransportData, letI := x.r; letI := x.m; MonoidAlgebra x.R x.M
noncomputable abbrev MulMonomialTransportVia (x : MulMonomialTransportInput) : MulMonomialTransportOutput := letI := x.r; letI := x.m; ⟨x,(MonoidAlgebra.domCongrAut (R := x.R) (A := x.R) x.e) (MonoidAlgebra.single x.v x.c)⟩
noncomputable abbrev MulMonomialTransportDirect (x : MulMonomialTransportInput) : MulMonomialTransportOutput := letI := x.r; letI := x.m; ⟨x,MonoidAlgebra.single (x.e x.v) x.c⟩
/-- A monoid automorphism and a monomial. -/
structure AddMonomialTransportData where
  R : Type
  M : Type
  [r : CommSemiring R]
  [m : AddMonoid M]
  e : AddAut M
  v : M
  c : R
/-- Change of index for an additive monoid algebra. -/
noncomputable abbrev AddMonomialTransportInput : Type 1 :=
  AddMonomialTransportData
/-- Element of the additive index algebra. -/
noncomputable abbrev AddMonomialTransportOutput : Type 1 :=
  Σ x : AddMonomialTransportData, letI := x.r; letI := x.m; AddMonoidAlgebra x.R x.M
noncomputable abbrev AddMonomialTransportVia (x : AddMonomialTransportInput) : AddMonomialTransportOutput := letI := x.r; letI := x.m; ⟨x,(Additive.toMul (AddMonoidAlgebra.domCongrAut x.R x.R x.e)) (AddMonoidAlgebra.single x.v x.c)⟩
noncomputable abbrev AddMonomialTransportDirect (x : AddMonomialTransportInput) : AddMonomialTransportOutput := letI := x.r; letI := x.m; ⟨x,AddMonoidAlgebra.single (x.e x.v) x.c⟩
end
section
open CategoryTheory
/-- A grading on an additive monoid algebra and a monomial. -/
structure GradedMonomialData where
  R : Type
  M : Type
  I : Type
  [r : CommSemiring R]
  [m : AddMonoid M]
  [i : AddMonoid I]
  [d : DecidableEq I]
  f : M →+ I
  v : M
  c : R
/-- Monomial in a graded additive monoid algebra. -/
noncomputable abbrev GradedMonomialInput : Type 1 :=
  GradedMonomialData
/-- Tuple of graded monoid algebra components. -/
noncomputable abbrev GradedMonomialOutput : Type 1 :=
  Σ x : GradedMonomialData, letI := x.r; letI := x.m; letI := x.i; letI := x.d; DirectSum x.I (fun i => ↥(AddMonoidAlgebra.gradeBy x.R x.f i))
noncomputable abbrev GradedMonomialDecompose (x : GradedMonomialInput) : GradedMonomialOutput := letI := x.r; letI := x.m; letI := x.i; letI := x.d; ⟨x, AddMonoidAlgebra.decomposeAux x.f (AddMonoidAlgebra.single x.v x.c)⟩
noncomputable abbrev GradedMonomialDegree (x : GradedMonomialInput) : GradedMonomialOutput := letI := x.r; letI := x.m; letI := x.i; letI := x.d; ⟨x, DirectSum.of (fun i => AddMonoidAlgebra.gradeBy x.R x.f i) (x.f x.v) ⟨AddMonoidAlgebra.single x.v x.c, AddMonoidAlgebra.single_mem_gradeBy _ _ _⟩⟩
end
section
open CategoryTheory
/-- A polynomial-like element with two exponents for a coefficient shift. -/
structure CoefficientShiftData where
  R : Type
  M : Type
  [r : Semiring R]
  [m : AddCommMonoid M]
  [a : IsCancelAdd M]
  f : AddMonoidAlgebra R M
  i : M
  j : M
/-- Coefficient shift in an additive monoid algebra. -/
noncomputable abbrev CoefficientShiftInput : Type 1 :=
  CoefficientShiftData
/-- Coefficient of the shifted sum. -/
noncomputable abbrev CoefficientShiftOutput : Type 1 :=
  Σ x : CoefficientShiftData, x.R
noncomputable abbrev CoefficientShiftApplied (x : CoefficientShiftInput) : CoefficientShiftOutput := letI := x.r; letI := x.m; letI := x.a; ⟨x, (AddMonoidAlgebra.divOfHom (Multiplicative.ofAdd x.i) x.f).coeff x.j⟩
noncomputable abbrev CoefficientShiftDirect (x : CoefficientShiftInput) : CoefficientShiftOutput := letI := x.r; letI := x.m; letI := x.a; ⟨x,x.f.coeff (x.i + x.j)⟩
end
section
open CategoryTheory
/-- A submodule invariant under the monoid generators. -/
structure PlainStableModuleData where
  R : Type
  G : Type
  V : Type
  [r : CommSemiring R]
  [g : Monoid G]
  [v : AddCommMonoid V]
  [a : Module R V]
  [b : Module (MonoidAlgebra R G) V]
  [c : IsScalarTower R (MonoidAlgebra R G) V]
  U : Submodule R V
  h : ∀ (g : G) (v : V), v ∈ U → MonoidAlgebra.of R G g • v ∈ U
/-- Stable submodule for an ordinary monoid algebra. -/
noncomputable abbrev PlainStableModuleInput : Type 1 :=
  PlainStableModuleData
/-- Carrier for the ordinary monoid algebra action. -/
noncomputable abbrev PlainStableModuleOutput : Type 1 :=
  Σ x : PlainStableModuleData, Set x.V
noncomputable abbrev PlainStableModuleExtension (x : PlainStableModuleInput) : PlainStableModuleOutput := letI := x.r; letI := x.g; letI := x.v; letI := x.a; letI := x.b; letI := x.c; ⟨x, (MonoidAlgebra.submoduleOfSMulMem x.U x.h : Set x.V)⟩
noncomputable abbrev PlainStableModuleOriginal (x : PlainStableModuleInput) : PlainStableModuleOutput := letI := x.r; letI := x.g; letI := x.v; letI := x.a; letI := x.b; letI := x.c; ⟨x, (x.U : Set x.V)⟩
/-- A submodule invariant under the monoid generators. -/
structure SkewStableModuleData where
  R : Type
  G : Type
  V : Type
  [r : Semiring R]
  [g : Monoid G]
  [s : MulSemiringAction G R]
  [v : AddCommMonoid V]
  [a : Module R V]
  [b : Module (SkewMonoidAlgebra R G) V]
  [c : IsScalarTower R (SkewMonoidAlgebra R G) V]
  U : Submodule R V
  h : ∀ (g : G) (v : V), v ∈ U → SkewMonoidAlgebra.of R G g • v ∈ U
/-- Stable submodule for a skew monoid algebra. -/
noncomputable abbrev SkewStableModuleInput : Type 1 :=
  SkewStableModuleData
/-- Carrier for the skew monoid algebra action. -/
noncomputable abbrev SkewStableModuleOutput : Type 1 :=
  Σ x : SkewStableModuleData, Set x.V
noncomputable abbrev SkewStableModuleExtension (x : SkewStableModuleInput) : SkewStableModuleOutput := letI := x.r; letI := x.g; letI := x.s; letI := x.v; letI := x.a; letI := x.b; letI := x.c; ⟨x, (SkewMonoidAlgebra.submoduleOfSmulMem x.U x.h : Set x.V)⟩
noncomputable abbrev SkewStableModuleOriginal (x : SkewStableModuleInput) : SkewStableModuleOutput := letI := x.r; letI := x.g; letI := x.s; letI := x.v; letI := x.a; letI := x.b; letI := x.c; ⟨x, (x.U : Set x.V)⟩
end
section
open CategoryTheory
/-- A linear map intertwining the monoid generators and a point of its source. -/
structure IntertwiningMonoidPoint where
  R : Type
  G : Type
  V : Type
  W : Type
  [r : CommSemiring R]
  [g : Monoid G]
  [v : AddCommMonoid V]
  [w : AddCommMonoid W]
  [a : Module R V]
  [b : Module R W]
  [c : Module (MonoidAlgebra R G) V]
  [d : Module (MonoidAlgebra R G) W]
  [e : IsScalarTower R (MonoidAlgebra R G) V]
  [j : IsScalarTower R (MonoidAlgebra R G) W]
  f : V →ₗ[R] W
  h : ∀ (g : G) (v : V), f (MonoidAlgebra.single g (1 : R) • v) = MonoidAlgebra.single g (1 : R) • f v
  y : V
/-- Marked linear map intertwining monoid generators. -/
noncomputable abbrev IntertwiningMonoidInput : Type 1 :=
  IntertwiningMonoidPoint
/-- Value of an intertwining map. -/
noncomputable abbrev IntertwiningMonoidOutput : Type 1 :=
  Σ x : IntertwiningMonoidPoint, x.W
noncomputable abbrev IntertwiningMonoidVia (x : IntertwiningMonoidInput) : IntertwiningMonoidOutput := letI := x.r; letI := x.g; letI := x.v; letI := x.w; letI := x.a; letI := x.b; letI := x.c; letI := x.d; letI := x.e; letI := x.j; ⟨x, MonoidAlgebra.equivariantOfLinearOfComm (M := x.G) x.f x.h x.y⟩
noncomputable abbrev IntertwiningMonoidOriginal (x : IntertwiningMonoidInput) : IntertwiningMonoidOutput := letI := x.r; letI := x.g; letI := x.v; letI := x.w; letI := x.a; letI := x.b; letI := x.c; letI := x.d; letI := x.e; letI := x.j; ⟨x,x.f x.y⟩
end
section
open CategoryTheory
/-- A trivial square-zero extension of a commutative ring by a central bimodule. -/
structure CentralSquareZeroData where
  R : Type
  M : Type
  [r : CommRing R]
  [m : AddCommGroup M]
  [a : Module R M]
  [b : Module Rᵐᵒᵖ M]
  [c : IsCentralScalar R M]
/-- Trivial square zero extension by a central bimodule. -/
noncomputable abbrev CentralSquareZeroInput : Type 1 :=
  CentralSquareZeroData
/-- Ideal in the central square zero extension. -/
noncomputable abbrev CentralSquareZeroOutput : Type 1 :=
  Σ x : CentralSquareZeroData, letI := x.r; letI := x.m; letI := x.a; letI := x.b; letI := x.c; Ideal (TrivSqZeroExt x.R x.M)
noncomputable abbrev CentralSquareZeroSquare (x : CentralSquareZeroInput) : CentralSquareZeroOutput := letI := x.r; letI := x.m; letI := x.a; letI := x.b; letI := x.c; ⟨x,TrivSqZeroExt.kerIdeal x.R x.M ^ 2⟩
noncomputable abbrev CentralSquareZeroBot (x : CentralSquareZeroInput) : CentralSquareZeroOutput := letI := x.r; letI := x.m; letI := x.a; letI := x.b; letI := x.c; ⟨x,⊥⟩
end
section
open CategoryTheory
/-- An element with invertible first component in a square-zero extension. -/
structure SquareZeroInvertibility where
  R : Type
  M : Type
  [r : Ring R]
  [m : AddCommGroup M]
  [a : Module R M]
  [b : Module Rᵐᵒᵖ M]
  [c : SMulCommClass R Rᵐᵒᵖ M]
  v : TrivSqZeroExt R M
  i : Invertible v.fst
/-- Unit lifted through a trivial square zero extension. -/
noncomputable abbrev SquareZeroInvertibilityInput : Type 1 :=
  SquareZeroInvertibility
/-- Value in the base of a square zero extension. -/
noncomputable abbrev SquareZeroInvertibilityOutput : Type 1 :=
  Σ x : SquareZeroInvertibility, x.R
noncomputable abbrev SquareZeroInvertibilityLift (x : SquareZeroInvertibilityInput) : SquareZeroInvertibilityOutput := letI := x.r; letI := x.m; letI := x.a; letI := x.b; letI := x.c; ⟨x,((TrivSqZeroExt.invertibleEquivInvertibleFst x.v).symm x.i).invOf.fst⟩
noncomputable abbrev SquareZeroInvertibilityBase (x : SquareZeroInvertibilityInput) : SquareZeroInvertibilityOutput := letI := x.r; letI := x.m; letI := x.a; letI := x.b; letI := x.c; ⟨x,x.i.invOf⟩
end
section
open CategoryTheory
/-- A homomorphism out of a trivial square-zero extension of a commutative ring. -/
structure SquareZeroHomomorphism where
  R : Type
  M : Type
  A : Type
  [r : CommRing R]
  [m : AddCommGroup M]
  [a : Module R M]
  [b : Module Rᵐᵒᵖ M]
  [c : IsCentralScalar R M]
  [t : Ring A]
  [u : Algebra R A]
  f : TrivSqZeroExt R M →ₐ[R] A
/-- Homomorphism from a central square zero extension. -/
noncomputable abbrev SquareZeroHomInput : Type 1 :=
  SquareZeroHomomorphism
/-- Linear part of a square zero homomorphism. -/
noncomputable abbrev SquareZeroHomOutput : Type 1 :=
  Σ x : SquareZeroHomomorphism, letI := x.r; letI := x.m; letI := x.a; letI := x.b; letI := x.c; letI := x.t; letI := x.u; x.M →ₗ[x.R] x.A
noncomputable abbrev SquareZeroHomPair (x : SquareZeroHomInput) : SquareZeroHomOutput := letI := x.r; letI := x.m; letI := x.a; letI := x.b; letI := x.c; letI := x.t; letI := x.u; ⟨x,(TrivSqZeroExt.liftEquiv.symm x.f).val.2⟩
noncomputable abbrev SquareZeroHomComm (x : SquareZeroHomInput) : SquareZeroHomOutput := letI := x.r; letI := x.m; letI := x.a; letI := x.b; letI := x.c; letI := x.t; letI := x.u; ⟨x,(TrivSqZeroExt.liftEquivOfComm.symm x.f).val⟩
end
section JBGrpCatConeFactoringModels
open CategoryTheory CategoryTheory.Limits
/-- a cone on a small diagram of multiplicative groups with a marked index -/
abbrev JBGrpCatConeFactor : Type _ := Σ J : Type, Σ j : SmallCategory J, letI := j; Σ F : J ⥤ GrpCat.{0}, Cone F × J
noncomputable abbrev JBGrpCatConeFactorProperty (x : JBGrpCatConeFactor) : Prop := by
  rcases x with ⟨J,j,F,t,i⟩
  exact (GrpCat.limitConeIsLimit F).lift t ≫ (GrpCat.limitCone F).π.app i = t.π.app i
/-- a cone on a small diagram of additive groups with a marked index -/
abbrev JBAddGrpCatConeFactor : Type _ := Σ J : Type, Σ j : SmallCategory J, letI := j; Σ F : J ⥤ AddGrpCat.{0}, Cone F × J
noncomputable abbrev JBAddGrpCatConeFactorProperty (x : JBAddGrpCatConeFactor) : Prop := by
  rcases x with ⟨J,j,F,t,i⟩
  exact (AddGrpCat.limitConeIsLimit F).lift t ≫ (AddGrpCat.limitCone F).π.app i = t.π.app i
end JBGrpCatConeFactoringModels
section JBMonCatConeFactoringModels
open CategoryTheory CategoryTheory.Limits
/-- a cone on a small diagram of multiplicative monoids with a marked index -/
abbrev JBMonCatConeFactor : Type _ := Σ J : Type, Σ j : SmallCategory J, letI := j; Σ F : J ⥤ MonCat.{0}, Cone F × J
noncomputable abbrev JBMonCatConeFactorProperty (x : JBMonCatConeFactor) : Prop := by
  rcases x with ⟨J,j,F,t,i⟩
  exact (MonCat.HasLimits.limitConeIsLimit F).lift t ≫ (MonCat.HasLimits.limitCone F).π.app i = t.π.app i
/-- a cone on a small diagram of additive monoids with a marked index -/
abbrev JBAddMonCatConeFactor : Type _ := Σ J : Type, Σ j : SmallCategory J, letI := j; Σ F : J ⥤ AddMonCat.{0}, Cone F × J
noncomputable abbrev JBAddMonCatConeFactorProperty (x : JBAddMonCatConeFactor) : Prop := by
  rcases x with ⟨J,j,F,t,i⟩
  exact (AddMonCat.HasLimits.limitConeIsLimit F).lift t ≫ (AddMonCat.HasLimits.limitCone F).π.app i = t.π.app i
end JBMonCatConeFactoringModels
section JBCommMonCatConeFactoringModels
open CategoryTheory CategoryTheory.Limits
/-- a cone on a small diagram of multiplicative commutative monoids with a marked index -/
abbrev JBCommMonCatConeFactor : Type _ := Σ J : Type, Σ j : SmallCategory J, letI := j; Σ F : J ⥤ CommMonCat.{0}, Cone F × J
noncomputable abbrev JBCommMonCatConeFactorProperty (x : JBCommMonCatConeFactor) : Prop := by
  rcases x with ⟨J,j,F,t,i⟩
  exact (CommMonCat.limitConeIsLimit F).lift t ≫ (CommMonCat.limitCone F).π.app i = t.π.app i
/-- a cone on a small diagram of additive commutative monoids with a marked index -/
abbrev JBAddCommMonCatConeFactor : Type _ := Σ J : Type, Σ j : SmallCategory J, letI := j; Σ F : J ⥤ AddCommMonCat.{0}, Cone F × J
noncomputable abbrev JBAddCommMonCatConeFactorProperty (x : JBAddCommMonCatConeFactor) : Prop := by
  rcases x with ⟨J,j,F,t,i⟩
  exact (AddCommMonCat.limitConeIsLimit F).lift t ≫ (AddCommMonCat.limitCone F).π.app i = t.π.app i
end JBCommMonCatConeFactoringModels
section JBIntermediateFieldClosureChoicesModels
open Polynomial
/-- an intermediate field of a field extension -/
abbrev JBIntermediateFieldChoice : Type _ := Σ K : Type, Σ k : Field K, letI := k; Σ L : Type, Σ l : Field L, letI := l; Σ b : Algebra K L, letI := b; IntermediateField K L
noncomputable abbrev JBIntermediateFieldChoiceProperty (x : JBIntermediateFieldChoice) : Prop := by
  rcases x with ⟨K,k,L,l,b,S⟩
  exact IntermediateField.gi.choice (S : Set L) (le_of_eq (congrArg (fun T : IntermediateField K L => (T : Set L)) (IntermediateField.gi.l_u_eq S))) = S
end JBIntermediateFieldClosureChoicesModels
section JBSerreRelationFamiliesModels
open LieAlgebra
/-- a coefficient ring, an integer matrix and two indices for the Cartan bracket relation -/
abbrev JBSerreHH : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ B : Type, Σ d : DecidableEq B, letI := d; Σ _ : Matrix B B ℤ, B × B
noncomputable abbrev JBSerreHHProperty (x : JBSerreHH) : Prop := by
  rcases x with ⟨R,r,B,d,A,b⟩
  exact CartanMatrix.Relations.HH R b ∈ CartanMatrix.Relations.toSet R A
/-- a coefficient ring, an integer matrix and two indices for the mixed root bracket relation -/
abbrev JBSerreEF : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ B : Type, Σ d : DecidableEq B, letI := d; Σ _ : Matrix B B ℤ, B × B
noncomputable abbrev JBSerreEFProperty (x : JBSerreEF) : Prop := by
  rcases x with ⟨R,r,B,d,A,b⟩
  exact CartanMatrix.Relations.EF R b ∈ CartanMatrix.Relations.toSet R A
/-- a coefficient ring, an integer matrix and two indices for the positive weight relation -/
abbrev JBSerreHE : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ B : Type, Σ d : DecidableEq B, letI := d; Σ _ : Matrix B B ℤ, B × B
noncomputable abbrev JBSerreHEProperty (x : JBSerreHE) : Prop := by
  rcases x with ⟨R,r,B,d,A,b⟩
  exact CartanMatrix.Relations.HE R A b ∈ CartanMatrix.Relations.toSet R A
/-- a coefficient ring, an integer matrix and two indices for the negative weight relation -/
abbrev JBSerreHF : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ B : Type, Σ d : DecidableEq B, letI := d; Σ _ : Matrix B B ℤ, B × B
noncomputable abbrev JBSerreHFProperty (x : JBSerreHF) : Prop := by
  rcases x with ⟨R,r,B,d,A,b⟩
  exact CartanMatrix.Relations.HF R A b ∈ CartanMatrix.Relations.toSet R A
/-- a coefficient ring, an integer matrix and two indices for the positive Serre relation -/
abbrev JBSerreadE : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ B : Type, Σ d : DecidableEq B, letI := d; Σ _ : Matrix B B ℤ, B × B
noncomputable abbrev JBSerreadEProperty (x : JBSerreadE) : Prop := by
  rcases x with ⟨R,r,B,d,A,b⟩
  exact CartanMatrix.Relations.adE R A b ∈ CartanMatrix.Relations.toSet R A
/-- a coefficient ring, an integer matrix and two indices for the negative Serre relation -/
abbrev JBSerreadF : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ B : Type, Σ d : DecidableEq B, letI := d; Σ _ : Matrix B B ℤ, B × B
noncomputable abbrev JBSerreadFProperty (x : JBSerreadF) : Prop := by
  rcases x with ⟨R,r,B,d,A,b⟩
  exact CartanMatrix.Relations.adF R A b ∈ CartanMatrix.Relations.toSet R A
end JBSerreRelationFamiliesModels
section JBSerreIdealContainmentModels
open LieAlgebra
/-- a defining relation in the free Lie algebra attached to an integer matrix -/
abbrev JBSerreIdealGenerator : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ B : Type, Σ d : DecidableEq B, letI := d; Σ A : Matrix B B ℤ, ↥(CartanMatrix.Relations.toSet R A)
noncomputable abbrev JBSerreIdealGeneratorProperty (x : JBSerreIdealGenerator) : Prop := by
  rcases x with ⟨R,r,B,d,A,x⟩
  exact x.val ∈ CartanMatrix.Relations.toIdeal R A
end JBSerreIdealContainmentModels
section JBAbelianLieCharacterCoordinatesModels
open LieAlgebra
/-- a character of an abelian Lie algebra -/
abbrev JBAbelianLieCharacter : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ L : Type, Σ l : LieRing L, letI := l; Σ a : LieAlgebra R L, letI := a; Σ i : PLift (IsLieAbelian L), letI := i.down; LieCharacter R L
noncomputable abbrev JBAbelianLieCharacterProperty (x : JBAbelianLieCharacter) : Prop := by
  rcases x with ⟨R,r,L,l,a,⟨i⟩,x⟩
  exact let e := LieAlgebra.lieCharacterEquivLinearDual (R := R) (L := L); e.symm (e x) = x
/-- a pair of elements of Lie algebras over the same ring -/
abbrev JBTrivialLieSemidirect : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ L : Type, Σ l : LieRing L, letI := l; Σ a : LieAlgebra R L, letI := a; Σ K : Type, Σ k : LieRing K, letI := k; Σ b : LieAlgebra R K, letI := b; K × L
noncomputable abbrev JBTrivialLieSemidirectProperty (x : JBTrivialLieSemidirect) : Prop := by
  rcases x with ⟨R,r,L,l,a,K,k,b,x⟩
  exact let e := LieAlgebra.SemiDirectSum.prod_iso R K L; e (e.symm x) = x
end JBAbelianLieCharacterCoordinatesModels
section JBLieMatrixComparisonsModels
open LieAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
/-- a square matrix with an invertible change of basis -/
abbrev JBLieMatrixConjugation : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ N : Type, Σ f : Fintype N, letI := f; Σ d : DecidableEq N, letI := d; Σ P : Matrix N N R, Σ _ : Invertible P, Matrix N N R
noncomputable abbrev JBLieMatrixConjugationProperty (x : JBLieMatrixConjugation) : Prop := by
  rcases x with ⟨R,r,N,f,d,P,h,x⟩
  exact let e := Matrix.lieConj P h; e.symm (e x) = x
/-- a skew-adjoint matrix with its form and a change of basis -/
abbrev JBLieSkewBasis : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ N : Type, Σ f : Fintype N, letI := f; Σ d : DecidableEq N, letI := d; Σ P : Matrix N N R, Σ _ : Invertible P, Σ J : Matrix N N R, ↥(skewAdjointMatricesLieSubalgebra J)
noncomputable abbrev JBLieSkewBasisProperty (x : JBLieSkewBasis) : Prop := by
  rcases x with ⟨R,r,N,f,d,P,h,J,x⟩
  exact let e := skewAdjointMatricesLieSubalgebraEquiv J P h; e.symm (e x) = x
/-- an element of the orthogonal Lie algebra of type B with two invertible -/
abbrev JBLieOrthogonalB : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ N : Type, Σ f : Fintype N, letI := f; Σ d : DecidableEq N, letI := d; Σ i : Invertible (2 : R), letI := i; ↥(LieAlgebra.Orthogonal.typeB N R)
noncomputable abbrev JBLieOrthogonalBProperty (x : JBLieOrthogonalB) : Prop := by
  rcases x with ⟨R,r,N,f,d,i,x⟩
  exact let e := LieAlgebra.Orthogonal.typeBEquivSo' N R; e.symm (e x) = x
end JBLieMatrixComparisonsModels
section JBLieExponentialInversesModels
open LieAlgebra
/-- a nilpotent derivation of a Lie algebra with rational scalar multiplication and an element -/
abbrev JBLieNilExponent : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ L : Type, Σ l : LieRing L, letI := l; Σ a : LieAlgebra R L, letI := a; Σ i : Module ℚ L, letI := i; Σ D : LieDerivation R L L, Σ _ : PLift (IsNilpotent D.toLinearMap), L
noncomputable abbrev JBLieNilExponentProperty (x : JBLieNilExponent) : Prop := by
  rcases x with ⟨R,r,L,l,a,i,D,h,x⟩
  exact let e := LieDerivation.exp D h.down; e.symm (e x) = x
/-- a Lie derivation and two inputs -/
abbrev JBLieDerivationMap : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ L : Type, Σ l : LieRing L, letI := l; Σ a : LieAlgebra R L, letI := a; LieDerivation R L L × L × L
noncomputable abbrev JBLieDerivationMapProperty (x : JBLieDerivationMap) : Prop := by
  rcases x with ⟨R,r,L,l,a,D,x,y⟩
  exact let f := LieDerivation.Simps.apply D; f (x+y) = f x + f y
end JBLieExponentialInversesModels
section JBEnvelopingRelationPairsModels
open LieAlgebra
/-- two elements of a Lie algebra -/
abbrev JBEnvelopingRelation : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ L : Type, Σ l : LieRing L, letI := l; Σ a : LieAlgebra R L, letI := a; L × L
noncomputable abbrev JBEnvelopingRelationProperty (x : JBEnvelopingRelation) : Prop := by
  rcases x with ⟨R,r,L,l,a,x,y⟩
  exact let i := TensorAlgebra.ι R (M := L); UniversalEnvelopingAlgebra.Rel R L (i ⁅x, y⁆ + i y * i x) (i x * i y)
/-- a weight of the adjoint representation of a nilpotent Lie algebra -/
abbrev JBLieAdjointWeight : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ L : Type, Σ l : LieRing L, letI := l; Σ a : LieAlgebra R L, letI := a; Σ i : PLift (LieRing.IsNilpotent L), letI := i.down; LieModule.Weight R L L
noncomputable abbrev JBLieAdjointWeightProperty (x : JBLieAdjointWeight) : Prop := by
  rcases x with ⟨R,r,L,l,a,⟨i⟩,x⟩
  exact let e := LieModule.Weight.equivSetOfPred R L L; e.symm (e x) = x
end JBEnvelopingRelationPairsModels
section JBLieBaseChangeSumsModels
open LieAlgebra
/-- two derivations with a coefficient algebra and a Lie algebra -/
abbrev JBLieDerivationBaseSum0 : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ L : Type, Σ l : LieRing L, letI := l; Σ a : LieAlgebra R L, letI := a; Σ A : Type, Σ b : CommRing A, letI := b; Σ c : Algebra R A, letI := c; Derivation R A A × Derivation R A A
noncomputable abbrev JBLieDerivationBaseSum0Property (x : JBLieDerivationBaseSum0) : Prop := by
  rcases x with ⟨R,r,L,l,a,A,b,c,x,y⟩
  exact let f := Lie.Derivation.ofDerivation L; f (x+y) = f x + f y
/-- two derivations with a coefficient algebra and a Lie algebra -/
abbrev JBLieDerivationBaseSum1 : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ L : Type, Σ l : LieRing L, letI := l; Σ a : LieAlgebra R L, letI := a; Σ A : Type, Σ b : CommRing A, letI := b; Σ c : Algebra R A, letI := c; LieDerivation R L L × LieDerivation R L L
noncomputable abbrev JBLieDerivationBaseSum1Property (x : JBLieDerivationBaseSum1) : Prop := by
  rcases x with ⟨R,r,L,l,a,A,b,c,x,y⟩
  exact let f := Lie.Derivation.ofLieDerivation A; f (x+y) = f x + f y
end JBLieBaseChangeSumsModels
section JBGradingDerivationSumsModels
open LieAlgebra DirectSum
/-- a Lie grading, an additive weight and two points of the Lie algebra -/
abbrev JBLieGradingSum0 : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ L : Type, Σ l : LieRing L, letI := l; Σ a : LieAlgebra R L, letI := a; Σ I : Type, Σ m : AddCommMonoid I, letI := m; Σ d : DecidableEq I, letI := d; Σ V : I → Submodule R L, Σ v : GradedLieAlgebra V, letI := v; (I →+ R) × L × L
noncomputable abbrev JBLieGradingSum0Property (x : JBLieGradingSum0) : Prop := by
  rcases x with ⟨R,r,L,l,a,I,m,d,V,v,φ,x,y⟩
  exact let f := LieDerivation.ofGrading V φ; f (x+y) = f x + f y
/-- a Lie grading, an additive weight and two points of the sum of the homogeneous components -/
abbrev JBLieGradingSum1 : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ L : Type, Σ l : LieRing L, letI := l; Σ a : LieAlgebra R L, letI := a; Σ I : Type, Σ m : AddCommMonoid I, letI := m; Σ d : DecidableEq I, letI := d; Σ V : I → Submodule R L, Σ v : GradedLieAlgebra V, letI := v; (I →+ R) × (⨁ i, V i) × (⨁ i, V i)
noncomputable abbrev JBLieGradingSum1Property (x : JBLieGradingSum1) : Prop := by
  rcases x with ⟨R,r,L,l,a,I,m,d,V,v,φ,x,y⟩
  exact let f := LieDerivation.ofGradingSum V φ; f (x+y) = f x + f y
end JBGradingDerivationSumsModels
section JBAdjointDirectSumComponentsModels
open LieAlgebra
/-- an index and an element of the corresponding copy of the adjoint module -/
abbrev JBLieAdjointComponent : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ L : Type, Σ l : LieRing L, letI := l; Σ a : LieAlgebra R L, letI := a; Σ I : Type, Σ d : DecidableEq I, letI := d; I × L
noncomputable abbrev JBLieAdjointComponentProperty (x : JBLieAdjointComponent) : Prop := by
  rcases x with ⟨R,r,L,l,a,I,d,i,x⟩
  exact DirectSum.lieModuleComponent R I L (fun _ => L) i (DirectSum.lieModuleOf R I L (fun _ => L) i x) = x
end JBAdjointDirectSumComponentsModels
section JBLieCocycleTranslationsModels
open LieAlgebra LieModule.Cohomology
/-- an element of an extension by a two-cocycle together with a second cocycle differing by the coboundary of a given one-cochain -/
abbrev JBLieCocycleChange : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ L : Type, Σ l : LieRing L, letI := l; Σ a : LieAlgebra R L, letI := a; Σ M : Type, Σ m : AddCommGroup M, letI := m; Σ b : Module R M, letI := b; Σ n : LieRingModule L M, letI := n; Σ v : PLift (LieModule R L M), letI := v.down; Σ c : twoCocycle R L M, Σ g : twoCocycle R L M, Σ f : oneCochain R L M, PLift (g.val = c.val + d₁₂ R L M f) × ofTwoCocycle c
noncomputable abbrev JBLieCocycleChangeProperty (x : JBLieCocycleChange) : Prop := by
  rcases x with ⟨R,r,L,l,a,M,m,b,n,⟨v⟩,c,g,f,h,x⟩
  exact let e := LieAlgebra.LieEquiv.ofCoboundary c g f h.down; e.symm (e x) = x
end JBLieCocycleTranslationsModels
section JBLieAdjointOrthogonalityModels
open LieAlgebra
/-- two derivations orthogonal to the range of the adjoint representation -/
abbrev JBLieOrthogonalAdd : Type _ := Σ R : Type, Σ r : Field R, letI := r; Σ L : Type, Σ l : LieRing L, letI := l; Σ a : LieAlgebra R L, letI := a; let S := LieDerivation.IsKilling.rangeAdOrthogonal R L; ↥S × ↥S
noncomputable abbrev JBLieOrthogonalAddProperty (x : JBLieOrthogonalAdd) : Prop := by
  rcases x with ⟨R,r,L,l,a,x,y⟩
  exact x.val + y.val ∈ LieDerivation.IsKilling.rangeAdOrthogonal R L
end JBLieAdjointOrthogonalityModels
section JBLieRootReflectionsModels
open LieAlgebra
/-- two weights for a splitting Cartan subalgebra in characteristic zero with nondegenerate Killing form -/
abbrev JBLieRootReflection : Type _ := Σ R : Type, Σ r : Field R, letI := r; Σ L : Type, Σ l : LieRing L, letI := l; Σ a : LieAlgebra R L, letI := a; Σ z : PLift (CharZero R), letI := z.down; Σ f : PLift (FiniteDimensional R L), letI := f.down; Σ H : LieSubalgebra R L, Σ c : PLift H.IsCartanSubalgebra, letI := c.down; Σ t : PLift (LieModule.IsTriangularizable R H L), letI := t.down; Σ s : PLift (IsKilling R L), letI := s.down; LieModule.Weight R H L × LieModule.Weight R H L
noncomputable abbrev JBLieRootReflectionProperty (x : JBLieRootReflection) : Prop := by
  rcases x with ⟨R,r,L,l,a,⟨z⟩,⟨f⟩,H,⟨c⟩,⟨t⟩,⟨s⟩,α,β⟩
  exact β.IsNonZero → (IsKilling.reflectRoot α β).IsNonZero
/-- a symmetry of the root system of a simple Lie algebra and an element of that algebra -/
abbrev JBLieRootSystemAuto : Type _ := Σ R : Type, Σ r : Field R, letI := r; Σ L : Type, Σ l : LieRing L, letI := l; Σ a : LieAlgebra R L, letI := a; Σ z : PLift (CharZero R), letI := z.down; Σ f : PLift (FiniteDimensional R L), letI := f.down; Σ H : LieSubalgebra R L, Σ c : PLift H.IsCartanSubalgebra, letI := c.down; Σ t : PLift (LieModule.IsTriangularizable R H L), letI := t.down; Σ s : PLift (IsSimple R L), letI := s.down; (IsKilling.rootSystem H).Equiv (IsKilling.rootSystem H) × L
noncomputable abbrev JBLieRootSystemAutoProperty (x : JBLieRootSystemAuto) : Prop := by
  rcases x with ⟨R,r,L,l,a,⟨z⟩,⟨f⟩,H,⟨c⟩,⟨t⟩,⟨s⟩,e,x⟩
  exact let e := LieAlgebra.equivOfRootSystemEquiv e; e.symm (e x) = x
end JBLieRootReflectionsModels
section
open CategoryTheory
/-- A point in a linearly ordered type with addition. -/
structure TropicalDualityData where
  R : Type
  [o : LinearOrder R]
  [a : Add R]
  x : R
/-- Marked tropical coordinate. -/
noncomputable abbrev TropicalDualityInput : Type 1 :=
  TropicalDualityData
/-- Dual tropical coordinate. -/
noncomputable abbrev TropicalDualityOutput : Type 1 :=
  Σ d : TropicalDualityData, OrderDual d.R
noncomputable abbrev TropicalDualityMin (x : TropicalDualityInput) : TropicalDualityOutput := letI := x.o; letI := x.a; let t := MinTropical.tropOrderIso x.x; let y := MinTropical.equivMaxTropical t; ⟨x, MaxTropical.tropRec (F := fun _ => OrderDual x.R) (fun v => v) y⟩
noncomputable abbrev TropicalDualityMax (x : TropicalDualityInput) : TropicalDualityOutput := letI := x.o; letI := x.a; let t := MaxTropical.tropOrderIso x.x; let y := MaxTropical.equivMinTropical t; ⟨x, MinTropical.tropRec (F := fun _ => OrderDual x.R) (fun v => v) y⟩
noncomputable abbrev TropicalDualityDirect (x : TropicalDualityInput) : TropicalDualityOutput := ⟨x,OrderDual.toDual x.x⟩
end
section
open CategoryTheory
/-- A semilinear map over a semiring homomorphism. -/
structure SemilinearKernelData where
  R : Type
  S : Type
  M : Type
  N : Type
  [r : Semiring R]
  [s : Semiring S]
  [m : AddCommMonoid M]
  [n : AddCommMonoid N]
  [a : Module R M]
  [b : Module S N]
  σ : R →+* S
  f : M →ₛₗ[σ] N
/-- Semilinear kernel comparison. -/
noncomputable abbrev SemilinearKernelInput : Type 1 :=
  SemilinearKernelData
/-- Scalar congruence for a kernel comparison. -/
noncomputable abbrev SemilinearKernelOutput : Type 1 :=
  Σ x : SemilinearKernelData, letI := x.r; letI := x.m; letI := x.a; SMulCon x.R x.M
noncomputable abbrev SemilinearKernelRestrict (x : SemilinearKernelInput) : SemilinearKernelOutput := letI := x.r; letI := x.s; letI := x.m; letI := x.n; letI := x.a; letI := x.b; ⟨x,ModuleCon.toSMulCon (ModuleCon.ker (LinearMap.toDistribMulActionHom x.f))⟩
noncomputable abbrev SemilinearKernelScalar (x : SemilinearKernelInput) : SemilinearKernelOutput := letI := x.r; letI := x.s; letI := x.m; letI := x.n; letI := x.a; letI := x.b; ⟨x,SMulCon.ker (LinearMap.toMulActionHom x.f)⟩
end
section
open CategoryTheory
/-- A scalar congruence for a distributive action. -/
structure ScalarCongruenceData where
  R : Type
  M : Type
  [m : AddZeroClass M]
  [a : DistribSMul R M]
  c : SMulCon R M
/-- Scalar congruence for a distributive action. -/
noncomputable abbrev ScalarCongruenceInput : Type 1 :=
  ScalarCongruenceData
/-- Additive extension of a scalar congruence. -/
noncomputable abbrev ScalarCongruenceOutput : Type 1 :=
  Σ x : ScalarCongruenceData, letI := x.m; letI := x.a; ModuleCon x.R x.M
noncomputable abbrev ScalarCongruenceGenerate (x : ScalarCongruenceInput) : ScalarCongruenceOutput := letI := x.m; letI := x.a; ⟨x,SMulCon.addConGen x.c⟩
noncomputable abbrev ScalarCongruenceRelation (x : ScalarCongruenceInput) : ScalarCongruenceOutput := letI := x.m; letI := x.a; ⟨x,SMulCon.addConGen' x.c.r x.c.smul⟩
end
section
open CategoryTheory
/-- A surjective module map and a chosen source point. -/
structure SurjectiveModulePoint where
  R : Type
  M : Type
  N : Type
  [r : Semiring R]
  [m : AddCommMonoid M]
  [n : AddCommMonoid N]
  [a : Module R M]
  [b : Module R N]
  f : M →ₗ[R] N
  h : Function.Surjective f
  x : M
/-- Marked linear surjection. -/
noncomputable abbrev ModuleFirstIsoInput : Type 1 :=
  SurjectiveModulePoint
/-- Target point of a marked linear surjection. -/
noncomputable abbrev ModuleFirstIsoTarget : Type 1 :=
  Σ d : SurjectiveModulePoint, d.N
noncomputable abbrev ModuleFirstIsoClass (x : ModuleFirstIsoInput) : ModuleFirstIsoTarget := letI := x.r; letI := x.m; letI := x.n; letI := x.a; letI := x.b; ⟨x,ModuleCon.quotientKerEquivOfSurjective x.f x.h (Quotient.mk _ x.x)⟩
noncomputable abbrev ModuleFirstIsoDirect (x : ModuleFirstIsoInput) : ModuleFirstIsoTarget := letI := x.r; letI := x.m; letI := x.n; letI := x.a; letI := x.b; ⟨x,x.f x.x⟩
end
section
open CategoryTheory
/-- A pair of modules over a common commutative ring. -/
structure TensorCharacterBase where
  R : Type
  A : Type
  B : Type
  [r : CommRing R]
  [a : AddCommGroup A]
  [b : AddCommGroup B]
  [m : Module R A]
  [n : Module R B]
/-- Linear map to a character module. -/
noncomputable abbrev TensorCharacterMap : Type 1 :=
  Σ x : TensorCharacterBase, letI := x.r; letI := x.a; letI := x.b; letI := x.m; letI := x.n; x.A →ₗ[x.R] CharacterModule x.B
/-- Additive character of a tensor product. -/
noncomputable abbrev TensorCharacterOutput : Type 1 :=
  Σ x : TensorCharacterBase, letI := x.r; letI := x.a; letI := x.b; letI := x.m; letI := x.n; CharacterModule (TensorProduct x.R x.A x.B)
noncomputable abbrev TensorCharacterHom (x : TensorCharacterMap) : TensorCharacterOutput := letI := x.1.r; letI := x.1.a; letI := x.1.b; letI := x.1.m; letI := x.1.n; ⟨x.1,CharacterModule.homEquiv x.2⟩
noncomputable abbrev TensorCharacterUncurry (x : TensorCharacterMap) : TensorCharacterOutput := letI := x.1.r; letI := x.1.a; letI := x.1.b; letI := x.1.m; letI := x.1.n; ⟨x.1,CharacterModule.uncurry x.2⟩
noncomputable abbrev TensorCharacterCurry (x : TensorCharacterOutput) : TensorCharacterMap := letI := x.1.r; letI := x.1.a; letI := x.1.b; letI := x.1.m; letI := x.1.n; ⟨x.1,CharacterModule.curry x.2⟩
end
section
open CategoryTheory
/-- A linear equivalence of modules over a commutative ring. -/
structure CharacterTransportBase where
  R : Type
  A : Type
  B : Type
  [r : CommRing R]
  [a : AddCommGroup A]
  [b : AddCommGroup B]
  [m : Module R A]
  [n : Module R B]
  e : A ≃ₗ[R] B
/-- Source character for a linear equivalence. -/
noncomputable abbrev CharacterTransportInput : Type 1 :=
  Σ x : CharacterTransportBase, letI := x.a; CharacterModule x.A
/-- Target character for a linear equivalence. -/
noncomputable abbrev CharacterTransportTarget : Type 1 :=
  Σ x : CharacterTransportBase, letI := x.b; CharacterModule x.B
noncomputable abbrev CharacterTransportForward (x : CharacterTransportInput) : CharacterTransportTarget := letI := x.1.r; letI := x.1.a; letI := x.1.b; letI := x.1.m; letI := x.1.n; ⟨x.1,CharacterModule.congr x.1.e x.2⟩
noncomputable abbrev CharacterTransportDual (x : CharacterTransportInput) : CharacterTransportTarget := letI := x.1.r; letI := x.1.a; letI := x.1.b; letI := x.1.m; letI := x.1.n; ⟨x.1,CharacterModule.dual x.1.e.symm.toLinearMap x.2⟩
end
section
open CategoryTheory
/-- Rational class modulo the integers. -/
noncomputable abbrev RationalCircleValue : Type :=
  AddCircle (1 : ℚ)
noncomputable abbrev CyclicCharacterSpan {G : Type} [AddCommGroup G] (x : G) : RationalCircleValue := CharacterModule.ofSpanSingleton x ⟨x,Submodule.mem_span_singleton_self x⟩
noncomputable abbrev CyclicCharacterInteger {G : Type} [AddCommGroup G] (x : G) : RationalCircleValue := CharacterModule.int.divByNat (if addOrderOf x = 0 then 2 else addOrderOf x) 1
end
/-- Marked integer scalar datum. -/
noncomputable abbrev IntegralScalarDatum (G : Type) [AddCommGroup G] : Type :=
  ℤ × G
noncomputable abbrev IntegralScalarDatumLinear {G : Type} [AddCommGroup G] (x : IntegralScalarDatum G) : G := addMonoidEndRingEquivInt G (Module.toAddMonoidEnd ℤ G x.1) x.2
noncomputable abbrev IntegralScalarDatumDirect {G : Type} [AddCommGroup G] (x : IntegralScalarDatum G) : G := x.1 • x.2
section
open CategoryTheory
/-- A map intertwining two additive actions over a map of operators. -/
structure AddActionKernelData where
  R : Type
  S : Type
  M : Type
  N : Type
  [r : VAdd R M]
  [s : VAdd S N]
  φ : R → S
  f : AddActionHom φ M N
/-- Additive action kernel comparison. -/
noncomputable abbrev AddActionKernelInput : Type 1 :=
  AddActionKernelData
/-- Relation for an additive action comparison. -/
noncomputable abbrev AddActionKernelTarget : Type 1 :=
  Σ d : AddActionKernelData, Setoid d.M
noncomputable abbrev AddActionKernelCongruence (x : AddActionKernelInput) : AddActionKernelTarget := letI := x.r; letI := x.s; ⟨x,(VAddCon.ker x.f).toSetoid⟩
noncomputable abbrev AddActionKernelDirect (x : AddActionKernelInput) : AddActionKernelTarget := letI := x.r; letI := x.s; ⟨x,Setoid.ker x.f⟩
end
section
open CategoryTheory
/-- A fixed submodule for the map and preimage correspondence. -/
structure SurjStableSubmoduleData where
  R : Type
  M : Type
  N : Type
  [r : Semiring R]
  [m : AddCommMonoid M]
  [n : AddCommMonoid N]
  [a : Module R M]
  [b : Module R N]
  f : M →ₗ[R] N
  hf : Function.Surjective f
  U : Submodule R M
  h : Submodule.comap f (Submodule.map f U) ≤ U
/-- Fixed submodule for a linear surjection. -/
noncomputable abbrev SurjStableSubmoduleInput : Type 1 :=
  SurjStableSubmoduleData
/-- Corresponding submodule for a linear surjection. -/
noncomputable abbrev SurjStableSubmoduleOutput : Type 1 :=
  Σ x : SurjStableSubmoduleData, letI := x.r; letI := x.m; letI := x.n; letI := x.a; letI := x.b; Submodule x.R x.N
noncomputable abbrev SurjStableSubmoduleChosen (x : SurjStableSubmoduleInput) : SurjStableSubmoduleOutput := letI := x.r; letI := x.m; letI := x.n; letI := x.a; letI := x.b; ⟨x, (Submodule.giMapComap x.hf).choice x.U x.h⟩
noncomputable abbrev SurjStableSubmoduleDirect (x : SurjStableSubmoduleInput) : SurjStableSubmoduleOutput := letI := x.r; letI := x.m; letI := x.n; letI := x.a; letI := x.b; ⟨x, Submodule.map x.f x.U⟩
/-- A fixed submodule for the map and preimage correspondence. -/
structure InjStableSubmoduleData where
  R : Type
  M : Type
  N : Type
  [r : Semiring R]
  [m : AddCommMonoid M]
  [n : AddCommMonoid N]
  [a : Module R M]
  [b : Module R N]
  f : M →ₗ[R] N
  hf : Function.Injective f
  U : Submodule R N
  h : U ≤ Submodule.map f (Submodule.comap f U)
/-- Fixed submodule for a linear injection. -/
noncomputable abbrev InjStableSubmoduleInput : Type 1 :=
  InjStableSubmoduleData
/-- Corresponding submodule for a linear injection. -/
noncomputable abbrev InjStableSubmoduleOutput : Type 1 :=
  Σ x : InjStableSubmoduleData, letI := x.r; letI := x.m; letI := x.n; letI := x.a; letI := x.b; Submodule x.R x.M
noncomputable abbrev InjStableSubmoduleChosen (x : InjStableSubmoduleInput) : InjStableSubmoduleOutput := letI := x.r; letI := x.m; letI := x.n; letI := x.a; letI := x.b; ⟨x, (Submodule.gciMapComap x.hf).choice x.U x.h⟩
noncomputable abbrev InjStableSubmoduleDirect (x : InjStableSubmoduleInput) : InjStableSubmoduleOutput := letI := x.r; letI := x.m; letI := x.n; letI := x.a; letI := x.b; ⟨x, Submodule.comap x.f x.U⟩
end
section
open CategoryTheory
/-- A saturated submodule for a localization of a semimodule. -/
structure SaturatedLocalSubmodule where
  R : Type
  S : Type
  M : Type
  N : Type
  [r : CommSemiring R]
  [s : CommSemiring S]
  [m : AddCommMonoid M]
  [n : AddCommMonoid N]
  [a : Module R M]
  [b : Module R N]
  [c : Algebra R S]
  [d : Module S N]
  [e : IsScalarTower R S N]
  p : Submonoid R
  [l : IsLocalization p S]
  f : M →ₗ[R] N
  [q : IsLocalizedModule p f]
  U : Submodule R M
  h : Submodule.comap f ((Submodule.localized' S p f U).restrictScalars R) ≤ U
/-- Saturated submodule for localization. -/
noncomputable abbrev SaturatedLocalInput : Type 1 :=
  SaturatedLocalSubmodule
/-- Extended submodule for localization. -/
noncomputable abbrev SaturatedLocalOutput : Type 1 :=
  Σ x : SaturatedLocalSubmodule, letI := x.s; letI := x.n; letI := x.d; Submodule x.S x.N
noncomputable abbrev SaturatedLocalChosen (x : SaturatedLocalInput) : SaturatedLocalOutput := letI := x.r; letI := x.s; letI := x.m; letI := x.n; letI := x.a; letI := x.b; letI := x.c; letI := x.d; letI := x.e; letI := x.l; letI := x.q; ⟨x,(Submodule.localized'gi x.S x.p x.f).choice x.U x.h⟩
noncomputable abbrev SaturatedLocalDirect (x : SaturatedLocalInput) : SaturatedLocalOutput := letI := x.r; letI := x.s; letI := x.m; letI := x.n; letI := x.a; letI := x.b; letI := x.c; letI := x.d; letI := x.e; letI := x.l; letI := x.q; ⟨x,Submodule.localized' x.S x.p x.f x.U⟩
end
section
open CategoryTheory
/-- Two elements in a localized algebra, both specified by their numerators. -/
structure LocalizationProductData where
  R : Type
  A : Type
  [r : CommSemiring R]
  [a : Semiring A]
  [b : Algebra R A]
  S : Submonoid R
  x : A
  y : A
/-- Pair of numerators for algebra localization. -/
noncomputable abbrev LocalizationProductInput : Type 1 :=
  LocalizationProductData
/-- Value for a localized algebra product. -/
noncomputable abbrev LocalizationProductOutput : Type 1 :=
  Σ x : LocalizationProductData, letI := x.r; letI := x.a; letI := x.b; LocalizedModule x.S x.A
noncomputable abbrev LocalizationProductMultiply (x : LocalizationProductInput) : LocalizationProductOutput := letI := x.r; letI := x.a; letI := x.b; ⟨x,LocalizedModule.mul ((LocalizedModule.numeratorRingHom (S := x.S) (A := x.A)) x.x) ((LocalizedModule.numeratorRingHom (S := x.S) (A := x.A)) x.y)⟩
noncomputable abbrev LocalizationProductMap (x : LocalizationProductInput) : LocalizationProductOutput := letI := x.r; letI := x.a; letI := x.b; ⟨x,(LocalizedModule.numeratorRingHom (S := x.S) (A := x.A)) (x.x * x.y)⟩
end
section
open CategoryTheory
/-- A binary rule respecting equivalence of fractions, with two inputs. -/
structure LocalModuleRule where
  R : Type
  M : Type
  Y : Type
  [r : CommSemiring R]
  [m : AddCommMonoid M]
  [a : Module R M]
  S : Submonoid R
  f : M × S → M × S → Y
  h : ∀ p q u v, LocalizedModule.r S M p u → LocalizedModule.r S M q v → f p q = f u v
  p : M × S
  q : M × S
/-- Binary rule on module fractions. -/
noncomputable abbrev LocalModuleRuleInput : Type 1 :=
  LocalModuleRule
/-- Value of a binary fraction rule. -/
noncomputable abbrev LocalModuleRuleOutput : Type 1 :=
  Σ x : LocalModuleRule, x.Y
noncomputable abbrev LocalModuleRuleLift (x : LocalModuleRuleInput) : LocalModuleRuleOutput := letI := x.r; letI := x.m; letI := x.a; ⟨x,LocalizedModule.liftOn₂ (LocalizedModule.mk x.p.1 x.p.2) (LocalizedModule.mk x.q.1 x.q.2) x.f x.h⟩
noncomputable abbrev LocalModuleRuleDirect (x : LocalModuleRuleInput) : LocalModuleRuleOutput := ⟨x,x.f x.p x.q⟩
end
section
open CategoryTheory
/-- Nested sets of denominators and a marked module element. -/
structure NestedDenominatorData where
  R : Type
  M : Type
  [r : CommSemiring R]
  [m : AddCommMonoid M]
  [a : Module R M]
  S : Submonoid R
  T : Submonoid R
  h : S ≤ T
  x : M
/-- Marked change of module denominators. -/
noncomputable abbrev NestedDenominatorInput : Type 1 :=
  NestedDenominatorData
/-- Value after enlarging denominators. -/
noncomputable abbrev NestedDenominatorOutput : Type 1 :=
  Σ x : NestedDenominatorData, letI := x.r; letI := x.m; letI := x.a; LocalizedModule x.T x.M
noncomputable abbrev NestedDenominatorLift (x : NestedDenominatorInput) : NestedDenominatorOutput := letI := x.r; letI := x.m; letI := x.a; ⟨x,LocalizedModule.liftOfLE x.S x.T x.h (LocalizedModule.mkLinearMap x.S x.M x.x)⟩
noncomputable abbrev NestedDenominatorDirect (x : NestedDenominatorInput) : NestedDenominatorOutput := letI := x.r; letI := x.m; letI := x.a; ⟨x,LocalizedModule.mkLinearMap x.T x.M x.x⟩
end
section
open CategoryTheory
/-- A module presentation and an isomorphic target module. -/
structure TransportedGenerators where
  R : Type
  M : Type
  N : Type
  [r : Ring R]
  [m : AddCommGroup M]
  [n : AddCommGroup N]
  [a : Module R M]
  [b : Module R N]
  P : Module.Presentation.{0,0} R M
  e : M ≃ₗ[R] N
/-- Change of module presentation by isomorphism. -/
noncomputable abbrev TransportedGeneratorInput : Type 1 :=
  TransportedGenerators
/-- Presentation of the target module. -/
noncomputable abbrev TransportedGeneratorOutput : Type 1 :=
  Σ x : TransportedGenerators, letI := x.r; letI := x.m; letI := x.n; letI := x.a; letI := x.b; Module.Presentation.{0,0} x.R x.N
noncomputable abbrev TransportedGeneratorLift (x : TransportedGeneratorInput) : TransportedGeneratorOutput := letI := x.r; letI := x.m; letI := x.n; letI := x.a; letI := x.b; ⟨x,Module.Presentation.ofLinearEquiv x.P x.e⟩
noncomputable abbrev TransportedGeneratorDirect (x : TransportedGeneratorInput) : TransportedGeneratorOutput := letI := x.r; letI := x.m; letI := x.n; letI := x.a; letI := x.b; ⟨x,Module.Presentation.ofIsPresentation (x.P.toIsPresentation.of_linearEquiv x.e)⟩
end
section
open CategoryTheory
/-- A linear map from a finitely presented module and a denominator submonoid. -/
structure LocalizableHomData where
  R : Type
  M : Type
  N : Type
  [r : CommRing R]
  [m : AddCommGroup M]
  [n : AddCommGroup N]
  [a : Module R M]
  [b : Module R N]
  [p : Module.FinitePresentation R M]
  S : Submonoid R
  f : M →ₗ[R] N
/-- Localization of a map from a finitely presented module. -/
noncomputable abbrev LocalizableHomInput : Type 1 :=
  LocalizableHomData
/-- Localized module map over the original ring. -/
noncomputable abbrev LocalizableHomOutput : Type 1 :=
  Σ x : LocalizableHomData, letI := x.r; letI := x.m; letI := x.n; letI := x.a; letI := x.b; letI := x.p; LocalizedModule x.S x.M →ₗ[x.R] LocalizedModule x.S x.N
noncomputable abbrev LocalizableHomLift (x : LocalizableHomInput) : LocalizableHomOutput := letI := x.r; letI := x.m; letI := x.n; letI := x.a; letI := x.b; letI := x.p; ⟨x,Module.FinitePresentation.linearEquivMap x.S (LocalizedModule.mkLinearMap x.S (x.M →ₗ[x.R] x.N) x.f)⟩
noncomputable abbrev LocalizableHomDirect (x : LocalizableHomInput) : LocalizableHomOutput := letI := x.r; letI := x.m; letI := x.n; letI := x.a; letI := x.b; letI := x.p; ⟨x,IsLocalizedModule.map x.S (LocalizedModule.mkLinearMap x.S x.M) (LocalizedModule.mkLinearMap x.S x.N) x.f⟩
/-- Localized module map over the localized ring. -/
noncomputable abbrev LocalizableHomExtendScalarsOutput : Type 1 :=
  Σ x : LocalizableHomData, letI := x.r; letI := x.m; letI := x.n; letI := x.a; letI := x.b; letI := x.p; LocalizedModule x.S x.M →ₗ[Localization x.S] LocalizedModule x.S x.N
noncomputable abbrev LocalizableHomExtendScalarsLift (x : LocalizableHomInput) : LocalizableHomExtendScalarsOutput := letI := x.r; letI := x.m; letI := x.n; letI := x.a; letI := x.b; letI := x.p; ⟨x,Module.FinitePresentation.linearEquivMapExtendScalars x.S (LocalizedModule.mkLinearMap x.S (x.M →ₗ[x.R] x.N) x.f)⟩
noncomputable abbrev LocalizableHomExtendScalarsDirect (x : LocalizableHomInput) : LocalizableHomExtendScalarsOutput := letI := x.r; letI := x.m; letI := x.n; letI := x.a; letI := x.b; letI := x.p; ⟨x,IsLocalizedModule.mapExtendScalars x.S (LocalizedModule.mkLinearMap x.S x.M) (LocalizedModule.mkLinearMap x.S x.N) (Localization x.S) x.f⟩
end
section
open CategoryTheory
/-- A directed system, a cocone and an element at one stage. -/
structure CoconeEvalNonUnitalRingData where
  I : Type
  [o : Preorder I]
  [d : IsDirectedOrder I]
  G : I → Type
  P : Type
  [m : ∀ i, NonUnitalRing (G i)]
  [n : NonUnitalRing P]
  f : ∀ i j : I, i ≤ j → G i →ₙ+* G j
  [t : DirectedSystem G (fun i j h => ⇑(f i j h))]
  g : ∀ i, G i →ₙ+* P
  h : ∀ i j e x, g j (f i j e x) = g i x
  i : I
  v : G i
/-- Marked direct system of nonunital rings. -/
noncomputable abbrev CoconeEvalNonUnitalRingInput : Type 1 :=
  CoconeEvalNonUnitalRingData
/-- Cocone value for nonunital rings. -/
noncomputable abbrev CoconeEvalNonUnitalRingOutput : Type 1 :=
  Σ x : CoconeEvalNonUnitalRingData, x.P
noncomputable abbrev CoconeEvalNonUnitalRingLift (x : CoconeEvalNonUnitalRingInput) : CoconeEvalNonUnitalRingOutput := letI := x.o; letI := x.d; letI := x.m; letI := x.n; letI := x.t; letI : Nonempty x.I := ⟨x.i⟩; ⟨x,DirectLimit.NonUnitalRing.lift (T := fun ⦃i j⦄ _ => x.G i →ₙ+* x.G j) x.G x.f x.P x.g x.h (DirectLimit.NonUnitalRing.of (T := fun ⦃i j⦄ _ => x.G i →ₙ+* x.G j) x.G x.f x.i x.v)⟩
noncomputable abbrev CoconeEvalNonUnitalRingDirect (x : CoconeEvalNonUnitalRingInput) : CoconeEvalNonUnitalRingOutput := letI := x.o; letI := x.d; letI := x.m; letI := x.n; letI := x.t; letI : Nonempty x.I := ⟨x.i⟩; ⟨x,x.g x.i x.v⟩
/-- A directed system, a cocone and an element at one stage. -/
structure CoconeEvalNonUnitalStarRingData where
  I : Type
  [o : Preorder I]
  [d : IsDirectedOrder I]
  G : I → Type
  P : Type
  [m : ∀ i, NonUnitalRing (G i)]
  [n : NonUnitalRing P]
  [aa : ∀ i, StarRing (G i)]
  [ab : StarRing P]
  f : ∀ i j : I, i ≤ j → G i →⋆ₙ+* G j
  [t : DirectedSystem G (fun i j h => ⇑(f i j h))]
  g : ∀ i, G i →⋆ₙ+* P
  h : ∀ i j e x, g j (f i j e x) = g i x
  i : I
  v : G i
/-- Marked direct system of nonunital star rings. -/
noncomputable abbrev CoconeEvalNonUnitalStarRingInput : Type 1 :=
  CoconeEvalNonUnitalStarRingData
/-- Cocone value for nonunital star rings. -/
noncomputable abbrev CoconeEvalNonUnitalStarRingOutput : Type 1 :=
  Σ x : CoconeEvalNonUnitalStarRingData, x.P
noncomputable abbrev CoconeEvalNonUnitalStarRingLift (x : CoconeEvalNonUnitalStarRingInput) : CoconeEvalNonUnitalStarRingOutput := letI := x.o; letI := x.d; letI := x.m; letI := x.n; letI := x.aa; letI := x.ab; letI := x.t; letI : Nonempty x.I := ⟨x.i⟩; ⟨x,DirectLimit.NonUnitalStarRing.lift (T := fun ⦃i j⦄ _ => x.G i →⋆ₙ+* x.G j) x.G x.f x.P x.g x.h (DirectLimit.NonUnitalStarRing.of (T := fun ⦃i j⦄ _ => x.G i →⋆ₙ+* x.G j) x.G x.f x.i x.v)⟩
noncomputable abbrev CoconeEvalNonUnitalStarRingDirect (x : CoconeEvalNonUnitalStarRingInput) : CoconeEvalNonUnitalStarRingOutput := letI := x.o; letI := x.d; letI := x.m; letI := x.n; letI := x.aa; letI := x.ab; letI := x.t; letI : Nonempty x.I := ⟨x.i⟩; ⟨x,x.g x.i x.v⟩
end
section
open CategoryTheory
/-- A directed system, a cocone and an element at one stage. -/
structure CoconeEvalAlgebraData where
  I : Type
  [o : Preorder I]
  [d : IsDirectedOrder I]
  G : I → Type
  P : Type
  R : Type
  [r : CommSemiring R]
  [m : ∀ i, Ring (G i)]
  [n : Ring P]
  [aa : ∀ i, Algebra R (G i)]
  [ab : Algebra R P]
  f : ∀ i j : I, i ≤ j → G i →ₐ[R] G j
  [t : DirectedSystem G (fun i j h => ⇑(f i j h))]
  g : ∀ i, G i →ₐ[R] P
  h : ∀ i j e x, g j (f i j e x) = g i x
  i : I
  v : G i
/-- Marked direct system of algebras. -/
noncomputable abbrev CoconeEvalAlgebraInput : Type 1 :=
  CoconeEvalAlgebraData
/-- Cocone value for algebras. -/
noncomputable abbrev CoconeEvalAlgebraOutput : Type 1 :=
  Σ x : CoconeEvalAlgebraData, x.P
noncomputable abbrev CoconeEvalAlgebraLift (x : CoconeEvalAlgebraInput) : CoconeEvalAlgebraOutput := letI := x.o; letI := x.d; letI := x.r; letI := x.m; letI := x.n; letI := x.aa; letI := x.ab; letI := x.t; letI : Nonempty x.I := ⟨x.i⟩; ⟨x,DirectLimit.Algebra.lift (T := fun ⦃i j⦄ _ => x.G i →ₐ[x.R] x.G j) (R := x.R) x.G x.f x.P x.g x.h (DirectLimit.Algebra.of (T := fun ⦃i j⦄ _ => x.G i →ₐ[x.R] x.G j) (R := x.R) x.G x.f x.i x.v)⟩
noncomputable abbrev CoconeEvalAlgebraDirect (x : CoconeEvalAlgebraInput) : CoconeEvalAlgebraOutput := letI := x.o; letI := x.d; letI := x.r; letI := x.m; letI := x.n; letI := x.aa; letI := x.ab; letI := x.t; letI : Nonempty x.I := ⟨x.i⟩; ⟨x,x.g x.i x.v⟩
/-- A directed system, a cocone and an element at one stage. -/
structure CoconeEvalNonUnitalAlgebraData where
  I : Type
  [o : Preorder I]
  [d : IsDirectedOrder I]
  G : I → Type
  P : Type
  R : Type
  [r : CommSemiring R]
  [m : ∀ i, NonUnitalRing (G i)]
  [n : NonUnitalRing P]
  [aa : ∀ i, Module R (G i)]
  [ab : Module R P]
  [ac : ∀ i, IsScalarTower R (G i) (G i)]
  [ad : IsScalarTower R P P]
  [ae : ∀ i, SMulCommClass R (G i) (G i)]
  [af : SMulCommClass R P P]
  f : ∀ i j : I, i ≤ j → G i →ₙₐ[R] G j
  [t : DirectedSystem G (fun i j h => ⇑(f i j h))]
  g : ∀ i, G i →ₙₐ[R] P
  h : ∀ i j e x, g j (f i j e x) = g i x
  i : I
  v : G i
/-- Marked direct system of nonunital algebras. -/
noncomputable abbrev CoconeEvalNonUnitalAlgebraInput : Type 1 :=
  CoconeEvalNonUnitalAlgebraData
/-- Cocone value for nonunital algebras. -/
noncomputable abbrev CoconeEvalNonUnitalAlgebraOutput : Type 1 :=
  Σ x : CoconeEvalNonUnitalAlgebraData, x.P
noncomputable abbrev CoconeEvalNonUnitalAlgebraLift (x : CoconeEvalNonUnitalAlgebraInput) : CoconeEvalNonUnitalAlgebraOutput := letI := x.o; letI := x.d; letI := x.r; letI := x.m; letI := x.n; letI := x.aa; letI := x.ab; letI := x.t; letI : Nonempty x.I := ⟨x.i⟩; ⟨x,DirectLimit.NonUnitalAlgebra.lift (T := fun ⦃i j⦄ _ => x.G i →ₙₐ[x.R] x.G j) (R := x.R) x.G x.f x.P x.g x.h (DirectLimit.NonUnitalAlgebra.of (T := fun ⦃i j⦄ _ => x.G i →ₙₐ[x.R] x.G j) (R := x.R) x.G x.f x.i x.v)⟩
noncomputable abbrev CoconeEvalNonUnitalAlgebraDirect (x : CoconeEvalNonUnitalAlgebraInput) : CoconeEvalNonUnitalAlgebraOutput := letI := x.o; letI := x.d; letI := x.r; letI := x.m; letI := x.n; letI := x.aa; letI := x.ab; letI := x.t; letI : Nonempty x.I := ⟨x.i⟩; ⟨x,x.g x.i x.v⟩
end
section
open CategoryTheory
/-- A pair of elements of a direct sum related by one generating identification. -/
structure ModuleTransitionPair where
  R : Type
  I : Type
  G : I → Type
  [r : Semiring R]
  [o : Preorder I]
  [d : DecidableEq I]
  [m : ∀ i, AddCommMonoid (G i)]
  [a : ∀ i, Module R (G i)]
  f : ∀ i j : I, i ≤ j → G i →ₗ[R] G j
  u : DirectSum I G
  v : DirectSum I G
  h : Module.DirectLimit.Eqv f u v
/-- Generating pair for a module direct limit. -/
noncomputable abbrev ModuleTransitionInput : Type 1 :=
  ModuleTransitionPair
/-- Class in a module direct limit. -/
noncomputable abbrev ModuleTransitionOutput : Type 1 :=
  Σ x : ModuleTransitionPair, letI := x.r; letI := x.o; letI := x.d; letI := x.m; letI := x.a; Module.DirectLimit x.G x.f
noncomputable abbrev ModuleTransitionSource (x : ModuleTransitionInput) : ModuleTransitionOutput := letI := x.r; letI := x.o; letI := x.d; letI := x.m; letI := x.a; ⟨x,AddCon.mk' (Module.DirectLimit.moduleCon x.f).toAddCon x.u⟩
noncomputable abbrev ModuleTransitionTarget (x : ModuleTransitionInput) : ModuleTransitionOutput := letI := x.r; letI := x.o; letI := x.d; letI := x.m; letI := x.a; ⟨x,AddCon.mk' (Module.DirectLimit.moduleCon x.f).toAddCon x.v⟩
end
section
open CategoryTheory
/-- A coherent family in a nonempty direct system of rings. -/
structure CoherentRingPoint where
  I : Type
  [o : Preorder I]
  [d : IsDirectedOrder I]
  [e : Nonempty I]
  G : I → Type
  [m : ∀ i, Ring (G i)]
  f : ∀ i j : I, i ≤ j → G i →+* G j
  [t : DirectedSystem G (fun i j h => ⇑(f i j h))]
  v : ∀ i, G i
  h : ∀ i j e, f i j e (v i) = v j
/-- Coherent point of a direct system of rings. -/
noncomputable abbrev CoherentRingInput : Type 1 :=
  CoherentRingPoint
/-- Class of a coherent ring point. -/
noncomputable abbrev CoherentRingOutput : Type 1 :=
  Σ x : CoherentRingPoint, letI := x.o; letI := x.d; letI := x.e; letI := x.m; letI := x.t; DirectLimit (T := fun ⦃i j⦄ _ => x.G i →+* x.G j) x.G x.f
noncomputable abbrev CoherentRingRing (x : CoherentRingInput) : CoherentRingOutput := letI := x.o; letI := x.d; letI := x.e; letI := x.m; letI := x.t; ⟨x, DirectLimit.map₀RingHom (T := fun ⦃i j⦄ _ => x.G i →+* x.G j) (G := x.G) x.f x.v⟩
noncomputable abbrev CoherentRingMonoid (x : CoherentRingInput) : CoherentRingOutput := letI := x.o; letI := x.d; letI := x.e; letI := x.m; letI := x.t; ⟨x, DirectLimit.map₀MonoidHom (T := fun ⦃i j⦄ _ => x.G i →+* x.G j) (G := x.G) x.f x.v⟩
noncomputable abbrev CoherentRingAddMonoid (x : CoherentRingInput) : CoherentRingOutput := letI := x.o; letI := x.d; letI := x.e; letI := x.m; letI := x.t; ⟨x, DirectLimit.map₀AddMonoidHom (T := fun ⦃i j⦄ _ => x.G i →+* x.G j) (G := x.G) x.f x.v⟩
end
section
open CategoryTheory
/-- A nonzero class in a direct limit of fields. -/
structure NonzeroFieldLimitPoint where
  I : Type
  [o : Preorder I]
  [d : IsDirectedOrder I]
  [e : Nonempty I]
  G : I → Type
  [m : ∀ i, Field (G i)]
  f : ∀ i j : I, i ≤ j → G i →+* G j
  [t : DirectedSystem G (fun i j h => ⇑(f i j h))]
  v : Ring.DirectLimit G (fun i j h => ⇑(f i j h))
  h : v ≠ 0
/-- Nonzero class in a direct limit of fields. -/
noncomputable abbrev NonzeroFieldLimitInput : Type 1 :=
  NonzeroFieldLimitPoint
/-- Element of a marked field colimit. -/
noncomputable abbrev NonzeroFieldLimitOutput : Type 1 :=
  Σ x : NonzeroFieldLimitPoint, letI := x.o; letI := x.d; letI := x.e; letI := x.m; letI := x.t; Ring.DirectLimit x.G (fun i j h => ⇑(x.f i j h))
noncomputable abbrev NonzeroFieldLimitInverseProduct (x : NonzeroFieldLimitInput) : NonzeroFieldLimitOutput := letI := x.o; letI := x.d; letI := x.e; letI := x.m; letI := x.t; ⟨x,x.v * Field.DirectLimit.inv x.G (fun i j h => ⇑(x.f i j h)) x.v⟩
noncomputable abbrev NonzeroFieldLimitOne (x : NonzeroFieldLimitInput) : NonzeroFieldLimitOutput := letI := x.o; letI := x.d; letI := x.e; letI := x.m; letI := x.t; ⟨x,1⟩
end
section
open CategoryTheory
/-- A nonzero divisor and its coefficient monoid. -/
structure RegularAssociateData where
  M : Type
  [m : CommMonoidWithZero M]
  a : nonZeroDivisors M
/-- A point of a commutative monoid with zero whose only unit is one. -/
structure UniqueUnitAssociateData where
  M : Type
  [m : CommMonoidWithZero M]
  [u : Subsingleton Mˣ]
  a : M
/-- Marked monoid nonzero divisor. -/
noncomputable abbrev RegularAssociateInput : Type 1 :=
  RegularAssociateData
/-- Associate class among nonzero divisors. -/
noncomputable abbrev RegularAssociateOutput : Type 1 :=
  Σ x : RegularAssociateData, letI := x.m; Associates (nonZeroDivisors x.M)
noncomputable abbrev RegularAssociateTransport (x : RegularAssociateInput) : RegularAssociateOutput := letI := x.m; ⟨x,associatesNonZeroDivisorsEquiv ⟨Associates.mkMonoidHom x.a.val, mk_mem_nonZeroDivisors_associates.2 x.a.property⟩⟩
noncomputable abbrev RegularAssociateDirect (x : RegularAssociateInput) : RegularAssociateOutput := letI := x.m; ⟨x,Associates.mk x.a⟩
/-- Point of a trivial unit monoid. -/
noncomputable abbrev UniqueUnitAssociateInput : Type 1 :=
  UniqueUnitAssociateData
/-- Element of a marked monoid with trivial units. -/
noncomputable abbrev UniqueUnitAssociateOutput : Type 1 :=
  Σ x : UniqueUnitAssociateData, x.M
noncomputable abbrev UniqueUnitAssociateTake (x : UniqueUnitAssociateInput) : UniqueUnitAssociateOutput := letI := x.m; letI := x.u; ⟨x,associatesEquivOfUniqueUnits (Associates.mk x.a)⟩
noncomputable abbrev UniqueUnitAssociateDirect (x : UniqueUnitAssociateInput) : UniqueUnitAssociateOutput := ⟨x,x.a⟩
end
section
open CategoryTheory
/-- Class of associated integers. -/
noncomputable abbrev IntegerAssociateInput : Type :=
  Associates ℤ
/-- Canonical unsigned representative. -/
noncomputable abbrev IntegerAssociateRep : Type :=
  ℕ
noncomputable abbrev IntegerAssociateSelect (x : IntegerAssociateInput) : IntegerAssociateRep := associatesIntEquivNat x
noncomputable abbrev IntegerAssociateClass (x : IntegerAssociateInput) : IntegerAssociateInput := Associates.mk (associatesIntEquivNat x : ℤ)
noncomputable abbrev IntegerAssociateReverse (x : IntegerAssociateRep) : IntegerAssociateInput := associatesIntEquivNat.symm x
end
section
open CategoryTheory
/-- A split monoid embedding and a point whose image has an inverse. -/
structure SplitInvertibleData where
  R : Type
  S : Type
  [r : Monoid R]
  [s : Monoid S]
  f : R →* S
  g : S →* R
  h : Function.LeftInverse g f
  x : R
  i : Invertible (f x)
/-- Point of a split monoid embedding over a unit. -/
noncomputable abbrev SplitInvertibleInput : Type 1 :=
  SplitInvertibleData
/-- Element of the retract monoid. -/
noncomputable abbrev SplitInvertibleOutput : Type 1 :=
  Σ x : SplitInvertibleData, x.R
noncomputable abbrev SplitInvertibleTake (x : SplitInvertibleInput) : SplitInvertibleOutput := letI := x.r; letI := x.s; ⟨x,((invertibleEquivOfLeftInverse x.f x.g x.x x.h) x.i).invOf⟩
noncomputable abbrev SplitInvertibleReturn (x : SplitInvertibleInput) : SplitInvertibleOutput := letI := x.r; letI := x.s; ⟨x,x.g x.i.invOf⟩
end
section JBRationalPolynomialDescentsModels
open Polynomial
/-- a field element and a polynomial over the field -/
abbrev JBRatLaurentTaylor : Type _ := Σ K : Type, Σ k : Field K, letI := k; K × Polynomial K
noncomputable abbrev JBRatLaurentTaylorProperty (x : JBRatLaurentTaylor) : Prop := by
  rcases x with ⟨K,k,r,f⟩
  exact RatFunc.laurentAux r (algebraMap (Polynomial K) (RatFunc K) f) = algebraMap _ _ (Polynomial.taylor r f)
/-- a scalar rule on polynomial pairs invariant under nonzero rescaling for nonzero denominators, normalized at denominator zero, and a valid fraction -/
abbrev JBRatLiftRescaling : Type _ := Σ K : Type, Σ k : Field K, letI := k; Σ f : Polynomial K → Polynomial K → K, PLift (∀ p, f p 0 = f 0 1) × PLift (∀ {p q a} (_hq : q ≠ 0) (_ha : a ≠ 0), f (a * p) (a * q) = f p q) × Polynomial K × {q : Polynomial K // q ≠ 0}
noncomputable abbrev JBRatLiftRescalingProperty (x : JBRatLiftRescaling) : Prop := by
  rcases x with ⟨K,k,f,⟨z⟩,⟨h⟩,p,⟨q,hq⟩⟩
  exact RatFunc.liftOn' (RatFunc.mk p q) f @h = f p q
end JBRationalPolynomialDescentsModels
section JBPerfectClosureUniversalMapsModels
open Polynomial
/-- a field of prime characteristic and two elements -/
abbrev JBPerfectClosureInclusion : Type _ := Σ K : Type, Σ k : Field K, letI := k; Σ p : ℕ, Σ u : PLift (Fact p.Prime), letI := u.down; Σ c : PLift (CharP K p), letI := c.down; K × K
noncomputable abbrev JBPerfectClosureInclusionProperty (x : JBPerfectClosureInclusion) : Prop := by
  rcases x with ⟨K,k,p,⟨u⟩,⟨c⟩,x,y⟩
  exact PerfectClosure.of K p (x+y) = PerfectClosure.of K p x + PerfectClosure.of K p y
/-- a field of prime characteristic with a rule compatible with the perfect closure relation and a representative -/
abbrev JBPerfectClosureLift : Type _ := Σ K : Type, Σ k : Field K, letI := k; Σ p : ℕ, Σ u : PLift (Fact p.Prime), letI := u.down; Σ c : PLift (CharP K p), letI := c.down; Σ f : ℕ × K → K, PLift (∀ x y, PerfectClosure.R K p x y → f x = f y) × (ℕ × K)
noncomputable abbrev JBPerfectClosureLiftProperty (x : JBPerfectClosureLift) : Prop := by
  rcases x with ⟨K,k,p,⟨u⟩,⟨c⟩,f,⟨h⟩,x⟩
  exact PerfectClosure.liftOn (PerfectClosure.mk K p x) f h = f x
/-- a map of fields of the same prime characteristic with perfect target -/
abbrev JBPerfectClosureHomLift : Type _ := Σ K : Type, Σ k : Field K, letI := k; Σ p : ℕ, Σ u : PLift (Fact p.Prime), letI := u.down; Σ c : PLift (CharP K p), letI := c.down; Σ L : Type, Σ l : Field L, letI := l; Σ w : PLift (CharP L p), letI := w.down; PLift (PerfectRing L p) × (K →+* L)
noncomputable abbrev JBPerfectClosureHomLiftProperty (x : JBPerfectClosureHomLift) : Prop := by
  rcases x with ⟨K,k,p,⟨u⟩,⟨c⟩,L,l,⟨w⟩,⟨a⟩,x⟩
  exact let e := PerfectClosure.lift K p L; e.symm (e x) = x
end JBPerfectClosureUniversalMapsModels
section JBPrimeCharacteristicPolynomialMapsModels
open Polynomial FirstOrder FirstOrder.Language FirstOrder.Field FirstOrder.Ring FirstOrder.Language.BoundedFormula
/-- a prime characteristic, a ring formula with parameters and finite sets of allowed monomials -/
abbrev JBACFPolynomialMapSentence : Type _ := Σ n : ℕ, Σ m : ℕ, {p : ℕ // p.Prime} × FirstOrder.Language.ring.Formula (Fin m ⊕ Fin n) × (Fin n → Finset (Fin n →₀ ℕ))
noncomputable abbrev JBACFPolynomialMapSentenceProperty (x : JBACFPolynomialMapSentence) : Prop := by
  rcases x with ⟨n,m,⟨p,h⟩,φ,s⟩
  exact FirstOrder.Language.Theory.ACF p ⊨ᵇ FirstOrder.genericPolyMapSurjOnOfInjOn φ s
end JBPrimeCharacteristicPolynomialMapsModels
section JBSplittingFieldRealizationsModels
open Polynomial
/-- a polynomial over a field and an element of its splitting field -/
abbrev JBSplittingFieldModel : Type _ := Σ K : Type, Σ k : Field K, letI := k; Σ f : Polynomial K, Polynomial.SplittingField f
noncomputable abbrev JBSplittingFieldModelProperty (x : JBSplittingFieldModel) : Prop := by
  rcases x with ⟨K,k,f,x⟩
  exact let e := Polynomial.SplittingField.algEquivSplittingFieldAux f; e.symm (e x) = x
/-- a realization of a splitting field of a polynomial and a chosen element -/
abbrev JBSplittingFieldRealization : Type _ := Σ K : Type, Σ k : Field K, letI := k; Σ L : Type, Σ l : Field L, letI := l; Σ b : Algebra K L, letI := b; Σ f : Polynomial K, PLift (Polynomial.IsSplittingField K L f) × L
noncomputable abbrev JBSplittingFieldRealizationProperty (x : JBSplittingFieldRealization) : Prop := by
  rcases x with ⟨K,k,L,l,b,f,⟨h⟩,x⟩
  exact let e := Polynomial.IsSplittingField.algEquiv L f; e.symm (e x) = x
/-- a field extension splitting a given polynomial and a scalar -/
abbrev JBSplittingFieldLiftScalar : Type _ := Σ K : Type, Σ k : Field K, letI := k; Σ L : Type, Σ l : Field L, letI := l; Σ b : Algebra K L, letI := b; Σ f : Polynomial K, PLift ((f.map (algebraMap K L)).Splits) × K
noncomputable abbrev JBSplittingFieldLiftScalarProperty (x : JBSplittingFieldLiftScalar) : Prop := by
  rcases x with ⟨K,k,L,l,b,f,⟨h⟩,x⟩
  exact (Polynomial.SplittingField.lift f h) (algebraMap K _ x) = algebraMap K L x
end JBSplittingFieldRealizationsModels
section JBRootScalingAutomorphismsModels
open Polynomial
/-- a field element, a natural exponent and two roots of unity whose orders divide the exponent -/
abbrev JBRootScaling0 : Type _ := Σ K : Type, Σ k : Field K, letI := k; Σ n : ℕ, K × rootsOfUnity n K × rootsOfUnity n K
noncomputable abbrev JBRootScaling0Property (x : JBRootScaling0) : Prop := by
  rcases x with ⟨K,k,n,a,u,v⟩
  exact autAdjoinRootXPowSubCHom n a (u * v) = autAdjoinRootXPowSubCHom n a u * autAdjoinRootXPowSubCHom n a v
/-- a field element, a natural exponent and two roots of unity whose orders divide the exponent -/
abbrev JBRootScaling1 : Type _ := Σ K : Type, Σ k : Field K, letI := k; Σ n : ℕ, K × rootsOfUnity n K × rootsOfUnity n K
noncomputable abbrev JBRootScaling1Property (x : JBRootScaling1) : Prop := by
  rcases x with ⟨K,k,n,a,u,v⟩
  exact autAdjoinRootXPowSubC n a (u * v) = autAdjoinRootXPowSubC n a u * autAdjoinRootXPowSubC n a v
end JBRootScalingAutomorphismsModels
section JBRootScalingEquivalencesModels
open Polynomial
/-- a field containing a primitive root of a nonzero order, an irreducible binomial of this degree and a root of unity of order dividing the degree -/
abbrev JBRootScaleInverse : Type _ := Σ K : Type, Σ k : Field K, letI := k; Σ n : ℕ, Σ a : K, PLift (NeZero n) × PLift (primitiveRoots n K).Nonempty × PLift (Irreducible ((Polynomial.X : Polynomial K) ^ n - Polynomial.C a)) × rootsOfUnity n K
noncomputable abbrev JBRootScaleInverseProperty (x : JBRootScaleInverse) : Prop := by
  rcases x with ⟨K,k,n,a,⟨v⟩,⟨h⟩,⟨w⟩,x⟩
  exact AdjoinRootXPowSubCEquivToRootsOfUnity h w (autAdjoinRootXPowSubC n a x) = x
/-- a splitting field of an irreducible binomial with a chosen root, a primitive root of unity in the base and a splitting field element -/
abbrev JBRootSplittingComparison : Type _ := Σ K : Type, Σ k : Field K, letI := k; Σ L : Type, Σ l : Field L, letI := l; Σ b : Algebra K L, letI := b; Σ n : ℕ, Σ a : K, Σ y : L, PLift (Polynomial.IsSplittingField K L ((Polynomial.X : Polynomial K) ^ n - Polynomial.C a)) × PLift (primitiveRoots n K).Nonempty × PLift (Irreducible ((Polynomial.X : Polynomial K) ^ n - Polynomial.C a)) × PLift (y ^ n = algebraMap K L a) × L
noncomputable abbrev JBRootSplittingComparisonProperty (x : JBRootSplittingComparison) : Prop := by
  rcases x with ⟨K,k,L,l,b,n,a,y,⟨s⟩,⟨h⟩,⟨w⟩,⟨q⟩,x⟩
  exact let e := adjoinRootXPowSubCEquiv h w q; e (e.symm x) = x
end JBRootScalingEquivalencesModels
section JBFieldEmbeddingCorrespondencesModels
open Polynomial
/-- two isomorphic extensions with an isomorphism and an embedding of the first -/
abbrev JBEquivalentFieldEmbeddings : Type _ := Σ K : Type, Σ k : Field K, letI := k; Σ L : Type, Σ l : Field L, letI := l; Σ b : Algebra K L, letI := b; Σ E : Type, Σ m : Field E, letI := m; Σ c : Algebra K E, letI := c; (L ≃ₐ[K] E) × Field.Emb K L
noncomputable abbrev JBEquivalentFieldEmbeddingsProperty (x : JBEquivalentFieldEmbeddings) : Prop := by
  rcases x with ⟨K,k,L,l,b,E,m,c,e,x⟩
  exact let e := Field.embEquivOfEquiv K L E e; e.symm (e x) = x
/-- an algebraic extension, an algebraically closed target and an embedding -/
abbrev JBClosedFieldEmbeddings : Type _ := Σ K : Type, Σ k : Field K, letI := k; Σ L : Type, Σ l : Field L, letI := l; Σ b : Algebra K L, letI := b; Σ E : Type, Σ m : Field E, letI := m; Σ c : Algebra K E, letI := c; PLift (Algebra.IsAlgebraic K L) × PLift (IsAlgClosed E) × Field.Emb K L
noncomputable abbrev JBClosedFieldEmbeddingsProperty (x : JBClosedFieldEmbeddings) : Prop := by
  rcases x with ⟨K,k,L,l,b,E,m,c,⟨h⟩,⟨j⟩,x⟩
  exact let e := Field.embEquivOfIsAlgClosed K L E; e.symm (e x) = x
end JBFieldEmbeddingCorrespondencesModels
section JBTowerEmbeddingCorrespondencesModels
open Polynomial
/-- a tower with algebraic upper extension and a pair of embeddings -/
abbrev JBTowerFieldEmbeddings : Type _ := Σ K : Type, Σ k : Field K, letI := k; Σ L : Type, Σ l : Field L, letI := l; Σ b : Algebra K L, letI := b; Σ E : Type, Σ m : Field E, letI := m; Σ c : Algebra K E, letI := c; Σ a : Algebra L E, letI := a; PLift (IsScalarTower K L E) × PLift (Algebra.IsAlgebraic L E) × (Field.Emb K L × Field.Emb L E)
noncomputable abbrev JBTowerFieldEmbeddingsProperty (x : JBTowerFieldEmbeddings) : Prop := by
  rcases x with ⟨K,k,L,l,b,E,m,c,a,⟨h⟩,⟨j⟩,x⟩
  exact let e := Field.embProdEmbOfIsAlgebraic K L E; e.symm (e x) = x
/-- an extension generated by integral elements, a target splitting their minimal polynomials and a chosen embedding -/
abbrev JBGeneratorFieldEmbeddings : Type _ := Σ K : Type, Σ k : Field K, letI := k; Σ L : Type, Σ l : Field L, letI := l; Σ b : Algebra K L, letI := b; Σ E : Type, Σ m : Field E, letI := m; Σ c : Algebra K E, letI := c; Σ S : Set L, PLift (IntermediateField.adjoin K S = ⊤) × PLift (∀ s ∈ S, IsIntegral K s ∧ ((minpoly K s).map (algebraMap K E)).Splits) × Field.Emb K L
noncomputable abbrev JBGeneratorFieldEmbeddingsProperty (x : JBGeneratorFieldEmbeddings) : Prop := by
  rcases x with ⟨K,k,L,l,b,E,m,c,S,⟨h⟩,⟨j⟩,x⟩
  exact let e := Field.embEquivOfAdjoinSplits K L E h j; e.symm (e x) = x
end JBTowerEmbeddingCorrespondencesModels
section JBChainsOfFieldLiftsModels
open Polynomial
/-- a nonempty chain of extendible partial field embeddings from an algebraic extension into another extension -/
abbrev JBExtendibleLiftChain : Type _ := Σ K : Type, Σ k : Field K, letI := k; Σ L : Type, Σ l : Field L, letI := l; Σ b : Algebra K L, letI := b; Σ E : Type, Σ m : Field E, letI := m; Σ c : Algebra K E, letI := c; Σ S : Set (IntermediateField.Lifts K L E), PLift (Algebra.IsAlgebraic K L) × PLift (Nonempty S) × PLift (IsChain (· ≤ ·) S) × PLift (∀ σ ∈ S, IntermediateField.Lifts.IsExtendible σ)
noncomputable abbrev JBExtendibleLiftChainProperty (x : JBExtendibleLiftChain) : Prop := by
  rcases x with ⟨K,k,L,l,b,E,m,c,S,⟨a⟩,⟨b₁⟩,⟨h⟩,⟨w⟩⟩
  exact IntermediateField.Lifts.IsExtendible (IntermediateField.Lifts.union S h)
end JBChainsOfFieldLiftsModels
section JBEmbeddingFiltrationBijectionsModels
open Polynomial
/-- an infinite dimensional algebraic separable field extension and a basis index -/
abbrev JBEmbeddingFiltration0 : Type _ := Σ K : Type, Σ k : Field K, letI := k; Σ L : Type, Σ l : Field L, letI := l; Σ b : Algebra K L, letI := b; PLift (Fact (Cardinal.aleph0 ≤ Module.rank K L)) × PLift (Algebra.IsAlgebraic K L) × PLift (Algebra.IsSeparable K L) × (Module.rank K L).ord.ToType
noncomputable abbrev JBEmbeddingFiltration0Property (x : JBEmbeddingFiltration0) : Prop := by
  rcases x with ⟨K,k,L,l,b,⟨a⟩,⟨r⟩,⟨s⟩,j⟩
  exact let e := Field.Emb.Cardinal.succEquiv (F := K) (E := L) j; Function.LeftInverse e.symm e
/-- an infinite dimensional algebraic separable field extension and an index with a top element adjoined -/
abbrev JBEmbeddingFiltration1 : Type _ := Σ K : Type, Σ k : Field K, letI := k; Σ L : Type, Σ l : Field L, letI := l; Σ b : Algebra K L, letI := b; PLift (Fact (Cardinal.aleph0 ≤ Module.rank K L)) × PLift (Algebra.IsAlgebraic K L) × PLift (Algebra.IsSeparable K L) × WithTop (Module.rank K L).ord.ToType
noncomputable abbrev JBEmbeddingFiltration1Property (x : JBEmbeddingFiltration1) : Prop := by
  rcases x with ⟨K,k,L,l,b,⟨a⟩,⟨r⟩,⟨s⟩,j⟩
  exact let e := Field.Emb.Cardinal.equivSucc (F := K) (E := L) j; Function.LeftInverse e.symm e
/-- an infinite dimensional algebraic separable field extension and a successor prelimit index -/
abbrev JBEmbeddingFiltration2 : Type _ := Σ K : Type, Σ k : Field K, letI := k; Σ L : Type, Σ l : Field L, letI := l; Σ b : Algebra K L, letI := b; PLift (Fact (Cardinal.aleph0 ≤ Module.rank K L)) × PLift (Algebra.IsAlgebraic K L) × PLift (Algebra.IsSeparable K L) × (Σ j : WithTop (Module.rank K L).ord.ToType, PLift (Order.IsSuccPrelimit j))
noncomputable abbrev JBEmbeddingFiltration2Property (x : JBEmbeddingFiltration2) : Prop := by
  rcases x with ⟨K,k,L,l,b,⟨a⟩,⟨r⟩,⟨s⟩,j,⟨h⟩⟩
  exact let e := Field.Emb.Cardinal.equivLim (F := K) (E := L) h; Function.LeftInverse e.symm e
end JBEmbeddingFiltrationBijectionsModels
section JBFieldGeneratorsAndCoordinatesModels
open Polynomial
/-- a field extension and an intermediate field -/
abbrev JBIntermediateAdjoinOrder : Type _ := Σ K : Type, Σ k : Field K, letI := k; Σ L : Type, Σ l : Field L, letI := l; Σ b : Algebra K L, letI := b; IntermediateField K L
noncomputable abbrev JBIntermediateAdjoinOrderProperty (x : JBIntermediateAdjoinOrder) : Prop := by
  rcases x with ⟨K,k,L,l,b,S⟩
  exact IntermediateField.adjoin K (S : Set L) ≤ S
/-- a finite separable extension and an element -/
abbrev JBSeparablePowerCoordinates : Type _ := Σ K : Type, Σ k : Field K, letI := k; Σ L : Type, Σ l : Field L, letI := l; Σ b : Algebra K L, letI := b; PLift (FiniteDimensional K L) × PLift (Algebra.IsSeparable K L) × L
noncomputable abbrev JBSeparablePowerCoordinatesProperty (x : JBSeparablePowerCoordinates) : Prop := by
  rcases x with ⟨K,k,L,l,b,⟨a⟩,⟨b₁⟩,x⟩
  exact let e := (Field.powerBasisOfFiniteOfSeparable K L).basis.repr; e.symm (e x) = x
end JBFieldGeneratorsAndCoordinatesModels
section JBFiniteGaloisTowerRestrictionsModels
open Polynomial CategoryTheory
/-- a field extension and an object of the opposite category of finite Galois intermediate fields -/
abbrev JBFiniteGaloisRestriction : Type _ := Σ K : Type, Σ k : Field K, letI := k; Σ L : Type, Σ l : Field L, letI := l; Σ b : Algebra K L, letI := b; (FiniteGaloisIntermediateField K L)ᵒᵖ
noncomputable abbrev JBFiniteGaloisRestrictionProperty (x : JBFiniteGaloisRestriction) : Prop := by
  rcases x with ⟨K,k,L,l,b,X⟩
  exact finGaloisGroupMap (𝟙 X) = 𝟙 X.unop.finGaloisGroup
/-- two polynomials over a field with nonconstant inner polynomial and two automorphisms in the Galois group of the composite -/
abbrev JBPolynomialGalComposition : Type _ := Σ K : Type, Σ k : Field K, letI := k; Σ f : Polynomial K, Σ g : Polynomial K, PLift (g.natDegree ≠ 0) × (f.comp g).Gal × (f.comp g).Gal
noncomputable abbrev JBPolynomialGalCompositionProperty (x : JBPolynomialGalComposition) : Prop := by
  rcases x with ⟨K,k,f,g,⟨h⟩,x,y⟩
  exact Polynomial.Gal.restrictComp f g h (x*y) = Polynomial.Gal.restrictComp f g h x * Polynomial.Gal.restrictComp f g h y
end JBFiniteGaloisTowerRestrictionsModels
section JBKrullBasisAndSplittingMapsModels
open Polynomial
/-- a field extension and a basic identity neighborhood in its Galois group -/
abbrev JBKrullBasisIdentity : Type _ := Σ K : Type, Σ k : Field K, letI := k; Σ L : Type, Σ l : Field L, letI := l; Σ b : Algebra K L, letI := b; {U : Set (L ≃ₐ[K] L) // U ∈ galBasis K L}
noncomputable abbrev JBKrullBasisIdentityProperty (x : JBKrullBasisIdentity) : Prop := by
  rcases x with ⟨K,k,L,l,b,⟨U,h⟩⟩
  exact (1 : L ≃ₐ[K] L) ∈ U
/-- a finite set of monic polynomials and a scalar over a field -/
abbrev JBSplittingScalarImage : Type _ := Σ K : Type, Σ k : Field K, letI := k; Finset (AlgebraicClosure.Monics K) × K
noncomputable abbrev JBSplittingScalarImageProperty (x : JBSplittingScalarImage) : Prop := by
  rcases x with ⟨K,k,S,x⟩
  exact (AlgebraicClosure.toSplittingField S) (algebraMap K _ x) = algebraMap K _ x
end JBKrullBasisAndSplittingMapsModels
section JBCongruenceProductsModels
open Function
/-- a multiplicative congruence on a commutative monoid -/
abbrev JBCongruenceGen : Type _ := Σ M : Type, Σ a : CommMonoid M, letI := a; Con M
noncomputable abbrev JBCongruenceGenProperty (x : JBCongruenceGen) : Prop := by
  rcases x with ⟨M,a,r⟩
  exact (Con.gi M).choice (⇑r) (le_of_eq (congrArg (fun c : Con M => ⇑c) ((Con.gi M).l_u_eq r))) = r
/-- a family of congruences on a commutative monoid and two tuples -/
abbrev JBCongruencePi : Type _ := Σ M : Type, Σ a : CommMonoid M, letI := a; Σ I : Type, (I → Con M) × (I → M) × (I → M)
noncomputable abbrev JBCongruencePiProperty (x : JBCongruencePi) : Prop := by
  rcases x with ⟨M,a,I,r,x,y⟩
  exact Con.pi (f := fun _ : I => M) r x y ↔ ∀ i, r i (x i) (y i)
end JBCongruenceProductsModels
section JBAddCongruenceProductsModels
open Function
/-- a additive congruence on a commutative monoid -/
abbrev JBAddCongruenceGen : Type _ := Σ M : Type, Σ a : AddCommMonoid M, letI := a; AddCon M
noncomputable abbrev JBAddCongruenceGenProperty (x : JBAddCongruenceGen) : Prop := by
  rcases x with ⟨M,a,r⟩
  exact (AddCon.gi M).choice (⇑r) (le_of_eq (congrArg (fun c : AddCon M => ⇑c) ((AddCon.gi M).l_u_eq r))) = r
/-- a family of congruences on a commutative additive monoid and two tuples -/
abbrev JBAddCongruencePi : Type _ := Σ M : Type, Σ a : AddCommMonoid M, letI := a; Σ I : Type, (I → AddCon M) × (I → M) × (I → M)
noncomputable abbrev JBAddCongruencePiProperty (x : JBAddCongruencePi) : Prop := by
  rcases x with ⟨M,a,I,r,x,y⟩
  exact AddCon.pi (f := fun _ : I => M) r x y ↔ ∀ i, r i (x i) (y i)
end JBAddCongruenceProductsModels
section JBLocalizationOrderComparisonsModels
open Function
/-- a partially ordered cancellative commutative monoid, a denominator in a submonoid and two numerators -/
abbrev JBLocalizationOrder : Type _ := Σ M : Type, Σ a : CommMonoid M, letI := a; Σ b : PartialOrder M, letI := b; PLift (IsOrderedCancelMonoid M) × (Σ S : Submonoid M, S × M × M)
noncomputable abbrev JBLocalizationOrderProperty (x : JBLocalizationOrder) : Prop := by
  rcases x with ⟨M,a,b,⟨u⟩,S,d,x,y⟩
  exact Localization.mkOrderEmbedding d x ≤ Localization.mkOrderEmbedding d y ↔ x ≤ y
/-- a numerator and denominator for a localization of a commutative monoid -/
abbrev JBLocalizationRelation : Type _ := Σ M : Type, Σ a : CommMonoid M, letI := a; Σ S : Submonoid M, M × S
noncomputable abbrev JBLocalizationRelationProperty (x : JBLocalizationRelation) : Prop := by
  rcases x with ⟨M,a,S,x⟩
  exact Localization.r' S x x
end JBLocalizationOrderComparisonsModels
section JBAddLocalizationOrderComparisonsModels
open Function
/-- a partially ordered cancellative commutative additive monoid, a denominator in a submonoid and two numerators -/
abbrev JBAddLocalizationOrder : Type _ := Σ M : Type, Σ a : AddCommMonoid M, letI := a; Σ b : PartialOrder M, letI := b; PLift (IsOrderedCancelAddMonoid M) × (Σ S : AddSubmonoid M, S × M × M)
noncomputable abbrev JBAddLocalizationOrderProperty (x : JBAddLocalizationOrder) : Prop := by
  rcases x with ⟨M,a,b,⟨u⟩,S,d,x,y⟩
  exact AddLocalization.mkOrderEmbedding d x ≤ AddLocalization.mkOrderEmbedding d y ↔ x ≤ y
/-- a numerator and denominator for a localization of a commutative additive monoid -/
abbrev JBAddLocalizationRelation : Type _ := Σ M : Type, Σ a : AddCommMonoid M, letI := a; Σ S : AddSubmonoid M, M × S
noncomputable abbrev JBAddLocalizationRelationProperty (x : JBAddLocalizationRelation) : Prop := by
  rcases x with ⟨M,a,S,x⟩
  exact AddLocalization.r' S x x
end JBAddLocalizationOrderComparisonsModels
section JBGroupExtensionSectionsModels
open Function
/-- a multiplicative group extension and a quotient element -/
abbrev JBGroupExtensionSection : Type _ := Σ N : Type, Σ n : Group N, letI := n; Σ E : Type, Σ e : Group E, letI := e; Σ G : Type, Σ g : Group G, letI := g; GroupExtension N E G × G
noncomputable abbrev JBGroupExtensionSectionProperty (x : JBGroupExtensionSection) : Prop := by
  rcases x with ⟨N,n,E,e,G,g,S,x⟩
  exact S.rightHom (S.surjInvRightHom x) = x
/-- an equivalence of multiplicative group extensions and a middle group element -/
abbrev JBGroupExtensionReverse : Type _ := Σ N : Type, Σ n : Group N, letI := n; Σ E : Type, Σ e : Group E, letI := e; Σ G : Type, Σ g : Group G, letI := g; Σ D : Type, Σ d : Group D, letI := d; Σ S : GroupExtension N E G, Σ T : GroupExtension N D G, S.Equiv T × E
noncomputable abbrev JBGroupExtensionReverseProperty (x : JBGroupExtensionReverse) : Prop := by
  rcases x with ⟨N,n,E,e,G,g,D,d,S,T,f,x⟩
  exact GroupExtension.Equiv.Simps.symm_apply f (f x) = x
end JBGroupExtensionSectionsModels
section JBAddGroupExtensionSectionsModels
open Function
/-- an additive group extension and a quotient element -/
abbrev JBAddGroupExtensionSection : Type _ := Σ N : Type, Σ n : AddGroup N, letI := n; Σ E : Type, Σ e : AddGroup E, letI := e; Σ G : Type, Σ g : AddGroup G, letI := g; AddGroupExtension N E G × G
noncomputable abbrev JBAddGroupExtensionSectionProperty (x : JBAddGroupExtensionSection) : Prop := by
  rcases x with ⟨N,n,E,e,G,g,S,x⟩
  exact S.rightHom (S.surjInvRightHom x) = x
/-- an equivalence of additive group extensions and a middle group element -/
abbrev JBAddGroupExtensionReverse : Type _ := Σ N : Type, Σ n : AddGroup N, letI := n; Σ E : Type, Σ e : AddGroup E, letI := e; Σ G : Type, Σ g : AddGroup G, letI := g; Σ D : Type, Σ d : AddGroup D, letI := d; Σ S : AddGroupExtension N E G, Σ T : AddGroupExtension N D G, S.Equiv T × E
noncomputable abbrev JBAddGroupExtensionReverseProperty (x : JBAddGroupExtensionReverse) : Prop := by
  rcases x with ⟨N,n,E,e,G,g,D,d,S,T,f,x⟩
  exact AddGroupExtension.Equiv.Simps.symm_apply f (f x) = x
end JBAddGroupExtensionSectionsModels
section JBOreUnitLawsModels
open Function
/-- a commutative monoid and a submonoid with a denominator -/
abbrev JBOreUnitProduct : Type _ := Σ R : Type, Σ r : CommMonoid R, letI := r; Σ S : Submonoid R, S
noncomputable abbrev JBOreUnitProductProperty (x : JBOreUnitProduct) : Prop := by
  rcases x with ⟨R,r,S,x⟩
  exact let u := OreLocalization.numeratorUnit x; u.val * u.inv = 1
/-- a commutative monoid and a submonoid with a localization element -/
abbrev JBOrePower : Type _ := Σ R : Type, Σ r : CommMonoid R, letI := r; Σ S : Submonoid R, OreLocalization S R
noncomputable abbrev JBOrePowerProperty (x : JBOrePower) : Prop := by
  rcases x with ⟨R,r,S,x⟩
  exact OreLocalization.npow 1 x = x
/-- a commutative monoid and a submonoid with a localization element -/
abbrev JBOreIdentity : Type _ := Σ R : Type, Σ r : CommMonoid R, letI := r; Σ S : Submonoid R, OreLocalization S R
noncomputable abbrev JBOreIdentityProperty (x : JBOreIdentity) : Prop := by
  rcases x with ⟨R,r,S,x⟩
  exact (OreLocalization.one : OreLocalization S R) * x = x
end JBOreUnitLawsModels
section JBAddOreUnitLawsModels
open Function
/-- a commutative additive monoid and a submonoid with a denominator -/
abbrev JBAddOreUnitProduct : Type _ := Σ R : Type, Σ r : AddCommMonoid R, letI := r; Σ S : AddSubmonoid R, S
noncomputable abbrev JBAddOreUnitProductProperty (x : JBAddOreUnitProduct) : Prop := by
  rcases x with ⟨R,r,S,x⟩
  exact let u := AddOreLocalization.numeratorAddUnit x; u.val + u.neg = 0
/-- a commutative additive monoid and a submonoid with a localization element -/
abbrev JBAddOrePower : Type _ := Σ R : Type, Σ r : AddCommMonoid R, letI := r; Σ S : AddSubmonoid R, AddOreLocalization S R
noncomputable abbrev JBAddOrePowerProperty (x : JBAddOrePower) : Prop := by
  rcases x with ⟨R,r,S,x⟩
  exact AddOreLocalization.nsmul 1 x = x
/-- a commutative additive monoid and a submonoid with a localization element -/
abbrev JBAddOreIdentity : Type _ := Σ R : Type, Σ r : AddCommMonoid R, letI := r; Σ S : AddSubmonoid R, AddOreLocalization S R
noncomputable abbrev JBAddOreIdentityProperty (x : JBAddOreIdentity) : Prop := by
  rcases x with ⟨R,r,S,x⟩
  exact (AddOreLocalization.zero : AddOreLocalization S R) + x = x
end JBAddOreUnitLawsModels
section JBLocalizationUniversalTestsModels
open Function
/-- a map of commutative monoids satisfying the unit, fraction and equality conditions for localization at a submonoid, and a denominator -/
abbrev JBLocalizationNumerator : Type _ := Σ M : Type, Σ m : CommMonoid M, letI := m; Σ S : Submonoid M, Σ N : Type, Σ n : CommMonoid N, letI := n; Σ f : M →* N, PLift (∀ y : S, IsUnit (f y)) × PLift (∀ z, ∃ p : M × S, z * f p.2 = f p.1) × PLift (∀ x y, f x = f y → ∃ c : S, ↑c * x = ↑c * y) × S
noncomputable abbrev JBLocalizationNumeratorProperty (x : JBLocalizationNumerator) : Prop := by
  rcases x with ⟨M,m,S,N,n,f,⟨a⟩,⟨b⟩,⟨c⟩,d⟩
  exact IsUnit ((MonoidHom.toLocalizationMap f a b c) d)
/-- two elements of a localization of a commutative monoid -/
abbrev JBLocalizationPair : Type _ := Σ M : Type, Σ m : CommMonoid M, letI := m; Σ S : Submonoid M, Localization S × Localization S
noncomputable abbrev JBLocalizationPairProperty (x : JBLocalizationPair) : Prop := by
  rcases x with ⟨M,m,S,x,y⟩
  exact ∀ P : Localization S → Localization S → Prop, (∀ a c : M, ∀ b d : S, P (Localization.mk a b) (Localization.mk c d)) → P x y
end JBLocalizationUniversalTestsModels
section JBAddLocalizationUniversalTestsModels
open Function
/-- a map of commutative additive monoids satisfying the unit, fraction and equality conditions for localization at a submonoid, and a denominator -/
abbrev JBAddLocalizationNumerator : Type _ := Σ M : Type, Σ m : AddCommMonoid M, letI := m; Σ S : AddSubmonoid M, Σ N : Type, Σ n : AddCommMonoid N, letI := n; Σ f : M →+ N, PLift (∀ y : S, IsAddUnit (f y)) × PLift (∀ z, ∃ p : M × S, z + f p.2 = f p.1) × PLift (∀ x y, f x = f y → ∃ c : S, ↑c + x = ↑c + y) × S
noncomputable abbrev JBAddLocalizationNumeratorProperty (x : JBAddLocalizationNumerator) : Prop := by
  rcases x with ⟨M,m,S,N,n,f,⟨a⟩,⟨b⟩,⟨c⟩,d⟩
  exact IsAddUnit ((AddMonoidHom.toLocalizationMap f a b c) d)
/-- two elements of a localization of a commutative additive monoid -/
abbrev JBAddLocalizationPair : Type _ := Σ M : Type, Σ m : AddCommMonoid M, letI := m; Σ S : AddSubmonoid M, AddLocalization S × AddLocalization S
noncomputable abbrev JBAddLocalizationPairProperty (x : JBAddLocalizationPair) : Prop := by
  rcases x with ⟨M,m,S,x,y⟩
  exact ∀ P : AddLocalization S → AddLocalization S → Prop, (∀ a c : M, ∀ b d : S, P (AddLocalization.mk a b) (AddLocalization.mk c d)) → P x y
end JBAddLocalizationUniversalTestsModels
section JBOreLocalizationComparisonsModels
open Function
/-- an element of the localization of a commutative monoid -/
abbrev JBOreCommutativeEquivalence : Type _ := Σ R : Type, Σ r : CommMonoid R, letI := r; Σ S : Submonoid R, Localization S
noncomputable abbrev JBOreCommutativeEquivalenceProperty (x : JBOreCommutativeEquivalence) : Prop := by
  rcases x with ⟨R,r,S,x⟩
  exact let e := OreLocalization.equivMonoidLocalization R S; e.symm (e x) = x
/-- two elements of a commutative monoid and a submonoid -/
abbrev JBOreCommutativeNatural : Type _ := Σ R : Type, Σ r : CommMonoid R, letI := r; Σ _S : Submonoid R, R × R
noncomputable abbrev JBOreCommutativeNaturalProperty (x : JBOreCommutativeNatural) : Prop := by
  rcases x with ⟨R,r,S,x,y⟩
  exact (OreLocalization.localizationMap R S) (x*y) = (OreLocalization.localizationMap R S) x * (OreLocalization.localizationMap R S) y
end JBOreLocalizationComparisonsModels
section JBOreLocalizationNeutralActionsModels
open Function
/-- an additive Ore localization element over a commutative additive monoid -/
abbrev JBAddOreAction : Type _ := Σ R : Type, Σ r : AddCommMonoid R, letI := r; Σ S : AddSubmonoid R, AddOreLocalization S R
noncomputable abbrev JBAddOreActionProperty (x : JBAddOreAction) : Prop := by
  rcases x with ⟨R,r,S,x⟩
  exact AddOreLocalization.hvadd (0 : R) x = x
/-- an Ore localization element over a commutative monoid with zero -/
abbrev JBOreZeroProduct : Type _ := Σ R : Type, Σ r : CommMonoidWithZero R, letI := r; Σ S : Submonoid R, OreLocalization S R
noncomputable abbrev JBOreZeroProductProperty (x : JBOreZeroProduct) : Prop := by
  rcases x with ⟨R,r,S,x⟩
  exact (OreLocalization.zero : OreLocalization S R) * x = 0
end JBOreLocalizationNeutralActionsModels
section JBRegularWreathCoordinatesModels
open Function
/-- an element of a regular wreath product -/
abbrev JBWreathProductPoint : Type _ := Σ D : Type, Σ d : Group D, letI := d; Σ Q : Type, Σ q : Group Q, letI := q; RegularWreathProduct D Q
noncomputable abbrev JBWreathProductPointProperty (x : JBWreathProductPoint) : Prop := by
  rcases x with ⟨D,d,Q,q,x⟩
  exact let e := RegularWreathProduct.equivProd D Q; e.symm (e x) = x
/-- a wreath product element with automorphisms of its two factors -/
abbrev JBWreathProductChange : Type _ := Σ D : Type, Σ d : Group D, letI := d; Σ Q : Type, Σ q : Group Q, letI := q; Σ _ : D ≃* D, Σ _ : Q ≃* Q, RegularWreathProduct D Q
noncomputable abbrev JBWreathProductChangeProperty (x : JBWreathProductChange) : Prop := by
  rcases x with ⟨D,d,Q,q,f,h,x⟩
  exact let e := RegularWreathProduct.congr f h; e.symm (e x) = x
end JBRegularWreathCoordinatesModels
section JBIteratedWreathPermutationsModels
open Function
/-- two elements of an iterated regular wreath product -/
abbrev JBWreathPermutationProduct : Type _ := Σ G : Type, Σ g : Group G, letI := g; Σ n : ℕ, IteratedWreathProduct G n × IteratedWreathProduct G n
noncomputable abbrev JBWreathPermutationProductProperty (x : JBWreathPermutationProduct) : Prop := by
  rcases x with ⟨G,g,n,x,y⟩
  exact let f := iteratedWreathToPermHom G n; f (x*y) = f x * f y
/-- an element of a Sylow subgroup of a permutation group of prime power degree with a model group of prime order -/
abbrev JBSylowWreathComparison : Type _ := Σ p : ℕ, Σ h : PLift (Fact p.Prime), letI := h.down; Σ n : ℕ, Σ A : Type, Σ i : Fintype A, letI := i; Σ _ : PLift (Nat.card A = p ^ n), Σ G : Type, Σ g : Group G, letI := g; Σ j : Fintype G, letI := j; Σ _ : PLift (Nat.card G = p), Σ P : Sylow p (Equiv.Perm A), ↥P
noncomputable abbrev JBSylowWreathComparisonProperty (x : JBSylowWreathComparison) : Prop := by
  rcases x with ⟨p,⟨h⟩,n,A,i,u,G,g,j,v,P,x⟩
  exact let e := Sylow.mulEquivIteratedWreathProduct p n A u.down G v.down P; e.symm (e x) = x
end JBIteratedWreathPermutationsModels
section JBPermutationCycleRecoveriesModels
open Function
/-- a cyclic permutation of a finite type -/
abbrev JBCycleRecovery0 : Type _ := Σ A : Type, Σ f : Fintype A, letI := f; Σ d : DecidableEq A, letI := d; { x : Equiv.Perm A // x.IsCycle }
noncomputable abbrev JBCycleRecovery0Property (x : JBCycleRecovery0) : Prop := by
  rcases x with ⟨A,f,d,x⟩
  exact let e := (Equiv.Perm.isoCycle (α := A)); e.symm (e x) = x
/-- a cyclic permutation of a finite type -/
abbrev JBCycleRecovery1 : Type _ := Σ A : Type, Σ f : Fintype A, letI := f; Σ d : DecidableEq A, letI := d; { x : Equiv.Perm A // x.IsCycle }
noncomputable abbrev JBCycleRecovery1Property (x : JBCycleRecovery1) : Prop := by
  rcases x with ⟨A,f,d,x⟩
  exact let e := (Equiv.Perm.isoCycle' (α := A)); e.symm (e x) = x
end JBPermutationCycleRecoveriesModels
section JBFocalQuotientRecoveriesModels
open Function
/-- a class modulo the kernel of the focal transfer for a Sylow subgroup of finite index -/
abbrev JBFocalQuotientComparison : Type _ := Σ G : Type, Σ g : Group G, letI := g; Σ p : ℕ, Σ h : PLift (Fact p.Prime), letI := h.down; Σ P : Sylow p G, Σ i : PLift P.FiniteIndex, letI := i.down; G ⧸ P.transferFocal.ker
noncomputable abbrev JBFocalQuotientComparisonProperty (x : JBFocalQuotientComparison) : Prop := by
  rcases x with ⟨G,g,p,⟨h⟩,P,⟨i⟩,x⟩
  exact let e := Subgroup.transferFocal.quotientKerMulEquivQuotientFocalSubroupOf P; e.symm (e x) = x
/-- an element of the quaternion group at parameter zero -/
abbrev JBQuaternionDihedralRecovery : Type _ := QuaternionGroup 0
noncomputable abbrev JBQuaternionDihedralRecoveryProperty (x : JBQuaternionDihedralRecovery) : Prop := by
  exact let e := QuaternionGroup.quaternionGroupZeroEquivDihedralGroupZero; e.symm (e x) = x
end JBFocalQuotientRecoveriesModels
section JBIwasawaGeneratingFamiliesModels
open Function
open scoped Classical
/-- an element of the symmetric group on a finite type -/
abbrev JBIwasawaGenerators2 : Type _ := Σ A : Type, Σ f : Fintype A, letI := f; Σ d : DecidableEq A, letI := d; Equiv.Perm A
noncomputable abbrev JBIwasawaGenerators2Property (x : JBIwasawaGenerators2) : Prop := by
  rcases x with ⟨A,f,d,x⟩
  exact x ∈ iSup (Equiv.Perm.iwasawaStructure_two (α := A)).T
/-- an element of the alternating group on a finite type -/
abbrev JBIwasawaGenerators3 : Type _ := Σ A : Type, Σ f : Fintype A, letI := f; Σ d : DecidableEq A, letI := d; alternatingGroup A
noncomputable abbrev JBIwasawaGenerators3Property (x : JBIwasawaGenerators3) : Prop := by
  rcases x with ⟨A,f,d,x⟩
  exact x ∈ iSup (alternatingGroup.iwasawaStructure_three (α := A)).T
/-- an element of the alternating group on a finite type with at least five elements -/
abbrev JBIwasawaGenerators4 : Type _ := Σ A : Type, Σ f : Fintype A, letI := f; Σ d : DecidableEq A, letI := d; Σ _ : PLift (5 ≤ Nat.card A), alternatingGroup A
noncomputable abbrev JBIwasawaGenerators4Property (x : JBIwasawaGenerators4) : Prop := by
  rcases x with ⟨A,f,d,h,x⟩
  exact x ∈ iSup (alternatingGroup.iwasawaStructure_four (α := A) h.down).T
end JBIwasawaGeneratingFamiliesModels
section JBNormalFixedPointStabilityModels
open Function
/-- a group element and a point of a group action with a normal subgroup -/
abbrev JBFixedPointStability : Type _ := Σ G : Type, Σ g : Group G, letI := g; Σ A : Type, Σ m : MulAction G A, letI := m; Σ H : Subgroup G, Σ h : PLift H.Normal, letI := h.down; G × A
noncomputable abbrev JBFixedPointStabilityProperty (x : JBFixedPointStability) : Prop := by
  rcases x with ⟨G,g,A,m,H,⟨h⟩,s,x⟩
  exact x ∈ (fixedPointsSubMulOfNormal (H := H) (α := A)) → s • x ∈ (fixedPointsSubMulOfNormal (H := H) (α := A))
/-- a group element and a point of a group action with a normal subgroup -/
abbrev JBAddFixedPointStability : Type _ := Σ G : Type, Σ g : AddGroup G, letI := g; Σ A : Type, Σ m : AddAction G A, letI := m; Σ H : AddSubgroup G, Σ h : PLift H.Normal, letI := h.down; G × A
noncomputable abbrev JBAddFixedPointStabilityProperty (x : JBAddFixedPointStability) : Prop := by
  rcases x with ⟨G,g,A,m,H,⟨h⟩,s,x⟩
  exact x ∈ (fixedPointsSubAddOfNormal (H := H) (α := A)) → s +ᵥ x ∈ (fixedPointsSubAddOfNormal (H := H) (α := A))
/-- a unit and a point of a distributive action -/
abbrev JBUnitNonzeroStability : Type _ := Σ R : Type, Σ r : Monoid R, letI := r; Σ M : Type, Σ m : AddCommMonoid M, letI := m; Σ a : DistribMulAction R M, letI := a; Rˣ × M
noncomputable abbrev JBUnitNonzeroStabilityProperty (x : JBUnitNonzeroStability) : Prop := by
  rcases x with ⟨R,r,M,m,a,s,x⟩
  exact x ∈ Units.nonZeroSubMul R M → s • x ∈ Units.nonZeroSubMul R M
end JBNormalFixedPointStabilityModels
section JBEquivariantHomomorphismConversionsModels
open Function
/-- an equivariant endomorphism and two points of its domain -/
abbrev JBMulDistribMulActionBundling : Type _ := Σ M : Type, Σ m : Monoid M, letI := m; Σ R : Type, Σ r : Monoid R, letI := r; Σ a : MulDistribMulAction M R, letI := a; (MulDistribMulActionHom (MonoidHom.id M) R R) × R × R
noncomputable abbrev JBMulDistribMulActionBundlingProperty (x : JBMulDistribMulActionBundling) : Prop := by
  rcases x with ⟨M,m,R,r,a,f,x,y⟩
  exact let g := MulDistribMulActionSemiHomClass.toMulDistribMulActionHom f; g (x * y) = g x * g y
/-- an equivariant endomorphism and two points of its domain -/
abbrev JBDistribMulActionBundling : Type _ := Σ M : Type, Σ m : Monoid M, letI := m; Σ R : Type, Σ r : AddMonoid R, letI := r; Σ a : DistribMulAction M R, letI := a; (DistribMulActionHom (MonoidHom.id M) R R) × R × R
noncomputable abbrev JBDistribMulActionBundlingProperty (x : JBDistribMulActionBundling) : Prop := by
  rcases x with ⟨M,m,R,r,a,f,x,y⟩
  exact let g := DistribMulActionSemiHomClass.toDistribMulActionHom f; g (x + y) = g x + g y
/-- an equivariant endomorphism and two points of its domain -/
abbrev JBMulSemiringActionBundling : Type _ := Σ M : Type, Σ m : Monoid M, letI := m; Σ R : Type, Σ r : Semiring R, letI := r; Σ a : MulSemiringAction M R, letI := a; (MulSemiringActionHom (MonoidHom.id M) R R) × R × R
noncomputable abbrev JBMulSemiringActionBundlingProperty (x : JBMulSemiringActionBundling) : Prop := by
  rcases x with ⟨M,m,R,r,a,f,x,y⟩
  exact let g := MulSemiringActionHomClass.toMulSemiringActionHom f; g (x * y) = g x * g y
end JBEquivariantHomomorphismConversionsModels
section JBEquivariantSemiringInversesModels
open Function
/-- an equivariant semiring endomorphism with a two-sided inverse and an input -/
abbrev JBSemiringInverseSample : Type _ := Σ M : Type, Σ m : Monoid M, letI := m; Σ R : Type, Σ r : Semiring R, letI := r; Σ a : MulSemiringAction M R, letI := a; Σ f : MulSemiringActionHom (MonoidHom.id M) R R, Σ g : R → R, Σ _ : PLift (LeftInverse g f), Σ _ : PLift (RightInverse g f), R
noncomputable abbrev JBSemiringInverseSampleProperty (x : JBSemiringInverseSample) : Prop := by
  rcases x with ⟨M,m,R,r,a,f,g,h,k,x⟩
  exact let u := MulSemiringActionHom.inverse' (φ' := (MonoidHom.id M)) f g (fun _ => rfl) h.down k.down; u (f x) = x
end JBEquivariantSemiringInversesModels
section JBHNNDefiningRelationsModels
open Function Monoid Coprod Multiplicative
/-- an isomorphism of subgroups and an element of the source subgroup -/
abbrev JBHNNRelationPoint : Type _ := Σ G : Type, Σ g : Group G, letI := g; Σ A : Subgroup G, Σ B : Subgroup G, Σ _ : A ≃* B, ↥A
noncomputable abbrev JBHNNRelationPointProperty (x : JBHNNRelationPoint) : Prop := by
  rcases x with ⟨G,g,A,B,f,x⟩
  exact (HNNExtension.con G A B f) (inr (ofAdd 1) * inl (x : G)) (inl (f x : G) * inr (ofAdd 1))
/-- an element of a group viewed with the conjugation action -/
abbrev JBConjRecPoint : Type _ := Σ G : Type, Σ g : Group G, letI := g; ConjAct G
noncomputable abbrev JBConjRecPointProperty (x : JBConjRecPoint) : Prop := by
  rcases x with ⟨G,g,x⟩
  exact ConjAct.toConjAct (ConjAct.rec (C := fun _ => G) (fun y => y) x) = x
end JBHNNDefiningRelationsModels
section JBKummerAutomorphismParametersModels
open Polynomial
/-- a root of unity over a field with a primitive root of the given nonzero order and an irreducible binomial of this degree -/
abbrev JBKummerParameter : Type _ := Σ K : Type, Σ k : Field K, letI := k; Σ n : ℕ, Σ z : PLift (NeZero n), letI := z.down; Σ _ : PLift (primitiveRoots n K).Nonempty, Σ a : K, Σ _ : PLift (Irreducible ((Polynomial.X : Polynomial K) ^ n - Polynomial.C a)), ↥(rootsOfUnity n K)
noncomputable abbrev JBKummerParameterProperty (x : JBKummerParameter) : Prop := by
  rcases x with ⟨K,k,n,⟨z⟩,h,a,u,x⟩
  exact let e := autAdjoinRootXPowSubCEquiv h.down (a := a) u.down; e.symm (e x) = x
end JBKummerAutomorphismParametersModels
section JBLocalizedSectionUniquenessModels
open Function
/-- two localized elements in a commutative monoid -/
abbrev JBLocalizationSectionUniqueness : Type _ := Σ M : Type, Σ m : CommMonoid M, letI := m; Σ S : Submonoid M, Localization S × Localization S
noncomputable abbrev JBLocalizationSectionUniquenessProperty (x : JBLocalizationSectionUniqueness) : Prop := by
  rcases x with ⟨M,m,S,x,y⟩
  exact ∀ P : Localization S → Localization S → Type, ∀ [i : ∀ a b, Subsingleton (P a b)] (f : ∀ a c : M, ∀ b d : S, P (Localization.mk a b) (Localization.mk c d)) (u : P x y), Localization.recOnSubsingleton₂ (r := P) x y f = u
/-- two localized elements in a commutative monoid -/
abbrev JBAddLocalizationSectionUniqueness : Type _ := Σ M : Type, Σ m : AddCommMonoid M, letI := m; Σ S : AddSubmonoid M, AddLocalization S × AddLocalization S
noncomputable abbrev JBAddLocalizationSectionUniquenessProperty (x : JBAddLocalizationSectionUniqueness) : Prop := by
  rcases x with ⟨M,m,S,x,y⟩
  exact ∀ P : AddLocalization S → AddLocalization S → Type, ∀ [i : ∀ a b, Subsingleton (P a b)] (f : ∀ a c : M, ∀ b d : S, P (AddLocalization.mk a b) (AddLocalization.mk c d)) (u : P x y), AddLocalization.recOnSubsingleton₂ (r := P) x y f = u
end JBLocalizedSectionUniquenessModels
section
open CategoryTheory
/-- A class order isomorphism with one marked finite class. -/
structure MulFiniteClassTransportData where
  M : Type
  [g1 : CommGroup M]
  [o1 : LinearOrder M]
  [m1 : IsOrderedMonoid M]
  N : Type
  [g2 : CommGroup N]
  [o2 : LinearOrder N]
  [m2 : IsOrderedMonoid N]
  e : MulArchimedeanClass M ≃o MulArchimedeanClass N
  x : FiniteMulArchimedeanClass M
/-- Marked isomorphism of multiplicative archimedean class orders. -/
noncomputable abbrev MulFiniteClassTransportInput : Type 1 :=
  MulFiniteClassTransportData
/-- Target value for multiplicative archimedean transport. -/
noncomputable abbrev MulFiniteClassTransportOutput : Type 1 :=
  Σ x : MulFiniteClassTransportData, letI := x.g2; letI := x.o2; letI := x.m2;  MulArchimedeanClass x.N
noncomputable abbrev MulFiniteClassTransportRestrict (x : MulFiniteClassTransportInput) : MulFiniteClassTransportOutput := letI := x.g1; letI := x.o1; letI := x.m1; letI := x.g2; letI := x.o2; letI := x.m2; ⟨x, (FiniteMulArchimedeanClass.congrOrderIso x.e x.x : MulArchimedeanClass x.N)⟩
noncomputable abbrev MulFiniteClassTransportDirect (x : MulFiniteClassTransportInput) : MulFiniteClassTransportOutput := letI := x.g1; letI := x.o1; letI := x.m1; letI := x.g2; letI := x.o2; letI := x.m2; ⟨x,x.e x.x⟩
/-- A class order isomorphism with one marked finite class. -/
structure AddFiniteClassTransportData where
  M : Type
  [g1 : AddCommGroup M]
  [o1 : LinearOrder M]
  [m1 : IsOrderedAddMonoid M]
  N : Type
  [g2 : AddCommGroup N]
  [o2 : LinearOrder N]
  [m2 : IsOrderedAddMonoid N]
  e : ArchimedeanClass M ≃o ArchimedeanClass N
  x : FiniteArchimedeanClass M
/-- Marked isomorphism of additive archimedean class orders. -/
noncomputable abbrev AddFiniteClassTransportInput : Type 1 :=
  AddFiniteClassTransportData
/-- Target value for additive archimedean transport. -/
noncomputable abbrev AddFiniteClassTransportOutput : Type 1 :=
  Σ x : AddFiniteClassTransportData, letI := x.g2; letI := x.o2; letI := x.m2;  ArchimedeanClass x.N
noncomputable abbrev AddFiniteClassTransportRestrict (x : AddFiniteClassTransportInput) : AddFiniteClassTransportOutput := letI := x.g1; letI := x.o1; letI := x.m1; letI := x.g2; letI := x.o2; letI := x.m2; ⟨x, (FiniteArchimedeanClass.congrOrderIso x.e x.x : ArchimedeanClass x.N)⟩
noncomputable abbrev AddFiniteClassTransportDirect (x : AddFiniteClassTransportInput) : AddFiniteClassTransportOutput := letI := x.g1; letI := x.o1; letI := x.m1; letI := x.g2; letI := x.o2; letI := x.m2; ⟨x,x.e x.x⟩
end
section
open CategoryTheory
/-- An upper set of finite Archimedean classes over Archimedean scalars. -/
structure OrderedModuleUpperClasses where
  K : Type
  M : Type
  [r : Ring K]
  [o : LinearOrder K]
  [i : IsOrderedRing K]
  [a : Archimedean K]
  [g : AddCommGroup M]
  [p : LinearOrder M]
  [u : IsOrderedAddMonoid M]
  [m : Module K M]
  [s : PosSMulMono K M]
  U : UpperSet (FiniteArchimedeanClass M)
/-- Class cut in an ordered module. -/
noncomputable abbrev OrderedModuleUpperInput : Type 1 :=
  OrderedModuleUpperClasses
/-- Carrier for an ordered module cut. -/
noncomputable abbrev OrderedModuleUpperCarrier : Type 1 :=
  Σ d : OrderedModuleUpperClasses, Set d.M
noncomputable abbrev OrderedModuleUpperSubmodule (x : OrderedModuleUpperInput) : OrderedModuleUpperCarrier := letI := x.r; letI := x.o; letI := x.i; letI := x.a; letI := x.g; letI := x.p; letI := x.u; letI := x.m; letI := x.s; ⟨x,(FiniteArchimedeanClass.submodule x.K x.U : Set x.M)⟩
noncomputable abbrev OrderedModuleUpperSubgroup (x : OrderedModuleUpperInput) : OrderedModuleUpperCarrier := letI := x.g; letI := x.p; letI := x.u; ⟨x,(FiniteArchimedeanClass.addSubgroup x.U : Set x.M)⟩
end
section
open CategoryTheory
/-- Two ordered groups with zero, in the chosen order. -/
structure LexUnitPairData where
  G : Type
  H : Type
  [g : LinearOrderedCommGroupWithZero G]
  [h : LinearOrderedCommGroupWithZero H]
/-- First coordinate for a lexicographic unit product. -/
noncomputable abbrev LexUnitFirstValue : Type 1 :=
  Σ d : LexUnitPairData, d.G
/-- Lexicographic unit product point. -/
noncomputable abbrev LexUnitPoint : Type 1 :=
  Σ d : LexUnitPairData, letI := d.g; letI := d.h; WithZero (Lex (d.Gˣ × d.Hˣ))
/-- First unit or zero for a lexicographic product. -/
noncomputable abbrev LexUnitFirstZero : Type 1 :=
  Σ d : LexUnitPairData, letI := d.g; WithZero (d.Gˣ)
noncomputable abbrev LexUnitLeft (x : LexUnitFirstValue) : LexUnitPoint := letI := x.1.g; letI := x.1.h; ⟨x.1, LinearOrderedCommGroupWithZero.inl x.1.G x.1.H x.2⟩
noncomputable abbrev LexUnitFst (x : LexUnitPoint) : LexUnitFirstValue := letI := x.1.g; letI := x.1.h; ⟨x.1, LinearOrderedCommGroupWithZero.fst x.1.G x.1.H x.2⟩
noncomputable abbrev LexUnitEncode (x : LexUnitFirstValue) : LexUnitFirstZero := letI := x.1.g; ⟨x.1,OrderIso.withZeroUnits.symm x.2⟩
noncomputable abbrev LexUnitDecode (x : LexUnitFirstZero) : LexUnitFirstValue := letI := x.1.g; ⟨x.1,OrderIso.withZeroUnits x.2⟩
end
section
open CategoryTheory
/-- Positive natural denominator. -/
noncomputable abbrev PositiveDenominator : Type :=
  ℕ+
/-- Regular natural denominator. -/
noncomputable abbrev RegularDenominator : Type :=
  ↥(nonZeroDivisors ℕ)
noncomputable abbrev PositiveDenominatorRegular (x : PositiveDenominator) : RegularDenominator := PNat.equivNonZeroDivisorsNat x
noncomputable abbrev RegularDenominatorPositive (x : RegularDenominator) : PositiveDenominator := PNat.equivNonZeroDivisorsNat.symm x
end
section
open CategoryTheory
/-- A ring isomorphism preserving order, with a second description of its forward map. -/
structure OrderedRingMapDescription where
  R : Type
  S : Type
  [r : Ring R]
  [s : Ring S]
  [a : PartialOrder R]
  [b : PartialOrder S]
  e : R ≃+*o S
  f : R → S
  h : f = ⇑e
/-- Second description of an ordered ring isomorphism. -/
noncomputable abbrev OrderedRingMapInput : Type 1 :=
  OrderedRingMapDescription
/-- Forward homomorphism for a ring comparison. -/
noncomputable abbrev OrderedRingMapOutput : Type 1 :=
  Σ x : OrderedRingMapDescription, letI := x.r; letI := x.s; letI := x.a; letI := x.b; x.R →+*o x.S
noncomputable abbrev OrderedRingMapForget (x : OrderedRingMapInput) : OrderedRingMapOutput := letI := x.r; letI := x.s; letI := x.a; letI := x.b; ⟨x,OrderRingIso.toOrderRingHom x.e⟩
noncomputable abbrev OrderedRingMapRewrite (x : OrderedRingMapInput) : OrderedRingMapOutput := letI := x.r; letI := x.s; letI := x.a; letI := x.b; ⟨x,OrderRingHom.copy x.e.toOrderRingHom x.f x.h⟩
end
section
open CategoryTheory
/-- A law preserving equivalence identifying the two orders. -/
structure MulOrderedGroupRuleData where
  M : Type
  N : Type
  [m : CommGroup M]
  [n : CommGroup N]
  [a : PartialOrder M]
  [b : PartialOrder N]
  e : M ≃ N
  h : ∀ {x y}, e x ≤ e y ↔ x ≤ y
  law : ∀ x y, e (x * y) = e x * e y
  f : M → N
  hf : f = ⇑e
/-- Second description of a multiplicative order equivalence. -/
noncomputable abbrev MulOrderedGroupRuleInput : Type 1 :=
  MulOrderedGroupRuleData
/-- Forward multiplicative map for an order equivalence. -/
noncomputable abbrev MulOrderedGroupRuleOutput : Type 1 :=
  Σ x : MulOrderedGroupRuleData, letI := x.m; letI := x.n; letI := x.a; letI := x.b; x.M →*o x.N
noncomputable abbrev MulOrderedGroupRuleDirect (x : MulOrderedGroupRuleInput) : MulOrderedGroupRuleOutput := letI := x.m; letI := x.n; letI := x.a; letI := x.b; ⟨x,OrderMonoidHom.mk' x.e (fun _ _ h => x.h.mpr h) x.law⟩
noncomputable abbrev MulOrderedGroupRuleForget (x : MulOrderedGroupRuleInput) : MulOrderedGroupRuleOutput := letI := x.m; letI := x.n; letI := x.a; letI := x.b; ⟨x, ((OrderMonoidIso.mk' x.e x.h x.law) : x.M →*o x.N)⟩
noncomputable abbrev MulOrderedGroupRuleCopy (x : MulOrderedGroupRuleInput) : MulOrderedGroupRuleOutput := letI := x.m; letI := x.n; letI := x.a; letI := x.b; ⟨x,OrderMonoidHom.copy (OrderMonoidHom.mk' x.e (fun _ _ h => x.h.mpr h) x.law) x.f x.hf⟩
/-- A law preserving equivalence identifying the two orders. -/
structure AddOrderedGroupRuleData where
  M : Type
  N : Type
  [m : AddCommGroup M]
  [n : AddCommGroup N]
  [a : PartialOrder M]
  [b : PartialOrder N]
  e : M ≃ N
  h : ∀ {x y}, e x ≤ e y ↔ x ≤ y
  law : ∀ x y, e (x + y) = e x + e y
  f : M → N
  hf : f = ⇑e
/-- Second description of an additive order equivalence. -/
noncomputable abbrev AddOrderedGroupRuleInput : Type 1 :=
  AddOrderedGroupRuleData
/-- Forward additive map for an order equivalence. -/
noncomputable abbrev AddOrderedGroupRuleOutput : Type 1 :=
  Σ x : AddOrderedGroupRuleData, letI := x.m; letI := x.n; letI := x.a; letI := x.b; x.M →+o x.N
noncomputable abbrev AddOrderedGroupRuleDirect (x : AddOrderedGroupRuleInput) : AddOrderedGroupRuleOutput := letI := x.m; letI := x.n; letI := x.a; letI := x.b; ⟨x,OrderAddMonoidHom.mk' x.e (fun _ _ h => x.h.mpr h) x.law⟩
noncomputable abbrev AddOrderedGroupRuleForget (x : AddOrderedGroupRuleInput) : AddOrderedGroupRuleOutput := letI := x.m; letI := x.n; letI := x.a; letI := x.b; ⟨x, ((OrderAddMonoidIso.mk' x.e x.h x.law) : x.M →+o x.N)⟩
noncomputable abbrev AddOrderedGroupRuleCopy (x : AddOrderedGroupRuleInput) : AddOrderedGroupRuleOutput := letI := x.m; letI := x.n; letI := x.a; letI := x.b; ⟨x,OrderAddMonoidHom.copy (OrderAddMonoidHom.mk' x.e (fun _ _ h => x.h.mpr h) x.law) x.f x.hf⟩
end
section
open CategoryTheory
/-- A member of a family of order and law preserving equivalences. -/
structure MulOrderedIsoFamilyData where
  M : Type
  N : Type
  F : Type
  [m : CommGroup M]
  [n : CommGroup N]
  [a : PartialOrder M]
  [b : PartialOrder N]
  [e : EquivLike F M N]
  [ord : OrderIsoClass F M N]
  [g : MulEquivClass F M N]
  f : F
  x : M
/-- Marked member of a multiplicative order isomorphism family. -/
noncomputable abbrev MulOrderedIsoFamilyInput : Type 1 :=
  MulOrderedIsoFamilyData
/-- Target value for a multiplicative order isomorphism family. -/
noncomputable abbrev MulOrderedIsoFamilyOutput : Type 1 :=
  Σ x : MulOrderedIsoFamilyData, x.N
noncomputable abbrev MulOrderedIsoFamilyBundle (x : MulOrderedIsoFamilyInput) : MulOrderedIsoFamilyOutput := letI := x.m; letI := x.n; letI := x.a; letI := x.b; letI := x.e; letI := x.ord; letI := x.g; ⟨x, OrderMonoidIsoClass.toOrderMonoidIso x.f x.x⟩
noncomputable abbrev MulOrderedIsoFamilyEvaluate (x : MulOrderedIsoFamilyInput) : MulOrderedIsoFamilyOutput := letI := x.e; ⟨x,x.f x.x⟩
/-- A member of a family of order and law preserving equivalences. -/
structure AddOrderedIsoFamilyData where
  M : Type
  N : Type
  F : Type
  [m : AddCommGroup M]
  [n : AddCommGroup N]
  [a : PartialOrder M]
  [b : PartialOrder N]
  [e : EquivLike F M N]
  [ord : OrderIsoClass F M N]
  [g : AddEquivClass F M N]
  f : F
  x : M
/-- Marked member of an additive order isomorphism family. -/
noncomputable abbrev AddOrderedIsoFamilyInput : Type 1 :=
  AddOrderedIsoFamilyData
/-- Target value for an additive order isomorphism family. -/
noncomputable abbrev AddOrderedIsoFamilyOutput : Type 1 :=
  Σ x : AddOrderedIsoFamilyData, x.N
noncomputable abbrev AddOrderedIsoFamilyBundle (x : AddOrderedIsoFamilyInput) : AddOrderedIsoFamilyOutput := letI := x.m; letI := x.n; letI := x.a; letI := x.b; letI := x.e; letI := x.ord; letI := x.g; ⟨x, OrderMonoidIsoClass.toOrderAddMonoidIso x.f x.x⟩
noncomputable abbrev AddOrderedIsoFamilyEvaluate (x : AddOrderedIsoFamilyInput) : AddOrderedIsoFamilyOutput := letI := x.e; ⟨x,x.f x.x⟩
end
section
open CategoryTheory CategoryTheory.Limits
/-- A ring preordering specified by closure conditions and a second carrier description. -/
structure PreorderingCarrierData (X : Type) [CommRing X] where
  P : Set X
  add : ∀ {x y : X}, x ∈ P → y ∈ P → x + y ∈ P
  mul : ∀ {x y : X}, x ∈ P → y ∈ P → x * y ∈ P
  sq : ∀ x : X, x * x ∈ P
  negOne : -1 ∉ P
  S : Set X
  h : S = P
/-- Pair of descriptions of a preordering. -/
noncomputable abbrev PreorderingCarrierInput (X : Type) [CommRing X] : Type :=
  PreorderingCarrierData X
noncomputable abbrev PreorderingCarrierConstruct {X : Type} [CommRing X] (x : PreorderingCarrierInput X) : Set X := let P := RingPreordering.mk' x.P x.add x.mul x.sq x.negOne; (P : Set X)
noncomputable abbrev PreorderingCarrierCopy {X : Type} [CommRing X] (x : PreorderingCarrierInput X) : Set X := let P := RingPreordering.mk' x.P x.add x.mul x.sq x.negOne; (RingPreordering.copy P x.S x.h : Set X)
end
section
open CategoryTheory
/-- A monoid map preserving zero and order, with a second description of its forward map. -/
structure OrderedZeroMonoidMapDescription where
  R : Type
  S : Type
  [r : MonoidWithZero R]
  [s : MonoidWithZero S]
  [a : PartialOrder R]
  [b : PartialOrder S]
  e : R →*₀o S
  f : R → S
  h : f = ⇑e
/-- Second description of an ordered monoid map preserving zero. -/
noncomputable abbrev OrderedZeroMonoidMapInput : Type 1 :=
  OrderedZeroMonoidMapDescription
/-- Forward homomorphism for a monoid comparison. -/
noncomputable abbrev OrderedZeroMonoidMapOutput : Type 1 :=
  Σ x : OrderedZeroMonoidMapDescription, letI := x.r; letI := x.s; letI := x.a; letI := x.b; x.R →*o x.S
noncomputable abbrev OrderedZeroMonoidMapForget (x : OrderedZeroMonoidMapInput) : OrderedZeroMonoidMapOutput := letI := x.r; letI := x.s; letI := x.a; letI := x.b; ⟨x,x.e.toOrderMonoidHom⟩
noncomputable abbrev OrderedZeroMonoidMapRewrite (x : OrderedZeroMonoidMapInput) : OrderedZeroMonoidMapOutput := letI := x.r; letI := x.s; letI := x.a; letI := x.b; ⟨x,OrderMonoidWithZeroHom.copy x.e x.f x.h⟩
end
section
open CategoryTheory
/-- A preordered monoid. -/
structure TopSubmonoidBase where
  M : Type
  [m : Monoid M]
  [o : Preorder M]
/-- Full submonoid element. -/
noncomputable abbrev TopSubmonoidPoint : Type 1 :=
  Σ d : TopSubmonoidBase, letI := d.m; ↥(⊤ : Submonoid d.M)
/-- Ambient point of a preordered monoid. -/
noncomputable abbrev TopSubmonoidAmbient : Type 1 :=
  Σ d : TopSubmonoidBase, d.M
noncomputable abbrev TopSubmonoidProject (x : TopSubmonoidPoint) : TopSubmonoidAmbient := letI := x.1.m; letI := x.1.o; ⟨x.1,Submonoid.topOrderMonoidIso x.2⟩
noncomputable abbrev TopSubmonoidEmbed (x : TopSubmonoidAmbient) : TopSubmonoidPoint := letI := x.1.m; letI := x.1.o; ⟨x.1,Submonoid.topOrderMonoidIso.symm x.2⟩
end
section
open CategoryTheory
/-- A point of a value group with nontrivial locally finite group of units. -/
structure DiscreteUnitPointData where
  G : Type
  [g : LinearOrderedCommGroupWithZero G]
  [l : LocallyFiniteOrder Gˣ]
  [n : Nontrivial Gˣ]
  x : G
/-- Discrete value group element. -/
noncomputable abbrev DiscreteUnitPoint : Type 1 :=
  DiscreteUnitPointData
/-- Multiplicative integer coordinate with zero. -/
noncomputable abbrev DiscreteUnitCoordinate : Type 1 :=
  Σ _d : DiscreteUnitPointData, WithZero (Multiplicative ℤ)
noncomputable abbrev DiscreteUnitEmbedding (x : DiscreteUnitPoint) : DiscreteUnitCoordinate := letI := x.g; letI := x.l; ⟨x,LocallyFiniteOrder.orderMonoidWithZeroHom x.G x.x⟩
noncomputable abbrev DiscreteUnitEquivalence (x : DiscreteUnitPoint) : DiscreteUnitCoordinate := letI := x.g; letI := x.l; letI := x.n; ⟨x,LocallyFiniteOrder.orderMonoidWithZeroEquiv x.G x.x⟩
end
section
open CategoryTheory
/-- Two generators whose ordered cyclic subgroups are simultaneously trivial or nontrivial. -/
structure MulCyclicClosureData where
  M : Type
  [g1 : CommGroup M]
  [o1 : LinearOrder M]
  [m1 : IsOrderedMonoid M]
  N : Type
  [g2 : CommGroup N]
  [o2 : LinearOrder N]
  [m2 : IsOrderedMonoid N]
  x : M
  y : N
  h : x = 1 ↔ y = 1
/-- Source element for a multiplicative cyclic comparison. -/
noncomputable abbrev MulCyclicClosureInput : Type 1 :=
  Σ x : MulCyclicClosureData, letI := x.g1; ↥(Subgroup.closure ({x.x} : Set x.M))
/-- Target element for a multiplicative cyclic comparison. -/
noncomputable abbrev MulCyclicClosureTarget : Type 1 :=
  Σ x : MulCyclicClosureData, letI := x.g2; ↥(Subgroup.closure ({x.y} : Set x.N))
noncomputable abbrev MulCyclicClosureForward (x : MulCyclicClosureInput) : MulCyclicClosureTarget := letI := x.1.g1; letI := x.1.o1; letI := x.1.m1; letI := x.1.g2; letI := x.1.o2; letI := x.1.m2; ⟨x.1, LinearOrderedCommGroup.closure_equiv_closure x.1.x x.1.y x.1.h x.2⟩
noncomputable abbrev MulCyclicClosureBackward (x : MulCyclicClosureTarget) : MulCyclicClosureInput := letI := x.1.g1; letI := x.1.o1; letI := x.1.m1; letI := x.1.g2; letI := x.1.o2; letI := x.1.m2; ⟨x.1, (LinearOrderedCommGroup.closure_equiv_closure x.1.x x.1.y x.1.h).symm x.2⟩
/-- Two generators whose ordered cyclic subgroups are simultaneously trivial or nontrivial. -/
structure AddCyclicClosureData where
  M : Type
  [g1 : AddCommGroup M]
  [o1 : LinearOrder M]
  [m1 : IsOrderedAddMonoid M]
  N : Type
  [g2 : AddCommGroup N]
  [o2 : LinearOrder N]
  [m2 : IsOrderedAddMonoid N]
  x : M
  y : N
  h : x = 0 ↔ y = 0
/-- Source element for an additive cyclic comparison. -/
noncomputable abbrev AddCyclicClosureInput : Type 1 :=
  Σ x : AddCyclicClosureData, letI := x.g1; ↥(AddSubgroup.closure ({x.x} : Set x.M))
/-- Target element for an additive cyclic comparison. -/
noncomputable abbrev AddCyclicClosureTarget : Type 1 :=
  Σ x : AddCyclicClosureData, letI := x.g2; ↥(AddSubgroup.closure ({x.y} : Set x.N))
noncomputable abbrev AddCyclicClosureForward (x : AddCyclicClosureInput) : AddCyclicClosureTarget := letI := x.1.g1; letI := x.1.o1; letI := x.1.m1; letI := x.1.g2; letI := x.1.o2; letI := x.1.m2; ⟨x.1, LinearOrderedAddCommGroup.closure_equiv_closure x.1.x x.1.y x.1.h x.2⟩
noncomputable abbrev AddCyclicClosureBackward (x : AddCyclicClosureTarget) : AddCyclicClosureInput := letI := x.1.g1; letI := x.1.o1; letI := x.1.m1; letI := x.1.g2; letI := x.1.o2; letI := x.1.m2; ⟨x.1, (LinearOrderedAddCommGroup.closure_equiv_closure x.1.x x.1.y x.1.h).symm x.2⟩
end
section
open CategoryTheory
/-- A discrete Archimedean ordered group with its least element above the identity. -/
structure MulDiscreteArchimedeanData where
  M : Type
  [g : CommGroup M]
  [o : LinearOrder M]
  [m : IsOrderedMonoid M]
  [a : MulArchimedean M]
  x : M
  h : IsLeast {y : M | 1 < y} x
/-- Discrete multiplicative archimedean element. -/
noncomputable abbrev MulDiscreteArchimedeanInput : Type 1 :=
  Σ d : MulDiscreteArchimedeanData, d.M
/-- Integer coordinate for a discrete multiplicative archimedean group. -/
noncomputable abbrev MulDiscreteArchimedeanTarget : Type 1 :=
  Σ _d : MulDiscreteArchimedeanData, Multiplicative ℤ
noncomputable abbrev MulDiscreteArchimedeanForward (x : MulDiscreteArchimedeanInput) : MulDiscreteArchimedeanTarget := letI := x.1.g; letI := x.1.o; letI := x.1.m; letI := x.1.a; ⟨x.1, LinearOrderedCommGroup.multiplicative_int_orderMonoidIso_of_isLeast_one_lt x.1.h x.2⟩
noncomputable abbrev MulDiscreteArchimedeanBackward (x : MulDiscreteArchimedeanTarget) : MulDiscreteArchimedeanInput := letI := x.1.g; letI := x.1.o; letI := x.1.m; letI := x.1.a; ⟨x.1, (LinearOrderedCommGroup.multiplicative_int_orderMonoidIso_of_isLeast_one_lt x.1.h).symm x.2⟩
/-- A discrete Archimedean ordered group with its least element above the identity. -/
structure AddDiscreteArchimedeanData where
  M : Type
  [g : AddCommGroup M]
  [o : LinearOrder M]
  [m : IsOrderedAddMonoid M]
  [a : Archimedean M]
  x : M
  h : IsLeast {y : M | 0 < y} x
/-- Discrete additive archimedean element. -/
noncomputable abbrev AddDiscreteArchimedeanInput : Type 1 :=
  Σ d : AddDiscreteArchimedeanData, d.M
/-- Integer coordinate for a discrete additive archimedean group. -/
noncomputable abbrev AddDiscreteArchimedeanTarget : Type 1 :=
  Σ _d : AddDiscreteArchimedeanData, ℤ
noncomputable abbrev AddDiscreteArchimedeanForward (x : AddDiscreteArchimedeanInput) : AddDiscreteArchimedeanTarget := letI := x.1.g; letI := x.1.o; letI := x.1.m; letI := x.1.a; ⟨x.1, LinearOrderedAddCommGroup.int_orderAddMonoidIso_of_isLeast_pos x.1.h x.2⟩
noncomputable abbrev AddDiscreteArchimedeanBackward (x : AddDiscreteArchimedeanTarget) : AddDiscreteArchimedeanInput := letI := x.1.g; letI := x.1.o; letI := x.1.m; letI := x.1.a; ⟨x.1, (LinearOrderedAddCommGroup.int_orderAddMonoidIso_of_isLeast_pos x.1.h).symm x.2⟩
end
section
open CategoryTheory
/-- A Cauchy sequence and a pointwise equal formula. -/
structure CauchyFormulaData where
  R : Type
  K : Type
  [r : Ring R]
  [k : Field K]
  [l : LinearOrder K]
  [s : IsStrictOrderedRing K]
  v : R → K
  [a : IsAbsoluteValue v]
  f : CauSeq R v
  g : ℕ → R
  h : ∀ i, f i = g i
/-- Second formula for a cauchy sequence. -/
noncomputable abbrev CauchyFormulaInput : Type 1 :=
  CauchyFormulaData
/-- Sequence in a cauchy comparison. -/
noncomputable abbrev CauchyFormulaOutput : Type 1 :=
  Σ x : CauchyFormulaData, letI := x.r; letI := x.k; letI := x.l; letI := x.s; CauSeq x.R x.v
noncomputable abbrev CauchyFormulaOriginal (x : CauchyFormulaInput) : CauchyFormulaOutput := letI := x.r; letI := x.k; letI := x.l; letI := x.s; ⟨x,x.f⟩
noncomputable abbrev CauchyFormulaRewrite (x : CauchyFormulaInput) : CauchyFormulaOutput := letI := x.r; letI := x.k; letI := x.l; letI := x.s; ⟨x,CauSeq.ofEq x.f x.g x.h⟩
end
section
open CategoryTheory
/-- A marked input for the canonical embedding via rational cuts. -/
structure CompleteFieldInputData where
  K : Type
  L : Type
  [k : Field K]
  [o : LinearOrder K]
  [s : IsStrictOrderedRing K]
  [a : Archimedean K]
  [l : Field L]
  [p : ConditionallyCompleteLinearOrder L]
  [t : IsStrictOrderedRing L]
  x : K
/-- Marked input for a rational cut embedding. -/
noncomputable abbrev CompleteFieldInput : Type 1 :=
  CompleteFieldInputData
/-- Value of a rational cut embedding. -/
noncomputable abbrev CompleteFieldValue : Type 1 :=
  Σ d : CompleteFieldInputData, d.L
noncomputable abbrev CompleteFieldHom (x : CompleteFieldInput) : CompleteFieldValue := letI := x.k; letI := x.o; letI := x.s; letI := x.a; letI := x.l; letI := x.p; letI := x.t; ⟨x,ConditionallyCompleteLinearOrderedField.inducedOrderRingHom x.K x.L x.x⟩
noncomputable abbrev CompleteFieldCut (x : CompleteFieldInput) : CompleteFieldValue := letI := x.k; letI := x.o; letI := x.s; letI := x.l; letI := x.p; letI := x.t; ⟨x,ConditionallyCompleteLinearOrderedField.inducedMap x.K x.L x.x⟩
end
section
open CategoryTheory
/-- A point of the value group of a map preserving zero and one. -/
structure OrderedValueGroupInputData where
  M : Type
  G : Type
  [m : MonoidWithZero M]
  [g : LinearOrderedCommGroupWithZero G]
  f : M →*₀ G
  x : f.ValueGroup₀
/-- Ordered value group element. -/
noncomputable abbrev OrderedValueGroupPoint : Type 1 :=
  OrderedValueGroupInputData
/-- Ambient value group coordinate. -/
noncomputable abbrev OrderedValueGroupImage : Type 1 :=
  Σ d : OrderedValueGroupInputData, letI := d.g; WithZero d.Gˣ
noncomputable abbrev OrderedValueGroupIncl (x : OrderedValueGroupPoint) : OrderedValueGroupImage := letI := x.m; letI := x.g; ⟨x,MonoidWithZeroHom.ValueGroup₀.orderMonoidWithZeroHom x.f x.x⟩
noncomputable abbrev OrderedValueGroupLift (x : OrderedValueGroupPoint) : OrderedValueGroupImage := letI := x.m; letI := x.g; ⟨x,WithZero.map' (MonoidWithZeroHom.valueGroup x.f).subtype x.x⟩
end
section
open CategoryTheory
/-- A linear equivalence with a marked element in the convolution copy of the source. -/
structure ConvLinearTransportData where
  R : Type
  A : Type
  B : Type
  [r : Semiring R]
  [a : AddCommMonoid A]
  [b : AddCommMonoid B]
  [m : Module R A]
  [n : Module R B]
  e : A ≃ₗ[R] B
  x : WithConv A
/-- Marked linear equivalence for convolution. -/
noncomputable abbrev ConvLinearInput : Type 1 :=
  ConvLinearTransportData
/-- Target value for convolution transport. -/
noncomputable abbrev ConvLinearTarget : Type 1 :=
  Σ d : ConvLinearTransportData, d.B
noncomputable abbrev ConvLinearLinear (x : ConvLinearInput) : ConvLinearTarget := letI := x.r; letI := x.a; letI := x.b; letI := x.m; letI := x.n; ⟨x,WithConv.linearEquiv x.R x.B (WithConv.congrLinearEquiv x.e x.x)⟩
noncomputable abbrev ConvLinearSet (x : ConvLinearInput) : ConvLinearTarget := letI := x.r; letI := x.a; letI := x.b; letI := x.m; letI := x.n; ⟨x,WithConv.equiv x.B (WithConv.congr x.e.toEquiv x.x)⟩
noncomputable abbrev ConvLinearAdd (x : ConvLinearInput) : ConvLinearTarget := letI := x.r; letI := x.a; letI := x.b; letI := x.m; letI := x.n; ⟨x,x.e (WithConv.addEquiv x.A x.x)⟩
end
section
open CategoryTheory CategoryTheory.Limits
/-- Cubic truncation. -/
noncomputable abbrev PolynomialAtMostThree (X : Type) [Semiring X] : Type :=
  {p : Polynomial X // p.degree ≤ 3}
noncomputable abbrev PolynomialCubicTuple {X : Type} [Semiring X] (x : PolynomialAtMostThree X) : CubicCoefficients X := Cubic.equiv.symm x
noncomputable abbrev PolynomialCubicFromTuple {X : Type} [Semiring X] (x : CubicCoefficients X) : PolynomialAtMostThree X := Cubic.equiv x
end
section
open CategoryTheory
/-- A Boolean ring map and a source element. -/
structure BooleanRingRoundTripData where
  R : Type
  S : Type
  [r : BooleanRing R]
  [s : BooleanRing S]
  f : R →+* S
  x : R
/-- Marked boolean ring map. -/
noncomputable abbrev BooleanRingRoundTripInput : Type 1 :=
  BooleanRingRoundTripData
/-- Target value for a boolean ring map. -/
noncomputable abbrev BooleanRingRoundTripOutput : Type 1 :=
  Σ d : BooleanRingRoundTripData, d.S
noncomputable abbrev BooleanRingRoundTripTransport (x : BooleanRingRoundTripInput) : BooleanRingRoundTripOutput := letI := x.r; letI := x.s; ⟨x, RingEquiv.asBoolRingAsBoolAlg x.S (BoundedLatticeHom.asBoolRing (RingHom.asBoolAlg x.f) ((RingEquiv.asBoolRingAsBoolAlg x.R).symm x.x))⟩
noncomputable abbrev BooleanRingRoundTripDirect (x : BooleanRingRoundTripInput) : BooleanRingRoundTripOutput := letI := x.r; letI := x.s; ⟨x,x.f x.x⟩
/-- A Boolean algebra map and a source element. -/
structure BooleanLatticeRoundTripData where
  R : Type
  S : Type
  [r : BooleanAlgebra R]
  [s : BooleanAlgebra S]
  f : BoundedLatticeHom R S
  x : R
/-- Marked boolean algebra map. -/
noncomputable abbrev BooleanLatticeRoundTripInput : Type 1 :=
  BooleanLatticeRoundTripData
/-- Target value for a boolean algebra map. -/
noncomputable abbrev BooleanLatticeRoundTripOutput : Type 1 :=
  Σ d : BooleanLatticeRoundTripData, d.S
noncomputable abbrev BooleanLatticeRoundTripTransport (x : BooleanLatticeRoundTripInput) : BooleanLatticeRoundTripOutput := letI := x.r; letI := x.s; ⟨x, OrderIso.asBoolAlgAsBoolRing x.S (RingHom.asBoolAlg (BoundedLatticeHom.asBoolRing x.f) ((OrderIso.asBoolAlgAsBoolRing x.R).symm x.x))⟩
noncomputable abbrev BooleanLatticeRoundTripDirect (x : BooleanLatticeRoundTripInput) : BooleanLatticeRoundTripOutput := letI := x.r; letI := x.s; ⟨x,x.f x.x⟩
end
section
open CategoryTheory
/-- Two related rack words and a map to a conjugation quandle. -/
structure RackWordComparison where
  R : Type
  G : Type
  [r : Rack R]
  [g : Group G]
  f : ShelfHom R (Quandle.Conj G)
  u : Rack.PreEnvelGroup R
  v : Rack.PreEnvelGroup R
  h : Rack.PreEnvelGroupRel R u v
/-- Pair of equivalent rack words. -/
noncomputable abbrev RackWordInput : Type 1 :=
  RackWordComparison
/-- Value in a rack word comparison. -/
noncomputable abbrev RackWordTarget : Type 1 :=
  Σ d : RackWordComparison, d.G
noncomputable abbrev RackWordDirect (x : RackWordInput) : RackWordTarget := letI := x.r; letI := x.g; ⟨x,Rack.toEnvelGroup.mapAux x.f x.u⟩
noncomputable abbrev RackWordInduced (x : RackWordInput) : RackWordTarget := letI := x.r; letI := x.g; ⟨x,Rack.toEnvelGroup.map x.f (Quotient.mk (Rack.PreEnvelGroup.setoid x.R) x.v)⟩
end
section
open CategoryTheory
/-- A rack map followed by a group homomorphism, with a chosen argument. -/
structure QuandleMapComparison where
  R : Type
  G : Type
  H : Type
  [r : Rack R]
  [g : Group G]
  [h : Group H]
  f : ShelfHom R (Quandle.Conj G)
  gmap : G →* H
  x : R
/-- Marked conjugation quandle comparison. -/
noncomputable abbrev QuandleMapInput : Type 1 :=
  QuandleMapComparison
/-- Target of a conjugation quandle comparison. -/
noncomputable abbrev QuandleMapTarget : Type 1 :=
  Σ d : QuandleMapComparison, d.H
noncomputable abbrev QuandleMapComposite (x : QuandleMapInput) : QuandleMapTarget := letI := x.r; letI := x.g; letI := x.h; ⟨x,ShelfHom.comp (Quandle.Conj.map x.gmap) x.f x.x⟩
noncomputable abbrev QuandleMapDirect (x : QuandleMapInput) : QuandleMapTarget := letI := x.r; letI := x.g; letI := x.h; ⟨x,x.gmap (x.f x.x)⟩
end
section
open CategoryTheory
/-- A monoid map with a chosen source representative. -/
structure MulConjClassTransportData where
  M : Type
  N : Type
  [m : Monoid M]
  [n : Monoid N]
  f : M →* N
  x : M
/-- Marked multiplicative monoid map. -/
noncomputable abbrev MulConjClassTransportInput : Type 1 :=
  MulConjClassTransportData
/-- Target class for multiplicative conjugation. -/
noncomputable abbrev MulConjClassTransportOutput : Type 1 :=
  Σ d : MulConjClassTransportData, letI := d.n; ConjClasses d.N
noncomputable abbrev MulConjClassTransportMap (x : MulConjClassTransportInput) : MulConjClassTransportOutput := letI := x.m; letI := x.n; ⟨x, ConjClasses.map x.f (ConjClasses.mk x.x)⟩
noncomputable abbrev MulConjClassTransportDirect (x : MulConjClassTransportInput) : MulConjClassTransportOutput := letI := x.m; letI := x.n; ⟨x, ConjClasses.mk (x.f x.x)⟩
/-- Collection of target conjugacy classes. -/
noncomputable abbrev NoncentralTargetClasses : Type 1 :=
  Σ d : MulConjClassTransportData, letI := d.n; Set (ConjClasses d.N)
noncomputable abbrev NoncentralTargetClassesSet (x : MulConjClassTransportInput) : NoncentralTargetClasses := letI := x.n; ⟨x,ConjClasses.noncenter x.N⟩
noncomputable abbrev NoncentralTargetClassesMany (x : MulConjClassTransportInput) : NoncentralTargetClasses := letI := x.n; ⟨x,{c : ConjClasses x.N | c.carrier.Nontrivial}⟩
/-- A monoid map with a chosen source representative. -/
structure AddConjClassTransportData where
  M : Type
  N : Type
  [m : AddMonoid M]
  [n : AddMonoid N]
  f : M →+ N
  x : M
/-- Marked additive monoid map. -/
noncomputable abbrev AddConjClassTransportInput : Type 1 :=
  AddConjClassTransportData
/-- Target class for additive conjugation. -/
noncomputable abbrev AddConjClassTransportOutput : Type 1 :=
  Σ d : AddConjClassTransportData, letI := d.n; AddConjClasses d.N
noncomputable abbrev AddConjClassTransportMap (x : AddConjClassTransportInput) : AddConjClassTransportOutput := letI := x.m; letI := x.n; ⟨x, AddConjClasses.map x.f (AddConjClasses.mk x.x)⟩
noncomputable abbrev AddConjClassTransportDirect (x : AddConjClassTransportInput) : AddConjClassTransportOutput := letI := x.m; letI := x.n; ⟨x, AddConjClasses.mk (x.f x.x)⟩
end
section
open CategoryTheory
/-- A polynomial sequence with invertible leading coefficients at a chosen index. -/
structure UnitLeadingSequenceData where
  R : Type
  [r : Ring R]
  [a : IsDomain R]
  S : Polynomial.Sequence R
  h : ∀ i, IsUnit (S i).leadingCoeff
  n : ℕ
/-- Marked polynomial basis sequence. -/
noncomputable abbrev UnitLeadingInput : Type 1 :=
  UnitLeadingSequenceData
/-- Term of a marked polynomial sequence. -/
noncomputable abbrev UnitLeadingTerm : Type 1 :=
  Σ d : UnitLeadingSequenceData, letI := d.r; Polynomial d.R
noncomputable abbrev UnitLeadingBasis (x : UnitLeadingInput) : UnitLeadingTerm := letI := x.r; letI := x.a; ⟨x,Polynomial.Sequence.basis x.S x.h x.n⟩
noncomputable abbrev UnitLeadingElement (x : UnitLeadingInput) : UnitLeadingTerm := letI := x.r; ⟨x,x.S x.n⟩
end
section
open CategoryTheory
/-- A module in a scalar tower and a chosen acting element. -/
structure EvaluationTowerData where
  R : Type
  A : Type
  M : Type
  [r : CommSemiring R]
  [a : Semiring A]
  [b : Algebra R A]
  [m : AddCommMonoid M]
  [n : Module A M]
  [p : Module R M]
  [s : IsScalarTower R A M]
  x : A
/-- Stable submodule for polynomial evaluation. -/
noncomputable abbrev EvaluationTowerInvariant : Type 1 :=
  Σ x : EvaluationTowerData, letI := x.r; letI := x.a; letI := x.b; letI := x.m; letI := x.n; letI := x.p; letI := x.s; ↥((Algebra.lsmul x.R x.R x.M x.x).invtSubmodule)
/-- Submodule for the induced polynomial action. -/
noncomputable abbrev EvaluationTowerPolynomial : Type 1 :=
  Σ x : EvaluationTowerData, letI := x.r; letI := x.a; letI := x.b; letI := x.m; letI := x.n; letI := x.p; letI := x.s; Submodule (Polynomial x.R) (Module.AEval x.R x.M x.x)
noncomputable abbrev EvaluationTowerExtend (x : EvaluationTowerInvariant) : EvaluationTowerPolynomial := letI := x.1.r; letI := x.1.a; letI := x.1.b; letI := x.1.m; letI := x.1.n; letI := x.1.p; letI := x.1.s; ⟨x.1,Module.AEval.mapSubmodule x.1.R x.1.M x.1.x x.2⟩
noncomputable abbrev EvaluationTowerRestrict (x : EvaluationTowerPolynomial) : EvaluationTowerInvariant := letI := x.1.r; letI := x.1.a; letI := x.1.b; letI := x.1.m; letI := x.1.n; letI := x.1.p; letI := x.1.s; ⟨x.1,(Module.AEval.mapSubmodule x.1.R x.1.M x.1.x).symm x.2⟩
end
section
open CategoryTheory
/-- A linear endomorphism with a chosen vector. -/
structure PolynomialActionData where
  R : Type
  M : Type
  [r : CommSemiring R]
  [m : AddCommMonoid M]
  [n : Module R M]
  f : M →ₗ[R] M
  x : M
/-- Marked endomorphism for polynomial evaluation. -/
noncomputable abbrev PolynomialActionInput : Type 1 :=
  PolynomialActionData
/-- Value for an endomorphism action. -/
noncomputable abbrev PolynomialActionOutput : Type 1 :=
  Σ d : PolynomialActionData, d.M
noncomputable abbrev PolynomialActionIndeterminate (x : PolynomialActionInput) : PolynomialActionOutput := letI := x.r; letI := x.m; letI := x.n; let e := Module.AEval'.of x.f; ⟨x,e.symm ((Polynomial.X : Polynomial x.R) • e x.x)⟩
noncomputable abbrev PolynomialActionEnd (x : PolynomialActionInput) : PolynomialActionOutput := letI := x.r; letI := x.m; letI := x.n; ⟨x,x.f x.x⟩
end
section
open CategoryTheory CategoryTheory.Limits
/-- Marked semiring unit. -/
noncomputable abbrev MarkedSemiringUnit (X : Type) [Semiring X] : Type :=
  Xˣ × X
noncomputable abbrev MarkedSemiringUnitLeftAutomorphism {X : Type} [Semiring X] (x : MarkedSemiringUnit X) : X := (AddAut.mulLeft x.1).toAdd x.2
noncomputable abbrev MarkedSemiringUnitLeftDirect {X : Type} [Semiring X] (x : MarkedSemiringUnit X) : X := (x.1 : X) * x.2
noncomputable abbrev MarkedSemiringUnitRightAutomorphism {X : Type} [Semiring X] (x : MarkedSemiringUnit X) : X := AddAut.mulRight x.1 x.2
noncomputable abbrev MarkedSemiringUnitRightDirect {X : Type} [Semiring X] (x : MarkedSemiringUnit X) : X := x.2 * (x.1 : X)
end
/-- Pair of invertible factors. -/
noncomputable abbrev InvertibleFactorPair (G : Type) [Monoid G] : Type :=
  Σ a b : G, Invertible a × Invertible b
/-- Inverse witness for a product. -/
noncomputable abbrev InvertibleFactorPairProduct (G : Type) [Monoid G] : Type :=
  Σ d : InvertibleFactorPair G, Invertible (d.1 * d.2.1)
noncomputable abbrev InvertibleFactorPairLeft {G : Type} [Monoid G] (x : InvertibleFactorPair G) : InvertibleFactorPairProduct G := ⟨x, Invertible.mulLeft x.2.2.1 x.2.1 x.2.2.2⟩
noncomputable abbrev InvertibleFactorPairRight {G : Type} [Monoid G] (x : InvertibleFactorPair G) : InvertibleFactorPairProduct G := ⟨x, Invertible.mulRight x.1 x.2.2.2 x.2.2.1⟩
section
open CategoryTheory
/-- A nonunital star subalgebra and another description of its carrier. -/
structure NonunitalStarCarrierData where
  R : Type
  A : Type
  [r : CommRing R]
  [a : NonUnitalRing A]
  [m : Module R A]
  [s : Star A]
  U : NonUnitalStarSubalgebra R A
  S : Set A
  h : S = ↑U
/-- Second description of a nonunital star subalgebra. -/
noncomputable abbrev NonunitalStarCarrierInput : Type 1 :=
  NonunitalStarCarrierData
/-- Underlying subring for a nonunital star comparison. -/
noncomputable abbrev NonunitalStarCarrierOutput : Type 1 :=
  Σ d : NonunitalStarCarrierData, letI := d.a; NonUnitalSubring d.A
noncomputable abbrev NonunitalStarCarrierForget (x : NonunitalStarCarrierInput) : NonunitalStarCarrierOutput := letI := x.r; letI := x.a; letI := x.m; letI := x.s; ⟨x,NonUnitalStarSubalgebra.toNonUnitalSubring x.U⟩
noncomputable abbrev NonunitalStarCarrierCopy (x : NonunitalStarCarrierInput) : NonunitalStarCarrierOutput := letI := x.r; letI := x.a; letI := x.m; letI := x.s; ⟨x,(NonUnitalStarSubalgebra.copy x.U x.S x.h).toNonUnitalSubring⟩
end
section
open CategoryTheory
/-- A member of a family of star subsemirings and a second description of its carrier. -/
structure NonUnitalStarFamilyCarrierData where
  R : Type
  F : Type
  [r : NonUnitalNonAssocSemiring R]
  [a : StarRing R]
  [e : SetLike F R]
  [b : NonUnitalSubsemiringClass F R]
  [g : StarMemClass F R]
  U : F
  S : Set R
  h : S = ↑U
/-- Second description of a nonunital star subsemiring. -/
noncomputable abbrev NonUnitalStarFamilyCarrierInput : Type 1 :=
  NonUnitalStarFamilyCarrierData
/-- Bundled nonunital star subsemiring. -/
noncomputable abbrev NonUnitalStarFamilyCarrierOutput : Type 1 :=
  Σ x : NonUnitalStarFamilyCarrierData, letI := x.r; letI := x.a; NonUnitalStarSubsemiring x.R
noncomputable abbrev NonUnitalStarFamilyCarrierBundle (x : NonUnitalStarFamilyCarrierInput) : NonUnitalStarFamilyCarrierOutput := letI := x.r; letI := x.a; letI := x.e; letI := x.b; letI := x.g; ⟨x, NonUnitalStarSubsemiring.ofClass x.U⟩
noncomputable abbrev NonUnitalStarFamilyCarrierCopy (x : NonUnitalStarFamilyCarrierInput) : NonUnitalStarFamilyCarrierOutput := letI := x.r; letI := x.a; letI := x.e; letI := x.b; letI := x.g; ⟨x, NonUnitalStarSubsemiring.copy (NonUnitalStarSubsemiring.ofClass x.U) x.S x.h⟩
/-- A member of a family of star subsemirings and a second description of its carrier. -/
structure StarFamilyCarrierData where
  R : Type
  F : Type
  [r : NonAssocSemiring R]
  [a : StarRing R]
  [e : SetLike F R]
  [b : SubsemiringClass F R]
  [g : StarMemClass F R]
  U : F
  S : Set R
  h : S = ↑U
/-- Second description of a unital star subsemiring. -/
noncomputable abbrev StarFamilyCarrierInput : Type 1 :=
  StarFamilyCarrierData
/-- Bundled unital star subsemiring. -/
noncomputable abbrev StarFamilyCarrierOutput : Type 1 :=
  Σ x : StarFamilyCarrierData, letI := x.r; letI := x.a; StarSubsemiring x.R
noncomputable abbrev StarFamilyCarrierBundle (x : StarFamilyCarrierInput) : StarFamilyCarrierOutput := letI := x.r; letI := x.a; letI := x.e; letI := x.b; letI := x.g; ⟨x, StarSubsemiring.ofClass x.U⟩
noncomputable abbrev StarFamilyCarrierCopy (x : StarFamilyCarrierInput) : StarFamilyCarrierOutput := letI := x.r; letI := x.a; letI := x.e; letI := x.b; letI := x.g; ⟨x, StarSubsemiring.copy (StarSubsemiring.ofClass x.U) x.S x.h⟩
end
section
open CategoryTheory
/-- A nonunital star map in a family, with an alternate formula. -/
structure NonunitalStarFormulaData where
  R : Type
  S : Type
  F : Type
  [r : NonUnitalRing R]
  [s : NonUnitalRing S]
  [a : Star R]
  [b : Star S]
  [e : FunLike F R S]
  [n : NonUnitalRingHomClass F R S]
  [g : NonUnitalStarRingHomClass F R S]
  f : F
  u : R → S
  h : u = ⇑f
/-- Second formula for a nonunital star homomorphism. -/
noncomputable abbrev NonunitalStarFormulaInput : Type 1 :=
  NonunitalStarFormulaData
/-- Bundled map for a nonunital star formula. -/
noncomputable abbrev NonunitalStarFormulaOutput : Type 1 :=
  Σ x : NonunitalStarFormulaData, letI := x.r; letI := x.s; letI := x.a; letI := x.b; x.R →⋆ₙ+* x.S
noncomputable abbrev NonunitalStarFormulaBundle (x : NonunitalStarFormulaInput) : NonunitalStarFormulaOutput := letI := x.r; letI := x.s; letI := x.a; letI := x.b; letI := x.e; letI := x.n; letI := x.g; ⟨x,NonUnitalStarRingHom.ofClass x.f⟩
noncomputable abbrev NonunitalStarFormulaCopy (x : NonunitalStarFormulaInput) : NonunitalStarFormulaOutput := letI := x.r; letI := x.s; letI := x.a; letI := x.b; letI := x.e; letI := x.n; letI := x.g; ⟨x,NonUnitalStarRingHom.copy (NonUnitalStarRingHom.ofClass x.f) x.u x.h⟩
end
section
open CategoryTheory
/-- A member of a family of star ring equivalences, together with a source element. -/
structure StarEquivFamilyData where
  R : Type
  S : Type
  F : Type
  [r : Ring R]
  [s : Ring S]
  [a : StarRing R]
  [b : StarRing S]
  [e : EquivLike F R S]
  [g : StarRingEquivClass F R S]
  f : F
  x : R
/-- Marked star ring equivalence in a family. -/
noncomputable abbrev StarEquivFamilyInput : Type 1 :=
  StarEquivFamilyData
/-- Target point for a star ring equivalence. -/
noncomputable abbrev StarEquivFamilyOutput : Type 1 :=
  Σ d : StarEquivFamilyData, d.S
noncomputable abbrev StarEquivFamilyRing (x : StarEquivFamilyInput) : StarEquivFamilyOutput := letI := x.r; letI := x.s; letI := x.a; letI := x.b; letI := x.e; letI := x.g; ⟨x,StarRingEquiv.ofClass x.f x.x⟩
noncomputable abbrev StarEquivFamilyMul (x : StarEquivFamilyInput) : StarEquivFamilyOutput := letI := x.r; letI := x.s; letI := x.a; letI := x.b; letI := x.e; letI := x.g; ⟨x,StarMulEquiv.ofClass x.f x.x⟩
end
section
open CategoryTheory
/-- A point in a commutative star semiring. -/
structure CommutativeStarPointData where
  R : Type
  [r : CommSemiring R]
  [a : StarRing R]
  x : R
/-- Commutative star semiring element. -/
noncomputable abbrev CommutativeStarPoint : Type 1 :=
  CommutativeStarPointData
noncomputable abbrev CommutativeStarMul (x : CommutativeStarPoint) : CommutativeStarPoint := letI := x.r; letI := x.a; { x with x := starMulAut x.x }
noncomputable abbrev CommutativeStarRing (x : CommutativeStarPoint) : CommutativeStarPoint := letI := x.r; letI := x.a; { x with x := starRingAut x.x }
end
section
open CategoryTheory CategoryTheory.Limits
/-- Marked free algebra element. -/
noncomputable abbrev StarFreeWord (X : Type) [CommSemiring X] : Type 1 :=
  Σ I : Type, FreeAlgebra X I
noncomputable abbrev StarFreeWordViaOpposite {X : Type} [CommSemiring X] (x : StarFreeWord X) : StarFreeWord X := ⟨x.1, MulOpposite.unop (FreeAlgebra.starHom x.2)⟩
noncomputable abbrev StarFreeWordDirect {X : Type} [CommSemiring X] (x : StarFreeWord X) : StarFreeWord X := ⟨x.1,Star.star x.2⟩
end
section
open CategoryTheory
/-- A magma endowed with a multiplication reversing involution. -/
structure StarMagmaData where
  A : Type
  [m : Mul A]
  [a : StarMul A]
/-- Star magma. -/
noncomputable abbrev StarMagmaInput : Type 1 :=
  StarMagmaData
/-- Subset of a star magma. -/
noncomputable abbrev StarMagmaSubset : Type 1 :=
  Σ d : StarMagmaData, Set d.A
noncomputable abbrev StarMagmaCentral (x : StarMagmaInput) : StarMagmaSubset := letI := x.m; letI := x.a; ⟨x,(SubStarSemigroup.center x.A).carrier⟩
noncomputable abbrev StarMagmaOrdinary (x : StarMagmaInput) : StarMagmaSubset := letI := x.m; ⟨x,Set.center x.A⟩
end
section
open CategoryTheory
/-- A subset fixed by star algebra generation. -/
structure NonUnitalStarAdjoinFixedData where
  R : Type
  A : Type
  [r : CommSemiring R]
  [s : StarRing R]
  [a : Semiring A]
  [b : Algebra R A]
  [g : StarRing A]
  [m : StarModule R A]
  S : Set A
  h : (↑(NonUnitalStarAlgebra.adjoin R S) : Set A) ⊆ S
/-- Fixed set for nonunital star generation. -/
noncomputable abbrev NonUnitalStarAdjoinFixedInput : Type 1 :=
  NonUnitalStarAdjoinFixedData
/-- Result of nonunital star generation. -/
noncomputable abbrev NonUnitalStarAdjoinFixedOutput : Type 1 :=
  Σ x : NonUnitalStarAdjoinFixedData, letI := x.r; letI := x.s; letI := x.a; letI := x.b; letI := x.g; letI := x.m; NonUnitalStarSubalgebra x.R x.A
noncomputable abbrev NonUnitalStarAdjoinFixedChoice (x : NonUnitalStarAdjoinFixedInput) : NonUnitalStarAdjoinFixedOutput := letI := x.r; letI := x.s; letI := x.a; letI := x.b; letI := x.g; letI := x.m; ⟨x, NonUnitalStarAlgebra.gi.choice x.S x.h⟩
noncomputable abbrev NonUnitalStarAdjoinFixedAdjoin (x : NonUnitalStarAdjoinFixedInput) : NonUnitalStarAdjoinFixedOutput := letI := x.r; letI := x.s; letI := x.a; letI := x.b; letI := x.g; letI := x.m; ⟨x, NonUnitalStarAlgebra.adjoin x.R x.S⟩
/-- A subset fixed by star algebra generation. -/
structure StarAdjoinFixedData where
  R : Type
  A : Type
  [r : CommSemiring R]
  [s : StarRing R]
  [a : Semiring A]
  [b : Algebra R A]
  [g : StarRing A]
  [m : StarModule R A]
  S : Set A
  h : (↑(StarAlgebra.adjoin R S) : Set A) ⊆ S
/-- Fixed set for unital star generation. -/
noncomputable abbrev StarAdjoinFixedInput : Type 1 :=
  StarAdjoinFixedData
/-- Result of unital star generation. -/
noncomputable abbrev StarAdjoinFixedOutput : Type 1 :=
  Σ x : StarAdjoinFixedData, letI := x.r; letI := x.s; letI := x.a; letI := x.b; letI := x.g; letI := x.m; StarSubalgebra x.R x.A
noncomputable abbrev StarAdjoinFixedChoice (x : StarAdjoinFixedInput) : StarAdjoinFixedOutput := letI := x.r; letI := x.s; letI := x.a; letI := x.b; letI := x.g; letI := x.m; ⟨x, StarAlgebra.gi.choice x.S x.h⟩
noncomputable abbrev StarAdjoinFixedAdjoin (x : StarAdjoinFixedInput) : StarAdjoinFixedOutput := letI := x.r; letI := x.s; letI := x.a; letI := x.b; letI := x.g; letI := x.m; ⟨x, StarAlgebra.adjoin x.R x.S⟩
end
section
open CategoryTheory
/-- Compatible maps from a directed family, at a point in one member. -/
structure DirectedStarMapData where
  I : Type
  R : Type
  A : Type
  B : Type
  [r : CommSemiring R]
  [s : StarRing R]
  [a : NonUnitalSemiring A]
  [b : StarRing A]
  [c : Module R A]
  [d : IsScalarTower R A A]
  [e : SMulCommClass R A A]
  [g : StarModule R A]
  [j : NonUnitalSemiring B]
  [k : StarRing B]
  [l : Module R B]
  K : I → NonUnitalStarSubalgebra R A
  dir : Directed (· ≤ ·) K
  f : ∀ i, K i →⋆ₙₐ[R] B
  hf : ∀ (i j : I) (h : K i ≤ K j), f i = (f j).comp (NonUnitalStarSubalgebra.inclusion h)
  i : I
  x : K i
/-- Marked directed system of nonunital star maps. -/
noncomputable abbrev DirectedStarInput : Type 1 :=
  DirectedStarMapData
/-- Target value for a directed star system. -/
noncomputable abbrev DirectedStarTarget : Type 1 :=
  Σ d : DirectedStarMapData, d.B
noncomputable abbrev DirectedStarSupremum (x : DirectedStarInput) : DirectedStarTarget := letI := x.r; letI := x.s; letI := x.a; letI := x.b; letI := x.c; letI := x.d; letI := x.e; letI := x.g; letI := x.j; letI := x.k; letI := x.l; letI : Nonempty x.I := ⟨x.i⟩; ⟨x,NonUnitalStarSubalgebra.iSupLift x.K x.dir x.f x.hf (iSup x.K) rfl (NonUnitalStarSubalgebra.inclusion (le_iSup x.K x.i) x.x)⟩
noncomputable abbrev DirectedStarStage (x : DirectedStarInput) : DirectedStarTarget := letI := x.r; letI := x.s; letI := x.a; letI := x.b; letI := x.c; letI := x.d; letI := x.e; letI := x.g; letI := x.j; letI := x.k; letI := x.l; ⟨x,x.f x.i x.x⟩
end
section
open CategoryTheory
/-- A nonunital star subalgebra and the ambient structures. -/
structure StarSubalgebraForgetData where
  R : Type
  A : Type
  [r : CommSemiring R]
  [a : NonUnitalNonAssocSemiring A]
  [m : Module R A]
  [s : Star A]
  U : NonUnitalStarSubalgebra R A
/-- Nonunital star subalgebra comparison. -/
noncomputable abbrev StarSubalgebraForgetInput : Type 1 :=
  StarSubalgebraForgetData
/-- Subalgebra in a nonunital star comparison. -/
noncomputable abbrev StarSubalgebraForgetTarget : Type 1 :=
  Σ x : StarSubalgebraForgetData, letI := x.r; letI := x.a; letI := x.m; NonUnitalSubalgebra x.R x.A
noncomputable abbrev StarSubalgebraForgetEmbed (x : StarSubalgebraForgetInput) : StarSubalgebraForgetTarget := letI := x.r; letI := x.a; letI := x.m; letI := x.s; ⟨x, NonUnitalStarSubalgebra.toNonUnitalSubalgebra' x.U⟩
noncomputable abbrev StarSubalgebraForgetProject (x : StarSubalgebraForgetInput) : StarSubalgebraForgetTarget := letI := x.r; letI := x.a; letI := x.m; letI := x.s; ⟨x,x.U.toNonUnitalSubalgebra⟩
end
section JBCoalgebraForgetfulUnitsModels
open CategoryTheory CategoryTheory.Limits
/-- a commutative base ring -/
abbrev JBInducedUnitBialgCat : Type _ := Σ R : Type, CommRing R
noncomputable abbrev JBInducedUnitBialgCatProperty (x : JBInducedUnitBialgCat) : Prop := by
  rcases x with ⟨R,r⟩
  exact let e := (BialgCat.MonoidalCategory.inducingFunctorData R).εIso; e.hom ≫ e.inv = 𝟙 _
/-- a commutative base ring -/
abbrev JBInducedUnitCoalgCat : Type _ := Σ R : Type, CommRing R
noncomputable abbrev JBInducedUnitCoalgCatProperty (x : JBInducedUnitCoalgCat) : Prop := by
  rcases x with ⟨R,r⟩
  exact let e := (CoalgCat.MonoidalCategory.inducingFunctorData R).εIso; e.hom ≫ e.inv = 𝟙 _
/-- a commutative base ring -/
abbrev JBInducedUnitHopfAlgCat : Type _ := Σ R : Type, CommRing R
noncomputable abbrev JBInducedUnitHopfAlgCatProperty (x : JBInducedUnitHopfAlgCat) : Prop := by
  rcases x with ⟨R,r⟩
  exact let e := (HopfAlgCat.MonoidalCategory.inducingFunctorData R).εIso; e.hom ≫ e.inv = 𝟙 _
end JBCoalgebraForgetfulUnitsModels
section JBSemigroupIsoConversionsModels
open CategoryTheory CategoryTheory.Limits
/-- an isomorphism of semigroups and a source element -/
abbrev JBCarrierConversionSemigrp : Type _ := Σ X : Semigrp.{0}, Σ Y : Semigrp.{0}, (X ≅ Y) × X
noncomputable abbrev JBCarrierConversionSemigrpProperty (x : JBCarrierConversionSemigrp) : Prop := by
  rcases x with ⟨X,Y,e,x⟩
  exact let e := e.semigrpIsoToMulEquiv; e.symm (e x) = x
/-- an isomorphism of additive semigroups and a source element -/
abbrev JBCarrierConversionAddSemigrp : Type _ := Σ X : AddSemigrp.{0}, Σ Y : AddSemigrp.{0}, (X ≅ Y) × X
noncomputable abbrev JBCarrierConversionAddSemigrpProperty (x : JBCarrierConversionAddSemigrp) : Prop := by
  rcases x with ⟨X,Y,e,x⟩
  exact let e := e.addSemigrpIsoToAddEquiv; e.symm (e x) = x
/-- an isomorphism of magmas and a source element -/
abbrev JBCarrierConversionMagmaCat : Type _ := Σ X : MagmaCat.{0}, Σ Y : MagmaCat.{0}, (X ≅ Y) × X
noncomputable abbrev JBCarrierConversionMagmaCatProperty (x : JBCarrierConversionMagmaCat) : Prop := by
  rcases x with ⟨X,Y,e,x⟩
  exact let e := e.magmaCatIsoToMulEquiv; e.symm (e x) = x
/-- an isomorphism of additive magmas and a source element -/
abbrev JBCarrierConversionAddMagmaCat : Type _ := Σ X : AddMagmaCat.{0}, Σ Y : AddMagmaCat.{0}, (X ≅ Y) × X
noncomputable abbrev JBCarrierConversionAddMagmaCatProperty (x : JBCarrierConversionAddMagmaCat) : Prop := by
  rcases x with ⟨X,Y,e,x⟩
  exact let e := e.addMagmaCatIsoToAddEquiv; e.symm (e x) = x
end JBSemigroupIsoConversionsModels
section JBFiniteModuleModelConversionsModels
open CategoryTheory CategoryTheory.Limits
/-- a finitely generated module over a ring and a point of its chosen finite free quotient presentation -/
abbrev JBFGModulePresentationPoint : Type _ := Σ R : Type, Σ r : Ring R, letI := r; Σ M : Type, Σ a : AddCommGroup M, letI := a; Σ b : Module R M, letI := b; Σ f : PLift (Module.Finite R M), letI := f.down; ↥(FGModuleRepr.ofFinite R M)
noncomputable abbrev JBFGModulePresentationPointProperty (x : JBFGModulePresentationPoint) : Prop := by
  rcases x with ⟨R,r,M,a,b,⟨f⟩,x⟩
  exact let e := FGModuleRepr.ofFiniteEquiv R M; e.symm (e x) = x
end JBFiniteModuleModelConversionsModels
section JBAlgebraDiagramSectionsModels
open CategoryTheory CategoryTheory.Limits
/-- a small diagram of algebras over a commutative ring and a scalar -/
abbrev JBAlgDiagramSections : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ J : Type, Σ j : SmallCategory J, letI := j; Σ _F : J ⥤ AlgCat.{0} R, R
noncomputable abbrev JBAlgDiagramSectionsProperty (x : JBAlgDiagramSections) : Prop := by
  rcases x with ⟨R,r,J,j,F,x⟩
  exact algebraMap R (∀ i, F.obj i) x ∈ AlgCat.sectionsSubalgebra F
/-- a small diagram of algebras over a commutative ring, an index and a scalar -/
abbrev JBAlgDiagramProjection : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ J : Type, Σ j : SmallCategory J, letI := j; Σ _F : J ⥤ AlgCat.{0} R, J × R
noncomputable abbrev JBAlgDiagramProjectionProperty (x : JBAlgDiagramProjection) : Prop := by
  rcases x with ⟨R,r,J,j,F,i,x⟩
  exact (AlgCat.limitπAlgHom F i) (algebraMap R _ x) = algebraMap R _ x
end JBAlgebraDiagramSectionsModels
section JBFiniteAlgebraFunctorComparisonsModels
open CategoryTheory CategoryTheory.Limits
/-- a commutative ring and a finite type algebra over it -/
abbrev JBFiniteTypeUnderUnit : Type _ := Σ R : CommRingCat.{0}, FGAlgCat.{0} R
noncomputable abbrev JBFiniteTypeUnderUnitProperty (x : JBFiniteTypeUnderUnit) : Prop := by
  rcases x with ⟨R,A⟩
  exact let e := (FGAlgCat.equivUnder R).unitIso.app A; e.hom ≫ e.inv = 𝟙 _
/-- a morphism of finite type algebras over a commutative ring -/
abbrev JBFiniteTypeLiftArrow : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ A : FGAlgCat.{0} R, Σ B : FGAlgCat.{0} R, (A ⟶ B)
noncomputable abbrev JBFiniteTypeLiftArrowProperty (x : JBFiniteTypeLiftArrow) : Prop := by
  rcases x with ⟨R,r,A,B,f⟩
  exact (FGAlgCat.fullyFaithfulUliftFunctor.{0,0,0} R).preimage ((FGAlgCat.uliftFunctor.{0,0,0} R).map f) = f
/-- a commutative algebra over a commutative ring and a map from the base algebra -/
abbrev JBInitialSelfAlgebra : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ A : CommAlgCat.{0} R, (CommAlgCat.of R R ⟶ A)
noncomputable abbrev JBInitialSelfAlgebraProperty (x : JBInitialSelfAlgebra) : Prop := by
  rcases x with ⟨R,r,A,f⟩
  exact f = (CommAlgCat.isInitialSelf (R := R)).to A
end JBFiniteAlgebraFunctorComparisonsModels
section JBMonoidIsoConversionsModels
open CategoryTheory CategoryTheory.Limits
/-- an isomorphism of monoids and a source element -/
abbrev JBCarrierConversionMonCat : Type _ := Σ X : MonCat.{0}, Σ Y : MonCat.{0}, (X ≅ Y) × X
noncomputable abbrev JBCarrierConversionMonCatProperty (x : JBCarrierConversionMonCat) : Prop := by
  rcases x with ⟨X,Y,e,x⟩
  exact let e := e.monCatIsoToMulEquiv; e.symm (e x) = x
/-- an isomorphism of additive monoids and a source element -/
abbrev JBCarrierConversionAddMonCat : Type _ := Σ X : AddMonCat.{0}, Σ Y : AddMonCat.{0}, (X ≅ Y) × X
noncomputable abbrev JBCarrierConversionAddMonCatProperty (x : JBCarrierConversionAddMonCat) : Prop := by
  rcases x with ⟨X,Y,e,x⟩
  exact let e := e.addMonCatIsoToAddEquiv; e.symm (e x) = x
/-- an isomorphism of commutative monoids and a source element -/
abbrev JBCarrierConversionCommMonCat : Type _ := Σ X : CommMonCat.{0}, Σ Y : CommMonCat.{0}, (X ≅ Y) × X
noncomputable abbrev JBCarrierConversionCommMonCatProperty (x : JBCarrierConversionCommMonCat) : Prop := by
  rcases x with ⟨X,Y,e,x⟩
  exact let e := e.commMonCatIsoToMulEquiv; e.symm (e x) = x
/-- an isomorphism of commutative additive monoids and a source element -/
abbrev JBCarrierConversionAddCommMonCat : Type _ := Σ X : AddCommMonCat.{0}, Σ Y : AddCommMonCat.{0}, (X ≅ Y) × X
noncomputable abbrev JBCarrierConversionAddCommMonCatProperty (x : JBCarrierConversionAddCommMonCat) : Prop := by
  rcases x with ⟨X,Y,e,x⟩
  exact let e := e.commMonCatIsoToAddEquiv; e.symm (e x) = x
end JBMonoidIsoConversionsModels
section JBMonoidCorepresentationsModels
open CategoryTheory CategoryTheory.Limits
/-- a monoid viewed as an object of its category -/
abbrev JBCorepresentationMonCat : Type _ := MonCat.{0}
noncomputable abbrev JBCorepresentationMonCatProperty (x : JBCorepresentationMonCat) : Prop := by
  let X := x
  exact let e := MonCat.coyonedaObjIsoForget.app X; e.hom ≫ e.inv = 𝟙 _
/-- an additive monoid viewed as an object of its category -/
abbrev JBCorepresentationAddMonCat : Type _ := AddMonCat.{0}
noncomputable abbrev JBCorepresentationAddMonCatProperty (x : JBCorepresentationAddMonCat) : Prop := by
  let X := x
  exact let e := AddMonCat.coyonedaObjIsoForget.app X; e.hom ≫ e.inv = 𝟙 _
/-- a commutative monoid viewed as an object of its category -/
abbrev JBCorepresentationCommMonCat : Type _ := CommMonCat.{0}
noncomputable abbrev JBCorepresentationCommMonCatProperty (x : JBCorepresentationCommMonCat) : Prop := by
  let X := x
  exact let e := CommMonCat.coyonedaObjIsoForget.app X; e.hom ≫ e.inv = 𝟙 _
/-- a commutative additive monoid viewed as an object of its category -/
abbrev JBCorepresentationAddCommMonCat : Type _ := AddCommMonCat.{0}
noncomputable abbrev JBCorepresentationAddCommMonCatProperty (x : JBCorepresentationAddCommMonCat) : Prop := by
  let X := x
  exact let e := AddCommMonCat.coyonedaObjIsoForget.app X; e.hom ≫ e.inv = 𝟙 _
end JBMonoidCorepresentationsModels
section JBRingIsoConversionsModels
open CategoryTheory CategoryTheory.Limits
/-- an isomorphism of rings and a source element -/
abbrev JBCarrierConversionRingCat : Type _ := Σ X : RingCat.{0}, Σ Y : RingCat.{0}, (X ≅ Y) × X
noncomputable abbrev JBCarrierConversionRingCatProperty (x : JBCarrierConversionRingCat) : Prop := by
  rcases x with ⟨X,Y,e,x⟩
  exact let e := e.ringCatIsoToRingEquiv; e.symm (e x) = x
/-- an isomorphism of semirings and a source element -/
abbrev JBCarrierConversionSemiRingCat : Type _ := Σ X : SemiRingCat.{0}, Σ Y : SemiRingCat.{0}, (X ≅ Y) × X
noncomputable abbrev JBCarrierConversionSemiRingCatProperty (x : JBCarrierConversionSemiRingCat) : Prop := by
  rcases x with ⟨X,Y,e,x⟩
  exact let e := e.semiRingCatIsoToRingEquiv; e.symm (e x) = x
/-- an isomorphism of commutative rings and a source element -/
abbrev JBCarrierConversionCommRingCat : Type _ := Σ X : CommRingCat.{0}, Σ Y : CommRingCat.{0}, (X ≅ Y) × X
noncomputable abbrev JBCarrierConversionCommRingCatProperty (x : JBCarrierConversionCommRingCat) : Prop := by
  rcases x with ⟨X,Y,e,x⟩
  exact let e := e.commRingCatIsoToRingEquiv; e.symm (e x) = x
/-- an isomorphism of commutative semirings and a source element -/
abbrev JBCarrierConversionCommSemiRingCat : Type _ := Σ X : CommSemiRingCat.{0}, Σ Y : CommSemiRingCat.{0}, (X ≅ Y) × X
noncomputable abbrev JBCarrierConversionCommSemiRingCatProperty (x : JBCarrierConversionCommSemiRingCat) : Prop := by
  rcases x with ⟨X,Y,e,x⟩
  exact let e := e.commSemiRingCatIsoToRingEquiv; e.symm (e x) = x
end JBRingIsoConversionsModels
end Leanify.Types
