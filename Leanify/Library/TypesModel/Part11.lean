import Leanify.Library.TypesModel.Base
import Leanify.Library.TypesModel.Part03

namespace Leanify.Types
variable {α β : Type}

section
open Filter _root_.Topology
structure JBPointGermOf (X : Type) [TopologicalSpace X] where
  x : X
  y : X
  φ : Germ (𝓝 x) ℝ
  ψ : Germ (𝓝 x) ℝ
  r : ℝ
  f : X × X → ℝ
  A : Set X
variable {X : Type} [TopologicalSpace X]
noncomputable abbrev JBPointGermValueOf (z : JBPointGermOf X) : ℝ :=
  Germ.valueOrderRingHom z.φ
noncomputable abbrev JBPointGermBaseOf (z : JBPointGermOf X) : ℝ :=
  z.φ.value
noncomputable abbrev JBPointGermSumOf (z : JBPointGermOf X) : Prop :=
  Germ.valueAddHom (z.φ + z.ψ) = z.φ.value + z.ψ.value
noncomputable abbrev JBPointGermProductOf (z : JBPointGermOf X) : Prop :=
  Germ.valueMulHom (z.φ * z.ψ) = z.φ.value * z.ψ.value
noncomputable abbrev JBPointGermRingOf (z : JBPointGermOf X) : Prop :=
  Germ.valueRingHom (1 : Germ (𝓝 z.x) ℝ) = 1
noncomputable abbrev JBPointGermLinearOf (z : JBPointGermOf X) : Prop :=
  Germ.valueₗ (𝕜 := ℝ) (z.r • z.φ) = z.r • z.φ.value
noncomputable abbrev JBPointGermLeftOf (z : JBPointGermOf X) : Prop :=
  (z.f : Germ (𝓝 (z.x,z.y)) ℝ).sliceLeft = (fun x => z.f (x,z.y) : X → ℝ)
noncomputable abbrev JBPointGermRightOf (z : JBPointGermOf X) : Prop :=
  (z.f : Germ (𝓝 (z.x,z.y)) ℝ).sliceRight = (fun y => z.f (z.x,y) : X → ℝ)
noncomputable abbrev JBPointGermRestrictOf (z : JBPointGermOf X) : Prop :=
  let f : X → ℝ := fun x => z.f (x,z.y)
  let P : ∀ x : X, Germ (𝓝 x) ℝ → Prop := fun _ g => 0 < g.value
  (∀ x, RestrictGermPredicate P z.A x f) ↔ ∀ᶠ x in 𝓝ˢ z.A, P x f

end
section
open PointwiseConvergenceCLM
structure JBStrongOpSampleOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  x : E
  f : E →L[ℝ] E
  g : E →L[ℝ] E
  φ : E →L[ℝ] ℝ
  T : ℕ → E →L[ℝ] E
  n : ℕ
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBStrongOpSampleValueOf (z : JBStrongOpSampleOf E) : E :=
  evalCLM (RingHom.id ℝ) E z.x z.f
noncomputable abbrev JBStrongOpSampleBaseOf (z : JBStrongOpSampleOf E) : E :=
  z.f z.x
noncomputable abbrev JBStrongOpSampleConversionOf (z : JBStrongOpSampleOf E) : Prop :=
  ContinuousLinearMap.toPointwiseConvergenceCLM ℝ (RingHom.id ℝ) E E z.g z.x = z.g z.x
noncomputable abbrev JBStrongOpSampleLinearOf (z : JBStrongOpSampleOf E) : Prop :=
  coeLM ℝ E E z.f z.x = z.f z.x
noncomputable abbrev JBStrongOpSampleSemilinearOf (z : JBStrongOpSampleOf E) : Prop :=
  coeLMₛₗ (RingHom.id ℝ) E E z.g z.x = z.g z.x
noncomputable abbrev JBStrongOpSamplePreOf (z : JBStrongOpSampleOf E) : Prop :=
  precomp (τ := RingHom.id ℝ) (ρ := RingHom.id ℝ) E z.f z.g z.x = z.g (z.f z.x)
noncomputable abbrev JBStrongOpSamplePostOf (z : JBStrongOpSampleOf E) : Prop :=
  postcomp (σ := RingHom.id ℝ) (ρ := RingHom.id ℝ) E z.g z.f z.x = z.g (z.f z.x)
noncomputable abbrev JBStrongOpSampleDualOf (z : JBStrongOpSampleOf E) : Prop :=
  equivWeakDual ℝ E z.φ z.x = z.φ z.x
noncomputable abbrev JBStrongOpSamplePiOf (z : JBStrongOpSampleOf E) : Prop :=
  piEquivL ℝ E (fun _ : ℕ => E) z.T z.x z.n = z.T z.n z.x

end
section
structure JBOpenDiagramOf (G : Type) [Group G] [TopologicalSpace G] where
  U : OpenSubgroup G
  V : OpenSubgroup G
  f : G →* G
  hf : Continuous f
  x : G
  y : G
  W : Fin 3 → OpenSubgroup G
variable {G : Type} [Group G] [TopologicalSpace G]
noncomputable abbrev JBOpenDiagramPointOf (z : JBOpenDiagramOf G) : G :=
  (z.f.comp z.f) z.x
noncomputable abbrev JBOpenDiagramBaseOf (z : JBOpenDiagramOf G) : G :=
  z.f (z.f z.x)
noncomputable abbrev JBOpenDiagramForgetOf (z : JBOpenDiagramOf G) : Prop :=
  z.x ∈ z.U.toOpens ↔ z.x ∈ z.U
noncomputable abbrev JBOpenDiagramProductOf (z : JBOpenDiagramOf G) : Prop :=
  (z.x,z.y) ∈ z.U.prod z.V ↔ z.x ∈ z.U ∧ z.y ∈ z.V
noncomputable abbrev JBOpenDiagramInverseOf (z : JBOpenDiagramOf G) : Prop :=
  z.x ∈ OpenSubgroup.comap z.f z.hf z.V ↔ z.f z.x ∈ z.V
noncomputable abbrev JBOpenDiagramCompositionOf (z : JBOpenDiagramOf G) : Prop :=
  OpenSubgroup.comap z.f z.hf (OpenSubgroup.comap z.f z.hf z.U) = OpenSubgroup.comap (z.f.comp z.f) (z.hf.comp z.hf) z.U
noncomputable abbrev JBOpenDiagramMeetOf (z : JBOpenDiagramOf G) : Prop :=
  ∀ i, OpenSubgroup.iInfOfFinite z.W ≤ z.W i

end
section
structure JBAddOpenDiagramOf (G : Type) [AddCommGroup G] [TopologicalSpace G] where
  U : OpenAddSubgroup G
  V : OpenAddSubgroup G
  f : G →+ G
  hf : Continuous f
  x : G
  y : G
  W : Fin 3 → OpenAddSubgroup G
variable {G : Type} [AddCommGroup G] [TopologicalSpace G]
noncomputable abbrev JBAddOpenDiagramPointOf (z : JBAddOpenDiagramOf G) : G :=
  (z.f.comp z.f) z.x
noncomputable abbrev JBAddOpenDiagramBaseOf (z : JBAddOpenDiagramOf G) : G :=
  z.f (z.f z.x)
noncomputable abbrev JBAddOpenDiagramForgetOf (z : JBAddOpenDiagramOf G) : Prop :=
  z.x ∈ z.U.toOpens ↔ z.x ∈ z.U
noncomputable abbrev JBAddOpenDiagramProductOf (z : JBAddOpenDiagramOf G) : Prop :=
  (z.x,z.y) ∈ z.U.prod z.V ↔ z.x ∈ z.U ∧ z.y ∈ z.V
noncomputable abbrev JBAddOpenDiagramInverseOf (z : JBAddOpenDiagramOf G) : Prop :=
  z.x ∈ OpenAddSubgroup.comap z.f z.hf z.V ↔ z.f z.x ∈ z.V
noncomputable abbrev JBAddOpenDiagramCompositionOf (z : JBAddOpenDiagramOf G) : Prop :=
  OpenAddSubgroup.comap z.f z.hf (OpenAddSubgroup.comap z.f z.hf z.U) = OpenAddSubgroup.comap (z.f.comp z.f) (z.hf.comp z.hf) z.U
noncomputable abbrev JBAddOpenDiagramMeetOf (z : JBAddOpenDiagramOf G) : Prop :=
  ∀ i, OpenAddSubgroup.iInfOfFinite z.W ≤ z.W i

end
section NestedExtendedTruncations
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNeExTrQData (C : Type) [Leanify.Types.SmallCategory C] [Preadditive C] [HasZeroObject C] [Leanify.Types.PretriangulatedCat C] where
  [tri : IsTriangulated C]
  t : Triangulated.TStructure C
  a : EInt
  b : EInt
  h : b ≤ a
  X : C
abbrev JFNeExTrQInputOf (C : Type) [Leanify.Types.SmallCategory C] [Preadditive C] [HasZeroObject C] [Leanify.Types.PretriangulatedCat C] := JFNeExTrQData C
open Classical in
noncomputable abbrev JFNeExTrQIsoOf {C : Type} [Leanify.Types.SmallCategory C] [Preadditive C] [HasZeroObject C] [Leanify.Types.PretriangulatedCat C] (S : JFNeExTrQInputOf C) : (S.t.eTruncLT.obj S.b).obj ((S.t.eTruncLT.obj S.a).obj S.X) ⟶ (S.t.eTruncLT.obj S.b).obj S.X := letI := S.tri; (S.t.eTruncLTLTIsoLT S.a S.b S.h).hom.app S.X
open Classical in
noncomputable abbrev JFNeExTrQMapOf {C : Type} [Leanify.Types.SmallCategory C] [Preadditive C] [HasZeroObject C] [Leanify.Types.PretriangulatedCat C] (S : JFNeExTrQInputOf C) : (S.t.eTruncLT.obj S.b).obj ((S.t.eTruncLT.obj S.a).obj S.X) ⟶ (S.t.eTruncLT.obj S.b).obj S.X := (S.t.eTruncLT.obj S.b).map ((S.t.eTruncLTι S.a).app S.X)
end NestedExtendedTruncations
section LeftKanExtensionTriangles
open CategoryTheory CategoryTheory.Limits Opposite
structure JFLfKeTrQData (C : Type) [Leanify.Types.SmallBicategory C] where
  a : C
  b : C
  c : C
  f : a ⟶ b
  g : a ⟶ c
  E : Bicategory.LeftExtension f g
  h : Bicategory.LeftExtension.IsKan E
  T : Bicategory.LeftExtension f g
abbrev JFLfKeTrQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFLfKeTrQData C
open Classical in
noncomputable abbrev JFLfKeTrQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFLfKeTrQInputOf C) : Prop := S.E.unit ≫ Bicategory.whiskerLeft S.f (Bicategory.LeftExtension.IsKan.desc S.h S.T) = S.T.unit
end LeftKanExtensionTriangles
section LeftKanLiftTriangles
open CategoryTheory CategoryTheory.Limits Opposite
structure JFLfKlTrQData (C : Type) [Leanify.Types.SmallBicategory C] where
  a : C
  b : C
  c : C
  f : b ⟶ a
  g : c ⟶ a
  E : Bicategory.LeftLift f g
  h : Bicategory.LeftLift.IsKan E
  T : Bicategory.LeftLift f g
abbrev JFLfKlTrQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFLfKlTrQData C
open Classical in
noncomputable abbrev JFLfKlTrQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFLfKlTrQInputOf C) : Prop := S.E.unit ≫ Bicategory.whiskerRight (Bicategory.LeftLift.IsKan.desc S.h S.T) S.f = S.T.unit
end LeftKanLiftTriangles
section RightKanLiftTriangles
open CategoryTheory CategoryTheory.Limits Opposite
structure JFRiKlTrQData (C : Type) [Leanify.Types.SmallBicategory C] where
  a : C
  b : C
  c : C
  f : b ⟶ a
  g : c ⟶ a
  E : Bicategory.RightLift f g
  h : Bicategory.RightLift.IsKan E
  T : Bicategory.RightLift f g
abbrev JFRiKlTrQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFRiKlTrQData C
open Classical in
noncomputable abbrev JFRiKlTrQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFRiKlTrQInputOf C) : Prop := Bicategory.whiskerRight (Bicategory.RightLift.IsKan.desc S.h S.T) S.f ≫ S.E.counit = S.T.counit
end RightKanLiftTriangles
section InducedBicategoryArrows
open CategoryTheory CategoryTheory.Limits Opposite
structure JFInBiArQData (C : Type) [Leanify.Types.SmallBicategory C] where
  I : Type
  F : I → C
  X : Bicategory.InducedBicategory C F
  Y : Bicategory.InducedBicategory C F
  f : X ⟶ Y
abbrev JFInBiArQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFInBiArQData C
open Classical in
noncomputable abbrev JFInBiArQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFInBiArQInputOf C) : Prop := (Bicategory.InducedBicategory.forget (C := C) (F := S.F)).map S.f = S.f.hom
end InducedBicategoryArrows
section LocallyDiscreteRetracts
open CategoryTheory CategoryTheory.Limits Opposite
structure JFLoDiReQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  Y : C
  U : C
  V : C
  f : X ⟶ Y
  g : U ⟶ V
  r : RetractArrow f g
abbrev JFLoDiReQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFLoDiReQData C
open Classical in
noncomputable abbrev JFLoDiReQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLoDiReQInputOf C) : Prop := S.r.toLoc.r₁ = Quiver.Hom.toLoc S.r.r.left ∧ S.r.toLoc.r₂ = Quiver.Hom.toLoc S.r.r.right
end LocallyDiscreteRetracts
section StrictlyUnitaryCompositeValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFStUnCvQData (C : Type) [Leanify.Types.SmallBicategory C] where
  A : Type
  B : Type
  [h : Bicategory.{0,0} A]
  [g : Bicategory.{0,0} B]
  F : StrictlyUnitaryLaxFunctor A B
  G : StrictlyUnitaryLaxFunctor B C
  X : A
  Y : A
  f : X ⟶ Y
abbrev JFStUnCvQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFStUnCvQData C
open Classical in
noncomputable abbrev JFStUnCvQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFStUnCvQInputOf C) : Prop := letI := S.h; letI := S.g; (StrictlyUnitaryLaxFunctor.comp S.F S.G).map S.f = S.G.map (S.F.map S.f)
end StrictlyUnitaryCompositeValues
section SubterminalSliceObjects
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSuTeSlQData (C : Type) [Leanify.Types.SmallCategory C] where
  [t : HasTerminal C]
  X : Subterminals C
abbrev JFSuTeSlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSuTeSlQData C
open Classical in
noncomputable abbrev JFSuTeSlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSuTeSlQInputOf C) : Prop := letI := S.t; ((subterminalsEquivMonoOverTerminal C).functor.obj S.X).obj.left = S.X.obj
end SubterminalSliceObjects
section SquareConeDuality
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSqCnDuQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : C
  B : C
  X : C
  Y : C
  f : A ⟶ X
  g : A ⟶ B
  h : X ⟶ Y
  i : B ⟶ Y
  s : CommSq f g h i
abbrev JFSqCnDuQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSqCnDuQData C
open Classical in
noncomputable abbrev JFSqCnDuQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSqCnDuQInputOf C) : Prop := (PullbackCone.unop (PushoutCocone.op S.s.cocone)).inl = S.h ∧ (PushoutCocone.unop (PullbackCone.op S.s.cone)).fst = S.f
end SquareConeDuality
section CoverRefinementLegs
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCoRfLgQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Cat.{0,0}
  X : D
  J : GrothendieckTopology D
  U : J.Cover X
  V : J.Cover X
  r : U ⟶ V
  i : U.Arrow
  P : Dᵒᵖ ⥤ C
abbrev JFCoRfLgQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCoRfLgQData C
open Classical in
noncomputable abbrev JFCoRfLgQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCoRfLgQInputOf C) : S.P.obj (op S.X) ⟶ S.P.obj (op S.i.Y) := (S.V.multifork S.P).ι (S.i.map S.r)
open Classical in
noncomputable abbrev JFCoRfLgQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCoRfLgQInputOf C) : S.P.obj (op S.X) ⟶ S.P.obj (op S.i.Y) := (S.U.multifork S.P).ι S.i
end CoverRefinementLegs
section PulledCoverBaseValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPlCoBsQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  Y : C
  J : GrothendieckTopology C
  U : J.Cover X
  f : Y ⟶ X
  i : (U.pullback f).Arrow
abbrev JFPlCoBsQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFPlCoBsQData C
open Classical in
noncomputable abbrev JFPlCoBsQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPlCoBsQInputOf C) : (S.i : (S.U.pullback S.f).Arrow).Y ⟶ S.X := (GrothendieckTopology.Cover.Arrow.base (S := S.U) (f := S.f) S.i).f
open Classical in
noncomputable abbrev JFPlCoBsQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPlCoBsQInputOf C) : (S.i : (S.U.pullback S.f).Arrow).Y ⟶ S.X := S.i.f ≫ S.f
end PulledCoverBaseValues
section PresheafArrowFibres
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPrArFiQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Cᵒᵖ ⥤ Type
  F : Cᵒᵖ ⥤ Type
  p : F ⟶ A
  X : C
  t : yoneda.obj X ⟶ A
  u : F.obj (op X)
abbrev JFPrArFiQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFPrArFiQData C
open Classical in
noncomputable abbrev JFPrArFiQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPrArFiQInputOf C) : Prop := OverPresheafAux.MakesOverArrow S.p S.t S.u ↔ S.p.app (op S.X) S.u = yonedaEquiv S.t
end PresheafArrowFibres
section YonedaCollectionTransport
open CategoryTheory CategoryTheory.Limits Opposite
structure JFYoClTrQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Cᵒᵖ ⥤ Type
  F : (CostructuredArrow yoneda A)ᵒᵖ ⥤ Type
  G : (CostructuredArrow yoneda A)ᵒᵖ ⥤ Type
  η : F ⟶ G
  X : C
  Y : C
  f : X ⟶ Y
  p : OverPresheafAux.YonedaCollection F Y
abbrev JFYoClTrQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFYoClTrQData C
open Classical in
noncomputable abbrev JFYoClTrQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFYoClTrQInputOf C) : Prop := (OverPresheafAux.YonedaCollection.map₂ S.G S.f (OverPresheafAux.YonedaCollection.map₁ S.η S.p)).fst = yoneda.map S.f ≫ S.p.fst
end YonedaCollectionTransport
section YonedaCounitSections
open CategoryTheory CategoryTheory.Limits Opposite
structure JFYoCuScQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Cᵒᵖ ⥤ Type
  F : (CostructuredArrow yoneda A)ᵒᵖ ⥤ Type
  s : CostructuredArrow yoneda A
  x : F.obj (op s)
abbrev JFYoCuScQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFYoCuScQData C
open Classical in
noncomputable abbrev JFYoCuScQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFYoCuScQInputOf C) : Prop := (OverPresheafAux.counitForward S.F S.s S.x).val.fst = S.s.hom
end YonedaCounitSections
section ExtensiveSheafUnderlyingValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFExShUvQData (C : Type) [Leanify.Types.SmallCategory C] where
  [p : Preregular C]
  [e : FinitaryExtensive C]
  [h : ∀ X : C, Projective X]
  D : Cat.{0,0}
  F : Sheaf (coherentTopology C) D
abbrev JFExShUvQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFExShUvQData C
open Classical in
noncomputable abbrev JFExShUvQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFExShUvQInputOf C) : Prop := letI := S.p; letI := S.e; letI := S.h; ((Presheaf.coherentExtensiveEquivalence (C := C) (A := S.D)).functor.obj S.F).obj = S.F.obj
end ExtensiveSheafUnderlyingValues
section PseudofunctorSubcategoryActions
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPsScAcQData (C : Type) [Leanify.Types.SmallBicategory C] where
  F : Pseudofunctor C Cat.{0,0}
  P : F.ObjectProperty
  [h : P.IsClosedUnderMapObj]
  X : C
  Y : C
  f : X ⟶ Y
abbrev JFPsScAcQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFPsScAcQData C
open Classical in
noncomputable abbrev JFPsScAcQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFPsScAcQInputOf C) : Prop := letI := S.h; (S.P.fullsubcategory.map S.f).toFunctor = S.P.map S.f
end PseudofunctorSubcategoryActions
section ClosedProductZeroValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFClPrZeQData (C : Type) [Leanify.Types.SmallCategory C] where
  [m : CartesianMonoidalCategory C]
  A : C
  [h : CategoryTheory.Closed A]
  I : C
  t : IsInitial I
abbrev JFClPrZeQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFClPrZeQData C
open Classical in
noncomputable abbrev JFClPrZeQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFClPrZeQInputOf C) : Prop := letI := S.m; letI := S.h; (CategoryTheory.zeroMul (A := S.A) S.t).hom = CartesianMonoidalCategory.snd S.A S.I
end ClosedProductZeroValues
section TriangulatedLocalizerInclusions
open CategoryTheory CategoryTheory.Limits Opposite
structure JFTrLoInQData (C : Type) [Leanify.Types.SmallCategory C] where
  [z : HasZeroObject C]
  [s : HasShift C ℤ]
  [a : Preadditive C]
  [l : ∀ n : ℤ, (shiftFunctor C n).Additive]
  [p : Pretriangulated C]
  A : ObjectProperty C
  B : ObjectProperty C
  [h : A.IsTriangulated]
abbrev JFTrLoInQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFTrLoInQData C
open Classical in
noncomputable abbrev JFTrLoInQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFTrLoInQInputOf C) : Prop := letI := S.z; letI := S.s; letI := S.a; letI := S.l; letI := S.p; letI := S.h; (S.A.triangulatedLocalizerMorphism S.B).functor = S.A.ι
end TriangulatedLocalizerInclusions
section RightwardsSquareOpposites
open CategoryTheory CategoryTheory.Limits Opposite
structure JFRiSqOpQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Cat.{0,0}
  B : Cat.{0,0}
  D : Cat.{0,0}
  T : A ⥤ B
  L : A ⥤ D
  R : B ⥤ C
  F : D ⥤ C
  w : TwoSquare T L R F
  X : Dᵒᵖ
  Y : Bᵒᵖ
  g : F.op.obj X ⟶ R.op.obj Y
  f : w.op.StructuredArrowRightwards g
abbrev JFRiSqOpQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFRiSqOpQData C
open Classical in
noncomputable abbrev JFRiSqOpQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFRiSqOpQInputOf C) : Prop := ((TwoSquare.structuredArrowRightwardsOpEquivalence.functor S.w S.g).obj (op S.f)).left.right = S.f.right.left.unop
end RightwardsSquareOpposites
section EndpointFactorisationArrows
open CategoryTheory CategoryTheory.Limits Opposite
open Classical in
noncomputable abbrev JFEnFaArQInitialOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFArSgZQObjectOf C) : S.left ⟶ S.right := (Factorisation.initial : Factorisation S.hom).π
open Classical in
noncomputable abbrev JFEnFaArQTerminalOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFArSgZQObjectOf C) : S.left ⟶ S.right := (Factorisation.terminal : Factorisation S.hom).ι
end EndpointFactorisationArrows
section CoalgebraEqualizerLegs
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCoEqLgQData (C : Type) [Leanify.Types.SmallCategory C] where
  T : CategoryTheory.Comonad C
  X : Comonad.Coalgebra T
abbrev JFCoEqLgQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCoEqLgQData C
open Classical in
noncomputable abbrev JFCoEqLgQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCoEqLgQInputOf C) : Prop := (Comonad.adj S.T).unit.app S.X ≫ Comonad.CofreeEqualizer.topMap S.X = (Comonad.adj S.T).unit.app S.X ≫ Comonad.CofreeEqualizer.bottomMap S.X
end CoalgebraEqualizerLegs
section PointedElementCorrespondences
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPoElCrQData (C : Type) [Leanify.Types.SmallCategory C] where
  F : C ⥤ Type
  X : F.Elements
abbrev JFPoElCrQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFPoElCrQData C
open Classical in
noncomputable abbrev JFPoElCrQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPoElCrQInputOf C) : Prop := (Functor.Elements.fromStructuredArrow S.F).obj ((Functor.Elements.toStructuredArrow S.F).obj S.X) = S.X
end PointedElementCorrespondences
section CostructuredElementCorrespondences
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCoElCrQData (C : Type) [Leanify.Types.SmallCategory C] where
  F : Cᵒᵖ ⥤ Type
  X : F.Elements
abbrev JFCoElCrQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCoElCrQData C
open Classical in
noncomputable abbrev JFCoElCrQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCoElCrQInputOf C) : Prop := (Functor.Elements.fromCostructuredArrow S.F).obj (op ((Functor.Elements.toCostructuredArrow S.F).obj (op S.X))) = S.X
end CostructuredElementCorrespondences
section ShrunkElementProjections
open CategoryTheory CategoryTheory.Limits Opposite
open Classical in
noncomputable abbrev JFShElPjQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCoElCrQInputOf C) : Prop := ((Functor.Elements.costructuredArrowShrinkYonedaEquivalence S.F).functor.obj (op S.X)).left = S.X.obj.unop
end ShrunkElementProjections
section SquareLeftExtensionValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSqLfExQData (C : Type) [Leanify.Types.SmallCategory C] where
  I : Cat.{0,0}
  A : Cat.{0,0}
  D : Cat.{0,0}
  H : Cat.{0,0}
  T : I ⥤ A
  L : I ⥤ D
  R : A ⥤ H
  B : D ⥤ H
  w : TwoSquare T L R B
  F : A ⥤ C
  E : R.LeftExtension F
  X : D
abbrev JFSqLfExQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSqLfExQData C
open Classical in
noncomputable abbrev JFSqLfExQChangedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSqLfExQInputOf C) : C := (Functor.LeftExtension.compTwoSquare S.E S.w).right.obj S.X
open Classical in
noncomputable abbrev JFSqLfExQComposedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSqLfExQInputOf C) : C := S.E.right.obj (S.B.obj S.X)
end SquareLeftExtensionValues
section SquareRightExtensionValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSqRtExQData (C : Type) [Leanify.Types.SmallCategory C] where
  I : Cat.{0,0}
  A : Cat.{0,0}
  D : Cat.{0,0}
  H : Cat.{0,0}
  T : I ⥤ A
  L : I ⥤ D
  R : A ⥤ H
  B : D ⥤ H
  w : TwoSquare T L R B
  F : D ⥤ C
  E : B.RightExtension F
  X : A
abbrev JFSqRtExQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSqRtExQData C
open Classical in
noncomputable abbrev JFSqRtExQChangedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSqRtExQInputOf C) : C := (Functor.RightExtension.compTwoSquare S.E S.w).left.obj S.X
open Classical in
noncomputable abbrev JFSqRtExQComposedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSqRtExQInputOf C) : C := S.E.left.obj (S.R.obj S.X)
end SquareRightExtensionValues
section FunctorArrowRelations
open CategoryTheory CategoryTheory.Limits Opposite
structure JFFuArRlQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Cat.{0,0}
  F : C ⥤ D
  X : C
  Y : C
  f : X ⟶ Y
  g : X ⟶ Y
abbrev JFFuArRlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFFuArRlQData C
open Classical in
noncomputable abbrev JFFuArRlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFuArRlQInputOf C) : Prop := S.F.homRel S.f S.g ↔ S.F.map S.f = S.F.map S.g
end FunctorArrowRelations
section MappedArrowImageSieves
open CategoryTheory CategoryTheory.Limits Opposite
structure JFMaArSvQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Cat.{0,0}
  F : C ⥤ D
  X : C
  Y : C
  f : X ⟶ Y
abbrev JFMaArSvQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFMaArSvQData C
open Classical in
noncomputable abbrev JFMaArSvQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFMaArSvQInputOf C) : Prop := S.F.imageSieve (S.F.map S.f) = ⊤
end MappedArrowImageSieves
section InterchangedPullbackIsomorphisms
open CategoryTheory CategoryTheory.Limits Opposite
structure JFIcPbIsQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  Y : C
  Z : C
  f : X ⟶ Z
  g : Y ⟶ Z
  [h : IsIso f]
abbrev JFIcPbIsQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFIcPbIsQData C
open Classical in
noncomputable abbrev JFIcPbIsQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFIcPbIsQInputOf C) : S.Y ⟶ S.X := letI := S.h; (pullbackConeOfLeftIso S.f S.g).fst
open Classical in
noncomputable abbrev JFIcPbIsQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFIcPbIsQInputOf C) : S.Y ⟶ S.X := letI := S.h; (Limits.PullbackCone.flip (pullbackConeOfRightIso S.g S.f)).fst
end InterchangedPullbackIsomorphisms
section InterchangedPushoutIsomorphisms
open CategoryTheory CategoryTheory.Limits Opposite
structure JFIcPoIsQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  Y : C
  Z : C
  f : X ⟶ Y
  g : X ⟶ Z
  [h : IsIso f]
abbrev JFIcPoIsQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFIcPoIsQData C
open Classical in
noncomputable abbrev JFIcPoIsQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFIcPoIsQInputOf C) : S.Y ⟶ S.Z := letI := S.h; (pushoutCoconeOfLeftIso S.f S.g).inl
open Classical in
noncomputable abbrev JFIcPoIsQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFIcPoIsQInputOf C) : S.Y ⟶ S.Z := letI := S.h; (Limits.PushoutCocone.flip (pushoutCoconeOfRightIso S.g S.f)).inl
end InterchangedPushoutIsomorphisms
section TransportedMonoFactorisations
open CategoryTheory CategoryTheory.Limits Opposite
structure JFTrMoFcQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  Y : C
  Z : C
  f : X ⟶ Y
  F : MonoFactorisation f
  e : F.I ≅ Z
abbrev JFTrMoFcQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFTrMoFcQData C
open Classical in
noncomputable abbrev JFTrMoFcQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFTrMoFcQInputOf C) : Prop := (S.F.ofIsoI S.e).e ≫ S.e.inv = S.F.e ∧ S.e.hom ≫ (S.F.ofIsoI S.e).m = S.F.m
end TransportedMonoFactorisations
section MonoFactorisationCopies
open CategoryTheory CategoryTheory.Limits Opposite
structure JFMoFcCpQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  Y : C
  f : X ⟶ Y
  F : MonoFactorisation f
  m : F.I ⟶ Y
  e : X ⟶ F.I
  hm : m = F.m
  he : e = F.e
abbrev JFMoFcCpQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFMoFcCpQData C
open Classical in
noncomputable abbrev JFMoFcCpQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFMoFcCpQInputOf C) : Prop := let R := S.F.copy S.m S.e S.hm S.he; R.m = S.m ∧ R.e = S.e
end MonoFactorisationCopies
section ArrowIsoMonoFactorisations
open CategoryTheory CategoryTheory.Limits Opposite
structure JFArIsMfQData (C : Type) [Leanify.Types.SmallCategory C] where
  f : Arrow C
  g : Arrow C
  F : MonoFactorisation f.hom
  e : f ≅ g
abbrev JFArIsMfQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFArIsMfQData C
open Classical in
noncomputable abbrev JFArIsMfQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFArIsMfQInputOf C) : Prop := (MonoFactorisation.ofArrowIso (f := S.f) (g := S.g) S.F S.e.hom).I = S.F.I
end ArrowIsoMonoFactorisations
section BinaryBiconeDualTransport
open CategoryTheory CategoryTheory.Limits Opposite
structure JFBiBcDtQData (C : Type) [Leanify.Types.SmallCategory C] where
  [z : HasZeroMorphisms C]
  X : C
  Y : C
  A : C
  B : C
  D : BinaryBicone X Y
  e : X ≅ A
  f : Y ≅ B
abbrev JFBiBcDtQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFBiBcDtQData C
open Classical in
noncomputable abbrev JFBiBcDtQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFBiBcDtQInputOf C) : Prop := letI := S.z; let t := BinaryBicone.op (S.D.ofIso S.e S.f); t.fst = S.D.inl.op ≫ S.e.inv.op ∧ t.snd = S.D.inr.op ≫ S.f.inv.op
end BinaryBiconeDualTransport
section BiconeIndexTransport
open CategoryTheory CategoryTheory.Limits Opposite
structure JFBcIxTrQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Cat.{0,0}
  [x : HasZeroMorphisms C]
  [y : HasZeroMorphisms D]
  F : C ⥤ D
  [h : F.PreservesZeroMorphisms]
  I : Type
  J : Type
  X : I → C
  c : Bicone X
  e : J ≃ I
abbrev JFBcIxTrQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFBcIxTrQData C
open Classical in
noncomputable abbrev JFBcIxTrQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFBcIxTrQInputOf C) : Prop := letI := S.x; letI := S.y; letI := S.h; (Bicones.functoriality (S.X ∘ S.e) S.F).obj (S.c.whisker S.e) = ((Bicones.functoriality S.X S.F).obj S.c).whisker S.e
end BiconeIndexTransport
section StrictPseudofunctorUnitValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFStPsUvQData (C : Type) [Leanify.Types.SmallBicategory C] where
  D : Type
  [h : Bicategory.{0,0} D]
  F : StrictPseudofunctor C D
  X : C
  Y : C
  f : X ⟶ Y
abbrev JFStPsUvQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFStPsUvQData C
open Classical in
noncomputable abbrev JFStPsUvQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFStPsUvQInputOf C) : Prop := letI := S.h; (StrictPseudofunctor.comp (StrictPseudofunctor.id C) S.F).map S.f = S.F.map S.f
end StrictPseudofunctorUnitValues
section UnitaryPseudoUnitValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFUnPsUvQData (C : Type) [Leanify.Types.SmallBicategory C] where
  D : Type
  [h : Bicategory.{0,0} D]
  F : StrictlyUnitaryPseudofunctor C D
  X : C
  Y : C
  f : X ⟶ Y
abbrev JFUnPsUvQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFUnPsUvQData C
open Classical in
noncomputable abbrev JFUnPsUvQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFUnPsUvQInputOf C) : Prop := letI := S.h; (StrictlyUnitaryPseudofunctor.comp (StrictlyUnitaryPseudofunctor.id C) S.F).map S.f = S.F.map S.f
end UnitaryPseudoUnitValues
section UnitaryLaxUnitValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFUnLaUvQData (C : Type) [Leanify.Types.SmallBicategory C] where
  D : Type
  [h : Bicategory.{0,0} D]
  F : StrictlyUnitaryLaxFunctor C D
  X : C
  Y : C
  f : X ⟶ Y
abbrev JFUnLaUvQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFUnLaUvQData C
open Classical in
noncomputable abbrev JFUnLaUvQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFUnLaUvQInputOf C) : Prop := letI := S.h; (StrictlyUnitaryLaxFunctor.comp (StrictlyUnitaryLaxFunctor.id C) S.F).map S.f = S.F.map S.f
end UnitaryLaxUnitValues
section LaxCompositionComparisons
open CategoryTheory CategoryTheory.Limits Opposite
structure JFLaCmCpQData (C : Type) [Leanify.Types.SmallBicategory C] where
  D : Type
  [h : Bicategory.{0,0} D]
  F : LaxFunctor C D
  X : C
  Y : C
  Z : C
  f : X ⟶ Y
  g : Y ⟶ Z
abbrev JFLaCmCpQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFLaCmCpQData C
open Classical in
noncomputable abbrev JFLaCmCpQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFLaCmCpQInputOf C) : Prop := letI := S.h; S.F.mapComp' S.f S.g (S.f ≫ S.g) rfl = S.F.mapComp S.f S.g
end LaxCompositionComparisons
section OplaxCompositionComparisons
open CategoryTheory CategoryTheory.Limits Opposite
structure JFOpCmCpQData (C : Type) [Leanify.Types.SmallBicategory C] where
  D : Type
  [h : Bicategory.{0,0} D]
  F : OplaxFunctor C D
  X : C
  Y : C
  Z : C
  f : X ⟶ Y
  g : Y ⟶ Z
abbrev JFOpCmCpQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFOpCmCpQData C
open Classical in
noncomputable abbrev JFOpCmCpQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFOpCmCpQInputOf C) : Prop := letI := S.h; S.F.mapComp' S.f S.g (S.f ≫ S.g) rfl = S.F.mapComp S.f S.g
end OplaxCompositionComparisons
section HomShrinkingValues
open CategoryTheory CategoryTheory.Limits Opposite
open Classical in
noncomputable abbrev JFHmShVlQRestoreOf {C : Type} [Leanify.Types.SmallCategory C] (S : C) : C := (ShrinkHoms.inverse.{0} C).obj ((ShrinkHoms.functor.{0} C).obj S)
end HomShrinkingValues
section UnderlyingMonadTransformations
open CategoryTheory CategoryTheory.Limits Opposite
open Classical in
noncomputable abbrev JFUnMoTfQMonadOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFCpMonadOf C) : Prop := (monadToFunctor C).map (X := S.1) (Y := S.2.1) S.2.2 = S.2.2.toNatTrans
open Classical in
noncomputable abbrev JFUnMoTfQComonadOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFCpComonadOf C) : Prop := (comonadToFunctor C).map (X := S.1) (Y := S.2.1) S.2.2 = S.2.2.toNatTrans
end UnderlyingMonadTransformations
section YonedaUnitRecovery
open CategoryTheory CategoryTheory.Limits Opposite
structure JFYoUnRcQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Cᵒᵖ ⥤ Type
  F : Cᵒᵖ ⥤ Type
  η : F ⟶ A
  X : C
  x : F.obj (op X)
abbrev JFYoUnRcQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFYoUnRcQData C
open Classical in
noncomputable abbrev JFYoUnRcQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFYoUnRcQInputOf C) : Prop := OverPresheafAux.unitForward S.η S.X (OverPresheafAux.unitBackward S.η S.X S.x) = S.x
end YonedaUnitRecovery
section CoyonedaIdentityEvaluation
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCyIdEvQData (C : Type) [Leanify.Types.SmallCategory C] where
  F : C ⥤ Type
  X : C
  α : coyoneda.obj (op X) ⟶ F
abbrev JFCyIdEvQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCyIdEvQData C
open Classical in
noncomputable abbrev JFCyIdEvQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCyIdEvQInputOf C) : Prop := coyonedaEquiv S.α = S.α.app S.X (𝟙 S.X)
end CoyonedaIdentityEvaluation
section CospanIdentityComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCsIdCpQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Cat.{0,0}
  B : Cat.{0,0}
  F : A ⥤ C
  G : B ⥤ C
  X : Cat.{0,0}
  D : CategoricalPullback.CatCommSqOver F G X
  x : X
abbrev JFCsIdCpQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCsIdCpQData C
open Classical in
noncomputable abbrev JFCsIdCpQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCsIdCpQInputOf C) : Prop := let f := (CategoricalPullback.CatCommSqOver.transformObjId S.X S.F S.G).hom.app S.D; let g := (CategoricalPullback.CatCommSqOver.precomposeObjId (X := S.X) (F := S.F) (G := S.G)).hom.app S.D; f.fst.app S.x = 𝟙 _ ∧ f.snd.app S.x = 𝟙 _ ∧ g.fst.app S.x = 𝟙 _ ∧ g.snd.app S.x = 𝟙 _
end CospanIdentityComponents
section CospanSquareIsomorphisms
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCsSqIsQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Cat.{0,0}
  B : Cat.{0,0}
  F : A ⥤ C
  G : B ⥤ C
  X : Cat.{0,0}
  D : CategoricalPullback.CatCommSqOver F G X
  E : CategoricalPullback.CatCommSqOver F G X
  l : D.fst ≅ E.fst
  r : D.snd ≅ E.snd
  w : Functor.whiskerRight l.hom F ≫ E.iso.hom = D.iso.hom ≫ Functor.whiskerRight r.hom G
abbrev JFCsSqIsQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCsSqIsQData C
open Classical in
noncomputable abbrev JFCsSqIsQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCsSqIsQInputOf C) : Prop := let e := CategoricalPullback.CatCommSqOver.mkIso (S := S.D) (S' := S.E) S.l S.r S.w; e.hom.fst = S.l.hom ∧ e.hom.snd = S.r.hom
end CospanSquareIsomorphisms
section CospanTransformIsomorphisms
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCsTfIsQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Cat.{0,0}
  B : Cat.{0,0}
  F : A ⥤ C
  G : B ⥤ C
  A' : Cat.{0,0}
  B' : Cat.{0,0}
  D : Cat.{0,0}
  F' : A' ⥤ D
  G' : B' ⥤ D
  P : CatCospanTransform F G F' G'
  Q : CatCospanTransform F G F' G'
  l : P.left ≅ Q.left
  r : P.right ≅ Q.right
  b : P.base ≅ Q.base
  u : P.squareLeft.iso.hom ≫ Functor.whiskerRight l.hom F' = Functor.whiskerLeft F b.hom ≫ Q.squareLeft.iso.hom
  v : P.squareRight.iso.hom ≫ Functor.whiskerRight r.hom G' = Functor.whiskerLeft G b.hom ≫ Q.squareRight.iso.hom
abbrev JFCsTfIsQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCsTfIsQData C
open Classical in
noncomputable abbrev JFCsTfIsQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCsTfIsQInputOf C) : Prop := let e := CatCospanTransform.mkIso (ψ := S.P) (ψ' := S.Q) S.l S.r S.b S.u S.v; e.hom.left = S.l.hom ∧ e.hom.right = S.r.hom ∧ e.hom.base = S.b.hom
end CospanTransformIsomorphisms
section ProjectedStructuredDiagrams
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPjStDiQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Cat.{0,0}
  D : Cat.{0,0}
  G : A ⥤ C
  X : D
  F : C ⥤ D
  u : (a : A) → X ⟶ F.obj (G.obj a)
  h : ∀ {a b : A} (f : a ⟶ b), u a ≫ F.map (G.map f) = u b
abbrev JFPjStDiQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFPjStDiQData C
open Classical in
noncomputable abbrev JFPjStDiQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPjStDiQInputOf C) : Prop := S.G.toStructuredArrow S.X S.F S.u S.h ⋙ StructuredArrow.proj _ _ = S.G
end ProjectedStructuredDiagrams
section ProjectedCostructuredDiagrams
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPjCoDiQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Cat.{0,0}
  D : Cat.{0,0}
  G : A ⥤ C
  X : D
  F : C ⥤ D
  u : (a : A) → F.obj (G.obj a) ⟶ X
  h : ∀ {a b : A} (f : a ⟶ b), F.map (G.map f) ≫ u b = u a
abbrev JFPjCoDiQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFPjCoDiQData C
open Classical in
noncomputable abbrev JFPjCoDiQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPjCoDiQInputOf C) : Prop := S.G.toCostructuredArrow S.F S.X S.u S.h ⋙ CostructuredArrow.proj _ _ = S.G
end ProjectedCostructuredDiagrams
section ReducedStructuredArrows
open CategoryTheory CategoryTheory.Limits Opposite
structure JFRdStArQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Cat.{0,0}
  B : Cat.{0,0}
  F : A ⥤ B
  G : B ⥤ C
  X : C
  f : StructuredArrow X G
  g : StructuredArrow f (StructuredArrow.pre X F G)
abbrev JFRdStArQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFRdStArQData C
open Classical in
noncomputable abbrev JFRdStArQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFRdStArQInputOf C) : Prop := ((StructuredArrow.preEquivalenceFunctor S.F S.f).obj S.g).hom = S.g.hom.right
end ReducedStructuredArrows
section ReducedCostructuredArrows
open CategoryTheory CategoryTheory.Limits Opposite
structure JFRdCoArQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Cat.{0,0}
  B : Cat.{0,0}
  F : A ⥤ B
  G : B ⥤ C
  X : C
  f : CostructuredArrow G X
  g : CostructuredArrow (CostructuredArrow.pre F G X) f
abbrev JFRdCoArQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFRdCoArQData C
open Classical in
noncomputable abbrev JFRdCoArQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFRdCoArQInputOf C) : Prop := ((CostructuredArrow.preEquivalence.functor S.F S.f).obj S.g).hom = S.g.hom.left
end ReducedCostructuredArrows
section SliceDiagramComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSlDiCpQData (C : Type) [Leanify.Types.SmallCategory C] where
  J : Cat.{0,0}
  X : C
  K : J ⥤ Over X
  i : J
abbrev JFSlDiCpQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSlDiCpQData C
open Classical in
noncomputable abbrev JFSlDiCpQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSlDiCpQInputOf C) : (S.K.obj S.i).left ⟶ S.X := (WithTerminal.commaFromOver.obj S.K).hom.app S.i
open Classical in
noncomputable abbrev JFSlDiCpQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSlDiCpQInputOf C) : (S.K.obj S.i).left ⟶ S.X := (S.K.obj S.i).hom
end SliceDiagramComponents
section CosliceDiagramComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCsDiCpQData (C : Type) [Leanify.Types.SmallCategory C] where
  J : Cat.{0,0}
  X : C
  K : J ⥤ Under X
  i : J
abbrev JFCsDiCpQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCsDiCpQData C
open Classical in
noncomputable abbrev JFCsDiCpQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCsDiCpQInputOf C) : S.X ⟶ (S.K.obj S.i).right := (WithInitial.commaFromUnder.obj S.K).hom.app S.i
open Classical in
noncomputable abbrev JFCsDiCpQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCsDiCpQInputOf C) : S.X ⟶ (S.K.obj S.i).right := (S.K.obj S.i).hom
end CosliceDiagramComponents
section SlicePresheafComparison
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSlPrCpQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Cᵒᵖ ⥤ Type
  P : Over A
abbrev JFSlPrCpQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSlPrCpQData C
open Classical in
noncomputable abbrev JFSlPrCpQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSlPrCpQInputOf C) : Prop := (overEquivPresheafCostructuredArrow S.A).functor.obj S.P = (OverPresheafAux.restrictedYoneda S.A).obj S.P
end SlicePresheafComparison
section SummedFunctorInterchange
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSmFnItQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : CategoryTheory.SmallCategory D]
  E : Type
  [e : CategoryTheory.SmallCategory E]
  B : Type
  [b : CategoryTheory.SmallCategory B]
  F : C ⥤ D
  G : E ⥤ B
  X : C ⊕ E
abbrev JFSmFnItQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSmFnItQData C
open Classical in
noncomputable abbrev JFSmFnItQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSmFnItQInputOf C) : Prop := letI := S.d; letI := S.e; letI := S.b; (Sum.Swap.equivalence S.D S.B).functor.obj ((S.F.sum S.G).obj S.X) = (S.G.sum S.F).obj ((Sum.Swap.equivalence C S.E).functor.obj S.X)
end SummedFunctorInterchange
section OppositeShiftedDegreeRecovery
open CategoryTheory CategoryTheory.Limits Opposite
structure JFOpShDeRcQData (C : Type) [Leanify.Types.SmallCategory C] where
  [s : HasShift C ℤ]
  X : C
  Y : C
  n : ℤ
  f : ShiftedHom X Y n
abbrev JFOpShDeRcQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFOpShDeRcQData C
open Classical in
noncomputable abbrev JFOpShDeRcQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFOpShDeRcQInputOf C) : Prop := letI := S.s; let e := ShiftedHom.opEquiv (X := S.X) (Y := S.Y) S.n; e.symm (e S.f) = S.f
end OppositeShiftedDegreeRecovery
section IdentityProfunctorEvaluation
open CategoryTheory CategoryTheory.Limits Opposite
structure JFIdPrEvQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  Y : C
  Z : C
  f : X ⟶ Y
  g : Y ⟶ Z
abbrev JFIdPrEvQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFIdPrEvQData C
open Classical in
noncomputable abbrev JFIdPrEvQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFIdPrEvQInputOf C) : Prop := ((Profunctor.id (C := C)).map S.g).app (op S.X) S.f = S.f ≫ S.g
end IdentityProfunctorEvaluation
section GeneratedSieveSectionExtension
open CategoryTheory CategoryTheory.Limits Opposite
structure JFGeSvSeQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  R : Presieve X
  F : Cᵒᵖ ⥤ Type
  x : Presieve.FamilyOfElements F R
  h : x.Compatible
abbrev JFGeSvSeQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFGeSvSeQData C
open Classical in
noncomputable abbrev JFGeSvSeQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFGeSvSeQInputOf C) : Prop := S.x.sieveExtend.restrict (Sieve.le_generate S.R) = S.x
end GeneratedSieveSectionExtension
section StrongHypercoverSeparation
open CategoryTheory CategoryTheory.Limits Opposite
structure JFStHySpQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  E : PreOneHypercover.{0} X
  F : Cᵒᵖ ⥤ Type
abbrev JFStHySpQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFStHySpQData C
open Classical in
noncomputable abbrev JFStHySpQInputLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFStHySpQInputOf C) : Prop := S.E.IsStronglySheafFor S.F
open Classical in
noncomputable abbrev JFStHySpQResultOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFStHySpQInputOf C) : Prop := S.E.IsStronglySeparatedFor S.F
end StrongHypercoverSeparation
section PreservedHypercoverLevels
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPrHyLvQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  J : GrothendieckTopology C
  E : J.OneHypercover.{0} X
  D : Type
  [d : CategoryTheory.SmallCategory D]
  K : GrothendieckTopology D
  F : C ⥤ D
abbrev JFPrHyLvQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFPrHyLvQData C
open Classical in
noncomputable abbrev JFPrHyLvQInputLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPrHyLvQInputOf C) : Prop := letI := S.d; S.E.IsPreservedBy S.F S.K
open Classical in
noncomputable abbrev JFPrHyLvQResultOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPrHyLvQInputOf C) : Prop := letI := S.d; (S.E.toPreOneHypercover.map S.F).sieve₀ ∈ S.K (S.F.obj S.X)
end PreservedHypercoverLevels
section RefinedOverlapSieves
open CategoryTheory CategoryTheory.Limits Opposite
structure JFRfOvSvQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  E : PreZeroHypercover.{0} X
  [h : E.HasPullbacks]
  F : ∀ i j, PreZeroHypercover.{0} (pullback (E.f i) (E.f j))
  i : E.I₀
  j : E.I₀
abbrev JFRfOvSvQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFRfOvSvQData C
open Classical in
noncomputable abbrev JFRfOvSvQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFRfOvSvQInputOf C) : Prop := letI := S.h; letI : HasPullback ((S.E.refineOneHypercover S.F).f S.i) ((S.E.refineOneHypercover S.F).f S.j) := S.h S.i S.j; (S.E.refineOneHypercover S.F).sieve₁' S.i S.j = (S.F S.i S.j).sieve₀
end RefinedOverlapSieves
section LiftedCategoryElementProjections
open CategoryTheory CategoryTheory.Limits Opposite
structure JFLfElPrQData (C : Type) [Leanify.Types.SmallCategory C] where
  I : Type
  [i : CategoryTheory.SmallCategory I]
  A : C ⥤ Type
  [h : HasLimitsOfShape I C]
  [p : PreservesLimitsOfShape I A]
  F : I ⥤ A.Elements
  j : I
abbrev JFLfElPrQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFLfElPrQData C
open Classical in
noncomputable abbrev JFLfElPrQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLfElPrQInputOf C) : Prop := letI := S.i; letI := S.h; letI := S.p; let c := Functor.Elements.CreatesLimitsAux.liftedCone S.F; S.A.map (c.π.app S.j).1 (Functor.Elements.CreatesLimitsAux.liftedConeElement S.F) = (S.F.obj S.j).val
end LiftedCategoryElementProjections
section CatLimitArrowProjections
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCtLmArPrQData (C : Type) [Leanify.Types.SmallCategory C] where
  F : C ⥤ Cat.{0,0}
  X : Cat.HasLimits.limitConeX F
  Y : Cat.HasLimits.limitConeX F
  f : X ⟶ Y
  i : C
abbrev JFCtLmArPrQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCtLmArPrQData C
open Classical in
noncomputable abbrev JFCtLmArPrQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCtLmArPrQInputOf C) : Prop := ((Cat.HasLimits.limitCone S.F).π.app S.i).toFunctor.map S.f = limit.π (Cat.HasLimits.homDiagram (F := S.F) S.X S.Y) S.i S.f
end CatLimitArrowProjections
section CatTwoIsomorphismValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCtTwIsVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Cat.{0,0}
  F : D ⟶ Cat.of C
  G : D ⟶ Cat.of C
  e : F ≅ G
  X : D
abbrev JFCtTwIsVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCtTwIsVlQData C
open Classical in
noncomputable abbrev JFCtTwIsVlQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCtTwIsVlQInputOf C) : S.F.toFunctor.obj S.X ⟶ S.G.toFunctor.obj S.X := (Cat.Hom.toNatIso S.e).hom.app S.X
open Classical in
noncomputable abbrev JFCtTwIsVlQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCtTwIsVlQInputOf C) : S.F.toFunctor.obj S.X ⟶ S.G.toFunctor.obj S.X := S.e.hom.toNatTrans.app S.X
end CatTwoIsomorphismValues
section GradingChangeComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFGrChCpQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Type
  B : Type
  f : A → B
  g : A → B
  h : f = g
  X : GradedObject B C
  i : A
abbrev JFGrChCpQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFGrChCpQData C
open Classical in
noncomputable abbrev JFGrChCpQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFGrChCpQInputOf C) : S.X (S.f S.i) ⟶ S.X (S.g S.i) := (GradedObject.comapEq C S.h).hom.app S.X S.i
open Classical in
noncomputable abbrev JFGrChCpQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFGrChCpQInputOf C) : S.X (S.f S.i) ⟶ S.X (S.g S.i) := eqToHom (congrArg (fun k => S.X (k S.i)) S.h)
end GradingChangeComponents
section MonoOverTransportComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFMoOvTsQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  Y : C
  e : X ≅ Y
  m : MonoOver X
abbrev JFMoOvTsQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFMoOvTsQData C
open Classical in
noncomputable abbrev JFMoOvTsQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFMoOvTsQInputOf C) : S.m.obj.left ⟶ S.Y := ((MonoOver.mapIso S.e).functor.obj S.m).arrow
open Classical in
noncomputable abbrev JFMoOvTsQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFMoOvTsQInputOf C) : S.m.obj.left ⟶ S.Y := S.m.arrow ≫ S.e.hom
end MonoOverTransportComponents
section SingleObjectEquivalenceValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSiObEqVQData (C : Type) [Monoid C] where
  N : Type
  [h : Monoid N]
  e : C ≃* N
  x : C
abbrev JFSiObEqVQInputOf (C : Type) [Monoid C] := JFSiObEqVQData C
open Classical in
noncomputable abbrev JFSiObEqVQLawOf {C : Type} [Monoid C] (S : JFSiObEqVQInputOf C) : Prop := letI := S.h; S.e.toSingleObjEquiv.functor.map (SingleObj.toEnd C S.x) = SingleObj.toEnd S.N (S.e S.x)
end SingleObjectEquivalenceValues
section PathCompositionRelation
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPaCoReQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : Paths C
  Y : Paths C
  p : X ⟶ Y
  q : X ⟶ Y
abbrev JFPaCoReQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFPaCoReQData C
open Classical in
noncomputable abbrev JFPaCoReQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPaCoReQInputOf C) : Prop := pathsHomRel C S.p S.q ↔ (pathComposition C).map S.p = (pathComposition C).map S.q
end PathCompositionRelation
section ComposedOplaxComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCoOpCpQData (C : Type) [Leanify.Types.SmallBicategory C] where
  D : Type
  [h : Bicategory.{0,0} D]
  F : OplaxFunctor C D
  G : OplaxFunctor C D
  H : OplaxFunctor C D
  a : Oplax.OplaxTrans F G
  b : Oplax.OplaxTrans G H
  X : C
abbrev JFCoOpCpQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFCoOpCpQData C
open Classical in
noncomputable abbrev JFCoOpCpQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFCoOpCpQInputOf C) : Prop := letI := S.h; (Oplax.OplaxTrans.vcomp S.a S.b).app S.X = S.a.app S.X ≫ S.b.app S.X
end ComposedOplaxComponents
section RestrictedArrowForgetfulComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFReArFgQData (C : Type) [Leanify.Types.SmallCategory C] where
  P : MorphismProperty C
  Q : MorphismProperty C
  W : MorphismProperty C
  [h : Q.IsMultiplicative]
  [k : W.IsMultiplicative]
  A : P.Arrow Q W
  B : P.Arrow Q W
  f : A ⟶ B
abbrev JFReArFgQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFReArFgQData C
open Classical in
noncomputable abbrev JFReArFgQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFReArFgQInputOf C) : Prop := letI := S.h; letI := S.k; let g := (MorphismProperty.Arrow.forget S.P S.Q S.W).map S.f; g.left = S.f.left ∧ g.right = S.f.right
end RestrictedArrowForgetfulComponents
section RestrictedCostructuredSlices
open CategoryTheory CategoryTheory.Limits Opposite
structure JFRsCtSlQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [h : CategoryTheory.SmallCategory D]
  P : MorphismProperty C
  X : C
  F : D ⥤ C
  A : P.CostructuredArrow ⊤ F X
abbrev JFRsCtSlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFRsCtSlQData C
open Classical in
noncomputable abbrev JFRsCtSlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFRsCtSlQInputOf C) : Prop := letI := S.h; ((MorphismProperty.CostructuredArrow.toOver S.P S.F S.X).obj S.A).hom = S.A.hom
end RestrictedCostructuredSlices
section BundledLaxMonoidalValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFBuLxMoVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  [m : MonoidalCategory C]
  D : Type
  [h : CategoryTheory.SmallCategory D]
  [n : MonoidalCategory D]
  F : C ⥤ D
  [p : F.LaxMonoidal]
  X : C
  Y : C
  f : X ⟶ Y
abbrev JFBuLxMoVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFBuLxMoVlQData C
open Classical in
noncomputable abbrev JFBuLxMoVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFBuLxMoVlQInputOf C) : Prop := letI := S.m; letI := S.h; letI := S.n; letI := S.p; (LaxMonoidalFunctor.of S.F).toFunctor.map S.f = S.F.map S.f
end BundledLaxMonoidalValues
section AlgebraCoequalizerLegs
open CategoryTheory CategoryTheory.Limits Opposite
structure JFAlCoLgQData (C : Type) [Leanify.Types.SmallCategory C] where
  T : CategoryTheory.Monad C
  X : T.Algebra
abbrev JFAlCoLgQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFAlCoLgQData C
open Classical in
noncomputable abbrev JFAlCoLgQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFAlCoLgQInputOf C) : Prop := Monad.FreeCoequalizer.topMap S.X ≫ (CategoryTheory.Monad.adj S.T).counit.app S.X = Monad.FreeCoequalizer.bottomMap S.X ≫ (CategoryTheory.Monad.adj S.T).counit.app S.X
end AlgebraCoequalizerLegs
section InjectiveDegreeZeroComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFInDrZrQData (C : Type) [Leanify.Types.SmallCategory C] where
  [a : Abelian C]
  D : Type
  [h : CategoryTheory.SmallCategory D]
  [b : Abelian D]
  F : C ⥤ D
  [p : F.Additive]
  X : C
  P : InjectiveResolution X
abbrev JFInDrZrQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFInDrZrQData C
open Classical in
noncomputable abbrev JFInDrZrQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFInDrZrQInputOf C) : Prop := letI := S.a; letI := S.h; letI := S.b; letI := S.p; S.P.toRightDerivedZero' S.F ≫ HomologicalComplex.iCycles _ _ = S.F.map (S.P.ι.f 0)
end InjectiveDegreeZeroComponents
section ProjectiveDegreeZeroComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPrDrZrQData (C : Type) [Leanify.Types.SmallCategory C] where
  [a : Abelian C]
  D : Type
  [h : CategoryTheory.SmallCategory D]
  [b : Abelian D]
  F : C ⥤ D
  [p : F.Additive]
  X : C
  P : ProjectiveResolution X
abbrev JFPrDrZrQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFPrDrZrQData C
open Classical in
noncomputable abbrev JFPrDrZrQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPrDrZrQInputOf C) : Prop := letI := S.a; letI := S.h; letI := S.b; letI := S.p; HomologicalComplex.pOpcycles _ _ ≫ S.P.fromLeftDerivedZero' S.F = S.F.map (S.P.π.f 0)
end ProjectiveDegreeZeroComponents
section InjectiveExtendedAugmentation
open CategoryTheory CategoryTheory.Limits Opposite
open Classical in
noncomputable abbrev JFInjExQzQuasiIsoOf {C : Type} [Leanify.Types.SmallCategory C] [Abelian C] (S : JFHInjectiveResolutionOf C) : Prop := QuasiIso S.2.ι'
end InjectiveExtendedAugmentation
section ProjectiveExtendedAugmentation
open CategoryTheory CategoryTheory.Limits Opposite
open Classical in
noncomputable abbrev JFProExQzQuasiIsoOf {C : Type} [Leanify.Types.SmallCategory C] [Abelian C] (S : JFHProjectiveResolutionOf C) : Prop := QuasiIso S.2.π'
end ProjectiveExtendedAugmentation
section CoverArrowPrecomposition
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCvArPcQData (C : Type) [Leanify.Types.SmallCategory C] where
  J : GrothendieckTopology C
  X : C
  V : J.Cover X
  I : V.Arrow
  Z : C
  g : Z ⟶ I.Y
abbrev JFCvArPcQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCvArPcQData C
open Classical in
noncomputable abbrev JFCvArPcQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCvArPcQInputOf C) : S.Z ⟶ S.X := (S.I.precomp S.g).f
open Classical in
noncomputable abbrev JFCvArPcQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCvArPcQInputOf C) : S.Z ⟶ S.X := S.g ≫ S.I.f
end CoverArrowPrecomposition
section MayerVietorisBiproducts
open CategoryTheory CategoryTheory.Limits Opposite
structure JFMaViBpQData (C : Type) [Leanify.Types.SmallCategory C] where
  J : GrothendieckTopology C
  T : J.MayerVietorisSquare
  F : Sheaf J AddCommGrpCat.{0}
  n : ℕ
abbrev JFMaViBpQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFMaViBpQData C
open Classical in
noncomputable abbrev JFMaViBpQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFMaViBpQInputOf C) : Prop := S.T.toBiprod S.F S.n ≫ S.T.fromBiprod S.F S.n = 0
end MayerVietorisBiproducts
section SheafPullbackTriangles
open CategoryTheory CategoryTheory.Limits Opposite
structure JFShPbTrQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : CategoryTheory.SmallCategory D]
  A : Type
  [a : CategoryTheory.SmallCategory A]
  J : GrothendieckTopology C
  K : GrothendieckTopology D
  G : C ⥤ D
  [c : G.IsContinuous J K]
  [r : (G.sheafPushforwardContinuous A J K).IsRightAdjoint]
  X : Sheaf J A
abbrev JFShPbTrQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFShPbTrQData C
open Classical in
noncomputable abbrev JFShPbTrQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFShPbTrQInputOf C) : Prop := letI := S.d; letI := S.a; letI := S.c; letI := S.r; let F := S.G.sheafPullback S.A S.J S.K; let e := S.G.sheafAdjunctionContinuous S.A S.J S.K; F.map (e.unit.app S.X) ≫ e.counit.app (F.obj S.X) = 𝟙 _
end SheafPullbackTriangles
section SheafPushforwardTriangles
open CategoryTheory CategoryTheory.Limits Opposite
structure JFShPfTrQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : CategoryTheory.SmallCategory D]
  A : Type
  [a : CategoryTheory.SmallCategory A]
  J : GrothendieckTopology C
  K : GrothendieckTopology D
  G : C ⥤ D
  [c : G.IsContinuous J K]
  [r : G.IsCocontinuous J K]
  [p : ∀ F : Cᵒᵖ ⥤ A, G.op.HasPointwiseRightKanExtension F]
  X : Sheaf K A
abbrev JFShPfTrQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFShPfTrQData C
open Classical in
noncomputable abbrev JFShPfTrQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFShPfTrQInputOf C) : Prop := letI := S.d; letI := S.a; letI := S.c; letI := S.r; letI := S.p; let F := S.G.sheafPushforwardContinuous S.A S.J S.K; let e := S.G.sheafAdjunctionCocontinuous S.A S.J S.K; F.map (e.unit.app S.X) ≫ e.counit.app (F.obj S.X) = 𝟙 _
end SheafPushforwardTriangles
section SheafConnectingAdditivity
open CategoryTheory CategoryTheory.Limits Opposite
structure JFShCnAdQData (C : Type) [Leanify.Types.SmallCategory C] where
  J : GrothendieckTopology C
  [a : HasSheafify J AddCommGrpCat.{0}]
  [b : CategoryTheory.HasExt.{0} (Sheaf J AddCommGrpCat.{0})]
  T : ShortComplex (Sheaf J AddCommGrpCat.{0})
  h : T.ShortExact
  n : ℕ
  x : Sheaf.H T.X₃ n
  y : Sheaf.H T.X₃ n
abbrev JFShCnAdQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFShCnAdQData C
open Classical in
noncomputable abbrev JFShCnAdQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFShCnAdQInputOf C) : Prop := letI := S.a; letI := S.b; let δ := Sheaf.H.δ S.h S.n (S.n + 1) rfl; δ (S.x + S.y) = δ S.x + δ S.y
end SheafConnectingAdditivity
section OverSheafIdentityTransport
open CategoryTheory CategoryTheory.Limits Opposite
structure JFOvShIdTrQData (C : Type) [Leanify.Types.SmallCategory C] where
  J : GrothendieckTopology C
  X : C
  A : Type
  [h : CategoryTheory.SmallCategory A]
  F : Sheaf J A
abbrev JFOvShIdTrQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFOvShIdTrQData C
open Classical in
noncomputable abbrev JFOvShIdTrQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFOvShIdTrQInputOf C) : Prop := letI := S.h; let F := (S.J.overPullback S.A S.X).obj S.F; let e := S.J.overMapPullbackId S.A S.X; e.inv.app F ≫ e.hom.app F = 𝟙 F
end OverSheafIdentityTransport
section SheafCompositionUnitSquares
open CategoryTheory CategoryTheory.Limits Opposite
structure JFShCpUnSqQData (C : Type) [Leanify.Types.SmallCategory C] where
  J : GrothendieckTopology C
  A : Type
  [a : CategoryTheory.SmallCategory A]
  B : Type
  [b : CategoryTheory.SmallCategory B]
  F : A ⥤ B
  [c : J.HasSheafCompose F]
  G : (Cᵒᵖ ⥤ A) ⥤ Sheaf J A
  H : (Cᵒᵖ ⥤ B) ⥤ Sheaf J B
  u : G ⊣ sheafToPresheaf J A
  v : H ⊣ sheafToPresheaf J B
  P : Cᵒᵖ ⥤ A
abbrev JFShCpUnSqQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFShCpUnSqQData C
open Classical in
noncomputable abbrev JFShCpUnSqQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFShCpUnSqQInputOf C) : Prop := letI := S.a; letI := S.b; letI := S.c; S.v.unit.app (S.P ⋙ S.F) ≫ (sheafToPresheaf S.J S.B).map ((sheafComposeNatTrans S.J S.F S.u S.v).app S.P) = Functor.whiskerRight (S.u.unit.app S.P) S.F
end SheafCompositionUnitSquares
section DenseSectionRestriction
open CategoryTheory CategoryTheory.Limits Opposite
structure JFDnSeRsQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : CategoryTheory.SmallCategory D]
  K : GrothendieckTopology D
  G : C ⥤ D
  [a : G.IsCoverDense K]
  [b : G.IsLocallyFull K]
  P : Dᵒᵖ ⥤ Type
  F : Sheaf K (Type)
  η : G.op ⋙ P ⟶ G.op ⋙ F.obj
  X : D
  Y : C
  f : G.obj Y ⟶ X
abbrev JFDnSeRsQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFDnSeRsQData C
open Classical in
noncomputable abbrev JFDnSeRsQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFDnSeRsQInputOf C) : Prop := letI := S.d; letI := S.a; letI := S.b; Functor.IsCoverDense.Types.appHom (G := S.G) (ℱ := S.P) (ℱ' := S.F) S.η S.X ≫ S.F.obj.map S.f.op = S.P.map S.f.op ≫ S.η.app (op S.Y)
end DenseSectionRestriction
section DenseSheafificationTriangles
open CategoryTheory CategoryTheory.Limits Opposite
structure JFDnShTrQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : CategoryTheory.SmallCategory D]
  A : Type
  [a : CategoryTheory.SmallCategory A]
  J : GrothendieckTopology C
  K : GrothendieckTopology D
  G : C ⥤ D
  [b : G.IsDenseSubsite J K]
  [h : HasWeakSheafify J A]
  [e : (G.sheafPushforwardContinuous A J K).IsEquivalence]
  P : Dᵒᵖ ⥤ A
abbrev JFDnShTrQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFDnShTrQData C
open Classical in
noncomputable abbrev JFDnShTrQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFDnShTrQInputOf C) : Prop := letI := S.d; letI := S.a; letI := S.b; letI := S.h; letI := S.e; let e := Functor.IsDenseSubsite.sheafifyOfIsEquivalenceCompIso S.J S.K S.G S.A; e.hom.app S.P ≫ e.inv.app S.P = 𝟙 ((S.G.sheafPushforwardContinuous S.A S.J S.K).obj ((Functor.IsDenseSubsite.sheafifyOfIsEquivalence S.J S.K S.G S.A).obj S.P))
end DenseSheafificationTriangles
section DenseOverlapWitnesses
open CategoryTheory CategoryTheory.Limits Opposite
structure JFDnOvWtQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : CategoryTheory.SmallCategory D]
  F : C ⥤ D
  X : D
  T : Functor.PreOneHypercoverDenseData.{0} F X
  i : T.I₀
  k : T.I₀
  j : T.I₁ i k
  W : C
  g : W ⟶ T.Y j
abbrev JFDnOvWtQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFDnOvWtQData C
open Classical in
noncomputable abbrev JFDnOvWtQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFDnOvWtQInputOf C) : Prop := letI := S.d; S.T.sieve₁₀ (S.T.p₁ S.j) (S.T.p₂ S.j) S.g
end DenseOverlapWitnesses
section LocalizedRelationPairs
open CategoryTheory CategoryTheory.Limits Opposite
structure JFLcRlPaQData (C : Type) [Leanify.Types.SmallCategory C] where
  W : MorphismProperty C
  R : HomRel C
  X : C
  Y : C
  f : X ⟶ Y
  g : X ⟶ Y
  h : R f g
abbrev JFLcRlPaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFLcRlPaQData C
open Classical in
noncomputable abbrev JFLcRlPaQInputLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLcRlPaQInputOf C) : Prop := S.R.FactorsThroughLocalization S.W
open Classical in
noncomputable abbrev JFLcRlPaQResultOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLcRlPaQInputOf C) : Prop := AreEqualizedByLocalization S.W S.f S.g
end LocalizedRelationPairs
section GrothendieckUniverseChanges
open CategoryTheory CategoryTheory.Limits Opposite
structure JFGrUnChQData (C : Type) [Leanify.Types.SmallCategory C] where
  F : C ⥤ Cat.{0,0}
  X : Grothendieck F
abbrev JFGrUnChQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFGrUnChQData C
open Classical in
noncomputable abbrev JFGrUnChQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFGrUnChQInputOf C) : Prop := (Grothendieck.compAsSmallFunctorEquivalenceFunctor.{0} S.F).obj ((Grothendieck.compAsSmallFunctorEquivalenceInverse.{0} S.F).obj S.X) = S.X
end GrothendieckUniverseChanges
section CostructuredPrecompositionLegs
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCoPrLgQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [h : CategoryTheory.SmallCategory D]
  F : C ⥤ D
  X : C
  Y : C
  Z : D
  f : F.obj Y ⟶ Z
  g : X ⟶ Y
abbrev JFCoPrLgQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCoPrLgQData C
open Classical in
noncomputable abbrev JFCoPrLgQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCoPrLgQInputOf C) : S.X ⟶ S.Y := letI := S.h; (CostructuredArrow.mkPrecomp (S := S.F) S.f S.g).left
open Classical in
noncomputable abbrev JFCoPrLgQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCoPrLgQInputOf C) : S.X ⟶ S.Y := letI := S.h; (CostructuredArrow.homMk' (CostructuredArrow.mk (S := S.F) S.f) S.g).left
end CostructuredPrecompositionLegs
section ConeArrowMorphisms
open CategoryTheory CategoryTheory.Limits Opposite
structure JFConArMrQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [h : CategoryTheory.SmallCategory D]
  F : D ⥤ C
  X : CostructuredArrow (Functor.const D) F
  Y : CostructuredArrow (Functor.const D) F
  f : X ⟶ Y
abbrev JFConArMrQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFConArMrQData C
open Classical in
noncomputable abbrev JFConArMrQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFConArMrQInputOf C) : (letI := S.h; S.X.left) ⟶ (letI := S.h; S.Y.left) := letI := S.h; ((Limits.Cone.fromCostructuredArrow S.F).map S.f).hom
open Classical in
noncomputable abbrev JFConArMrQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFConArMrQInputOf C) : (letI := S.h; S.X.left) ⟶ (letI := S.h; S.Y.left) := letI := S.h; S.f.left
end ConeArrowMorphisms
section CoconeArrowMorphisms
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCocArMrQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [h : CategoryTheory.SmallCategory D]
  F : D ⥤ C
  X : StructuredArrow F (Functor.const D)
  Y : StructuredArrow F (Functor.const D)
  f : X ⟶ Y
abbrev JFCocArMrQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCocArMrQData C
open Classical in
noncomputable abbrev JFCocArMrQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCocArMrQInputOf C) : (letI := S.h; S.X.right) ⟶ (letI := S.h; S.Y.right) := letI := S.h; ((Limits.Cocone.fromStructuredArrow S.F).map S.f).hom
open Classical in
noncomputable abbrev JFCocArMrQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCocArMrQInputOf C) : (letI := S.h; S.X.right) ⟶ (letI := S.h; S.Y.right) := letI := S.h; S.f.right
end CoconeArrowMorphisms
section MultiforkLegReconstruction
open CategoryTheory CategoryTheory.Limits Opposite
structure JFMuFoLeRcQData (C : Type) [Leanify.Types.SmallCategory C] where
  J : MulticospanShape.{0,0}
  I : MulticospanIndex J C
  c : Fan I.left
  d : Fan I.right
  hc : IsLimit c
  hd : IsLimit d
  K : Multifork I
  i : J.L
abbrev JFMuFoLeRcQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFMuFoLeRcQData C
open Classical in
noncomputable abbrev JFMuFoLeRcQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFMuFoLeRcQInputOf C) : S.K.pt ⟶ S.I.left S.i := (Multifork.ofPiFork (Multifork.toPiFork S.hc S.hd S.K)).ι S.i
open Classical in
noncomputable abbrev JFMuFoLeRcQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFMuFoLeRcQInputOf C) : S.K.pt ⟶ S.I.left S.i := S.K.ι S.i
end MultiforkLegReconstruction
section MulticoforkLegReconstruction
open CategoryTheory CategoryTheory.Limits Opposite
structure JFMuCoLeRcQData (C : Type) [Leanify.Types.SmallCategory C] where
  J : MultispanShape.{0,0}
  I : MultispanIndex J C
  c : Cofan I.left
  d : Cofan I.right
  hc : IsColimit c
  hd : IsColimit d
  K : Multicofork I
  i : J.R
abbrev JFMuCoLeRcQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFMuCoLeRcQData C
open Classical in
noncomputable abbrev JFMuCoLeRcQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFMuCoLeRcQInputOf C) : S.I.right S.i ⟶ S.K.pt := (Multicofork.ofSigmaCofork (Multicofork.toSigmaCofork S.hc S.hd S.K)).π S.i
open Classical in
noncomputable abbrev JFMuCoLeRcQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFMuCoLeRcQInputOf C) : S.I.right S.i ⟶ S.K.pt := S.K.π S.i
end MulticoforkLegReconstruction
section IteratedCostructuredEquivalences
open CategoryTheory CategoryTheory.Limits Opposite
structure JFItCoEqQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [h : CategoryTheory.SmallCategory D]
  F : C ⥤ D
  Y : D
  X : C
  A : CostructuredArrow (CostructuredArrow.proj F Y) X
abbrev JFItCoEqQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFItCoEqQData C
open Classical in
noncomputable abbrev JFItCoEqQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFItCoEqQInputOf C) : Prop := letI := S.h; (CostructuredArrow.ofCostructuredArrowProjEquivalence.inverse S.F S.Y S.X).obj ((CostructuredArrow.ofCostructuredArrowProjEquivalence.functor S.F S.Y S.X).obj S.A) = S.A
end IteratedCostructuredEquivalences
section DiagonalCostructuredValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFDiCoVaQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C × C
  A : CostructuredArrow (Functor.diag C) X
abbrev JFDiCoVaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFDiCoVaQData C
open Classical in
noncomputable abbrev JFDiCoVaQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFDiCoVaQInputOf C) : S.A.left ⟶ S.X.2 := ((CostructuredArrow.ofDiagEquivalence.functor S.X).obj S.A).hom
open Classical in
noncomputable abbrev JFDiCoVaQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFDiCoVaQInputOf C) : S.A.left ⟶ S.X.2 := S.A.hom.2
end DiagonalCostructuredValues
section IndexedBinaryBiconeValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFIxBiBcQData (C : Type) [Leanify.Types.SmallCategory C] where
  [h : HasZeroMorphisms C]
  X : C
  Y : C
  b : Bicone (pairFunction X Y)
abbrev JFIxBiBcQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFIxBiBcQData C
open Classical in
noncomputable abbrev JFIxBiBcQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFIxBiBcQInputOf C) : (letI := S.h; S.b.pt) ⟶ S.X := letI := S.h; (Bicone.toBinaryBiconeFunctor.obj S.b).fst
open Classical in
noncomputable abbrev JFIxBiBcQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFIxBiBcQInputOf C) : (letI := S.h; S.b.pt) ⟶ S.X := letI := S.h; S.b.π WalkingPair.left
end IndexedBinaryBiconeValues
section LimitBiconePresentations
open CategoryTheory CategoryTheory.Limits Opposite
structure JFLimBiPrQData (C : Type) [Leanify.Types.SmallCategory C] where
  [p : Preadditive C]
  X : C
  Y : C
  t : Cone (pair X Y)
  h : IsLimit t
abbrev JFLimBiPrQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFLimBiPrQData C
open Classical in
noncomputable abbrev JFLimBiPrQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLimBiPrQInputOf C) : S.t.pt ⟶ S.X := letI := S.p; (BinaryBicone.ofLimitCone S.h).fst
open Classical in
noncomputable abbrev JFLimBiPrQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLimBiPrQInputOf C) : S.t.pt ⟶ S.X := S.t.π.app ⟨WalkingPair.left⟩
end LimitBiconePresentations
section ColimitBiconePresentations
open CategoryTheory CategoryTheory.Limits Opposite
structure JFColBiPrQData (C : Type) [Leanify.Types.SmallCategory C] where
  [p : Preadditive C]
  X : C
  Y : C
  t : Cocone (pair X Y)
  h : IsColimit t
abbrev JFColBiPrQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFColBiPrQData C
open Classical in
noncomputable abbrev JFColBiPrQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFColBiPrQInputOf C) : S.X ⟶ S.t.pt := letI := S.p; (BinaryBicone.ofColimitCocone S.h).inl
open Classical in
noncomputable abbrev JFColBiPrQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFColBiPrQInputOf C) : S.X ⟶ S.t.pt := S.t.ι.app ⟨WalkingPair.left⟩
end ColimitBiconePresentations
section ElementIsomorphismValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFElIsVaQData (C : Type) [Leanify.Types.SmallCategory C] where
  F : C ⥤ Type
  X : F.Elements
  Y : F.Elements
  e : X.obj ≅ Y.obj
  h : F.map e.hom X.val = Y.val
abbrev JFElIsVaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFElIsVaQData C
open Classical in
noncomputable abbrev JFElIsVaQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFElIsVaQInputOf C) : S.X.obj ⟶ S.Y.obj := (Functor.Elements.isoMk (x := S.X) (y := S.Y) S.e S.h).hom.hom
open Classical in
noncomputable abbrev JFElIsVaQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFElIsVaQInputOf C) : S.X.obj ⟶ S.Y.obj := S.e.hom
end ElementIsomorphismValues
section CoconeTypeCorrespondence
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCoTyCrQData (C : Type) [Leanify.Types.SmallCategory C] where
  F : C ⥤ Type
  T : Functor.CoconeTypes F
abbrev JFCoTyCrQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCoTyCrQData C
open Classical in
noncomputable abbrev JFCoTyCrQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCoTyCrQInputOf C) : Prop := (Functor.coconeTypesEquiv S.F).symm ((Functor.coconeTypesEquiv S.F) S.T) = S.T
end CoconeTypeCorrespondence
section TensorBimoduleActions
open CategoryTheory CategoryTheory.Limits Opposite
structure JFTeBiAcQData (C : Type) [Leanify.Types.SmallCategory C] where
  [m : MonoidalCategory C]
  [h : HasCoequalizers C]
  [l : ∀ X : C, PreservesColimitsOfSize.{0,0} (MonoidalCategory.tensorLeft X)]
  [r : ∀ X : C, PreservesColimitsOfSize.{0,0} (MonoidalCategory.tensorRight X)]
  A : Mon C
  B : Mon C
  D : Mon C
  P : Bimod A B
  Q : Bimod B D
abbrev JFTeBiAcQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFTeBiAcQData C
open Classical in
noncomputable abbrev JFTeBiAcQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFTeBiAcQInputOf C) : Prop := letI := S.m; letI := S.h; letI := S.l; letI := S.r; let T := Bimod.tensorBimod S.P S.Q; T.actLeft = Bimod.TensorBimod.actLeft S.P S.Q ∧ T.actRight = Bimod.TensorBimod.actRight S.P S.Q
end TensorBimoduleActions
section MonoidLimitProjectionValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFMoLmPrVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  [m : MonoidalCategory C]
  D : Type
  [d : CategoryTheory.SmallCategory D]
  F : D ⥤ Mon C
  c : Cone (F ⋙ Mon.forget C)
  h : IsLimit c
  i : D
abbrev JFMoLmPrVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFMoLmPrVlQData C
open Classical in
noncomputable abbrev JFMoLmPrVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFMoLmPrVlQInputOf C) : Prop := letI := S.m; letI := S.d; (Mon.forget C).map ((Mon.limitCone S.F S.c S.h).π.app S.i) = S.c.π.app S.i
end MonoidLimitProjectionValues
section MonoidComonoidCarriers
open CategoryTheory CategoryTheory.Limits Opposite
structure JFMoCoCrQData (C : Type) [Leanify.Types.SmallCategory C] where
  [m : MonoidalCategory C]
  [b : BraidedCategory C]
  M : Mon (Comon C)
abbrev JFMoCoCrQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFMoCoCrQData C
open Classical in
noncomputable abbrev JFMoCoCrQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFMoCoCrQInputOf C) : Prop := letI := S.m; letI := S.b; (Bimon.ofMonComonObjX S.M).X = S.M.X.X
end MonoidComonoidCarriers
section ComposableArrowSubstrings
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCpArSuQData (C : Type) [Leanify.Types.SmallCategory C] where
  n : ℕ
  k : ℕ
  l : ℕ
  h : k + l ≤ n
  i : ℕ
  w : i ≤ l
  R : ComposableArrows C n
abbrev JFCpArSuQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCpArSuQData C
open Classical in
noncomputable abbrev JFCpArSuQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCpArSuQInputOf C) : Prop := ((ComposableArrows.natAddLEFunctor (C := C) S.h).obj S.R).obj' S.i S.w = S.R.obj' (S.k + S.i) ((Nat.add_le_add_left S.w S.k).trans S.h)
end ComposableArrowSubstrings
section CoconstantSectionValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCoCsSeQData (C : Type) [Leanify.Types.SmallCategory C] where
  J : GrothendieckTopology C
  [h : J.IsLocalSite]
  A : Type
  [a : CategoryTheory.SmallCategory A]
  [b : HasProducts.{0} A]
  [d : HasColimitsOfSize.{0,0} A]
  [s : HasWeakSheafify J A]
  X : A
abbrev JFCoCsSeQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCoCsSeQData C
open Classical in
noncomputable abbrev JFCoCsSeQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCoCsSeQInputOf C) : Prop := letI := S.h; letI := S.a; letI := S.b; letI := S.d; letI := S.s; Nonempty ((Sheaf.Γ S.J S.A).obj ((GrothendieckTopology.IsLocalSite.coconstantSheaf.{0} S.J S.A).obj S.X) ≅ S.X)
end CoconstantSectionValues
section ImageComparisonProjection
open CategoryTheory CategoryTheory.Limits Opposite
structure JFImCmPrQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  Y : C
  f : X ⟶ Y
  A : MonoFactorisation f
  B : MonoFactorisation f
  h : IsImage A
  k : IsImage B
abbrev JFImCmPrQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFImCmPrQData C
open Classical in
noncomputable abbrev JFImCmPrQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFImCmPrQInputOf C) : S.A.I ⟶ S.Y := (IsImage.isoExt S.h S.k).hom ≫ S.B.m
open Classical in
noncomputable abbrev JFImCmPrQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFImCmPrQInputOf C) : S.A.I ⟶ S.Y := S.A.m
end ImageComparisonProjection
section AbelianImageFactorValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFAbImFcQData (C : Type) [Leanify.Types.SmallCategory C] where
  [p : Preadditive C]
  [a : HasKernels C]
  [b : HasCokernels C]
  X : C
  Y : C
  f : X ⟶ Y
abbrev JFAbImFcQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFAbImFcQData C
open Classical in
noncomputable abbrev JFAbImFcQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFAbImFcQInputOf C) : S.X ⟶ S.Y := letI := S.p; letI := S.a; letI := S.b; let m := Abelian.OfCoimageImageComparisonIsIso.imageMonoFactorisation S.f; m.e ≫ m.m
open Classical in
noncomputable abbrev JFAbImFcQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFAbImFcQInputOf C) : S.X ⟶ S.Y := S.f
end AbelianImageFactorValues
section LaxIdentityTransformationValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFLxIdTrVQData (C : Type) [Leanify.Types.SmallBicategory C] where
  D : Type
  [h : Bicategory.{0,0} D]
  F : LaxFunctor C D
  X : C
abbrev JFLxIdTrVQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFLxIdTrVQData C
open Classical in
noncomputable abbrev JFLxIdTrVQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFLxIdTrVQInputOf C) : Prop := letI := S.h; (Lax.LaxTrans.id S.F).app S.X = 𝟙 (S.F.obj S.X)
end LaxIdentityTransformationValues
section BicategoryRepresentableValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFBiReVaQData (C : Type) [Leanify.Types.SmallBicategory C] where
  X : C
  Y : C
  Z : C
  f : X ⟶ Y
  g : Y ⟶ Z
abbrev JFBiReVaQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFBiReVaQData C
open Classical in
noncomputable abbrev JFBiReVaQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFBiReVaQInputOf C) : Prop := ((Bicategory.postcomp₂ S.g).app (op S.X)).toFunctor.obj S.f = S.f ≫ S.g
end BicategoryRepresentableValues
section IterationArrowComposites
open CategoryTheory CategoryTheory.Limits Opposite
structure JFItArCpQData (C : Type) [Leanify.Types.SmallCategory C] where
  J : Type
  [l : LinearOrder J]
  [s : SuccOrder J]
  [b : OrderBot J]
  [w : WellFoundedLT J]
  [h : HasIterationOfShape J C]
  P : SmallObject.SuccStruct C
  x : J
  y : J
  z : J
  f : x ≤ y
  g : y ≤ z
  A : P.Iteration x
  B : P.Iteration y
  D : P.Iteration z
abbrev JFItArCpQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFItArCpQData C
open Classical in
noncomputable abbrev JFItArCpQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFItArCpQInputOf C) : Prop := letI := S.l; letI := S.s; letI := S.b; letI := S.w; letI := S.h; S.A.mapObj S.B S.f le_rfl le_rfl S.f ≫ S.B.mapObj S.D S.g le_rfl le_rfl S.g = S.A.mapObj S.D (S.f.trans S.g) le_rfl le_rfl (S.f.trans S.g)
end IterationArrowComposites
section JoinWhiskeringTransformations
open CategoryTheory CategoryTheory.Limits Opposite
structure JFJoWhTfQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : CategoryTheory.SmallCategory D]
  E : Type
  [e : CategoryTheory.SmallCategory E]
  B : Type
  [b : CategoryTheory.SmallCategory B]
  F : C ⥤ D
  G : C ⥤ D
  α : F ≅ G
  H : E ⥤ B
abbrev JFJoWhTfQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFJoWhTfQData C
open Classical in
noncomputable abbrev JFJoWhTfQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFJoWhTfQInputOf C) : Prop := letI := S.d; letI := S.e; letI := S.b; (Join.mapIsoWhiskerLeft S.H S.α).hom = Join.mapWhiskerLeft S.H S.α.hom ∧ (Join.mapIsoWhiskerRight S.α S.H).hom = Join.mapWhiskerRight S.α.hom S.H
end JoinWhiskeringTransformations
section InjectionResolutionSquares
open CategoryTheory CategoryTheory.Limits Opposite
structure JFInReSqQData (C : Type) [Leanify.Types.SmallCategory C] where
  [a : Abelian C]
  X : C
  Y : C
  f : X ⟶ Y
  I : InjectiveResolution Y
  J : InjectiveResolution X
abbrev JFInReSqQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFInReSqQData C
open Classical in
noncomputable abbrev JFInReSqQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFInReSqQInputOf C) : Prop := letI := S.a; S.J.ι.f 0 ≫ (InjectiveResolution.desc S.f S.I S.J).f 0 = S.f ≫ S.I.ι.f 0
end InjectionResolutionSquares
section SingleFunctorLiftValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSiFnLfQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : CategoryTheory.SmallCategory D]
  E : Type
  [e : CategoryTheory.SmallCategory E]
  A : Type
  [a : AddMonoid A]
  [h : HasShift D A]
  [k : HasShift E A]
  F : SingleFunctors C E A
  G : D ⥤ E
  [s : G.CommShift A]
  [f : G.Full]
  [g : G.Faithful]
  Φ : A → C ⥤ D
  u : ∀ i, Φ i ⋙ G ≅ F.functor i
  i : A
abbrev JFSiFnLfQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSiFnLfQData C
open Classical in
noncomputable abbrev JFSiFnLfQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSiFnLfQInputOf C) : Prop := letI := S.d; letI := S.e; letI := S.a; letI := S.h; letI := S.k; letI := S.s; letI := S.f; letI := S.g; (SingleFunctors.lift S.F S.G S.Φ S.u).functor S.i = S.Φ S.i
end SingleFunctorLiftValues
section DescentCoalgebraValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFDsCoVaQData (C : Type) [Leanify.Types.SmallCategory C] where
  F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) (Bicategory.Adj Cat.{0,0})
  I : Type
  Y : C
  X : I → C
  f : ∀ i, X i ⟶ Y
  M : (F.obj (.mk (op Y))).obj
  i : I
abbrev JFDsCoVaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFDsCoVaQData C
open Classical in
noncomputable abbrev JFDsCoVaQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFDsCoVaQInputOf C) : Prop := ((S.F.toDescentDataAsCoalgebra S.f).obj S.M).obj S.i = (S.F.map (S.f S.i).op.toLoc).l.toFunctor.obj S.M
end DescentCoalgebraValues
section ContinuousGaloisFibers
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCtGaFiQData (C : Type) [Leanify.Types.SmallCategory C] where
  [g : GaloisCategory C]
  F : C ⥤ FintypeCat.{0}
  [h : PreGaloisCategory.FiberFunctor F]
  X : C
abbrev JFCtGaFiQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCtGaFiQData C
open Classical in
noncomputable abbrev JFCtGaFiQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCtGaFiQInputOf C) : Prop := letI := S.g; letI := S.h; ((PreGaloisCategory.functorToContAction S.F).obj S.X).obj.V = S.F.obj S.X
end ContinuousGaloisFibers
section FreeCategoryPathValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFFrCtPaQData (C : Type) [Leanify.Types.SmallQuiver C] where
  D : Type
  [h : Quiver.{1} D]
  F : Quiv.of C ⟶ Quiv.of D
  X : C
  Y : C
  p : Quiver.Path X Y
abbrev JFFrCtPaQInputOf (C : Type) [Leanify.Types.SmallQuiver C] := JFFrCtPaQData C
open Classical in
noncomputable abbrev JFFrCtPaQLawOf {C : Type} [Leanify.Types.SmallQuiver C] (S : JFFrCtPaQInputOf C) : Prop := letI := S.h; (Cat.free.map S.F).toFunctor.map (X := S.X) (Y := S.Y) S.p = (Prefunctor.ofQuivHom S.F).mapPath S.p
end FreeCategoryPathValues

section
open CategoryTheory FundamentalGroupoidFunctor
structure JBProductGroupoidOf where
  X : ℕ → TopCat.{0}
  x : ∀ i, FundamentalGroupoid (X i)
  i : ℕ
  j : ℕ
  w : X i → ℝ
noncomputable abbrev JBProductGroupoidValueOf (z : JBProductGroupoidOf) : ℝ :=
  z.w (((proj z.X z.i).obj ((piToPiTop z.X).obj z.x)).as)
noncomputable abbrev JBProductGroupoidBaseOf (z : JBProductGroupoidOf) : ℝ :=
  z.w (z.x z.i).as
noncomputable abbrev JBProductGroupoidFamilyOf (z : JBProductGroupoidOf) : Prop :=
  (piIso z.X).hom = piToPiTop z.X
noncomputable abbrev JBProductGroupoidConeOf (z : JBProductGroupoidOf) : Prop :=
  (piTopToPiCone z.X).hom = (piIso z.X).inv
noncomputable abbrev JBProductGroupoidIsomorphismOf (z : JBProductGroupoidOf) : Prop :=
  IsIso (piTopToPiCone z.X)
noncomputable abbrev JBProductGroupoidDiscreteOf (z : JBProductGroupoidOf) : Prop :=
  (coneDiscreteComp z.X).functor.obj (Functor.mapCone FundamentalGroupoid.fundamentalGroupoidFunctor (TopCat.piFan z.X)) = Limits.Fan.mk (Grpd.of (FundamentalGroupoid (∀ i, z.X i))) (proj z.X)
noncomputable abbrev JBProductGroupoidPairOf (z : JBProductGroupoidOf) : Prop :=
  (prodIso (z.X z.i) (z.X z.j)).hom = prodToProdTop (z.X z.i) (z.X z.j)
noncomputable abbrev JBProductGroupoidLeftOf (z : JBProductGroupoidOf) : Prop :=
  (projLeft (z.X z.i) (z.X z.j)).obj ((prodToProdTop (z.X z.i) (z.X z.j)).obj (z.x z.i, z.x z.j)) = z.x z.i
noncomputable abbrev JBProductGroupoidRightOf (z : JBProductGroupoidOf) : Prop :=
  (projRight (z.X z.i) (z.X z.j)).obj ((prodToProdTop (z.X z.i) (z.X z.j)).obj (z.x z.i, z.x z.j)) = z.x z.j

end
section
open CategoryTheory FundamentalGroupoid FundamentalGroupoidFunctor ContinuousMap.Homotopy
open scoped FundamentalGroupoid ContinuousMap unitInterval
structure JBHomotopySquareOf where
  X : TopCat.{0}
  Y : TopCat.{0}
  f : C(X,Y)
  g : C(X,Y)
  H : ContinuousMap.Homotopy f g
  x : X
  y : X
  p : fromTop x ⟶ fromTop y
  t : I
  w : Y → ℝ
  e : X ≃ₕ Y
noncomputable abbrev JBHomotopySquareValueOf (z : JBHomotopySquareOf) : ℝ :=
  z.w (z.H.uliftMap (ULift.up z.t,z.x))
noncomputable abbrev JBHomotopySquareBaseOf (z : JBHomotopySquareOf) : ℝ :=
  z.w (z.H (z.t,z.x))
noncomputable abbrev JBHomotopySquareNaturalOf (z : JBHomotopySquareOf) : Prop :=
  (homotopicMapsNatIso z.H).app (fromTop z.x) = ⟦z.H.evalAt z.x⟧
noncomputable abbrev JBHomotopySquareForwardOf (z : JBHomotopySquareOf) : Prop :=
  (equivOfHomotopyEquiv z.e).functor.obj (fromTop z.x) = fromTop (z.e.toFun z.x)
noncomputable abbrev JBHomotopySquareInverseOf (z : JBHomotopySquareOf) : Prop :=
  (equivOfHomotopyEquiv z.e).inverse.obj (fromTop (z.g z.y)) = fromTop (z.e.invFun (z.g z.y))
noncomputable abbrev JBHomotopySquareDiagonalOf (z : JBHomotopySquareOf) : Prop :=
  z.H.diagonalPath z.p = (πₘ (TopCat.ofHom z.H.uliftMap)).map (prodToProdTopI unitInterval.uhpath01 z.p)
noncomputable abbrev JBHomotopySquareCastOf (z : JBHomotopySquareOf) : Prop :=
  z.H.diagonalPath' z.p = hcast (z.H.apply_zero z.x).symm ≫ z.H.diagonalPath z.p ≫ hcast (z.H.apply_one z.y)
noncomputable abbrev JBHomotopySquareBottomOf (z : JBHomotopySquareOf) : Prop :=
  (πₘ (TopCat.ofHom z.f)).map z.p ≫ ⟦z.H.evalAt z.y⟧ = z.H.diagonalPath' z.p
noncomputable abbrev JBHomotopySquareTopOf (z : JBHomotopySquareOf) : Prop :=
  (⟦z.H.evalAt z.x⟧ ≫ (πₘ (TopCat.ofHom z.g)).map z.p : fromTop (z.f z.x) ⟶ fromTop (z.g z.y)) = z.H.diagonalPath' z.p

end
section
open UniformSpace
open scoped Uniformity
structure JBCauchyExtensionOf (X : Type) [UniformSpace X] where
  x : X
  y : X
  V : Set (X × X)
  hV : V ∈ 𝓤 X
  e : X ≃ᵤ X
  w : X → ℝ
  hw : UniformContinuous w
  f : X → X → X
  hf : UniformContinuous₂ f
  g : X → X → ℝ
  hg : UniformContinuous₂ g
variable {X : Type} [UniformSpace X]
noncomputable abbrev JBCauchyExtensionValueOf (z : JBCauchyExtensionOf X) : ℝ :=
  CauchyFilter.extend z.w (CauchyFilter.pureCauchy z.x)
noncomputable abbrev JBCauchyExtensionBaseOf (z : JBCauchyExtensionOf X) : ℝ :=
  z.w z.x
noncomputable abbrev JBCauchyExtensionGeneratedOf (z : JBCauchyExtensionOf X) : Prop :=
  CauchyFilter.gen z.V ∈ 𝓤 (CauchyFilter X)
noncomputable abbrev JBCauchyExtensionCanonicalOf (z : JBCauchyExtensionOf X) : Prop :=
  (Completion.cPkg (α := X)).coe z.y = (z.y : Completion X)
noncomputable abbrev JBCauchyExtensionRealOf (z : JBCauchyExtensionOf X) : Prop :=
  (AbstractCompletion.ofComplete (α := ℝ)).coe (z.w z.y) = z.w z.y
noncomputable abbrev JBCauchyExtensionRecoverOf (z : JBCauchyExtensionOf X) : Prop :=
  Completion.UniformCompletion.completeEquivSelf (α := ℝ) (z.w z.x : Completion ℝ) = z.w z.x
noncomputable abbrev JBCauchyExtensionMappedOf (z : JBCauchyExtensionOf X) : Prop :=
  Completion.mapEquiv z.e z.x = (z.e z.x : Completion X)
noncomputable abbrev JBCauchyExtensionPairOf (z : JBCauchyExtensionOf X) : Prop :=
  Completion.extension₂ z.g z.x z.y = z.g z.x z.y
noncomputable abbrev JBCauchyExtensionOperationOf (z : JBCauchyExtensionOf X) : Prop :=
  Completion.map₂ z.f z.x z.y = (z.f z.x z.y : Completion X)

end
section
open TopologicalSpace _root_.Topology
structure JBIrredOpenOf (X : Type) [TopologicalSpace X] where
  S : IrreducibleCloseds X
  T : IrreducibleCloseds X
  f : X → X
  h : IsOpenEmbedding f
variable {X : Type} [TopologicalSpace X]
noncomputable abbrev JBIrredOpenValueOf (z : JBIrredOpenOf X) : Set X :=
  (IrreducibleCloseds.map z.f z.h.continuous z.S : Set X)
noncomputable abbrev JBIrredOpenBaseOf (z : JBIrredOpenOf X) : Set X :=
  closure (z.f '' (z.S : Set X))
noncomputable abbrev JBIrredOpenCorrespondenceOf (z : JBIrredOpenOf X) : Prop :=
  (IrreducibleCloseds.orderIsoOfIsOpenEmbedding z.f z.h z.S).val = IrreducibleCloseds.map z.f z.h.continuous z.S
noncomputable abbrev JBIrredOpenReflectOf (z : JBIrredOpenOf X) : Prop :=
  let e := IrreducibleCloseds.orderIsoOfIsOpenEmbedding z.f z.h
  e z.S ≤ e z.T ↔ z.S ≤ z.T
noncomputable abbrev JBIrredOpenCoreOf (z : JBIrredOpenOf X) : Prop :=
  (Closeds.gi.choice (z.S : Set X) z.S.isClosed.closure_eq.le : Set X) = (z.S : Set X)
noncomputable abbrev JBIrredOpenFirstOf (z : JBIrredOpenOf X) : Prop :=
  IrreducibleCloseds.equivSubtype.symm (IrreducibleCloseds.equivSubtype z.S) = z.S
noncomputable abbrev JBIrredOpenSecondOf (z : JBIrredOpenOf X) : Prop :=
  IrreducibleCloseds.equivSubtype'.symm (IrreducibleCloseds.equivSubtype' z.T) = z.T
noncomputable abbrev JBIrredOpenOrderOf (z : JBIrredOpenOf X) : Prop :=
  IrreducibleCloseds.orderIsoSubtype X z.S ≤ IrreducibleCloseds.orderIsoSubtype X z.T ↔ z.S ≤ z.T
noncomputable abbrev JBIrredOpenDualOf (z : JBIrredOpenOf X) : Prop :=
  IrreducibleCloseds.orderIsoSubtype' X z.S ≤ IrreducibleCloseds.orderIsoSubtype' X z.T ↔ z.S ≤ z.T

end
section
structure JBOpConvergenceOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  x : E
  f : E →L[ℝ] E
  g : E →L[ℝ] E
  S : Set (Set E)
  T : Set (Set E)
  h : Set.MapsTo (f '' ·) S T
  e : E ≃L[ℝ] E
  d : E ≃L[ℝ] E
  he : ∀ t, t ∈ T ↔ e ⁻¹' t ∈ S
  A : ℕ → E →L[ℝ] E
  n : ℕ
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBOpConvergenceValueOf (z : JBOpConvergenceOf E) : E :=
  UniformConvergenceCLM.ofFun (σ := RingHom.id ℝ) (F := E) z.S z.f z.x
noncomputable abbrev JBOpConvergenceBaseOf (z : JBOpConvergenceOf E) : E :=
  ContinuousLinearMap.toUniformConvergenceCLM (σ := RingHom.id ℝ) (F := E) z.S z.f z.x
noncomputable abbrev JBOpConvergenceUniformPreOf (z : JBOpConvergenceOf E) : Prop :=
  ContinuousLinearMap.precompUniformConvergenceCLM (τ := RingHom.id ℝ) (ρ := RingHom.id ℝ) E z.S z.T z.f z.h z.g z.x = z.g (z.f z.x)
noncomputable abbrev JBOpConvergenceUniformPostOf (z : JBOpConvergenceOf E) : Prop :=
  ContinuousLinearMap.postcompUniformConvergenceCLM (σ := RingHom.id ℝ) (ρ := RingHom.id ℝ) z.S z.g z.f z.x = z.g (z.f z.x)
noncomputable abbrev JBOpConvergenceUniformProductOf (z : JBOpConvergenceOf E) : Prop :=
  UniformConvergenceCLM.piEquivL ℝ (fun _ : ℕ => E) z.S z.A z.x z.n = z.A z.n z.x
noncomputable abbrev JBOpConvergenceUniformCongruenceOf (z : JBOpConvergenceOf E) : Prop :=
  z.e.uniformConvergenceCLMCongr z.d z.S z.T z.he z.f z.x = z.d (z.f (z.e.symm z.x))
noncomputable abbrev JBOpConvergenceUniformSemiOf (z : JBOpConvergenceOf E) : Prop :=
  z.e.uniformConvergenceCLMCongrSL (σ₁₄ := RingHom.id ℝ) (σ₂₃ := RingHom.id ℝ) z.d z.S z.T z.he z.g z.x = z.d (z.g (z.e.symm z.x))
noncomputable abbrev JBOpConvergenceCompactPreOf (z : JBOpConvergenceOf E) : Prop :=
  ContinuousLinearMap.precompCompactConvergenceCLM (τ := RingHom.id ℝ) (ρ := RingHom.id ℝ) E z.f z.g z.x = z.g (z.f z.x)
noncomputable abbrev JBOpConvergenceCompactPostOf (z : JBOpConvergenceOf E) : Prop :=
  ContinuousLinearMap.postcompCompactConvergenceCLM (σ := RingHom.id ℝ) (ρ := RingHom.id ℝ) E z.g z.f z.x = z.g (z.f z.x)
noncomputable abbrev JBOpConvergenceCompactProductOf (z : JBOpConvergenceOf E) : Prop :=
  CompactConvergenceCLM.piEquivL ℝ E (fun _ : ℕ => E) z.A z.x z.n = z.A z.n z.x
noncomputable abbrev JBOpConvergenceCompactCongruenceOf (z : JBOpConvergenceOf E) : Prop :=
  z.e.compactConvergenceCLMCongr z.d z.f z.x = z.d (z.f (z.e.symm z.x))
noncomputable abbrev JBOpConvergenceCompactSemiOf (z : JBOpConvergenceOf E) : Prop :=
  z.e.compactConvergenceCLMCongrSL (σ₁₄ := RingHom.id ℝ) (σ₂₃ := RingHom.id ℝ) z.d z.g z.x = z.d (z.g (z.e.symm z.x))

end
section
open _root_.Topology
structure JBOrderTransportOf (X : Type) [PartialOrder X] where
  x : X
  f : X → ℝ
variable {X : Type} [PartialOrder X]
noncomputable abbrev JBOrderTransportValueOf (z : JBOrderTransportOf X) : ℝ :=
  z.f (OrderDual.ofDual (WithUpper.ofUpper (WithLower.toDualHomeomorph (WithLower.toLower z.x))))
noncomputable abbrev JBOrderTransportBaseOf (z : JBOrderTransportOf X) : ℝ :=
  z.f z.x
noncomputable abbrev JBOrderTransportLowerWeightOf (z : JBOrderTransportOf X) : Prop :=
  WithLower.rec (motive := fun _ => ℝ) z.f (WithLower.toLower z.x) = z.f z.x
noncomputable abbrev JBOrderTransportLowerTwiceOf (z : JBOrderTransportOf X) : Prop :=
  IsLower.withLowerHomeomorph (α := WithLower X) (WithLower.toLower (WithLower.toLower z.x)) = WithLower.toLower z.x
noncomputable abbrev JBOrderTransportUpperWeightOf (z : JBOrderTransportOf X) : Prop :=
  WithUpper.rec (motive := fun _ => ℝ) z.f (WithUpper.toUpper z.x) = z.f z.x
noncomputable abbrev JBOrderTransportUpperTwiceOf (z : JBOrderTransportOf X) : Prop :=
  IsUpper.withUpperHomeomorph (α := WithUpper X) (WithUpper.toUpper (WithUpper.toUpper z.x)) = WithUpper.toUpper z.x
noncomputable abbrev JBOrderTransportScottWeightOf (z : JBOrderTransportOf X) : Prop :=
  WithScott.rec (β := fun _ => ℝ) z.f (WithScott.toScott z.x) = z.f z.x
noncomputable abbrev JBOrderTransportScottTwiceOf (z : JBOrderTransportOf X) : Prop :=
  IsScott.withScottHomeomorph (α := WithScott X) (WithScott.toScott (WithScott.toScott z.x)) = WithScott.toScott z.x
noncomputable abbrev JBOrderTransportLawsonWeightOf (z : JBOrderTransportOf X) : Prop :=
  WithLawson.rec (β := fun _ => ℝ) z.f (WithLawson.toLawson z.x) = z.f z.x
noncomputable abbrev JBOrderTransportLawsonTwiceOf (z : JBOrderTransportOf X) : Prop :=
  WithLawson.homeomorph (α := WithLawson X) (WithLawson.toLawson (WithLawson.toLawson z.x)) = WithLawson.toLawson z.x

end
section
open CategoryTheory CategoryTheory.Limits
structure JBTopDiagramOf (C : Type) [SmallCategory C] where
  F : C ⥤ TopCat.{0}
  i : C
  l : Cone (F ⋙ forget TopCat)
  hl : IsLimit l
  d : Cocone (F ⋙ forget TopCat)
  hd : IsColimit d
  t : Cone F
  u : Cocone F
  x : t.pt
  w : F.obj i → ℝ
variable {C : Type} [SmallCategory C]
noncomputable abbrev JBTopDiagramValueOf (z : JBTopDiagramOf C) : ℝ :=
  z.w ((TopCat.limitCone z.F).π.app z.i ((TopCat.limitConeIsLimit z.F).lift z.t z.x))
noncomputable abbrev JBTopDiagramBaseOf (z : JBTopDiagramOf C) : ℝ :=
  z.w (z.t.π.app z.i z.x)
noncomputable abbrev JBTopDiagramLimitOf (z : JBTopDiagramOf C) : Prop :=
  (TopCat.limitConeIsLimit z.F).lift z.t ≫ (TopCat.limitCone z.F).π.app z.i = z.t.π.app z.i
noncomputable abbrev JBTopDiagramForgottenOf (z : JBTopDiagramOf C) : Prop :=
  (TopCat.isLimitConeOfForget (F := z.F) z.l z.hl).lift z.t ≫ (TopCat.coneOfConeForget (F := z.F) z.l).π.app z.i = z.t.π.app z.i
noncomputable abbrev JBTopDiagramCoinducedOf (z : JBTopDiagramOf C) : Prop :=
  (TopCat.coconeOfCoconeForget (F := z.F) z.d).ι.app z.i ≫ (TopCat.isColimitCoconeOfForget (F := z.F) z.d z.hd).desc z.u = z.u.ι.app z.i
noncomputable abbrev JBTopDiagramTerminalOf (z : JBTopDiagramOf C) : Prop :=
  terminal.from (z.F.obj z.i) ≫ TopCat.terminalIsoPUnit.hom = TopCat.isTerminalPUnit.from (z.F.obj z.i)
noncomputable abbrev JBTopDiagramInitialOf (z : JBTopDiagramOf C) : Prop :=
  TopCat.initialIsoPEmpty.hom ≫ TopCat.isInitialPEmpty.to (z.F.obj z.i) = initial.to (z.F.obj z.i)

end
section
open CategoryTheory ProfiniteAddGrp
structure JBOpenQuotientOf where
  G : ProfiniteAddGrp.{0}
  H : ClosedAddSubgroup G
  N : OpenNormalAddSubgroup G
  a : H
  f : G ⟶ G
  w : G → ℝ
noncomputable abbrev JBOpenQuotientValueOf (z : JBOpenQuotientOf) : ℝ :=
  z.w (z.f.hom z.a.val)
noncomputable abbrev JBOpenQuotientBaseOf (z : JBOpenQuotientOf) : ℝ :=
  z.w (z.f z.a.val)
noncomputable abbrev JBOpenQuotientClosedOf (z : JBOpenQuotientOf) : Prop :=
  (ofClosedAddSubgroup z.H : Type) = ↥z.H
noncomputable abbrev JBOpenQuotientIdentityOf (z : JBOpenQuotientOf) : Prop :=
  (𝟙 (ofClosedAddSubgroup z.H)) z.a = z.a
noncomputable abbrev JBOpenQuotientFunctorOf (z : JBOpenQuotientOf) : Prop :=
  diagram z.G = toFiniteQuotientFunctor z.G ⋙ forget₂ FiniteAddGrp ProfiniteAddGrp
noncomputable abbrev JBOpenQuotientConeOf (z : JBOpenQuotientOf) : Prop :=
  (cone z.G).π.app z.N = proj z.N
noncomputable abbrev JBOpenQuotientQuotientOf (z : JBOpenQuotientOf) : Prop :=
  proj z.N z.a.val = QuotientAddGroup.mk z.a.val

end
section
open CategoryTheory CategoryTheory.Limits SimplexCategory
open scoped Simplicial
structure JBSimplexBoundsOf where
  a : SimplexCategory
  b : SimplexCategory
  c : SimplexCategory
  f : a ⟶ b
  g : b ⟶ c
  n : ℕ
  m : ℕ
  ha : a.len ≤ n
  hb : b.len ≤ n
  hn : n ≤ m
  i : Fin (n+1)
  j : Fin (n+1)
  k : Fin (n+1)
  hij : i ≤ j
  hjk : j ≤ k
  w : Fin (n+1) → ℝ
noncomputable abbrev JBSimplexBoundsValueOf (z : JBSimplexBoundsOf) : ℝ :=
  z.w ((SimplexCategory.mkOfLeComp z.i z.j z.k z.hij z.hjk).toOrderHom 1)
noncomputable abbrev JBSimplexBoundsBaseOf (z : JBSimplexBoundsOf) : ℝ :=
  z.w z.j
noncomputable abbrev JBSimplexBoundsOrderOf (z : JBSimplexBoundsOf) : Prop :=
  SimplexCategory.Hom.mk z.f.toOrderHom = z.f
noncomputable abbrev JBSimplexBoundsCompositeOf (z : JBSimplexBoundsOf) : Prop :=
  SimplexCategory.Hom.comp z.g z.f = z.f ≫ z.g
noncomputable abbrev JBSimplexBoundsTruncatedOf (z : JBSimplexBoundsOf) : Prop :=
  (SimplexCategory.Truncated.inclusion z.n).map (SimplexCategory.Truncated.Hom.tr z.f z.ha z.hb) = z.f
noncomputable abbrev JBSimplexBoundsInclusionOf (z : JBSimplexBoundsOf) : Prop :=
  (SimplexCategory.Truncated.incl z.n z.m z.hn).obj ⟨z.a,z.ha⟩ = ⟨z.a,z.ha.trans z.hn⟩
noncomputable abbrev JBSimplexBoundsComparisonOf (z : JBSimplexBoundsOf) : Prop :=
  (SimplexCategory.Truncated.inclCompInclusion z.hn).hom.app ⟨z.a,z.ha⟩ = 𝟙 z.a
noncomputable abbrev JBSimplexBoundsSkeletalOf (z : JBSimplexBoundsOf) : Prop :=
  SimplexCategory.skeletalEquivalence.functor.map z.f = SimplexCategory.skeletalFunctor.map z.f
noncomputable abbrev JBSimplexBoundsPosetOf (z : JBSimplexBoundsOf) : Prop :=
  SimplexCategory.toPartOrd.{0}.map (z.f ≫ z.g) = SimplexCategory.toPartOrd.{0}.map z.f ≫ SimplexCategory.toPartOrd.{0}.map z.g
noncomputable abbrev JBSimplexBoundsCategoryOf (z : JBSimplexBoundsOf) : Prop :=
  SimplexCategory.toCat.map (z.f ≫ z.g) = SimplexCategory.toCat.map z.f ≫ SimplexCategory.toCat.map z.g
noncomputable abbrev JBSimplexBoundsTerminalOf (z : JBSimplexBoundsOf) : Prop :=
  terminal.from z.c ≫ SimplexCategory.topIsoZero.hom = SimplexCategory.isTerminalZero.from z.c

end
section
open CategoryTheory CategoryTheory.WalkingIso
structure JBWalkingSampleOf (C : Type) [SmallCategory C] where
  F : WalkingIso.{0} ⥤ C
  w : C → ℝ
variable {C : Type} [SmallCategory C]
noncomputable abbrev JBWalkingSampleValueOf (z : JBWalkingSampleOf C) : ℝ :=
  z.w ((WalkingIso.fromIso.{0} (WalkingIso.toIso z.F)).obj WalkingIso.zero)
noncomputable abbrev JBWalkingSampleBaseOf (z : JBWalkingSampleOf C) : ℝ :=
  z.w (z.F.obj WalkingIso.zero)
noncomputable abbrev JBWalkingSampleTargetOf (z : JBWalkingSampleOf C) : Prop :=
  (WalkingIso.fromIso.{0} (WalkingIso.toIso z.F)).obj WalkingIso.one = z.F.obj WalkingIso.one
noncomputable abbrev JBWalkingSampleForwardOf (z : JBWalkingSampleOf C) : Prop :=
  (WalkingIso.toIso z.F).hom = z.F.map WalkingIso.iso.hom
noncomputable abbrev JBWalkingSampleBackOf (z : JBWalkingSampleOf C) : Prop :=
  (WalkingIso.toIso z.F).inv = z.F.map WalkingIso.iso.inv
noncomputable abbrev JBWalkingSampleRecoverOf (z : JBWalkingSampleOf C) : Prop :=
  WalkingIso.equiv.symm (WalkingIso.equiv z.F) = z.F
noncomputable abbrev JBWalkingSampleInverseOf (z : JBWalkingSampleOf C) : Prop :=
  (SSet.coherentIso.invStructOfEqMapHom (f := SSet.coherentIso.hom.map (nerveMap z.F)) (g := nerveMap z.F) rfl).inv = SSet.coherentIso.inv.map (nerveMap z.F)
noncomputable abbrev JBWalkingSampleLeftOf (z : JBWalkingSampleOf C) : Prop :=
  (SSet.coherentIso.invStructHom.map (nerveMap z.F)).homInvId = SSet.coherentIso.homInvId.map (nerveMap z.F)
noncomputable abbrev JBWalkingSampleRightOf (z : JBWalkingSampleOf C) : Prop :=
  (SSet.coherentIso.invStructHom.map (nerveMap z.F)).invHomId = SSet.coherentIso.invHomId.map (nerveMap z.F)

end
section
open CategoryTheory SSet
structure JBTruncationTowerOf where
  X : SSet.{0}
  Y : SSet.{0}
  f : X ⟶ Y
  n : ℕ
  m : ℕ
  h : m ≤ n
  w : SSet.Truncated.{0} m → ℝ
noncomputable abbrev JBTruncationTowerValueOf (z : JBTruncationTowerOf) : ℝ :=
  z.w ((SSet.Truncated.trunc z.n z.m z.h).obj ((SSet.truncation z.n).obj z.X))
noncomputable abbrev JBTruncationTowerBaseOf (z : JBTruncationTowerOf) : ℝ :=
  z.w ((SSet.truncation z.m).obj z.X)
noncomputable abbrev JBTruncationTowerComparisonOf (z : JBTruncationTowerOf) : Prop :=
  (SSet.truncationCompTrunc z.h).hom.app z.Y = 𝟙 ((SSet.truncation z.m).obj z.Y)
noncomputable abbrev JBTruncationTowerLiftOf (z : JBTruncationTowerOf) : Prop :=
  (SSet.truncation z.n).map (SSet.uliftFunctor.{0,0}.map z.f) = (SSet.Truncated.uliftFunctor.{0,0} z.n).map ((SSet.truncation z.n).map z.f)
noncomputable abbrev JBTruncationTowerSkOf (z : JBTruncationTowerOf) : Prop :=
  (SSet.sk z.n).map z.f = (SSet.Truncated.sk z.n).map ((SSet.truncation z.n).map z.f)
noncomputable abbrev JBTruncationTowerCoskOf (z : JBTruncationTowerOf) : Prop :=
  (SSet.cosk z.n).map z.f = (SSet.Truncated.cosk z.n).map ((SSet.truncation z.n).map z.f)
noncomputable abbrev JBTruncationTowerAdjOf (z : JBTruncationTowerOf) : Prop :=
  let e := (SSet.skAdj z.n).homEquiv ((SSet.truncation z.n).obj z.X) z.Y
  e (e.symm ((SSet.truncation z.n).map z.f)) = (SSet.truncation z.n).map z.f
noncomputable abbrev JBTruncationTowerSkFaithfulOf (z : JBTruncationTowerOf) : Prop :=
  (SSet.Truncated.sk.fullyFaithful z.n).preimage ((SSet.Truncated.sk z.n).map ((SSet.truncation z.n).map z.f)) = (SSet.truncation z.n).map z.f
noncomputable abbrev JBTruncationTowerCoskFaithfulOf (z : JBTruncationTowerOf) : Prop :=
  (SSet.Truncated.cosk.fullyFaithful z.n).preimage ((SSet.Truncated.cosk z.n).map ((SSet.truncation z.n).map z.f)) = (SSet.truncation z.n).map z.f

end
section
open CategoryTheory MonoidalCategory CartesianMonoidalCategory SSet
open scoped Simplicial
structure JBRelativeChainOf where
  X : SSet.{0}
  Y : SSet.{0}
  Z : SSet.{0}
  A : X.Subcomplex
  B : Y.Subcomplex
  D : Z.Subcomplex
  φ : (A : SSet) ⟶ (B : SSet)
  ψ : (B : SSet) ⟶ (D : SSet)
  p : RelativeMorphism A B φ
  q : RelativeMorphism A B φ
  H : RelativeMorphism.Homotopy p q
  r : RelativeMorphism B D ψ
  s : RelativeMorphism B D ψ
  K : RelativeMorphism.Homotopy r s
  x : X _⦋0⦌
  w : Z _⦋0⦌ → ℝ
noncomputable abbrev JBRelativeChainValueOf (z : JBRelativeChainOf) : ℝ :=
  z.w ((z.p.comp z.r rfl).map.app _ z.x)
noncomputable abbrev JBRelativeChainBaseOf (z : JBRelativeChainOf) : ℝ :=
  z.w (z.r.map.app _ (z.p.map.app _ z.x))
noncomputable abbrev JBRelativeChainVertexOf (z : JBRelativeChainOf) : Prop :=
  (RelativeMorphism.ofSimplex₀ z.p.map z.x (z.p.map.app _ z.x) rfl).map = z.p.map
noncomputable abbrev JBRelativeChainIdentityOf (z : JBRelativeChainOf) : Prop :=
  (RelativeMorphism.Homotopy.ofEq (f := z.p) rfl).h = (RelativeMorphism.Homotopy.refl z.p).h
noncomputable abbrev JBRelativeChainPostOf (z : JBRelativeChainOf) : Prop :=
  (z.H.postcomp z.r rfl).h = z.H.h ≫ z.r.map
noncomputable abbrev JBRelativeChainPreOf (z : JBRelativeChainOf) : Prop :=
  (z.K.precomp z.p rfl).h = z.p.map ▷ _ ≫ z.K.h
noncomputable abbrev JBRelativeChainClassPostOf (z : JBRelativeChainOf) : Prop :=
  z.p.homotopyClass.postcomp z.r rfl = (z.p.comp z.r rfl).homotopyClass
noncomputable abbrev JBRelativeChainClassPreOf (z : JBRelativeChainOf) : Prop :=
  z.s.homotopyClass.precomp z.q rfl = (z.q.comp z.s rfl).homotopyClass
noncomputable abbrev JBRelativeChainInvariantOf (z : JBRelativeChainOf) : Prop :=
  (z.p.comp z.r rfl).homotopyClass = (z.q.comp z.s rfl).homotopyClass

end
section
open CategoryTheory SSet SSet.stdSimplex
open scoped Simplicial
structure JBOrderedFaceOf where
  n : ℕ
  d : ℕ
  i : Fin (n+3)
  j : Fin (n+3)
  hij : i < j
  t : (Δ[n+2] : SSet.{0}) _⦋d⦌
  k : Fin (d+1)
  w : Fin (n+3) → ℝ
noncomputable abbrev JBOrderedFaceValueOf (z : JBOrderedFaceOf) : ℝ :=
  z.w (((isoNerve.{0} (z.n+2)).hom.app _ z.t).obj z.k).down
noncomputable abbrev JBOrderedFaceBaseOf (z : JBOrderedFaceOf) : ℝ :=
  z.w (z.t z.k)
noncomputable abbrev JBOrderedFaceInverseOf (z : JBOrderedFaceOf) : Prop :=
  (isoNerve.{0} (z.n+2)).inv.app _ ((isoNerve.{0} (z.n+2)).hom.app _ z.t) = z.t
noncomputable abbrev JBOrderedFaceAugmentOf (z : JBOrderedFaceOf) : Prop :=
  (SSet.Augmented.stdSimplex.{0}.obj ⦋z.n+2⦌).left = Δ[z.n+2]
noncomputable abbrev JBOrderedFacePointOf (z : JBOrderedFaceOf) : Prop :=
  (faceSingletonIso.{0} (n := z.n+2) z.i).hom ≫ (faceSingletonIso.{0} (n := z.n+2) z.i).inv = 𝟙 _
noncomputable abbrev JBOrderedFaceEdgeOf (z : JBOrderedFaceOf) : Prop :=
  (facePairIso.{0} (n := z.n+2) z.i z.j z.hij).hom ≫ (facePairIso.{0} (n := z.n+2) z.i z.j z.hij).inv = 𝟙 _
noncomputable abbrev JBOrderedFaceFirstOf (z : JBOrderedFaceOf) : Prop :=
  (faceSingletonComplIso.{0} (n := z.n+1) z.i).hom ≫ (face {z.i}ᶜ).ι = SSet.stdSimplex.δ z.i
noncomputable abbrev JBOrderedFaceSecondOf (z : JBOrderedFaceOf) : Prop :=
  (facePairComplIso.{0} z.i z.j z.hij).hom ≫ (face {z.i,z.j}ᶜ).ι = SSet.stdSimplex.δ (z.i.castPred (Fin.ne_last_of_lt z.hij)) ≫ SSet.stdSimplex.δ z.j
noncomputable abbrev JBOrderedFaceAlternativeOf (z : JBOrderedFaceOf) : Prop :=
  (facePairComplIso.{0} z.i z.j z.hij).hom ≫ (face {z.i,z.j}ᶜ).ι = SSet.stdSimplex.δ (z.j.pred (Fin.ne_zero_of_lt z.hij)) ≫ SSet.stdSimplex.δ z.i

end
section
open CategoryTheory CategoryTheory.Limits CategoryTheory.SimplicialObject
structure JBSimplicialIndexFamilyOf (C : Type) [SmallCategory C] where
  S : Split C
  d : SimplexCategoryᵒᵖ
  a : Splitting.IndexSet d
  e : SimplexCategoryᵒᵖ
  p : d ⟶ e
  hp : Epi p.unop
  t : d ⟶ e
  Z : C
  f : ∀ i : Splitting.IndexSet d, S.s.N i.1.unop.len ⟶ Z
  F : C ⥤ C
  hF : PreservesFiniteCoproducts F
  w : C → ℝ
variable {C : Type} [SmallCategory C]
noncomputable abbrev JBSimplicialIndexFamilyValueOf (z : JBSimplicialIndexFamilyOf C) : ℝ :=
  let _ := z.hF
  z.w ((z.S.s.map z.F).N z.a.1.unop.len)
noncomputable abbrev JBSimplicialIndexFamilyBaseOf (z : JBSimplicialIndexFamilyOf C) : ℝ :=
  z.w (z.F.obj (z.S.s.N z.a.1.unop.len))
noncomputable abbrev JBSimplicialIndexFamilyIndexOf (z : JBSimplicialIndexFamilyOf C) : Prop :=
  Splitting.IndexSet.mk z.a.e = z.a
noncomputable abbrev JBSimplicialIndexFamilyIdentityOf (z : JBSimplicialIndexFamilyOf C) : Prop :=
  z.a.EqId ↔ z.a.1.unop.len = z.d.unop.len
noncomputable abbrev JBSimplicialIndexFamilyPullOf (z : JBSimplicialIndexFamilyOf C) : Prop :=
  (z.a.pull z.t).e ≫ image.ι (z.t.unop ≫ z.a.e) = z.t.unop ≫ z.a.e
noncomputable abbrev JBSimplicialIndexFamilyNaturalityOf (z : JBSimplicialIndexFamilyOf C) : Prop :=
  let _ := z.hp
  (z.S.s.cofan z.d).inj z.a ≫ z.S.X.map z.p = (z.S.s.cofan z.e).inj (z.a.epiComp z.p)
noncomputable abbrev JBSimplicialIndexFamilySectionOf (z : JBSimplicialIndexFamilyOf C) : Prop :=
  (Split.natTransCofanInj C z.a).app z.S = (z.S.s.cofan z.d).inj z.a
noncomputable abbrev JBSimplicialIndexFamilyDescentOf (z : JBSimplicialIndexFamilyOf C) : Prop :=
  (z.S.s.cofan z.d).inj z.a ≫ z.S.s.desc z.d z.f = z.f z.a
noncomputable abbrev JBSimplicialIndexFamilyColimitOf (z : JBSimplicialIndexFamilyOf C) : Prop :=
  z.S.s.desc z.d z.f = Cofan.IsColimit.desc (z.S.s.isColimit z.d) z.f

end
section
structure JBCoreLinearTransitionOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  B : TopCat.{0}
  ι : Type
  Z : VectorBundleCore ℝ B E ι
  b : B
  i : ι
  j : ι
  hi : b ∈ Z.baseSet i
  hj : b ∈ Z.baseSet j
  v : E
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBCoreLinearTransitionValueOf (z : JBCoreLinearTransitionOf E) : E :=
  (z.Z.trivChange z.i z.j (z.b,z.v)).2
noncomputable abbrev JBCoreLinearTransitionBaseOf (z : JBCoreLinearTransitionOf E) : E :=
  z.Z.coordChange z.i z.j z.b z.v
noncomputable abbrev JBCoreLinearTransitionChangeOf (z : JBCoreLinearTransitionOf E) : Prop :=
  (z.Z.localTriv z.i).coordChangeL ℝ (z.Z.localTriv z.j) z.b z.v = z.Z.coordChange z.i z.j z.b z.v
noncomputable abbrev JBCoreLinearTransitionForgetOf (z : JBCoreLinearTransitionOf E) : Prop :=
  z.Z.localTriv z.i = z.Z.toFiberBundleCore.localTriv z.i
noncomputable abbrev JBCoreLinearTransitionCenterOf (z : JBCoreLinearTransitionOf E) : Prop :=
  z.Z.localTrivAt z.b ⟨z.b,z.v⟩ = (z.b,z.v)
noncomputable abbrev JBCoreLinearTransitionZeroOf (z : JBCoreLinearTransitionOf E) : Prop :=
  z.Z.localTrivAt z.b (Bundle.zeroSection E z.Z.Fiber z.b) = (z.b,0)
noncomputable abbrev JBCoreLinearTransitionSectionOf (z : JBCoreLinearTransitionOf E) : Prop :=
  Continuous (Bundle.zeroSection E z.Z.Fiber)
noncomputable abbrev JBCoreLinearTransitionTrivialOf (z : JBCoreLinearTransitionOf E) : Prop :=
  (trivialVectorBundleCore ℝ z.B E Unit).coordChange () () z.b z.v = z.v

end
section
open Bundle
open scoped Bundle
structure JBPrebundleAtlasOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  B : TopCat.{0}
  A : VectorPrebundle ℝ E (fun _ : B => E)
  e : Pretrivialization E (π E (fun _ : B => E))
  d : Pretrivialization E (π E (fun _ : B => E))
  he : e ∈ A.pretrivializationAtlas
  hd : d ∈ A.pretrivializationAtlas
  b : B
  hb : b ∈ e.baseSet ∩ d.baseSet
  v : E
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBPrebundleAtlasValueOf (z : JBPrebundleAtlasOf E) : E :=
  z.A.coordChange z.he z.hd z.b z.v
noncomputable abbrev JBPrebundleAtlasBaseOf (z : JBPrebundleAtlasOf E) : E :=
  (z.d ⟨z.b, z.e.symm z.b z.v⟩).2
noncomputable abbrev JBPrebundleAtlasContinuousOf (z : JBPrebundleAtlasOf E) : Prop :=
  ContinuousOn (z.A.coordChange z.he z.hd) (z.e.baseSet ∩ z.d.baseSet)
noncomputable abbrev JBPrebundleAtlasForgetOf (z : JBPrebundleAtlasOf E) : Prop :=
  z.A.toFiberPrebundle.pretrivializationAtlas = z.A.pretrivializationAtlas
noncomputable abbrev JBPrebundleAtlasFirstOf (z : JBPrebundleAtlasOf E) : Prop :=
  z.A.trivializationOfMemPretrivializationAtlas z.he = z.A.toFiberPrebundle.trivializationOfMemPretrivializationAtlas z.he
noncomputable abbrev JBPrebundleAtlasSecondOf (z : JBPrebundleAtlasOf E) : Prop :=
  let _ := z.A.totalSpaceTopology
  Trivialization.IsLinear ℝ (z.A.trivializationOfMemPretrivializationAtlas z.hd)
noncomputable abbrev JBPrebundleAtlasTrivialOf (z : JBPrebundleAtlasOf E) : Prop :=
  Bundle.Trivial.trivialization z.B E ⟨z.b,z.v⟩ = Bundle.Trivial.homeomorphProd z.B E ⟨z.b,z.v⟩

end
section
open Bundle Bundle.Trivialization
open scoped Bundle
structure JBProductChartPairOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  B : TopCat.{0}
  ι : Type
  Z : VectorBundleCore ℝ B E ι
  b : B
  i : ι
  j : ι
  hi : b ∈ Z.baseSet i
  hj : b ∈ Z.baseSet j
  v : E
  w : E
  f : C(B,B)
  hf : f b ∈ Z.baseSet i
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBProductChartPairValueOf (z : JBProductChartPairOf E) : E :=
  (((z.Z.localTriv z.i).prod (z.Z.localTriv z.j)) ⟨z.b,z.v,z.w⟩).2.1
noncomputable abbrev JBProductChartPairBaseOf (z : JBProductChartPairOf E) : E :=
  (z.Z.localTriv z.i ⟨z.b,z.v⟩).2
noncomputable abbrev JBProductChartPairPairOf (z : JBProductChartPairOf E) : Prop :=
  (Trivialization.Prod.toFun' (z.Z.localTriv z.i) (z.Z.localTriv z.j) ⟨z.b,z.v,z.w⟩).2.2 = (z.Z.localTriv z.j ⟨z.b,z.w⟩).2
noncomputable abbrev JBProductChartPairInverseOf (z : JBProductChartPairOf E) : Prop :=
  let e := z.Z.localTriv z.i
  let d := z.Z.localTriv z.j
  Trivialization.Prod.invFun' e d (Trivialization.Prod.toFun' e d ⟨z.b,z.v,z.w⟩) = ⟨z.b,z.v,z.w⟩
noncomputable abbrev JBProductChartPairTargetOf (z : JBProductChartPairOf E) : Prop :=
  let e := z.Z.localTriv z.i
  let d := z.Z.localTriv z.j
  Trivialization.Prod.toFun' e d (Trivialization.Prod.invFun' e d (z.b,z.v,z.w)) = (z.b,z.v,z.w)
noncomputable abbrev JBProductChartPairPullbackOf (z : JBProductChartPairOf E) : Prop :=
  ((z.Z.localTriv z.i).pullback z.f ⟨z.b,z.v⟩).2 = (z.Z.localTriv z.i ⟨z.f z.b,z.v⟩).2
noncomputable abbrev JBProductChartPairDomainOf (z : JBProductChartPairOf E) : Prop :=
  z.b ∈ ((z.Z.localTriv z.i).pullback z.f).baseSet

end
section IteratedStructuredEquivalences
open CategoryTheory CategoryTheory.Limits Opposite
structure JFItStEqQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [h : CategoryTheory.SmallCategory D]
  F : C ⥤ D
  Y : D
  X : C
  A : StructuredArrow X (StructuredArrow.proj Y F)
abbrev JFItStEqQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFItStEqQData C
open Classical in
noncomputable abbrev JFItStEqQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFItStEqQInputOf C) : Prop := letI := S.h; (StructuredArrow.ofStructuredArrowProjEquivalence.inverse S.F S.Y S.X).obj ((StructuredArrow.ofStructuredArrowProjEquivalence.functor S.F S.Y S.X).obj S.A) = S.A
end IteratedStructuredEquivalences
section DiagonalStructuredValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFDiStVaQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C × C
  A : StructuredArrow X (Functor.diag C)
abbrev JFDiStVaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFDiStVaQData C
open Classical in
noncomputable abbrev JFDiStVaQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFDiStVaQInputOf C) : S.X.2 ⟶ S.A.right := ((StructuredArrow.ofDiagEquivalence.functor S.X).obj S.A).hom
open Classical in
noncomputable abbrev JFDiStVaQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFDiStVaQInputOf C) : S.X.2 ⟶ S.A.right := S.A.hom.2
end DiagonalStructuredValues
section StructuredPostcompositionLegs
open CategoryTheory CategoryTheory.Limits Opposite
structure JFStPoLgQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [h : CategoryTheory.SmallCategory D]
  F : C ⥤ D
  X : C
  Y : C
  Z : D
  f : Z ⟶ F.obj X
  g : X ⟶ Y
abbrev JFStPoLgQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFStPoLgQData C
open Classical in
noncomputable abbrev JFStPoLgQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFStPoLgQInputOf C) : S.X ⟶ S.Y := letI := S.h; (StructuredArrow.mkPostcomp (T := S.F) S.f S.g).right
open Classical in
noncomputable abbrev JFStPoLgQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFStPoLgQInputOf C) : S.X ⟶ S.Y := letI := S.h; (StructuredArrow.homMk' (StructuredArrow.mk (T := S.F) S.f) S.g).right
end StructuredPostcompositionLegs
section ProjectiveResolutionSquares
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPrReSqQData (C : Type) [Leanify.Types.SmallCategory C] where
  [a : Abelian C]
  X : C
  Y : C
  f : X ⟶ Y
  P : ProjectiveResolution X
  Q : ProjectiveResolution Y
abbrev JFPrReSqQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFPrReSqQData C
open Classical in
noncomputable abbrev JFPrReSqQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPrReSqQInputOf C) : Prop := letI := S.a; (ProjectiveResolution.lift S.f S.P S.Q).f 0 ≫ S.Q.π.f 0 = S.P.π.f 0 ≫ S.f
end ProjectiveResolutionSquares
section OplaxIdentityTransformationValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFOpIdTrVQData (C : Type) [Leanify.Types.SmallBicategory C] where
  D : Type
  [h : Bicategory.{0,0} D]
  F : OplaxFunctor C D
  X : C
abbrev JFOpIdTrVQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFOpIdTrVQData C
open Classical in
noncomputable abbrev JFOpIdTrVQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFOpIdTrVQInputOf C) : Prop := letI := S.h; (Oplax.OplaxTrans.id S.F).app S.X = 𝟙 (S.F.obj S.X)
end OplaxIdentityTransformationValues
section SplitMonoBiconePresentations
open CategoryTheory CategoryTheory.Limits Opposite
structure JFMonoSpBiQData (C : Type) [Leanify.Types.SmallCategory C] where
  [p : Preadditive C]
  X : C
  Y : C
  f : X ⟶ Y
  [a : IsSplitMono f]
  t : CokernelCofork f
  h : IsColimit t
abbrev JFMonoSpBiQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFMonoSpBiQData C
open Classical in
noncomputable abbrev JFMonoSpBiQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFMonoSpBiQInputOf C) : S.X ⟶ S.Y := letI := S.p; letI := S.a; (binaryBiconeOfIsSplitMonoOfCokernel S.h).inl
open Classical in
noncomputable abbrev JFMonoSpBiQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFMonoSpBiQInputOf C) : S.X ⟶ S.Y := S.f
end SplitMonoBiconePresentations
section SplitEpiBiconePresentations
open CategoryTheory CategoryTheory.Limits Opposite
structure JFEpiSpBiQData (C : Type) [Leanify.Types.SmallCategory C] where
  [p : Preadditive C]
  X : C
  Y : C
  f : X ⟶ Y
  [a : IsSplitEpi f]
  t : KernelFork f
  h : IsLimit t
abbrev JFEpiSpBiQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFEpiSpBiQData C
open Classical in
noncomputable abbrev JFEpiSpBiQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFEpiSpBiQInputOf C) : S.X ⟶ S.Y := letI := S.p; letI := S.a; (binaryBiconeOfIsSplitEpiOfKernel S.h).snd
open Classical in
noncomputable abbrev JFEpiSpBiQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFEpiSpBiQInputOf C) : S.X ⟶ S.Y := S.f
end SplitEpiBiconePresentations
section AmalgamatedPresieveSections
open CategoryTheory CategoryTheory.Limits Opposite
structure JFAmPrSeQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  R : Presieve X
  F : Cᵒᵖ ⥤ Type
  t : Presieve.IsSheafFor F R
  x : Presieve.FamilyOfElements F R
  h : x.Compatible
abbrev JFAmPrSeQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFAmPrSeQData C
open Classical in
noncomputable abbrev JFAmPrSeQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFAmPrSeQInputOf C) : Prop := S.x.IsAmalgamation (S.t.amalgamate S.x S.h)
end AmalgamatedPresieveSections
section SaturatedHypercoverValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSaHyVaQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  E : PreZeroHypercover.{0} X
  [h : E.HasPullbacks]
  i : E.I₀
abbrev JFSaHyVaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSaHyVaQData C
open Classical in
noncomputable abbrev JFSaHyVaQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSaHyVaQInputOf C) : Prop := letI := S.h; (PreZeroHypercover.fromSaturateOfHasPullbacks S.E).h₀ S.i = 𝟙 (S.E.X S.i)
end SaturatedHypercoverValues
section LeftCoverPullbackValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPbCvLVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  [h : HasPullbacks C]
  X : C
  Y : C
  Z : C
  f : X ⟶ Z
  g : Y ⟶ Z
  E : PreZeroHypercover.{0} X
  i : E.I₀
abbrev JFPbCvLVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFPbCvLVlQData C
open Classical in
noncomputable abbrev JFPbCvLVlQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPbCvLVlQInputOf C) : (letI := S.h; pullback (S.E.f S.i ≫ S.f) S.g) ⟶ S.X := letI := S.h; (S.E.pullbackCoverOfLeft S.f S.g).f S.i ≫ pullback.fst S.f S.g
open Classical in
noncomputable abbrev JFPbCvLVlQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPbCvLVlQInputOf C) : (letI := S.h; pullback (S.E.f S.i ≫ S.f) S.g) ⟶ S.X := letI := S.h; pullback.fst (S.E.f S.i ≫ S.f) S.g ≫ S.E.f S.i
end LeftCoverPullbackValues
section RightCoverPullbackValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPbCvRVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  [h : HasPullbacks C]
  X : C
  Y : C
  Z : C
  f : X ⟶ Z
  g : Y ⟶ Z
  E : PreZeroHypercover.{0} Y
  i : E.I₀
abbrev JFPbCvRVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFPbCvRVlQData C
open Classical in
noncomputable abbrev JFPbCvRVlQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPbCvRVlQInputOf C) : (letI := S.h; pullback S.f (S.E.f S.i ≫ S.g)) ⟶ S.Y := letI := S.h; (S.E.pullbackCoverOfRight S.f S.g).f S.i ≫ pullback.snd S.f S.g
open Classical in
noncomputable abbrev JFPbCvRVlQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPbCvRVlQInputOf C) : (letI := S.h; pullback S.f (S.E.f S.i ≫ S.g)) ⟶ S.Y := letI := S.h; pullback.snd S.f (S.E.f S.i ≫ S.g) ≫ S.E.f S.i
end RightCoverPullbackValues
section NaturalTransformationSumValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNaTrSmQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : CategoryTheory.SmallCategory D]
  E : Type
  [e : CategoryTheory.SmallCategory E]
  F : D ⥤ C
  G : D ⥤ C
  H : E ⥤ C
  I : E ⥤ C
  a : F ⟶ G
  b : H ⟶ I
  X : D
  Y : E
abbrev JFNaTrSmQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNaTrSmQData C
open Classical in
noncomputable abbrev JFNaTrSmQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNaTrSmQInputOf C) : Prop := letI := S.d; letI := S.e; let t := NatTrans.sum' S.a S.b; t.app (Sum.inl S.X) = S.a.app S.X ∧ t.app (Sum.inr S.Y) = S.b.app S.Y
end NaturalTransformationSumValues
section UnderlyingQuiverFunctorValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFUnQuFnQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : CategoryTheory.SmallCategory D]
  F : C ⥤ D
  X : C
  Y : C
  f : X ⟶ Y
abbrev JFUnQuFnQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFUnQuFnQData C
open Classical in
noncomputable abbrev JFUnQuFnQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFUnQuFnQInputOf C) : Prop := letI := S.d; (Prefunctor.ofQuivHom (Quiv.forget.map S.F.toCatHom)).map S.f = S.F.map S.f
end UnderlyingQuiverFunctorValues
section CoverCylinderComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCvCyCpQData (C : Type) [Leanify.Types.SmallCategory C] where
  [h : HasPullbacks C]
  X : C
  E : PreOneHypercover.{0} X
  F : PreOneHypercover.{0} X
  f : E.Hom F
  g : E.Hom F
  i : E.I₀
  k : F.I₁ (f.s₀ i) (g.s₀ i)
abbrev JFCvCyCpQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCvCyCpQData C
open Classical in
noncomputable abbrev JFCvCyCpQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCvCyCpQInputOf C) : (letI := S.h; PreOneHypercover.cylinderX S.f S.g S.k) ⟶ S.X := letI := S.h; PreOneHypercover.cylinderf S.f S.g S.k
open Classical in
noncomputable abbrev JFCvCyCpQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCvCyCpQInputOf C) : (letI := S.h; PreOneHypercover.cylinderX S.f S.g S.k) ⟶ S.X := letI := S.h; (PreOneHypercover.cylinderHom S.f S.g).h₀ ⟨S.i,S.k⟩ ≫ S.E.f S.i
end CoverCylinderComponents
section CoverByImageMembership
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCvImMeQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [h : CategoryTheory.SmallCategory D]
  F : D ⥤ C
  Z : D
  X : C
  Y : C
  f : X ⟶ F.obj Z
  g : F.obj Z ⟶ Y
abbrev JFCvImMeQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCvImMeQData C
open Classical in
noncomputable abbrev JFCvImMeQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCvImMeQInputOf C) : Prop := letI := S.h; Sieve.coverByImage S.F S.Y (S.f ≫ S.g)
end CoverByImageMembership
section FiniteCoproductPresieves
open CategoryTheory CategoryTheory.Limits Opposite
structure JFFnCpPrQData (C : Type) [Leanify.Types.SmallCategory C] where
  [h : FinitaryPreExtensive C]
  I : Type
  [f : Finite I]
  Z : I → C
abbrev JFFnCpPrQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFFnCpPrQData C
open Classical in
noncomputable abbrev JFFnCpPrQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFnCpPrQInputOf C) : Prop := letI := S.h; letI := S.f; Presieve.Extensive (Presieve.ofArrows S.Z (fun i ↦ Sigma.ι S.Z i))
end FiniteCoproductPresieves
section QuotientTransformationComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFQuTrCpQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : CategoryTheory.SmallCategory D]
  R : HomRel C
  F : CategoryTheory.Quotient R ⥤ D
  G : CategoryTheory.Quotient R ⥤ D
  t : CategoryTheory.Quotient.functor R ⋙ F ⟶ CategoryTheory.Quotient.functor R ⋙ G
  X : C
abbrev JFQuTrCpQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFQuTrCpQData C
open Classical in
noncomputable abbrev JFQuTrCpQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFQuTrCpQInputOf C) : Prop := letI := S.d; (CategoryTheory.Quotient.natTransLift S.R S.t).app ((CategoryTheory.Quotient.functor S.R).obj S.X) = S.t.app S.X
end QuotientTransformationComponents
section SheafLocalBijections
open CategoryTheory CategoryTheory.Limits Opposite
structure JFShLcBjQData (C : Type) [Leanify.Types.SmallCategory C] where
  J : GrothendieckTopology C
  X : Sheaf J (Type)
  Y : Sheaf J (Type)
  e : X ≅ Y
abbrev JFShLcBjQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFShLcBjQData C
open Classical in
noncomputable abbrev JFShLcBjQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFShLcBjQInputOf C) : Prop := Sheaf.locallyInjective S.J (Type) S.e.hom ∧ Sheaf.locallySurjective S.J (Type) S.e.hom
end SheafLocalBijections
section OverCoalgebraReconstruction
open CategoryTheory CategoryTheory.Limits Opposite
structure JFOverRcQData (C : Type) [Leanify.Types.SmallCategory C] where
  [h : HasBinaryProducts C]
  X : C
  A : Over X
abbrev JFOverRcQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFOverRcQData C
open Classical in
noncomputable abbrev JFOverRcQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFOverRcQInputOf C) : S.A.left ⟶ S.X := letI := S.h; ((coalgebraToOver S.X).obj ((overToCoalgebra S.X).obj S.A)).hom
open Classical in
noncomputable abbrev JFOverRcQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFOverRcQInputOf C) : S.A.left ⟶ S.X := S.A.hom
end OverCoalgebraReconstruction
section UnderAlgebraReconstruction
open CategoryTheory CategoryTheory.Limits Opposite
structure JFUnderRcQData (C : Type) [Leanify.Types.SmallCategory C] where
  [h : HasBinaryCoproducts C]
  X : C
  A : Under X
abbrev JFUnderRcQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFUnderRcQData C
open Classical in
noncomputable abbrev JFUnderRcQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFUnderRcQInputOf C) : S.X ⟶ S.A.right := letI := S.h; ((algebraToUnder S.X).obj ((underToAlgebra S.X).obj S.A)).hom
open Classical in
noncomputable abbrev JFUnderRcQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFUnderRcQInputOf C) : S.X ⟶ S.A.right := S.A.hom
end UnderAlgebraReconstruction
section BimonoidCarrierReconstruction
open CategoryTheory CategoryTheory.Limits Opposite
structure JFBiMoCrRcQData (C : Type) [Leanify.Types.SmallCategory C] where
  [m : MonoidalCategory C]
  [b : BraidedCategory C]
  M : Bimon C
abbrev JFBiMoCrRcQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFBiMoCrRcQData C
open Classical in
noncomputable abbrev JFBiMoCrRcQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFBiMoCrRcQInputOf C) : Prop := letI := S.m; letI := S.b; (Bimon.ofMonComonObj (Bimon.toMonComonObj S.M)).X.X = S.M.X.X
end BimonoidCarrierReconstruction
section OppositeComonoidCarriers
open CategoryTheory CategoryTheory.Limits Opposite
structure JFOpCoCrQData (C : Type) [Leanify.Types.SmallCategory C] where
  [m : MonoidalCategory C]
  M : Comon C
abbrev JFOpCoCrQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFOpCoCrQData C
open Classical in
noncomputable abbrev JFOpCoCrQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFOpCoCrQInputOf C) : Prop := letI := S.m; ((Comon.MonOpOpToComon C).obj ((Comon.ComonToMonOpOp C).obj S.M)).X = S.M.X
end OppositeComonoidCarriers
section WideIsomorphismProjection
open CategoryTheory CategoryTheory.Limits Opposite
structure JFWiIsPrQData (C : Type) [Leanify.Types.SmallCategory C] where
  P : MorphismProperty C
  [h : P.IsMultiplicative]
  X : WideSubcategory P
  Y : WideSubcategory P
  e : X.obj ≅ Y.obj
  f : P e.hom
  g : P e.inv
abbrev JFWiIsPrQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFWiIsPrQData C
open Classical in
noncomputable abbrev JFWiIsPrQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFWiIsPrQInputOf C) : (letI := S.h; S.X.obj) ⟶ (letI := S.h; S.Y.obj) := letI := S.h; (WideSubcategory.isoMk (X := S.X) (Y := S.Y) S.e S.f S.g).hom.hom
open Classical in
noncomputable abbrev JFWiIsPrQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFWiIsPrQInputOf C) : (letI := S.h; S.X.obj) ⟶ (letI := S.h; S.Y.obj) := S.e.hom
end WideIsomorphismProjection
section SubfunctorInclusionValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSuInVaQData (C : Type) [Leanify.Types.SmallCategory C] where
  F : C ⥤ Type
  A : Subfunctor F
abbrev JFSuInVaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSuInVaQData C
open Classical in
noncomputable abbrev JFSuInVaQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSuInVaQInputOf C) : Prop := ((Subfunctor.equivalenceMonoOver S.F).functor.obj S.A).arrow = S.A.ι
end SubfunctorInclusionValues
section RestrictedCostructuredProperties
open CategoryTheory CategoryTheory.Limits Opposite
structure JFReCoPrQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : CategoryTheory.SmallCategory D]
  F : D ⥤ C
  X : C
  A : CostructuredArrow F X
  W : MorphismProperty C
abbrev JFReCoPrQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFReCoPrQData C
open Classical in
noncomputable abbrev JFReCoPrQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFReCoPrQInputOf C) : Prop := letI := S.d; S.W.costructuredArrowObj S.F S.A ↔ S.W S.A.hom
end RestrictedCostructuredProperties
section RestrictedSliceMapValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFRsSlMpQData (C : Type) [Leanify.Types.SmallCategory C] where
  P : MorphismProperty C
  Q : MorphismProperty C
  [h : Q.IsMultiplicative]
  X : C
  A : P.Over Q X
  B : P.Over Q X
  f : A.left ⟶ B.left
  w : f ≫ B.hom = A.hom
  hf : Q f
abbrev JFRsSlMpQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFRsSlMpQData C
open Classical in
noncomputable abbrev JFRsSlMpQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFRsSlMpQInputOf C) : Prop := letI := S.h; (MorphismProperty.Over.homMk (A := S.A) (B := S.B) S.f S.w S.hf).left = S.f
end RestrictedSliceMapValues
section OppositeFractionValues
open CategoryTheory CategoryTheory.Limits Opposite
open Classical in
noncomputable abbrev JFOpFrVlQRestoreOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLocLeftFractionOf C) : Prop := S.2.2.2.op.unop = S.2.2.2
end OppositeFractionValues
section FirstBicategoricalMateRecovery
open CategoryTheory CategoryTheory.Limits Opposite
structure JFBcMaFReQData (C : Type) [Leanify.Types.SmallBicategory C] where
  b : C
  c : C
  z : C
  l : b ⟶ c
  r : c ⟶ b
  e : Bicategory.Adjunction l r
  g : b ⟶ z
  h : c ⟶ z
  t : g ⟶ l ≫ h
abbrev JFBcMaFReQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFBcMaFReQData C
open Classical in
noncomputable abbrev JFBcMaFReQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFBcMaFReQInputOf C) : Prop := let p := S.e.homEquiv₁ (g := S.g) (h := S.h); p.symm (p S.t) = S.t
end FirstBicategoricalMateRecovery
section SecondBicategoricalMateRecovery
open CategoryTheory CategoryTheory.Limits Opposite
structure JFBcMaSReQData (C : Type) [Leanify.Types.SmallBicategory C] where
  b : C
  c : C
  z : C
  l : b ⟶ c
  r : c ⟶ b
  e : Bicategory.Adjunction l r
  g : z ⟶ b
  h : z ⟶ c
  t : g ≫ l ⟶ h
abbrev JFBcMaSReQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFBcMaSReQData C
open Classical in
noncomputable abbrev JFBcMaSReQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFBcMaSReQInputOf C) : Prop := let p := S.e.homEquiv₂ (g := S.g) (h := S.h); p.symm (p S.t) = S.t
end SecondBicategoricalMateRecovery
section RestrictedCommaIsomorphismValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFReCmIsQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : CategoryTheory.SmallCategory D]
  E : Type
  [e : CategoryTheory.SmallCategory E]
  L : D ⥤ C
  R : E ⥤ C
  P : MorphismProperty C
  Q : MorphismProperty D
  W : MorphismProperty E
  [q : Q.IsMultiplicative]
  [w : W.IsMultiplicative]
  [a : Q.RespectsIso]
  [b : W.RespectsIso]
  X : P.Comma L R Q W
  Y : P.Comma L R Q W
  i : X.toComma ≅ Y.toComma
abbrev JFReCmIsQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFReCmIsQData C
open Classical in
noncomputable abbrev JFReCmIsQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFReCmIsQInputOf C) : Prop := letI := S.d; letI := S.e; letI := S.q; letI := S.w; letI := S.a; letI := S.b; (MorphismProperty.Comma.homFromCommaOfIsIso (X := S.X) (Y := S.Y) S.i.hom).hom = S.i.hom
end RestrictedCommaIsomorphismValues
section ClassifierProjectionValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFClPrVaQData (C : Type) [Leanify.Types.SmallCategory C] where
  [p : HasPullbacks C]
  Ω : C
  h : SubobjectRepresentableBy Ω
  U : C
  X : C
  m : U ⟶ X
  [i : Mono m]
abbrev JFClPrVaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFClPrVaQData C
open Classical in
noncomputable abbrev JFClPrVaQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFClPrVaQInputOf C) : S.U ⟶ (letI := S.p; Subobject.underlying.obj S.h.Ω₀) := letI := S.p; letI := S.i; S.h.π S.m
open Classical in
noncomputable abbrev JFClPrVaQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFClPrVaQInputOf C) : S.U ⟶ (letI := S.p; Subobject.underlying.obj S.h.Ω₀) := letI := S.p; letI := S.i; (S.h.iso S.m).hom.hom.left ≫ Subobject.pullbackπ (S.h.χ S.m) S.h.Ω₀
end ClassifierProjectionValues
section MonPointwiseCarriers
open CategoryTheory CategoryTheory.Limits Opposite
structure JFMonPwCrQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : CategoryTheory.SmallCategory D]
  [m : MonoidalCategory D]
  F : C ⥤ Mon D
  X : C
abbrev JFMonPwCrQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFMonPwCrQData C
open Classical in
noncomputable abbrev JFMonPwCrQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFMonPwCrQInputOf C) : Prop := letI := S.d; letI := S.m; (Monoidal.MonFunctorCategoryEquivalence.inverseObj S.F).X.obj S.X = (S.F.obj S.X).X
end MonPointwiseCarriers
section ComonPointwiseCarriers
open CategoryTheory CategoryTheory.Limits Opposite
structure JFComonPwCrQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : CategoryTheory.SmallCategory D]
  [m : MonoidalCategory D]
  F : C ⥤ Comon D
  X : C
abbrev JFComonPwCrQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFComonPwCrQData C
open Classical in
noncomputable abbrev JFComonPwCrQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFComonPwCrQInputOf C) : Prop := letI := S.d; letI := S.m; (Monoidal.ComonFunctorCategoryEquivalence.inverseObj S.F).X.obj S.X = (S.F.obj S.X).X
end ComonPointwiseCarriers
section SingleObjectMonoidalArrows
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSiMoArQData (C : Type) [Leanify.Types.SmallCategory C] where
  [m : MonoidalCategory C]
  X : C
  Y : C
  f : X ⟶ Y
abbrev JFSiMoArQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSiMoArQData C
open Classical in
noncomputable abbrev JFSiMoArQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSiMoArQInputOf C) : S.X ⟶ S.Y := letI := S.m; (MonoidalSingleObj.endMonoidalStarFunctor C).map (X := S.X) (Y := S.Y) S.f
open Classical in
noncomputable abbrev JFSiMoArQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSiMoArQInputOf C) : S.X ⟶ S.Y := S.f
end SingleObjectMonoidalArrows
section NestedUpperTruncations
open CategoryTheory CategoryTheory.Limits Opposite
open Classical in
noncomputable abbrev JFNeUpTrQIsoOf {C : Type} [Leanify.Types.SmallCategory C] [Preadditive C] [HasZeroObject C] [Leanify.Types.PretriangulatedCat C] (S : JFNeExTrQInputOf C) : (S.t.eTruncGE.obj S.a).obj S.X ⟶ (S.t.eTruncGE.obj S.a).obj ((S.t.eTruncGE.obj S.b).obj S.X) := letI := S.tri; (S.t.eTruncGEIsoGEGE S.b S.a S.h).hom.app S.X
open Classical in
noncomputable abbrev JFNeUpTrQMapOf {C : Type} [Leanify.Types.SmallCategory C] [Preadditive C] [HasZeroObject C] [Leanify.Types.PretriangulatedCat C] (S : JFNeExTrQInputOf C) : (S.t.eTruncGE.obj S.a).obj S.X ⟶ (S.t.eTruncGE.obj S.a).obj ((S.t.eTruncGE.obj S.b).obj S.X) := (S.t.eTruncGE.obj S.a).map ((S.t.eTruncGEπ S.b).app S.X)
end NestedUpperTruncations
section OctahedralTriangles
open CategoryTheory CategoryTheory.Limits Opposite
open Classical in
noncomputable abbrev JFOcTrFaQConeOf {C : Type} [Leanify.Types.SmallCategory C] [Preadditive C] [HasZeroObject C] [Leanify.Types.PretriangulatedCat C] (S : JFHShConeOf C) : Prop := S.o.triangle ∈ distTriang C
open Classical in
noncomputable abbrev JFOcTrFaQFibreOf {C : Type} [Leanify.Types.SmallCategory C] [Preadditive C] [HasZeroObject C] [Leanify.Types.PretriangulatedCat C] (S : JFHShFibreOf C) : Prop := S.o.triangle ∈ distTriang C
end OctahedralTriangles
section OppositeAdjointQuadruples
open CategoryTheory CategoryTheory.Limits Opposite
open Classical in
noncomputable abbrev JFOppAdQuQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFDBdQuadOf C) : Prop := let q := S.2.2.2.2.2; q.op.adj₁ = q.adj₃.op ∧ q.op.adj₃ = q.adj₁.op
end OppositeAdjointQuadruples
section MatrixBiproductRecovery
open CategoryTheory CategoryTheory.Limits Opposite
open Classical in
noncomputable abbrev JFMaBpRcQLawOf {C : Type} [Leanify.Types.SmallCategory C] [Preadditive C] (S : JFMatrixObjOf C) : Prop := let e := Mat_.isoBiproductEmbedding S; e.hom ≫ e.inv = 𝟙 S
end MatrixBiproductRecovery
section RingMatrixRecovery
open CategoryTheory CategoryTheory.Limits Opposite
open Classical in
noncomputable abbrev JFRiMaRcQLawOf {C : Type} [Ring C] (S : JFCRnMatOf C) : Prop := Nonempty (S ≅ (Mat.equivalenceSingleObjInverse C).obj ((Mat.equivalenceSingleObj C).functor.obj S))
end RingMatrixRecovery
section AdjunctionIsoComponentValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFAdIsCpQData (C : Type) [Leanify.Types.SmallBicategory C] where
  X : Bicategory.Adj C
  Y : Bicategory.Adj C
  f : X ⟶ Y
  g : X ⟶ Y
  l : f.l ≅ g.l
  r : g.r ≅ f.r
  h : Bicategory.conjugateEquiv g.adj f.adj l.hom = r.hom
abbrev JFAdIsCpQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFAdIsCpQData C
open Classical in
noncomputable abbrev JFAdIsCpQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFAdIsCpQInputOf C) : Prop := (Bicategory.Adj.forget₁ (B := C)).map₂ (Bicategory.Adj.iso₂Mk (α := S.f) (β := S.g) S.l S.r S.h).hom = S.l.hom
end AdjunctionIsoComponentValues
section CoproductFamilyValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCpFaVaQData (C : Type) [Leanify.Types.SmallCategory C] where
  P : ObjectProperty C
  X : C
  i : CostructuredArrow P.ι X
abbrev JFCpFaVaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCpFaVaQData C
open Classical in
noncomputable abbrev JFCpFaVaQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCpFaVaQInputOf C) : Prop := S.P.coproductFromFamily S.X S.i = S.i.left.obj
end CoproductFamilyValues
section GradedTrifunctorEvaluation
open CategoryTheory CategoryTheory.Limits Opposite
structure JFGrTrEvQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Type
  [a : CategoryTheory.SmallCategory A]
  B : Type
  [b : CategoryTheory.SmallCategory B]
  D : Type
  [d : CategoryTheory.SmallCategory D]
  I : Type
  J : Type
  K : Type
  F : A ⥤ B ⥤ D ⥤ C
  X : GradedObject I A
  Y : GradedObject J B
  Z : GradedObject K D
  i : I
  j : J
  k : K
abbrev JFGrTrEvQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFGrTrEvQData C
open Classical in
noncomputable abbrev JFGrTrEvQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFGrTrEvQInputOf C) : Prop := letI := S.a; letI := S.b; letI := S.d; (((GradedObject.mapTrifunctorObj S.F S.X S.J S.K).obj S.Y).obj S.Z) (S.i,S.j,S.k) = ((S.F.obj (S.X S.i)).obj (S.Y S.j)).obj (S.Z S.k)
end GradedTrifunctorEvaluation
section GradedSummandValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFGrSmVaQData (C : Type) [Leanify.Types.SmallCategory C] where
  [z : HasZeroMorphisms C]
  I : Type
  J : Type
  [d : DecidableEq J]
  p : I → J
  X : GradedObject I C
  [h : X.HasMap p]
  i : I
abbrev JFGrSmVaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFGrSmVaQData C
open Classical in
noncomputable abbrev JFGrSmVaQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFGrSmVaQInputOf C) : Prop := letI := S.z; letI := S.d; letI := S.h; S.X.ιMapObjOrZero S.p S.i (S.p S.i) = S.X.ιMapObj S.p S.i (S.p S.i) rfl
end GradedSummandValues
section GradedBraidingRecovery
open CategoryTheory CategoryTheory.Limits Opposite
structure JFGrBrRcQData (C : Type) [Leanify.Types.SmallCategory C] where
  [m : MonoidalCategory C]
  [b : BraidedCategory C]
  I : Type
  [i : AddCommMonoid I]
  X : GradedObject I C
  Y : GradedObject I C
  [h : GradedObject.HasTensor X Y]
  [k : GradedObject.HasTensor Y X]
abbrev JFGrBrRcQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFGrBrRcQData C
open Classical in
noncomputable abbrev JFGrBrRcQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFGrBrRcQInputOf C) : Prop := letI := S.m; letI := S.b; letI := S.i; letI := S.h; letI := S.k; let e := GradedObject.Monoidal.braiding S.X S.Y; e.hom ≫ e.inv = 𝟙 _
end GradedBraidingRecovery
section GluingDiagramRecovery
open CategoryTheory CategoryTheory.Limits Opposite
structure JFGlDiRcQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : CategoryTheory.SmallCategory D]
  G : GlueData C
  F : C ⥤ D
  [h : ∀ i j k, PreservesLimit (cospan (G.f i j) (G.f i k)) F]
  i : WalkingMultispan (.prod G.J)
abbrev JFGlDiRcQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFGlDiRcQData C
open Classical in
noncomputable abbrev JFGlDiRcQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFGlDiRcQInputOf C) : Prop := letI := S.d; letI := S.h; let e := S.G.diagramIso S.F; e.hom.app S.i ≫ e.inv.app S.i = 𝟙 _
end GluingDiagramRecovery
section ShiftedBifunctorIdentityValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFShBiIdQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Type
  [a : CategoryTheory.SmallCategory A]
  B : Type
  [b : CategoryTheory.SmallCategory B]
  M : Type
  [m : AddCommMonoid M]
  [x : HasShift A M]
  [y : HasShift B M]
  [z : HasShift C M]
  H : CommShift₂Setup C M
  F : A ⥤ B ⥤ C
  [p : F.CommShift₂ H]
abbrev JFShBiIdQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFShBiIdQData C
open Classical in
noncomputable abbrev JFShBiIdQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFShBiIdQInputOf C) : Prop := letI := S.a; letI := S.b; letI := S.m; letI := S.x; letI := S.y; letI := S.z; letI := S.p; NatTrans.CommShift₂ (𝟙 S.F) S.H
end ShiftedBifunctorIdentityValues
section AdditiveBundleValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFAdBuVaQData (C : Type) [Leanify.Types.SmallCategory C] where
  [p : Preadditive C]
  D : Type
  [d : CategoryTheory.SmallCategory D]
  [q : Preadditive D]
  F : C ⥤ D
  [a : F.Additive]
  X : C
  Y : C
  f : X ⟶ Y
abbrev JFAdBuVaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFAdBuVaQData C
open Classical in
noncomputable abbrev JFAdBuVaQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFAdBuVaQInputOf C) : Prop := letI := S.p; letI := S.d; letI := S.q; letI := S.a; (AdditiveFunctor.of S.F).1.map S.f = S.F.map S.f
end AdditiveBundleValues
section RefinementMultiforkProjections
open CategoryTheory CategoryTheory.Limits Opposite
structure JFRfMfPrQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : CategoryTheory.SmallCategory D]
  X : C
  E : PreOneHypercover.{0} X
  F : PreOneHypercover.{0} X
  f : E.Hom F
  P : Cᵒᵖ ⥤ D
  A : Multifork (E.multicospanIndex P)
  h : IsLimit A
  B : Multifork (F.multicospanIndex P)
  i : E.I₀
abbrev JFRfMfPrQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFRfMfPrQData C
open Classical in
noncomputable abbrev JFRfMfPrQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFRfMfPrQInputOf C) : Prop := letI := S.d; S.f.mapMultiforkOfIsLimit S.P S.h S.B ≫ S.A.ι S.i = S.B.ι (S.f.s₀ S.i) ≫ S.P.map (S.f.h₀ S.i).op
end RefinementMultiforkProjections
section CechCoproductComparisons
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCeCpCmQData (C : Type) [Leanify.Types.SmallCategory C] where
  [p : HasFiniteProducts C]
  U : FormalCoproduct.{0} C
  T : C
  h : IsTerminal T
  n : SimplexCategoryᵒᵖ
abbrev JFCeCpCmQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCeCpCmQData C
open Classical in
noncomputable abbrev JFCeCpCmQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCeCpCmQInputOf C) : Prop := letI := S.p; let e := S.U.cechIsoCechNerveApp S.h S.n; e.hom ≫ e.inv = 𝟙 _
end CechCoproductComparisons
section IndParallelPairProjections
open CategoryTheory CategoryTheory.Limits Opposite
structure JFInPaPrQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Cᵒᵖ ⥤ Type
  B : Cᵒᵖ ⥤ Type
  f : A ⟶ B
  g : A ⟶ B
  P : IndObjectPresentation A
  Q : IndObjectPresentation B
  i : NonemptyParallelPairPresentationAux.K f g P Q
abbrev JFInPaPrQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFInPaPrQData C
open Classical in
noncomputable abbrev JFInPaPrQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFInPaPrQInputOf C) : Prop := (NonemptyParallelPairPresentationAux.F₁ S.f S.g S.P S.Q).obj S.i = S.P.F.obj S.i.left ∧ (NonemptyParallelPairPresentationAux.F₂ S.f S.g S.P S.Q).obj S.i = S.Q.F.obj S.i.right
end IndParallelPairProjections
section PresheafInterchangeValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPrInVaQData (C : Type) [Leanify.Types.SmallCategory C] where
  [c : HasFiniteColimits C]
  A : Cᵒᵖ ⥤ Type
  J : Type
  [j : CategoryTheory.SmallCategory J]
  [h : FinCategory J]
  K : J ⥤ Cᵒᵖ
  i : J
  X : CostructuredArrow yoneda A
abbrev JFPrInVaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFPrInVaQData C
open Classical in
noncomputable abbrev JFPrInVaQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPrInVaQInputOf C) : Prop := letI := S.c; letI := S.j; letI := S.h; ((PreservesFiniteLimitsOfIsFilteredCostructuredArrowYonedaAux.functorToInterchange S.A S.K).obj S.i).obj S.X = ((S.K.obj S.i).unop ⟶ S.X.left)
end PresheafInterchangeValues
section GrothendieckColimitRecovery
open CategoryTheory CategoryTheory.Limits Opposite
structure JFGrClRcQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : CategoryTheory.SmallCategory D]
  [h : HasColimits D]
  F : C ⥤ Cat.{0,0}
  G : Grothendieck F ⥤ D
abbrev JFGrClRcQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFGrClRcQData C
open Classical in
noncomputable abbrev JFGrClRcQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFGrClRcQInputOf C) : Prop := letI := S.d; letI := S.h; let e := colimitFiberwiseColimitIso S.G; e.hom ≫ e.inv = 𝟙 _
end GrothendieckColimitRecovery
section PrelaxHomFunctorActions
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPrHoAcQData (C : Type) [Leanify.Types.SmallBicategory C] where
  D : Type
  [h : Bicategory.{0,0} D]
  F : C → D
  H : ∀ a b, (a ⟶ b) ⥤ (F a ⟶ F b)
  X : C
  Y : C
  f : X ⟶ Y
  g : X ⟶ Y
  t : f ⟶ g
abbrev JFPrHoAcQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFPrHoAcQData C
open Classical in
noncomputable abbrev JFPrHoAcQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFPrHoAcQInputOf C) : Prop := letI := S.h; (PrelaxFunctor.mkOfHomFunctors S.F S.H).map₂ S.t = (S.H S.X S.Y).map S.t
end PrelaxHomFunctorActions
section CartesianLiftBaseValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCaLiBaQData (C : Type) [Leanify.Types.SmallCategory C] where
  F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{0,0}
  X : C
  Y : C
  f : X ⟶ Y
  a : F.obj (.mk (op Y))
abbrev JFCaLiBaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCaLiBaQData C
open Classical in
noncomputable abbrev JFCaLiBaQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCaLiBaQInputOf C) : Prop := (Pseudofunctor.CoGrothendieck.domainCartesianLift (F := S.F) S.a S.f).base = S.X
end CartesianLiftBaseValues
section PointedGaloisSystemValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPtGaSyQData (C : Type) [Leanify.Types.SmallCategory C] where
  [g : GaloisCategory C]
  F : C ⥤ FintypeCat.{0}
  [h : PreGaloisCategory.FiberFunctor F]
  A : PreGaloisCategory.PointedGaloisObject F
abbrev JFPtGaSyQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFPtGaSyQData C
open Classical in
noncomputable abbrev JFPtGaSyQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPtGaSyQInputOf C) : Prop := letI := S.g; letI := S.h; (PreGaloisCategory.autGaloisSystem S.F).obj S.A = GrpCat.of (Aut (S.A : C))
end PointedGaloisSystemValues
section AdjoinedEndpointFunctorValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFAdEnFuQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : CategoryTheory.SmallCategory D]
  F : C ⥤ D
  X : C
abbrev JFAdEnFuQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFAdEnFuQData C
open Classical in
noncomputable abbrev JFAdEnFuQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFAdEnFuQInputOf C) : Prop := letI := S.d; (WithInitial.prelaxfunctor.map S.F.toCatHom).toFunctor.obj (.of S.X) = WithInitial.of (S.F.obj S.X) ∧ (WithTerminal.prelaxfunctor.map S.F.toCatHom).toFunctor.obj (.of S.X) = WithTerminal.of (S.F.obj S.X)
end AdjoinedEndpointFunctorValues
section SumAssociationRestrictions
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSuAsRsQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Type
  [a : CategoryTheory.SmallCategory A]
  B : Type
  [b : CategoryTheory.SmallCategory B]
  D : Type
  [d : CategoryTheory.SmallCategory D]
  F : ((A ⊕ B) ⊕ D) ⥤ C
abbrev JFSuAsRsQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSuAsRsQData C
open Classical in
noncomputable abbrev JFSuAsRsQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSuAsRsQInputOf C) : Prop := letI := S.a; letI := S.b; letI := S.d; let e := Sum.associativityFunctorEquivNaturalityFunctorIso (A := S.A) (A' := S.B) (B := C) S.D; e.hom.app S.F ≫ e.inv.app S.F = 𝟙 _
end SumAssociationRestrictions
section SheafCoyonedaRestriction
open CategoryTheory CategoryTheory.Limits Opposite
structure JFShCoYrQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Type
  [a : CategoryTheory.SmallCategory A]
  J : GrothendieckTopology C
  X : Sheaf J A
  Y : Sheaf J A
abbrev JFShCoYrQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFShCoYrQData C
open Classical in
noncomputable abbrev JFShCoYrQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFShCoYrQInputOf C) : Prop := letI := S.a; let e := sheafToPresheafCompCoyonedaCompWhiskeringLeftSheafToPresheaf (J := S.J) (A := S.A); (e.hom.app (op S.X)).app S.Y ≫ (e.inv.app (op S.X)).app S.Y = 𝟙 _
end SheafCoyonedaRestriction
section ShrunkGroupYonedaValues
open CategoryTheory CategoryTheory.Limits Opposite CategoryTheory.MonObj
structure JFShGrYoQData (C : Type) [Leanify.Types.SmallCategory C] where
  [m : CartesianMonoidalCategory C]
  M : Grp C
  X : C
  Y : C
  f : Y ⟶ M.X
  g : X ⟶ Y
abbrev JFShGrYoQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFShGrYoQData C
open Classical in
noncomputable abbrev JFShGrYoQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFShGrYoQInputOf C) : Prop := letI := S.m; shrinkYonedaGrpObjObjEquiv.{0}.symm (S.g ≫ S.f) = (shrinkYonedaGrp.{0}.obj S.M).map S.g.op (shrinkYonedaGrpObjObjEquiv.symm S.f)
end ShrunkGroupYonedaValues
section SingleObjectHomomorphismValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSiObHoVQData (C : Type) [Monoid C] where
  N : Type
  [h : Monoid N]
  e : C →* N
  x : C
abbrev JFSiObHoVQInputOf (C : Type) [Monoid C] := JFSiObHoVQData C
open Classical in
noncomputable abbrev JFSiObHoVQLawOf {C : Type} [Monoid C] (S : JFSiObHoVQInputOf C) : Prop := letI := S.h; S.e.toFunctor.map (SingleObj.toEnd C S.x) = SingleObj.toEnd S.N (S.e S.x)
end SingleObjectHomomorphismValues
section FreeReflexiveExtensionValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFFrRfExQData (C : Type) [Leanify.Types.SmallCategory C] where
  V : Type
  [h : ReflQuiver.{1} V]
  F : ReflPrefunctor V C
  X : V
  Y : V
  f : X ⟶ Y
abbrev JFFrRfExQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFFrRfExQData C
open Classical in
noncomputable abbrev JFFrRfExQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFrRfExQInputOf C) : Prop := letI := S.h; (Cat.FreeRefl.lift S.F).map ((Cat.toFreeRefl S.V).map S.f) = S.F.map S.f
end FreeReflexiveExtensionValues
section FreeReflexiveMapValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFFrRfMpQData (C : Type) [Leanify.Types.SmallCategory C] where
  V : Type
  [h : ReflQuiver.{1} V]
  F : ReflPrefunctor C V
  X : C
  Y : C
  f : X ⟶ Y
abbrev JFFrRfMpQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFFrRfMpQData C
open Classical in
noncomputable abbrev JFFrRfMpQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFrRfMpQInputOf C) : Prop := letI := S.h; (Cat.freeReflMap S.F).map ((Cat.toFreeRefl C).map S.f) = (Cat.toFreeRefl S.V).map (S.F.map S.f)
end FreeReflexiveMapValues
section CommaProjectionComposites
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCmPrCmQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Type
  [a : CategoryTheory.SmallCategory A]
  B : Type
  [b : CategoryTheory.SmallCategory B]
  L : A ⥤ C
  R : B ⥤ C
  Y : B
  X : CostructuredArrow (Comma.snd L R) Y
abbrev JFCmPrCmQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCmPrCmQData C
open Classical in
noncomputable abbrev JFCmPrCmQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCmPrCmQInputOf C) : (letI := S.a; letI := S.b; S.L.obj S.X.left.left) ⟶ (letI := S.b; S.R.obj S.Y) := letI := S.a; letI := S.b; ((Comma.costructuredArrowSndProj S.L S.R S.Y).obj S.X).hom
open Classical in
noncomputable abbrev JFCmPrCmQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCmPrCmQInputOf C) : (letI := S.a; letI := S.b; S.L.obj S.X.left.left) ⟶ (letI := S.b; S.R.obj S.Y) := letI := S.a; letI := S.b; S.X.left.hom ≫ S.R.map S.X.hom
end CommaProjectionComposites
section CostructuredProductRecovery
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCoPrRcQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : CategoryTheory.SmallCategory D]
  A : Type
  [a : CategoryTheory.SmallCategory A]
  B : Type
  [b : CategoryTheory.SmallCategory B]
  F : C ⥤ A
  G : D ⥤ B
  X : A
  Y : B
  L : CostructuredArrow F X
  R : CostructuredArrow G Y
abbrev JFCoPrRcQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCoPrRcQData C
open Classical in
noncomputable abbrev JFCoPrRcQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCoPrRcQInputOf C) : Prop := letI := S.d; letI := S.a; letI := S.b; (CostructuredArrow.prodFunctor S.F S.G S.X S.Y).obj ((CostructuredArrow.prodInverse S.F S.G S.X S.Y).obj (S.L,S.R)) = (S.L,S.R)
end CostructuredProductRecovery
section SuccessorStringComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSuStCpQData (C : Type) [Leanify.Types.SmallCategory C] where
  n : ℕ
  F : ComposableArrows C (n+1)
  G : ComposableArrows C (n+1)
  f : F.obj' 0 ⟶ G.obj' 0
  g : F.δ₀ ⟶ G.δ₀
  w : F.map' 0 1 ≫ ComposableArrows.app' g 0 = f ≫ G.map' 0 1
abbrev JFSuStCpQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSuStCpQData C
open Classical in
noncomputable abbrev JFSuStCpQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSuStCpQInputOf C) : Prop := (ComposableArrows.homMkSucc (F := S.F) (G := S.G) S.f S.g S.w).app 0 = S.f
end SuccessorStringComponents
section AlgebraNaturalEqualityValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFAlgNaEqQData (C : Type) [Leanify.Types.SmallCategory C] where
  F : C ⥤ C
  G : C ⥤ C
  a : F ⟶ G
  b : F ⟶ G
  e : a = b
  X : Endofunctor.Algebra G
abbrev JFAlgNaEqQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFAlgNaEqQData C
open Classical in
noncomputable abbrev JFAlgNaEqQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFAlgNaEqQInputOf C) : S.X.1 ⟶ S.X.1 := ((Endofunctor.Algebra.functorOfNatTransEq S.e).hom.app S.X).f
open Classical in
noncomputable abbrev JFAlgNaEqQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFAlgNaEqQInputOf C) : S.X.1 ⟶ S.X.1 := 𝟙 S.X.1
end AlgebraNaturalEqualityValues
section CoalgebraNaturalEqualityValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCoaNaEqQData (C : Type) [Leanify.Types.SmallCategory C] where
  F : C ⥤ C
  G : C ⥤ C
  a : F ⟶ G
  b : F ⟶ G
  e : a = b
  X : Endofunctor.Coalgebra F
abbrev JFCoaNaEqQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCoaNaEqQData C
open Classical in
noncomputable abbrev JFCoaNaEqQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCoaNaEqQInputOf C) : S.X.1 ⟶ S.X.1 := ((Endofunctor.Coalgebra.functorOfNatTransEq S.e).hom.app S.X).f
open Classical in
noncomputable abbrev JFCoaNaEqQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCoaNaEqQInputOf C) : S.X.1 ⟶ S.X.1 := 𝟙 S.X.1
end CoalgebraNaturalEqualityValues
section InducedEquivalenceValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFInEqVaQData (C : Type) [Leanify.Types.SmallCategory C] where
  T : Type
  e : T ≃ C
  X : C
abbrev JFInEqVaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFInEqVaQData C
open Classical in
noncomputable abbrev JFInEqVaQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFInEqVaQInputOf C) : Prop := let p := Equivalence.induced S.e; p.functor.obj (p.inverse.obj S.X) = S.X
end InducedEquivalenceValues
section GrothendieckElementRecovery
open CategoryTheory CategoryTheory.Limits Opposite
structure JFGrElRcQData (C : Type) [Leanify.Types.SmallCategory C] where
  F : C ⥤ Type
  X : F.Elements
abbrev JFGrElRcQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFGrElRcQData C
open Classical in
noncomputable abbrev JFGrElRcQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFGrElRcQInputOf C) : Prop := (Grothendieck.grothendieckTypeToCatFunctor S.F).obj ((Grothendieck.grothendieckTypeToCatInverse S.F).obj S.X) = S.X
end GrothendieckElementRecovery
section GrothendieckFiberUniverseComparison
open CategoryTheory CategoryTheory.Limits Opposite
structure JFGrBaChQData (C : Type) [Leanify.Types.SmallCategory C] where
  F : C ⥤ Cat.{0,0}
  X : Grothendieck F
abbrev JFGrBaChQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFGrBaChQData C
open Classical in
noncomputable abbrev JFGrBaChQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFGrBaChQInputOf C) : Prop := let e := Grothendieck.compAsSmallFunctorEquivalence.{0} S.F; (Grothendieck.forget _).obj (e.inverse.obj S.X) = S.X.base
end GrothendieckFiberUniverseComparison
section SumRestrictionRecovery
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSuRsRcQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Type
  [a : CategoryTheory.SmallCategory A]
  B : Type
  [b : CategoryTheory.SmallCategory B]
  F : (A ⊕ B) ⥤ C
  X : A ⊕ B
abbrev JFSuRsRcQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSuRsRcQData C
open Classical in
noncomputable abbrev JFSuRsRcQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSuRsRcQInputOf C) : Prop := letI := S.a; letI := S.b; (Functor.isoSum S.F).hom.app S.X ≫ (Functor.isoSum S.F).inv.app S.X = 𝟙 _
end SumRestrictionRecovery
section SetCoconePrecomposition
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSeCoPcQData (C : Type) [Leanify.Types.SmallCategory C] where
  F : C ⥤ Type
  G : C ⥤ Type
  T : Functor.CoconeTypes.{0} F
  a : ∀ i, G.obj i → F.obj i
  h : ∀ {i j} (f : i ⟶ j), a j ∘ G.map f = F.map f ∘ a i
  i : C
  x : G.obj i
abbrev JFSeCoPcQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSeCoPcQData C
open Classical in
noncomputable abbrev JFSeCoPcQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSeCoPcQInputOf C) : Prop := (S.T.precompose (G := S.G) S.a S.h).ι S.i S.x = S.T.ι S.i (S.a S.i S.x)
end SetCoconePrecomposition
section DifferentialObjectIsoValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFDfObIsQData (C : Type) [Leanify.Types.SmallCategory C] where
  S₀ : Type
  [a : AddMonoidWithOne S₀]
  [z : HasZeroMorphisms C]
  [h : HasShift C S₀]
  X : DifferentialObject S₀ C
  Y : DifferentialObject S₀ C
  e : X ≅ Y
abbrev JFDfObIsQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFDfObIsQData C
open Classical in
noncomputable abbrev JFDfObIsQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFDfObIsQInputOf C) : (letI := S.a; letI := S.z; letI := S.h; S.X.obj) ⟶ (letI := S.a; letI := S.z; letI := S.h; S.Y.obj) := letI := S.a; letI := S.z; letI := S.h; (DifferentialObject.isoApp S.e).hom
open Classical in
noncomputable abbrev JFDfObIsQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFDfObIsQInputOf C) : (letI := S.a; letI := S.z; letI := S.h; S.X.obj) ⟶ (letI := S.a; letI := S.z; letI := S.h; S.Y.obj) := letI := S.a; letI := S.z; letI := S.h; S.e.hom.f
end DifferentialObjectIsoValues
section DenseRestrictionEquivalences
open CategoryTheory CategoryTheory.Limits Opposite
structure JFDnRsEqQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : CategoryTheory.SmallCategory D]
  A : Type
  [a : CategoryTheory.SmallCategory A]
  J : GrothendieckTopology C
  K : GrothendieckTopology D
  G : C ⥤ D
  [b : G.IsDenseSubsite J K]
  [e : (G.sheafPushforwardContinuous A J K).IsEquivalence]
  P : Sheaf K A
abbrev JFDnRsEqQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFDnRsEqQData C
open Classical in
noncomputable abbrev JFDnRsEqQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFDnRsEqQInputOf C) : Prop := letI := S.d; letI := S.a; letI := S.b; letI := S.e; (Functor.IsDenseSubsite.sheafEquiv S.J S.K S.G S.A).inverse.obj S.P = (S.G.sheafPushforwardContinuous S.A S.J S.K).obj S.P
end DenseRestrictionEquivalences
section SiteEquivalenceRecovery
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSiEqRcQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : CategoryTheory.SmallCategory D]
  A : Type
  [a : CategoryTheory.SmallCategory A]
  J : GrothendieckTopology C
  K : GrothendieckTopology D
  e : C ≌ D
  [b : e.inverse.IsDenseSubsite K J]
  P : Sheaf J A
abbrev JFSiEqRcQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSiEqRcQData C
open Classical in
noncomputable abbrev JFSiEqRcQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSiEqRcQInputOf C) : Prop := letI := S.d; letI := S.a; letI := S.b; let e := S.e.sheafCongr S.J S.K S.A; Nonempty (S.P ≅ e.inverse.obj (e.functor.obj S.P))
end SiteEquivalenceRecovery
section BeckForkStructureMaps
open CategoryTheory CategoryTheory.Limits Opposite
structure JFBeFoSmQData (C : Type) [Leanify.Types.SmallCategory C] where
  T : CategoryTheory.Comonad C
  X : T.Coalgebra
abbrev JFBeFoSmQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFBeFoSmQData C
open Classical in
noncomputable abbrev JFBeFoSmQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFBeFoSmQInputOf C) : Prop := (Comonad.beckFork S.X).ι = S.X.a
end BeckForkStructureMaps
section EnrichedForgetfulArrowRecovery
open CategoryTheory CategoryTheory.Limits Opposite
structure JFEnFgArQData (C : Type) [Leanify.Types.SmallCategory C] where
  V : Type
  [v : CategoryTheory.SmallCategory V]
  [m : MonoidalCategory V]
  [e : EnrichedOrdinaryCategory V C]
  X : C
  Y : C
  f : X ⟶ Y
abbrev JFEnFgArQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFEnFgArQData C
open Classical in
noncomputable abbrev JFEnFgArQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFEnFgArQInputOf C) : Prop := letI := S.v; letI := S.m; letI := S.e; (ForgetEnrichment.equivFunctor S.V C).map ((ForgetEnrichment.equivInverse S.V C).map S.f) = S.f
end EnrichedForgetfulArrowRecovery
section BimoduleAssociativityRecovery
open CategoryTheory CategoryTheory.Limits Opposite
structure JFBiAcRcQData (C : Type) [Leanify.Types.SmallCategory C] where
  [m : MonoidalCategory C]
  [h : HasCoequalizers C]
  [l : ∀ X : C, PreservesColimitsOfSize.{0,0} (MonoidalCategory.tensorLeft X)]
  [r : ∀ X : C, PreservesColimitsOfSize.{0,0} (MonoidalCategory.tensorRight X)]
  A : Mon C
  B : Mon C
  D : Mon C
  E : Mon C
  P : Bimod A B
  Q : Bimod B D
  R : Bimod D E
abbrev JFBiAcRcQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFBiAcRcQData C
open Classical in
noncomputable abbrev JFBiAcRcQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFBiAcRcQInputOf C) : Prop := letI := S.m; letI := S.h; letI := S.l; letI := S.r; let e := Bimod.associatorBimod S.P S.Q S.R; e.hom ≫ e.inv = 𝟙 _
end BimoduleAssociativityRecovery
section GradedTensorWhiskerings
open CategoryTheory CategoryTheory.Limits Opposite
structure JFGrTeWhQData (C : Type) [Leanify.Types.SmallCategory C] where
  [m : MonoidalCategory C]
  I : Type
  [i : AddCommMonoid I]
  X : GradedObject I C
  Y : GradedObject I C
  A : GradedObject I C
  B : GradedObject I C
  f : X ⟶ Y
  g : A ⟶ B
  [h : GradedObject.HasTensor X A]
  [j : GradedObject.HasTensor Y B]
  [k : GradedObject.HasTensor Y A]
abbrev JFGrTeWhQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFGrTeWhQData C
open Classical in
noncomputable abbrev JFGrTeWhQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFGrTeWhQInputOf C) : Prop := letI := S.m; letI := S.i; letI := S.h; letI := S.j; letI := S.k; GradedObject.Monoidal.tensorHom S.f S.g = GradedObject.Monoidal.whiskerRight S.f S.A ≫ GradedObject.Monoidal.whiskerLeft S.Y S.g
end GradedTensorWhiskerings
section MonNaturalIsomorphismValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFMonNaIsQData (C : Type) [Leanify.Types.SmallCategory C] where
  [m : MonoidalCategory C]
  D : Type
  [d : CategoryTheory.SmallCategory D]
  [k : MonoidalCategory D]
  F : C ⥤ D
  G : C ⥤ D
  [f : F.LaxMonoidal]
  [g : G.LaxMonoidal]
  e : F ≅ G
  [h : NatTrans.IsMonoidal e.hom]
  X : Mon C
abbrev JFMonNaIsQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFMonNaIsQData C
open Classical in
noncomputable abbrev JFMonNaIsQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFMonNaIsQInputOf C) : Prop := letI := S.m; letI := S.d; letI := S.k; letI := S.f; letI := S.g; letI := S.h; ((Functor.mapMonNatIso S.e).hom.app S.X).hom = S.e.hom.app S.X.X
end MonNaturalIsomorphismValues

section
open Bundle
open scoped Bundle
structure JBLinearChartSampleOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  B : TopCat.{0}
  ι : Type
  Z : VectorBundleCore ℝ B E ι
  b : B
  i : ι
  j : ι
  hi : b ∈ Z.baseSet i
  hj : b ∈ Z.baseSet j
  L : E →L[ℝ] E
  v : E
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBLinearChartSampleValueOf (z : JBLinearChartSampleOf E) : E :=
  Bundle.Pretrivialization.continuousLinearMapCoordChange (RingHom.id ℝ) (z.Z.localTriv z.i) (z.Z.localTriv z.j) (z.Z.localTriv z.i) (z.Z.localTriv z.j) z.b z.L z.v
noncomputable abbrev JBLinearChartSampleBaseOf (z : JBLinearChartSampleOf E) : E :=
  (Bundle.Pretrivialization.continuousLinearMap (RingHom.id ℝ) (z.Z.localTriv z.j) (z.Z.localTriv z.j) ⟨z.b, (Bundle.Pretrivialization.continuousLinearMap (RingHom.id ℝ) (z.Z.localTriv z.i) (z.Z.localTriv z.i)).symm z.b z.L⟩).2 z.v
noncomputable abbrev JBLinearChartSampleDomainOf (z : JBLinearChartSampleOf E) : Prop :=
  z.b ∈ (Bundle.Pretrivialization.continuousLinearMap (RingHom.id ℝ) (z.Z.localTriv z.i) (z.Z.localTriv z.j)).baseSet
noncomputable abbrev JBLinearChartSampleOverlapOf (z : JBLinearChartSampleOf E) : Prop :=
  z.b ∈ (Bundle.Pretrivialization.continuousLinearMap (RingHom.id ℝ) (z.Z.localTriv z.i) (z.Z.localTriv z.i)).baseSet ∩ (Bundle.Pretrivialization.continuousLinearMap (RingHom.id ℝ) (z.Z.localTriv z.j) (z.Z.localTriv z.j)).baseSet
noncomputable abbrev JBLinearChartSampleAtlasOf (z : JBLinearChartSampleOf E) : Prop :=
  let _ : ∀ x : z.B, IsTopologicalAddGroup (z.Z.Fiber x) := fun _ => inferInstanceAs (IsTopologicalAddGroup E)
  let _ : ∀ x : z.B, ContinuousSMul ℝ (z.Z.Fiber x) := fun _ => inferInstanceAs (ContinuousSMul ℝ E)
  (Bundle.ContinuousLinearMap.vectorPrebundle (RingHom.id ℝ) E z.Z.Fiber E z.Z.Fiber).pretrivializationAt z.b = Bundle.Pretrivialization.continuousLinearMap (RingHom.id ℝ) (trivializationAt E z.Z.Fiber z.b) (trivializationAt E z.Z.Fiber z.b)
noncomputable abbrev JBLinearChartSampleCanonicalOf (z : JBLinearChartSampleOf E) : Prop :=
  let _ : ∀ x : z.B, IsTopologicalAddGroup (z.Z.Fiber x) := fun _ => inferInstanceAs (IsTopologicalAddGroup E)
  let _ : ∀ x : z.B, ContinuousSMul ℝ (z.Z.Fiber x) := fun _ => inferInstanceAs (ContinuousSMul ℝ E)
  trivializationAt (E →L[ℝ] E) (fun x => z.Z.Fiber x  →L[ℝ] z.Z.Fiber x) z.b = Bundle.Trivialization.continuousLinearMap (RingHom.id ℝ) (trivializationAt E z.Z.Fiber z.b) (trivializationAt E z.Z.Fiber z.b)
noncomputable abbrev JBLinearChartSampleBaseSetOf (z : JBLinearChartSampleOf E) : Prop :=
  let _ : ∀ x : z.B, IsTopologicalAddGroup (z.Z.Fiber x) := fun _ => inferInstanceAs (IsTopologicalAddGroup E)
  let _ : ∀ x : z.B, ContinuousSMul ℝ (z.Z.Fiber x) := fun _ => inferInstanceAs (ContinuousSMul ℝ E)
  (Bundle.Trivialization.continuousLinearMap (RingHom.id ℝ) (trivializationAt E z.Z.Fiber z.b) (trivializationAt E z.Z.Fiber z.b)).baseSet = (trivializationAt E z.Z.Fiber z.b).baseSet ∩ (trivializationAt E z.Z.Fiber z.b).baseSet

end
section
open Bundle
open scoped Bundle
structure JBAltChartSampleOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  B : TopCat.{0}
  ι : Type
  Z : VectorBundleCore ℝ B E ι
  b : B
  i : ι
  j : ι
  hi : b ∈ Z.baseSet i
  hj : b ∈ Z.baseSet j
  L : E [⋀^Fin 2]→L[ℝ] E
  v : Fin 2 → E
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBAltChartSampleValueOf (z : JBAltChartSampleOf E) : E :=
  Bundle.Pretrivialization.continuousAlternatingMapCoordChange ℝ (Fin 2) (z.Z.localTriv z.i) (z.Z.localTriv z.j) (z.Z.localTriv z.i) (z.Z.localTriv z.j) z.b z.L z.v
noncomputable abbrev JBAltChartSampleBaseOf (z : JBAltChartSampleOf E) : E :=
  (Bundle.Pretrivialization.continuousAlternatingMap ℝ (Fin 2) (z.Z.localTriv z.j) (z.Z.localTriv z.j) ⟨z.b, (Bundle.Pretrivialization.continuousAlternatingMap ℝ (Fin 2) (z.Z.localTriv z.i) (z.Z.localTriv z.i)).symm z.b z.L⟩).2 z.v
noncomputable abbrev JBAltChartSampleDomainOf (z : JBAltChartSampleOf E) : Prop :=
  z.b ∈ (Bundle.Pretrivialization.continuousAlternatingMap ℝ (Fin 2) (z.Z.localTriv z.i) (z.Z.localTriv z.j)).baseSet
noncomputable abbrev JBAltChartSampleOverlapOf (z : JBAltChartSampleOf E) : Prop :=
  z.b ∈ (Bundle.Pretrivialization.continuousAlternatingMap ℝ (Fin 2) (z.Z.localTriv z.i) (z.Z.localTriv z.i)).baseSet ∩ (Bundle.Pretrivialization.continuousAlternatingMap ℝ (Fin 2) (z.Z.localTriv z.j) (z.Z.localTriv z.j)).baseSet
noncomputable abbrev JBAltChartSampleAtlasOf (z : JBAltChartSampleOf E) : Prop :=
  let _ : ∀ x : z.B, IsTopologicalAddGroup (z.Z.Fiber x) := fun _ => inferInstanceAs (IsTopologicalAddGroup E)
  let _ : ∀ x : z.B, ContinuousSMul ℝ (z.Z.Fiber x) := fun _ => inferInstanceAs (ContinuousSMul ℝ E)
  (Bundle.ContinuousAlternatingMap.vectorPrebundle ℝ (Fin 2) E z.Z.Fiber E z.Z.Fiber).pretrivializationAt z.b = Bundle.Pretrivialization.continuousAlternatingMap ℝ (Fin 2) (trivializationAt E z.Z.Fiber z.b) (trivializationAt E z.Z.Fiber z.b)
noncomputable abbrev JBAltChartSampleCanonicalOf (z : JBAltChartSampleOf E) : Prop :=
  let _ : ∀ x : z.B, IsTopologicalAddGroup (z.Z.Fiber x) := fun _ => inferInstanceAs (IsTopologicalAddGroup E)
  let _ : ∀ x : z.B, ContinuousSMul ℝ (z.Z.Fiber x) := fun _ => inferInstanceAs (ContinuousSMul ℝ E)
  trivializationAt (E [⋀^Fin 2]→L[ℝ] E) (fun x => z.Z.Fiber x  [⋀^Fin 2]→L[ℝ] z.Z.Fiber x) z.b = Bundle.Trivialization.continuousAlternatingMap ℝ (Fin 2) (trivializationAt E z.Z.Fiber z.b) (trivializationAt E z.Z.Fiber z.b)
noncomputable abbrev JBAltChartSampleBaseSetOf (z : JBAltChartSampleOf E) : Prop :=
  let _ : ∀ x : z.B, IsTopologicalAddGroup (z.Z.Fiber x) := fun _ => inferInstanceAs (IsTopologicalAddGroup E)
  let _ : ∀ x : z.B, ContinuousSMul ℝ (z.Z.Fiber x) := fun _ => inferInstanceAs (ContinuousSMul ℝ E)
  (Bundle.Trivialization.continuousAlternatingMap ℝ (Fin 2) (trivializationAt E z.Z.Fiber z.b) (trivializationAt E z.Z.Fiber z.b)).baseSet = (trivializationAt E z.Z.Fiber z.b).baseSet ∩ (trivializationAt E z.Z.Fiber z.b).baseSet

end
section
open CliffordAlgebra
structure JBCliffordTransportOf where
  R : CommRingCat.{0}
  V : ModuleCat.{0} R
  Q : QuadraticForm R V
  e : Q.IsometryEquiv Q
  x : V
  y : V
  a : CliffordAlgebra Q
  w : CliffordAlgebra Q → ℝ
noncomputable abbrev JBCliffordTransportValueOf (z : JBCliffordTransportOf) : ℝ :=
  z.w (CliffordAlgebra.map z.e.toIsometry (ι z.Q z.x))
noncomputable abbrev JBCliffordTransportBaseOf (z : JBCliffordTransportOf) : ℝ :=
  z.w (ι z.Q (z.e z.x))
noncomputable abbrev JBCliffordTransportRelationOf (z : JBCliffordTransportOf) : Prop :=
  CliffordAlgebra.Rel z.Q (TensorAlgebra.ι z.R z.y * TensorAlgebra.ι z.R z.y) (algebraMap z.R _ (z.Q z.y))
noncomputable abbrev JBCliffordTransportTensorOf (z : JBCliffordTransportOf) : Prop :=
  TensorAlgebra.toClifford (Q := z.Q) (TensorAlgebra.ι z.R z.x) = ι z.Q z.x
noncomputable abbrev JBCliffordTransportLiftOf (z : JBCliffordTransportOf) : Prop :=
  let g := CliffordAlgebra.map z.e.toIsometry
  CliffordAlgebra.lift z.Q ⟨g.toLinearMap.comp (ι z.Q), comp_ι_sq_scalar g⟩ = g
noncomputable abbrev JBCliffordTransportEquivOf (z : JBCliffordTransportOf) : Prop :=
  let g := equivOfIsometry z.e
  g.symm (g z.a) = z.a
noncomputable abbrev JBCliffordTransportGradeOf (z : JBCliffordTransportOf) : Prop :=
  involuteEquiv (ι z.Q z.x) = -ι z.Q z.x
noncomputable abbrev JBCliffordTransportOppositeOf (z : JBCliffordTransportOf) : Prop :=
  reverseOp (ι z.Q z.y) = MulOpposite.op (ι z.Q z.y)
noncomputable abbrev JBCliffordTransportReverseOf (z : JBCliffordTransportOf) : Prop :=
  reverseEquiv (ι z.Q z.x) = ι z.Q z.x
noncomputable abbrev JBCliffordTransportRecoverOf (z : JBCliffordTransportOf) : Prop :=
  reverseOpEquiv.symm (reverseOpEquiv z.a) = z.a

end
section
open CliffordAlgebra
structure JBCliffordActionOf where
  R : CommRingCat.{0}
  V : ModuleCat.{0} R
  N : ModuleCat.{0} R
  Q : QuadraticForm R V
  F : V →ₗ[R] N →ₗ[R] N
  hF : ∀ v n, F v (F v n) = Q v • n
  G : V →ₗ[R] CliffordAlgebra Q × N →ₗ[R] N
  hG : ∀ v a n, G v (ι Q v * a, G v (a,n)) = Q v • n
  v : V
  n : N
  a : CliffordAlgebra Q
  b : CliffordAlgebra Q
  w : N → ℝ
noncomputable abbrev JBCliffordActionValueOf (z : JBCliffordActionOf) : ℝ :=
  z.w (foldr z.Q z.F z.hF z.n (ι z.Q z.v))
noncomputable abbrev JBCliffordActionBaseOf (z : JBCliffordActionOf) : ℝ :=
  z.w (z.F z.v z.n)
noncomputable abbrev JBCliffordActionRightOf (z : JBCliffordActionOf) : Prop :=
  foldr z.Q z.F z.hF z.n (z.a * z.b) = foldr z.Q z.F z.hF (foldr z.Q z.F z.hF z.n z.b) z.a
noncomputable abbrev JBCliffordActionLeftOf (z : JBCliffordActionOf) : Prop :=
  foldl z.Q z.F z.hF z.n (z.a * z.b) = foldl z.Q z.F z.hF (foldl z.Q z.F z.hF z.n z.a) z.b
noncomputable abbrev JBCliffordActionReverseOf (z : JBCliffordActionOf) : Prop :=
  foldl z.Q z.F z.hF z.n (reverse z.a) = foldr z.Q z.F z.hF z.n z.a
noncomputable abbrev JBCliffordActionExtendedOf (z : JBCliffordActionOf) : Prop :=
  foldr'Aux z.Q z.G z.v (z.a,z.n) = (ι z.Q z.v * z.a, z.G z.v (z.a,z.n))
noncomputable abbrev JBCliffordActionGeneratorOf (z : JBCliffordActionOf) : Prop :=
  foldr' z.Q z.G z.hG z.n (ι z.Q z.v) = z.G z.v (1,z.n)
noncomputable abbrev JBCliffordActionRecursiveOf (z : JBCliffordActionOf) : Prop :=
  foldr' z.Q z.G z.hG z.n (ι z.Q z.v * z.a) = z.G z.v (z.a,foldr' z.Q z.G z.hG z.n z.a)

end
section
open CliffordAlgebra
structure JBCliffordDeformOf where
  R : CommRingCat.{0}
  hR : Invertible (2 : R)
  V : ModuleCat.{0} R
  Q : QuadraticForm R V
  P : QuadraticForm R V
  B : LinearMap.BilinForm R V
  h : B.toQuadraticMap = P - Q
  d : Module.Dual R V
  x : V
  y : V
  a : CliffordAlgebra Q
  b : CliffordAlgebra Q
  w : CliffordAlgebra P → ℝ
noncomputable abbrev JBCliffordDeformValueOf (z : JBCliffordDeformOf) : ℝ :=
  z.w (changeForm z.h (ι z.Q z.x))
noncomputable abbrev JBCliffordDeformBaseOf (z : JBCliffordDeformOf) : ℝ :=
  z.w (ι z.P z.x)
noncomputable abbrev JBCliffordDeformProductOf (z : JBCliffordDeformOf) : Prop :=
  changeForm z.h (ι z.Q z.x * ι z.Q z.y) = ι z.P z.x * ι z.P z.y - algebraMap z.R _ (z.B z.x z.y)
noncomputable abbrev JBCliffordDeformInverseOf (z : JBCliffordDeformOf) : Prop :=
  (changeFormEquiv z.h).symm (changeForm z.h z.a) = z.a
noncomputable abbrev JBCliffordDeformContractOf (z : JBCliffordDeformOf) : Prop :=
  contractLeftAux z.Q z.d z.x (ι z.Q z.x * z.a, contractLeftAux z.Q z.d z.x (z.a,z.b)) = z.Q z.x • z.b
noncomputable abbrev JBCliffordDeformActionOf (z : JBCliffordDeformOf) : Prop :=
  changeFormAux z.Q z.B z.y (changeFormAux z.Q z.B z.y z.a) = (z.Q z.y - z.B z.y z.y) • z.a
noncomputable abbrev JBCliffordDeformExteriorOf (z : JBCliffordDeformOf) : Prop :=
  let _ := z.hR
  (equivExterior z.Q).symm (equivExterior z.Q z.b) = z.b

end
section
open CliffordAlgebra CliffordAlgebra.EquivEven
structure JBCliffordParityOf where
  R : CommRingCat.{0}
  V : ModuleCat.{0} R
  Q : QuadraticForm R V
  x : V
  y : V
  r : R
  s : R
  a : CliffordAlgebra Q
  b : CliffordAlgebra.even Q
  w : CliffordAlgebra Q → ℝ
noncomputable abbrev JBCliffordParityValueOf (z : JBCliffordParityOf) : ℝ :=
  z.w (ofEven z.Q (toEven z.Q z.a))
noncomputable abbrev JBCliffordParityBaseOf (z : JBCliffordParityOf) : ℝ :=
  z.w z.a
noncomputable abbrev JBCliffordParityGeneratorOf (z : JBCliffordParityOf) : Prop :=
  (toEven z.Q (ι z.Q z.x) : CliffordAlgebra (Q' z.Q)) = e0 z.Q * v z.Q z.x
noncomputable abbrev JBCliffordParityPairOf (z : JBCliffordParityOf) : Prop :=
  ofEven z.Q ((CliffordAlgebra.even.ι (Q' z.Q)).bilin (z.x,z.r) (z.y,z.s)) = (ι z.Q z.x + algebraMap z.R _ z.r) * (ι z.Q z.y - algebraMap z.R _ z.s)
noncomputable abbrev JBCliffordParityInvolutionOf (z : JBCliffordParityOf) : Prop :=
  (equivEven z.Q (reverse (involute z.a)) : CliffordAlgebra (Q' z.Q)) = reverse (Q := Q' z.Q) (equivEven z.Q z.a : CliffordAlgebra (Q' z.Q))
noncomputable abbrev JBCliffordParityNegateOf (z : JBCliffordParityOf) : Prop :=
  evenToNeg z.Q (-z.Q) rfl ((CliffordAlgebra.even.ι z.Q).bilin z.x z.y) = -(CliffordAlgebra.even.ι (-z.Q)).bilin z.x z.y
noncomputable abbrev JBCliffordParityInverseOf (z : JBCliffordParityOf) : Prop :=
  (evenEquivEvenNeg z.Q).symm (evenEquivEvenNeg z.Q z.b) = z.b
noncomputable abbrev JBCliffordParityLiftOf (z : JBCliffordParityOf) : Prop :=
  let g := evenToNeg z.Q (-z.Q) rfl
  CliffordAlgebra.even.lift z.Q ((CliffordAlgebra.even.ι z.Q).compr₂ g) = g

end
section
open CliffordAlgebra
open scoped TensorProduct
structure JBCliffordSumOf where
  R : CommRingCat.{0}
  hR : Invertible (2 : R)
  V : ModuleCat.{0} R
  W : ModuleCat.{0} R
  Q : QuadraticForm R V
  P : QuadraticForm R W
  x : V
  y : W
  a : CliffordAlgebra (Q.prod P)
  w : CliffordAlgebra (Q.prod P) → ℝ
  A : CommRingCat.{0}
  hA : Algebra R A
  u : A
noncomputable abbrev JBCliffordSumValueOf (z : JBCliffordSumOf) : ℝ :=
  z.w (toProd z.Q z.P (ofProd z.Q z.P z.a))
noncomputable abbrev JBCliffordSumBaseOf (z : JBCliffordSumOf) : ℝ :=
  z.w z.a
noncomputable abbrev JBCliffordSumSumOf (z : JBCliffordSumOf) : Prop :=
  ofProd z.Q z.P (ι _ (z.x,z.y)) = ι z.Q z.x ᵍ⊗ₜ 1 + 1 ᵍ⊗ₜ ι z.P z.y
noncomputable abbrev JBCliffordSumLeftOf (z : JBCliffordSumOf) : Prop :=
  toProd z.Q z.P (ι _ z.x ᵍ⊗ₜ 1) = ι _ (z.x,0)
noncomputable abbrev JBCliffordSumRightOf (z : JBCliffordSumOf) : Prop :=
  toProd z.Q z.P (1 ᵍ⊗ₜ ι _ z.y) = ι _ (0,z.y)
noncomputable abbrev JBCliffordSumAuxOf (z : JBCliffordSumOf) : Prop :=
  let _ := z.hR
  let _ := z.hA
  ofBaseChangeAux z.A z.Q (ι z.Q z.x) = ι (z.Q.baseChange z.A) (1 ⊗ₜ z.x)
noncomputable abbrev JBCliffordSumTensorOf (z : JBCliffordSumOf) : Prop :=
  let _ := z.hR
  let _ := z.hA
  equivBaseChange z.A z.Q (ι (z.Q.baseChange z.A) (z.u ⊗ₜ z.x)) = z.u ⊗ₜ ι z.Q z.x
noncomputable abbrev JBCliffordSumInverseOf (z : JBCliffordSumOf) : Prop :=
  let _ := z.hR
  let _ := z.hA
  (equivBaseChange z.A z.Q).symm (z.u ⊗ₜ ι z.Q z.x) = ι (z.Q.baseChange z.A) (z.u ⊗ₜ z.x)

end
section
open CategoryTheory QuadraticModuleCat
structure JBQuadraticTransportOf where
  R : CommRingCat.{0}
  V : ModuleCat.{0} R
  W : ModuleCat.{0} R
  Q : QuadraticForm R V
  P : QuadraticForm R W
  e : Q.IsometryEquiv P
  x : V
  w : W → ℝ
noncomputable abbrev JBQuadraticTransportValueOf (z : JBQuadraticTransportOf) : ℝ :=
  z.w ((ofHom z.e.toIsometry).toIsometry z.x)
noncomputable abbrev JBQuadraticTransportBaseOf (z : JBQuadraticTransportOf) : ℝ :=
  z.w (z.e z.x)
noncomputable abbrev JBQuadraticTransportFormOf (z : JBQuadraticTransportOf) : Prop :=
  (QuadraticModuleCat.of z.Q).form = z.Q
noncomputable abbrev JBQuadraticTransportForwardOf (z : JBQuadraticTransportOf) : Prop :=
  (ofIso z.e).hom = ofHom z.e.toIsometry
noncomputable abbrev JBQuadraticTransportBackOf (z : JBQuadraticTransportOf) : Prop :=
  (ofIso z.e).inv = ofHom z.e.symm.toIsometry
noncomputable abbrev JBQuadraticTransportRecoverOf (z : JBQuadraticTransportOf) : Prop :=
  (ofIso z.e).toIsometryEquiv z.x = z.e z.x
noncomputable abbrev JBQuadraticTransportFunctorOf (z : JBQuadraticTransportOf) : Prop :=
  (cliffordAlgebra (R := z.R)).obj (QuadraticModuleCat.of z.P) = AlgCat.of z.R (CliffordAlgebra z.P)
noncomputable abbrev JBQuadraticTransportGeneratorOf (z : JBQuadraticTransportOf) : Prop :=
  (cliffordAlgebra (R := z.R)).map (ofHom z.e.toIsometry) (CliffordAlgebra.ι z.Q z.x) = CliffordAlgebra.ι z.P (z.e z.x)

end
section
open exteriorPower
open scoped TensorProduct
structure JBExteriorPresentationOf where
  R : CommRingCat.{0}
  V : ModuleCat.{0} R
  N : ModuleCat.{0} R
  n : ℕ
  f : AlternatingMap R V N (Fin n)
  t : Fin n → V
  v : V
  w : N → ℝ
noncomputable abbrev JBExteriorPresentationValueOf (z : JBExteriorPresentationOf) : ℝ :=
  z.w (alternatingMapLinearEquiv z.f (ιMulti z.R z.n z.t))
noncomputable abbrev JBExteriorPresentationBaseOf (z : JBExteriorPresentationOf) : ℝ :=
  z.w (z.f z.t)
noncomputable abbrev JBExteriorPresentationInverseOf (z : JBExteriorPresentationOf) : Prop :=
  alternatingMapLinearEquiv.symm (alternatingMapLinearEquiv z.f) = z.f
noncomputable abbrev JBExteriorPresentationEmptyOf (z : JBExteriorPresentationOf) : Prop :=
  zeroEquiv z.R z.V (ιMulti z.R 0 (fun _ => z.v)) = 1
noncomputable abbrev JBExteriorPresentationSingleOf (z : JBExteriorPresentationOf) : Prop :=
  oneEquiv z.R z.V (ιMulti z.R 1 (fun _ => z.v)) = z.v
noncomputable abbrev JBExteriorPresentationGeneratorsOf (z : JBExteriorPresentationOf) : Prop :=
  (exteriorPower.presentation.relations z.R (Fin z.n) z.V).G = (Fin z.n → z.V)
noncomputable abbrev JBExteriorPresentationSolutionOf (z : JBExteriorPresentationOf) : Prop :=
  exteriorPower.presentation.relationsSolutionEquiv (exteriorPower.presentation.relationsSolutionEquiv.symm z.f) = z.f
noncomputable abbrev JBExteriorPresentationDescentOf (z : JBExteriorPresentationOf) : Prop :=
  let s := exteriorPower.presentation.relationsSolutionEquiv.symm z.f
  let u := exteriorPower.presentation.relationsSolutionEquiv.symm (ιMulti z.R z.n (M := z.V))
  u.postcomp ((exteriorPower.presentation.isPresentationCore z.R z.n z.V).desc s) = s

end
section
open ExteriorAlgebra
structure JBExteriorFamilyOf where
  R : CommRingCat.{0}
  V : ModuleCat.{0} R
  N : ModuleCat.{0} R
  f : ∀ i, AlternatingMap R V N (Fin i)
  n : ℕ
  t : Fin n → V
  v : V
  r : R
  hr : Invertible r
  w : N → ℝ
noncomputable abbrev JBExteriorFamilyValueOf (z : JBExteriorFamilyOf) : ℝ :=
  z.w (liftAlternating z.f (ιMulti z.R z.n z.t))
noncomputable abbrev JBExteriorFamilyBaseOf (z : JBExteriorFamilyOf) : ℝ :=
  z.w (z.f z.n z.t)
noncomputable abbrev JBExteriorFamilyUnitOf (z : JBExteriorFamilyOf) : Prop :=
  liftAlternating z.f 1 = z.f 0 0
noncomputable abbrev JBExteriorFamilyGeneratorOf (z : JBExteriorFamilyOf) : Prop :=
  liftAlternating z.f (ι z.R z.v) = z.f 1 ![z.v]
noncomputable abbrev JBExteriorFamilyRecoverOf (z : JBExteriorFamilyOf) : Prop :=
  liftAlternatingEquiv.symm (liftAlternating z.f) = z.f
noncomputable abbrev JBExteriorFamilyScalarOf (z : JBExteriorFamilyOf) : Prop :=
  algebraMapInv (algebraMap z.R (ExteriorAlgebra z.R z.V) z.r) = z.r
noncomputable abbrev JBExteriorFamilyInverseOf (z : JBExteriorFamilyOf) : Prop :=
  let e := invertibleAlgebraMapEquiv z.V z.r
  e (e.symm z.hr) = z.hr
noncomputable abbrev JBExteriorFamilyVectorOf (z : JBExteriorFamilyOf) : Prop :=
  ιInv (ι z.R z.v) = z.v
noncomputable abbrev JBExteriorFamilySquareOf (z : JBExteriorFamilyOf) : Prop :=
  let _ : Module z.Rᵐᵒᵖ z.V := Module.compHom _ ((RingHom.id z.R).fromOpposite mul_comm)
  let _ : IsCentralScalar z.R z.V := ⟨fun _ _ => rfl⟩
  toTrivSqZeroExt (ι z.R z.v) = TrivSqZeroExt.inr z.v

end
section
open TensorAlgebra
open scoped TensorProduct
structure JBTensorWordsOf where
  R : CommRingCat.{0}
  V : ModuleCat.{0} R
  κ : Type
  b : Module.Basis κ R V
  i : κ
  x : V
  y : V
  r : R
  n : ℕ
  t : Fin n → V
  a : TensorAlgebra R V
  w : V → ℝ
noncomputable abbrev JBTensorWordsValueOf (z : JBTensorWordsOf) : ℝ :=
  z.w (ιInv (ι z.R z.x))
noncomputable abbrev JBTensorWordsBaseOf (z : JBTensorWordsOf) : ℝ :=
  z.w z.x
noncomputable abbrev JBTensorWordsSumOf (z : JBTensorWordsOf) : Prop :=
  TensorAlgebra.Rel z.R z.V (FreeAlgebra.ι z.R (z.x + z.y)) (FreeAlgebra.ι z.R z.x + FreeAlgebra.ι z.R z.y)
noncomputable abbrev JBTensorWordsScalarOf (z : JBTensorWordsOf) : Prop :=
  TensorAlgebra.Rel z.R z.V (FreeAlgebra.ι z.R (z.r • z.y)) (algebraMap z.R (FreeAlgebra z.R z.V) z.r * FreeAlgebra.ι z.R z.y)
noncomputable abbrev JBTensorWordsFreeOf (z : JBTensorWordsOf) : Prop :=
  FreeAlgebra.toTensor (FreeAlgebra.ι z.R z.x) = ι z.R z.x
noncomputable abbrev JBTensorWordsBasisOf (z : JBTensorWordsOf) : Prop :=
  equivFreeAlgebra z.b (ι z.R (z.b z.i)) = FreeAlgebra.ι z.R z.i
noncomputable abbrev JBTensorWordsTupleOf (z : JBTensorWordsOf) : Prop :=
  TensorPower.toTensorAlgebra (PiTensorProduct.tprod z.R z.t) = TensorAlgebra.tprod z.R z.V z.n z.t
noncomputable abbrev JBTensorWordsDecomposeOf (z : JBTensorWordsOf) : Prop :=
  equivDirectSum.symm (equivDirectSum z.a) = z.a
noncomputable abbrev JBTensorWordsAugmentOf (z : JBTensorWordsOf) : Prop :=
  algebraMapInv (algebraMap z.R (TensorAlgebra z.R z.V) z.r) = z.r
noncomputable abbrev JBTensorWordsExteriorOf (z : JBTensorWordsOf) : Prop :=
  toExterior (ι z.R z.y) = ExteriorAlgebra.ι z.R z.y
noncomputable abbrev JBTensorWordsSquareOf (z : JBTensorWordsOf) : Prop :=
  let _ : Module z.Rᵐᵒᵖ z.V := Module.compHom _ ((RingHom.id z.R).fromOpposite mul_comm)
  let _ : IsCentralScalar z.R z.V := ⟨fun _ _ => rfl⟩
  toTrivSqZeroExt (ι z.R z.x) = TrivSqZeroExt.inr z.x

end
section
structure JBBilinearTransportOf where
  R : CommRingCat.{0}
  V : ModuleCat.{0} R
  W : ModuleCat.{0} R
  B : LinearMap.BilinForm R V
  D : LinearMap.BilinForm R W
  e : B.IsometryEquiv D
  x : V
  y : V
  w : W → ℝ
noncomputable abbrev JBBilinearTransportValueOf (z : JBBilinearTransportOf) : ℝ :=
  z.w (z.e.toIsometry z.x)
noncomputable abbrev JBBilinearTransportBaseOf (z : JBBilinearTransportOf) : ℝ :=
  z.w (z.e z.x)
noncomputable abbrev JBBilinearTransportFormOf (z : JBBilinearTransportOf) : Prop :=
  z.D (z.e.toIsometry z.x) (z.e.toIsometry z.y) = z.B z.x z.y
noncomputable abbrev JBBilinearTransportInverseOf (z : JBBilinearTransportOf) : Prop :=
  z.e.symm (z.e z.x) = z.x
noncomputable abbrev JBBilinearTransportCompositeOf (z : JBBilinearTransportOf) : Prop :=
  (z.e.trans z.e.symm) z.y = LinearMap.BilinForm.IsometryEquiv.refl z.B z.y
noncomputable abbrev JBBilinearTransportMapOf (z : JBBilinearTransportOf) : Prop :=
  (z.e.symm.toIsometry.comp z.e.toIsometry) z.x = z.x
noncomputable abbrev JBBilinearTransportUnitOf (z : JBBilinearTransportOf) : Prop :=
  (LinearMap.BilinForm.Isometry.id z.D).comp z.e.toIsometry = z.e.toIsometry
noncomputable abbrev JBBilinearTransportEqualityOf (z : JBBilinearTransportOf) : Prop :=
  LinearMap.BilinForm.Isometry.ofEq (rfl : z.B = z.B) = LinearMap.BilinForm.Isometry.id z.B
noncomputable abbrev JBBilinearTransportPullbackOf (z : JBBilinearTransportOf) : Prop :=
  (z.D.isometryEquivOfCompLinearEquiv z.e.toLinearEquiv) (z.e z.y) = z.y

end
section
open scoped TensorProduct
open GradedTensorProduct
structure JBGradedTensorInputOf where
  R : CommRingCat.{0}
  A : AlgCat.{0} R
  B : AlgCat.{0} R
  C : AlgCat.{0} R
  U : ℕ → Submodule R A
  V : ℕ → Submodule R B
  hU : GradedAlgebra U
  hV : GradedAlgebra V
  f : A →ₐ[R] C
  g : B →ₐ[R] C
  h : ∀ ⦃i j⦄ (a : U i) (b : V j), f a * g b = (-1 : ℤˣ) ^ (j * i) • (g b * f a)
  a : A
  b : B
  w : C → ℝ
noncomputable abbrev JBGradedTensorInputValueOf (z : JBGradedTensorInputOf) : ℝ :=
  let _ := z.hU
  let _ := z.hV
  z.w (GradedTensorProduct.lift z.U z.V z.f z.g z.h (z.a ᵍ⊗ₜ z.b))
noncomputable abbrev JBGradedTensorInputBaseOf (z : JBGradedTensorInputOf) : ℝ :=
  z.w (z.f z.a * z.g z.b)
noncomputable abbrev JBGradedTensorInputLinearOf (z : JBGradedTensorInputOf) : Prop :=
  let _ := z.hU
  let _ := z.hV
  GradedTensorProduct.of z.R z.U z.V (z.a ⊗ₜ[z.R] z.b) = z.a ᵍ⊗ₜ z.b
noncomputable abbrev JBGradedTensorInputDecomposeOf (z : JBGradedTensorInputOf) : Prop :=
  let _ := z.hU
  let _ := z.hV
  auxEquiv z.R z.U z.V (z.a ᵍ⊗ₜ z.b) = DirectSum.decompose z.U z.a ⊗ₜ[z.R] DirectSum.decompose z.V z.b
noncomputable abbrev JBGradedTensorInputLeftOf (z : JBGradedTensorInputOf) : Prop :=
  let _ := z.hU
  let _ := z.hV
  includeLeftRingHom z.U z.V z.a = includeLeft z.U z.V z.a
noncomputable abbrev JBGradedTensorInputProductOf (z : JBGradedTensorInputOf) : Prop :=
  let _ := z.hU
  let _ := z.hV
  includeLeft z.U z.V z.a * includeRight z.U z.V z.b = z.a ᵍ⊗ₜ z.b
noncomputable abbrev JBGradedTensorInputMultiplicationOf (z : JBGradedTensorInputOf) : Prop :=
  let _ := z.hU
  let _ := z.hV
  GradedTensorProduct.mulHom z.U z.V (includeLeft z.U z.V z.a) (includeRight z.U z.V z.b) = includeLeft z.U z.V z.a * includeRight z.U z.V z.b
noncomputable abbrev JBGradedTensorInputEquivOf (z : JBGradedTensorInputOf) : Prop :=
  let _ := z.hU
  let _ := z.hV
  let e := GradedTensorProduct.liftEquiv (C := z.C) z.U z.V
  e.symm (e ⟨(z.f,z.g),z.h⟩) = ⟨(z.f,z.g),z.h⟩
noncomputable abbrev JBGradedTensorInputSwapOf (z : JBGradedTensorInputOf) : Prop :=
  let _ := z.hU
  let _ := z.hV
  let e := GradedTensorProduct.comm z.U z.V
  e.symm (e (z.a ᵍ⊗ₜ z.b)) = z.a ᵍ⊗ₜ z.b

end
section
open PiTensorProduct
open scoped TensorProduct
structure JBIndexedTensorOf where
  R : CommRingCat.{0}
  V : ModuleCat.{0} R
  I : Type
  J : Type
  U : I → Submodule R V
  a : ∀ i, U i
  x : V
  b : J → V
  W : (I ⊕ J) → ModuleCat.{0} R
  c : ∀ k, W k
  w : V → ℝ
noncomputable abbrev JBIndexedTensorValueOf (z : JBIndexedTensorOf) : ℝ :=
  z.w (subsingletonEquiv () (tprod z.R (fun _ : Unit => z.x)))
noncomputable abbrev JBIndexedTensorBaseOf (z : JBIndexedTensorOf) : ℝ :=
  z.w z.x
noncomputable abbrev JBIndexedTensorEmptyOf (z : JBIndexedTensorOf) : Prop :=
  isEmptyEquiv Empty (tprod z.R (fun _ : Empty => z.x)) = 1
noncomputable abbrev JBIndexedTensorInverseOf (z : JBIndexedTensorOf) : Prop :=
  (subsingletonEquiv (R := z.R) (s := fun _ : Unit => z.V) ()).symm z.x = tprod z.R (fun _ : Unit => z.x)
noncomputable abbrev JBIndexedTensorSubmoduleOf (z : JBIndexedTensorOf) : Prop :=
  mapIncl z.U (tprod z.R z.a) = tprod z.R (fun i => (z.a i).val)
noncomputable abbrev JBIndexedTensorConstantOf (z : JBIndexedTensorOf) : Prop :=
  tmulEquiv z.R z.V (tprod z.R (fun i => (z.a i).val) ⊗ₜ[z.R] tprod z.R z.b) = tprod z.R (Sum.elim (fun i => (z.a i).val) z.b)
noncomputable abbrev JBIndexedTensorDependentOf (z : JBIndexedTensorOf) : Prop :=
  (tmulEquivDep z.R (fun k => z.W k)).symm (tprod z.R z.c) = tprod z.R (fun i => z.c (.inl i)) ⊗ₜ[z.R] tprod z.R (fun j => z.c (.inr j))
noncomputable abbrev JBIndexedTensorRestoreOf (z : JBIndexedTensorOf) : Prop :=
  let e := tmulEquivDep z.R (fun k => z.W k)
  e (e.symm (tprod z.R z.c)) = tprod z.R z.c

end
section
open exteriorPower
open scoped TensorProduct
structure JBDetPairingOf where
  R : CommRingCat.{0}
  V : ModuleCat.{0} R
  n : ℕ
  f : Fin n → Module.Dual R V
  v : Fin n → V
  w : R → ℝ
noncomputable abbrev JBDetPairingValueOf (z : JBDetPairingOf) : ℝ :=
  z.w (pairingDual z.R z.V z.n (ιMulti _ _ z.f) (ιMulti _ _ z.v))
noncomputable abbrev JBDetPairingBaseOf (z : JBDetPairingOf) : ℝ :=
  z.w (Matrix.det (n := Fin z.n) (.of (fun i j => z.f j (z.v i))))
noncomputable abbrev JBDetPairingDualOf (z : JBDetPairingOf) : Prop :=
  alternatingMapToDual z.R z.V z.n z.f (ιMulti _ _ z.v) = Matrix.det (n := Fin z.n) (.of (fun i j => z.f j (z.v i)))
noncomputable abbrev JBDetPairingPairOf (z : JBDetPairingOf) : Prop :=
  pairingDual z.R z.V z.n (ιMulti _ _ z.f) = alternatingMapToDual z.R z.V z.n z.f
noncomputable abbrev JBDetPairingVectorsOf (z : JBDetPairingOf) : Prop :=
  toTensorPower z.R z.V z.n (ιMulti _ _ z.v) = ∑ σ : Equiv.Perm (Fin z.n), Equiv.Perm.sign σ • PiTensorProduct.tprod z.R (fun i => z.v (σ i))
noncomputable abbrev JBDetPairingCovectorsOf (z : JBDetPairingOf) : Prop :=
  toTensorPower z.R (Module.Dual z.R z.V) z.n (ιMulti _ _ z.f) = ∑ σ : Equiv.Perm (Fin z.n), Equiv.Perm.sign σ • PiTensorProduct.tprod z.R (fun i => z.f (σ i))

end
section
open ExteriorAlgebra
open scoped TensorProduct
structure JBExteriorSumOf where
  R : CommRingCat.{0}
  V : ModuleCat.{0} R
  W : ModuleCat.{0} R
  x : V
  y : W
  i : ℕ
  j : ℕ
  m : Fin i → V
  n : Fin j → W
  a : ⋀[R]^i V
  b : ⋀[R]^j W
  w : ExteriorAlgebra R (V × W) → ℝ
noncomputable abbrev JBExteriorSumValueOf (z : JBExteriorSumOf) : ℝ :=
  z.w ((prodEquivTensor z.R z.V z.W).symm (z.a.val ᵍ⊗ₜ[z.R] z.b.val))
noncomputable abbrev JBExteriorSumBaseOf (z : JBExteriorSumOf) : ℝ :=
  z.w (ExteriorAlgebra.map (LinearMap.inl z.R z.V z.W) z.a.val * ExteriorAlgebra.map (LinearMap.inr z.R z.V z.W) z.b.val)
noncomputable abbrev JBExteriorSumForwardOf (z : JBExteriorSumOf) : Prop :=
  prodEquivTensor z.R z.V z.W (ι z.R (z.x,z.y)) = ι z.R z.x ᵍ⊗ₜ[z.R] 1 + 1 ᵍ⊗ₜ[z.R] ι z.R z.y
noncomputable abbrev JBExteriorSumLeftOf (z : JBExteriorSumOf) : Prop :=
  prodEquivTensorInverse z.R z.V z.W (ι z.R z.x ᵍ⊗ₜ[z.R] 1) = ι z.R (z.x,0)
noncomputable abbrev JBExteriorSumRightOf (z : JBExteriorSumOf) : Prop :=
  prodEquivTensorInverse z.R z.V z.W (1 ᵍ⊗ₜ[z.R] ι z.R z.y) = ι z.R (0,z.y)
noncomputable abbrev JBExteriorSumAppendOf (z : JBExteriorSumOf) : Prop :=
  (prodEquivTensor z.R z.V z.W).symm (ιMulti z.R z.i z.m ᵍ⊗ₜ[z.R] ιMulti z.R z.j z.n) = ιMulti z.R (z.i + z.j) (Fin.append (LinearMap.inl z.R z.V z.W ∘ z.m) (LinearMap.inr z.R z.V z.W ∘ z.n))
noncomputable abbrev JBExteriorSumGradingOf (z : JBExteriorSumOf) : Prop :=
  ExteriorAlgebra.GradedAlgebra.liftι z.R z.V z.a.val = DirectSum.of (fun i => ⋀[z.R]^i z.V) z.i z.a

end
section CommMonNaturalIsomorphismValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCommMonNaIsQData (C : Type) [Leanify.Types.SmallCategory C] where
  [m : MonoidalCategory C]
  [b : BraidedCategory C]
  D : Type
  [d : CategoryTheory.SmallCategory D]
  [k : MonoidalCategory D]
  [q : BraidedCategory D]
  F : C ⥤ D
  G : C ⥤ D
  [f : F.LaxBraided]
  [g : G.LaxBraided]
  e : F ≅ G
  [h : NatTrans.IsMonoidal e.hom]
  X : CommMon C
abbrev JFCommMonNaIsQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCommMonNaIsQData C
open Classical in
noncomputable abbrev JFCommMonNaIsQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCommMonNaIsQInputOf C) : Prop := letI := S.m; letI := S.b; letI := S.d; letI := S.k; letI := S.q; letI := S.f; letI := S.g; letI := S.h; ((Functor.mapCommMonNatIso S.e).hom.app S.X).hom.hom = S.e.hom.app S.X.X
end CommMonNaturalIsomorphismValues
section PullbackComparisonLegs
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPullbackCpLgQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  Y : C
  Z : C
  W : C
  f : X ⟶ Z
  g : Y ⟶ Z
  t : PullbackCone f g
  H : IsLimit t
  a : W ⟶ X
  b : W ⟶ Y
  w : a ≫ f = b ≫ g
abbrev JFPullbackCpLgQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFPullbackCpLgQData C
open Classical in
noncomputable abbrev JFPullbackCpLgQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPullbackCpLgQInputOf C) : S.W ⟶ S.X := PullbackCone.IsLimit.lift S.H S.a S.b S.w ≫ S.t.fst
open Classical in
noncomputable abbrev JFPullbackCpLgQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPullbackCpLgQInputOf C) : S.W ⟶ S.X := S.a
end PullbackComparisonLegs
section PushoutComparisonLegs
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPushoutCpLgQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  Y : C
  Z : C
  W : C
  f : Z ⟶ X
  g : Z ⟶ Y
  t : PushoutCocone f g
  H : IsColimit t
  a : X ⟶ W
  b : Y ⟶ W
  w : f ≫ a = g ≫ b
abbrev JFPushoutCpLgQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFPushoutCpLgQData C
open Classical in
noncomputable abbrev JFPushoutCpLgQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPushoutCpLgQInputOf C) : S.X ⟶ S.W := S.t.inl ≫ PushoutCocone.IsColimit.desc S.H S.a S.b S.w
open Classical in
noncomputable abbrev JFPushoutCpLgQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPushoutCpLgQInputOf C) : S.X ⟶ S.W := S.a
end PushoutComparisonLegs
section WeakPullbackComparisonLegs
open CategoryTheory CategoryTheory.Limits Opposite
structure JFWeakPullbackCpLgQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  Y : C
  Z : C
  W : C
  f : X ⟶ Z
  g : Y ⟶ Z
  t : PullbackCone f g
  H : IsWeakLimit t
  a : W ⟶ X
  b : W ⟶ Y
  w : a ≫ f = b ≫ g
abbrev JFWeakPullbackCpLgQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFWeakPullbackCpLgQData C
open Classical in
noncomputable abbrev JFWeakPullbackCpLgQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFWeakPullbackCpLgQInputOf C) : S.W ⟶ S.X := PullbackCone.IsWeakLimit.lift S.H S.a S.b S.w ≫ S.t.fst
open Classical in
noncomputable abbrev JFWeakPullbackCpLgQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFWeakPullbackCpLgQInputOf C) : S.W ⟶ S.X := S.a
end WeakPullbackComparisonLegs
section PullbackConeHorizComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPullHorizCpQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  Y : C
  Z : C
  W : C
  f : X ⟶ Z
  g : Y ⟶ Z
  t : PullbackCone f g
  h : W ⟶ X
  u : PullbackCone h t.fst
abbrev JFPullHorizCpQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFPullHorizCpQData C
open Classical in
noncomputable abbrev JFPullHorizCpQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPullHorizCpQInputOf C) : S.u.pt ⟶ S.Y := (S.t.pasteHoriz S.u rfl).snd
open Classical in
noncomputable abbrev JFPullHorizCpQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPullHorizCpQInputOf C) : S.u.pt ⟶ S.Y := S.u.snd ≫ S.t.snd
end PullbackConeHorizComponents
section PullbackConeVertComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPullVertCpQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  Y : C
  Z : C
  W : C
  f : X ⟶ Z
  g : Y ⟶ Z
  t : PullbackCone f g
  h : W ⟶ Y
  u : PullbackCone t.snd h
abbrev JFPullVertCpQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFPullVertCpQData C
open Classical in
noncomputable abbrev JFPullVertCpQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPullVertCpQInputOf C) : S.u.pt ⟶ S.X := (S.t.pasteVert S.u rfl).fst
open Classical in
noncomputable abbrev JFPullVertCpQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPullVertCpQInputOf C) : S.u.pt ⟶ S.X := S.u.fst ≫ S.t.fst
end PullbackConeVertComponents
section PushoutCoconeHorizComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPushHorizCpQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  Y : C
  Z : C
  W : C
  f : Z ⟶ X
  g : Z ⟶ Y
  t : PushoutCocone f g
  h : Y ⟶ W
  u : PushoutCocone t.inr h
abbrev JFPushHorizCpQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFPushHorizCpQData C
open Classical in
noncomputable abbrev JFPushHorizCpQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPushHorizCpQInputOf C) : S.X ⟶ S.u.pt := (S.t.pasteHoriz S.u rfl).inl
open Classical in
noncomputable abbrev JFPushHorizCpQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPushHorizCpQInputOf C) : S.X ⟶ S.u.pt := S.t.inl ≫ S.u.inl
end PushoutCoconeHorizComponents
section PushoutCoconeVertComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPushVertCpQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  Y : C
  Z : C
  W : C
  f : Z ⟶ X
  g : Z ⟶ Y
  t : PushoutCocone f g
  h : X ⟶ W
  u : PushoutCocone h t.inl
abbrev JFPushVertCpQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFPushVertCpQData C
open Classical in
noncomputable abbrev JFPushVertCpQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPushVertCpQInputOf C) : S.Y ⟶ S.u.pt := (S.t.pasteVert S.u rfl).inr
open Classical in
noncomputable abbrev JFPushVertCpQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPushVertCpQInputOf C) : S.Y ⟶ S.u.pt := S.t.inr ≫ S.u.inr
end PushoutCoconeVertComponents
section ComposedLaxComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCoLxCpQData (C : Type) [Leanify.Types.SmallBicategory C] where
  D : Type
  [h : Bicategory.{0,0} D]
  F : LaxFunctor C D
  G : LaxFunctor C D
  H : LaxFunctor C D
  a : Lax.LaxTrans F G
  b : Lax.LaxTrans G H
  X : C
abbrev JFCoLxCpQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFCoLxCpQData C
open Classical in
noncomputable abbrev JFCoLxCpQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFCoLxCpQInputOf C) : Prop := letI := S.h; (Lax.LaxTrans.vComp S.a S.b).app S.X = S.a.app S.X ≫ S.b.app S.X
end ComposedLaxComponents
section InducedEndProducts
open CategoryTheory CategoryTheory.Limits Opposite
structure JFInEndPrQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  F : D → C
  X : InducedCategory C F
  a : End X
  b : End X
abbrev JFInEndPrQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFInEndPrQData C
open Classical in
noncomputable abbrev JFInEndPrQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFInEndPrQInputOf C) : Prop := InducedCategory.endEquiv (S.a * S.b) = InducedCategory.endEquiv S.a * InducedCategory.endEquiv S.b
end InducedEndProducts
section ConeCommaArrows
open CategoryTheory CategoryTheory.Limits Opposite
structure JFConComArQData (C : Type) [Leanify.Types.SmallCategory C] where
  J : Type
  [h : Category.{0} J]
  F : J ⥤ C
  A : Cone F
  B : Cone F
  f : A ⟶ B
abbrev JFConComArQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFConComArQData C
open Classical in
noncomputable abbrev JFConComArQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFConComArQInputOf C) : letI := S.h; S.A.pt ⟶ S.B.pt := letI := S.h; (Limits.Cone.toCostructuredArrow S.F |>.map S.f).left
open Classical in
noncomputable abbrev JFConComArQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFConComArQInputOf C) : letI := S.h; S.A.pt ⟶ S.B.pt := letI := S.h; S.f.hom
end ConeCommaArrows
section CoconeCommaArrows
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCocComArQData (C : Type) [Leanify.Types.SmallCategory C] where
  J : Type
  [h : Category.{0} J]
  F : J ⥤ C
  A : Cocone F
  B : Cocone F
  f : A ⟶ B
abbrev JFCocComArQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCocComArQData C
open Classical in
noncomputable abbrev JFCocComArQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCocComArQInputOf C) : letI := S.h; S.A.pt ⟶ S.B.pt := letI := S.h; (Limits.Cocone.toStructuredArrow S.F |>.map S.f).right
open Classical in
noncomputable abbrev JFCocComArQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCocComArQInputOf C) : letI := S.h; S.A.pt ⟶ S.B.pt := letI := S.h; S.f.hom
end CoconeCommaArrows
section CoherentFamilyComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCoFamCpQData (C : Type) [Leanify.Types.SmallCategory C] where
  F : C ⥤ Type
  x : ∀ i, F.obj i
  h : ∀ (i j) (f : i ⟶ j), F.map f (x i) = x j
  i : C
abbrev JFCoFamCpQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCoFamCpQData C
open Classical in
noncomputable abbrev JFCoFamCpQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCoFamCpQInputOf C) : Prop := limit.π S.F S.i (Limits.Types.Limit.mk S.F S.x S.h) = S.x S.i
end CoherentFamilyComponents
section WidePullbackBaseRecovery
open CategoryTheory CategoryTheory.Limits Opposite
structure JFWiPbBsRecQData (C : Type) [Leanify.Types.SmallCategory C] where
  I : Type
  X : C
  Y : I → C
  f : ∀ i, Y i ⟶ X
  s : WidePullbackCone f
  h : IsLimit s
  W : C
  b : W ⟶ X
  a : ∀ i, W ⟶ Y i
  w : ∀ i, a i ≫ f i = b
abbrev JFWiPbBsRecQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFWiPbBsRecQData C
open Classical in
noncomputable abbrev JFWiPbBsRecQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFWiPbBsRecQInputOf C) : S.W ⟶ S.X := WidePullbackCone.IsLimit.lift S.h S.b S.a S.w ≫ S.s.base
open Classical in
noncomputable abbrev JFWiPbBsRecQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFWiPbBsRecQInputOf C) : S.W ⟶ S.X := S.b
end WidePullbackBaseRecovery
section CovariantColimitYonedaProjections
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCovClYoPrQData (C : Type) [Leanify.Types.SmallCategory C] where
  I : Type
  [h : Category.{0} I]
  F : I ⥤ C
  [l : HasColimit F]
  A : C
  i : I
abbrev JFCovClYoPrQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCovClYoPrQData C
open Classical in
noncomputable abbrev JFCovClYoPrQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCovClYoPrQInputOf C) : Prop := letI := S.h; letI := S.l; (colimitHomIsoLimitYoneda S.F S.A).hom ≫ limit.π (S.F.op ⋙ yoneda.obj S.A) ⟨S.i⟩ = (yoneda.obj S.A).map (colimit.ι S.F S.i).op
end CovariantColimitYonedaProjections
section ContravariantColimitYonedaProjections
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCtvClYoPrQData (C : Type) [Leanify.Types.SmallCategory C] where
  I : Type
  [h : Category.{0} I]
  F : Iᵒᵖ ⥤ C
  [l : HasColimit F]
  A : C
  i : I
abbrev JFCtvClYoPrQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCtvClYoPrQData C
open Classical in
noncomputable abbrev JFCtvClYoPrQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCtvClYoPrQInputOf C) : Prop := letI := S.h; letI := S.l; (colimitHomIsoLimitYoneda' S.F S.A).hom ≫ limit.π (S.F.rightOp ⋙ yoneda.obj S.A) S.i = (yoneda.obj S.A).map (colimit.ι S.F ⟨S.i⟩).op
end ContravariantColimitYonedaProjections
section SitePointFiberDescents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSPFibDesQData (C : Type) [Leanify.Types.SmallCategory C] where
  J : GrothendieckTopology C
  p : GrothendieckTopology.Point.{0} J
  A : Type
  [h : Category.{0} A]
  [l : HasColimits A]
  P : Cᵒᵖ ⥤ A
  T : A
  g : ∀ X, p.fiber.obj X → (P.obj (op X) ⟶ T)
  w : ∀ ⦃X Y : C⦄ (f : X ⟶ Y) (x : p.fiber.obj X), P.map f.op ≫ g X x = g Y (p.fiber.map f x)
  X : C
  x : p.fiber.obj X
abbrev JFSPFibDesQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSPFibDesQData C
open Classical in
noncomputable abbrev JFSPFibDesQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSPFibDesQInputOf C) : Prop := letI := S.h; letI := S.l; S.p.toPresheafFiber S.X S.x S.P ≫ S.p.presheafFiberDesc (P := S.P) S.g S.w = S.g S.X S.x
end SitePointFiberDescents
section SitePointFiberChange
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSPFibChQData (C : Type) [Leanify.Types.SmallCategory C] where
  J : GrothendieckTopology C
  p : GrothendieckTopology.Point.{0} J
  A : Type
  [h : Category.{0} A]
  [l : HasColimits A]
  P : Cᵒᵖ ⥤ A
  B : Type
  [b : Category.{0} B]
  [d : HasColimits B]
  F : A ⥤ B
  [f : PreservesFilteredColimits F]
  X : C
  x : p.fiber.obj X
abbrev JFSPFibChQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSPFibChQData C
open Classical in
noncomputable abbrev JFSPFibChQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSPFibChQInputOf C) : Prop := letI := S.h; letI := S.l; letI := S.b; letI := S.d; letI := S.f; S.p.toPresheafFiber S.X S.x (S.P ⋙ S.F) ≫ (S.p.presheafFiberCompIso S.F).hom.app S.P = S.F.map (S.p.toPresheafFiber S.X S.x S.P)
end SitePointFiberChange
section SkyscraperAdjunctionRecovery
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSkyAdjRecQData (C : Type) [Leanify.Types.SmallCategory C] where
  J : GrothendieckTopology C
  p : GrothendieckTopology.Point.{0} J
  A : Type
  [h : Category.{0} A]
  [l : HasColimits A]
  [b : HasProducts.{0} A]
  P : Sheaf J A
  X : A
  g : p.sheafFiber.obj P ⟶ X
abbrev JFSkyAdjRecQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSkyAdjRecQData C
open Classical in
noncomputable abbrev JFSkyAdjRecQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSkyAdjRecQInputOf C) : Prop := letI := S.h; letI := S.l; letI := S.b; let e := (S.p.skyscraperSheafAdjunction (A := S.A)).homEquiv S.P S.X; e.symm (e S.g) = S.g
end SkyscraperAdjunctionRecovery
section PointComapEvaluations
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPtComEvQData (C : Type) [Leanify.Types.SmallCategory C] where
  J : GrothendieckTopology C
  D : Type
  [d : Category.{0} D]
  K : GrothendieckTopology D
  p : GrothendieckTopology.Point.{0} K
  F : C ⥤ D
  [f : RepresentablyFlat F]
  h : CoverPreserving J K F
  [i : InitiallySmall.{0} (F ⋙ p.fiber).Elements]
  X : C
abbrev JFPtComEvQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFPtComEvQData C
open Classical in
noncomputable abbrev JFPtComEvQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPtComEvQInputOf C) : Prop := letI := S.d; letI := S.f; letI := S.i; (S.p.comap S.F S.h).fiber.obj S.X = S.p.fiber.obj (S.F.obj S.X)
end PointComapEvaluations
section NullChainEvaluation
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNullChEvQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
abbrev JFNullChEvQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNullChEvQData C
open Classical in
noncomputable abbrev JFNullChEvQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNullChEvQInputOf C) : Prop := (ComposableArrows.mk₀ S.X).obj 0 = S.X
end NullChainEvaluation
section IndCoconeLegs
open CategoryTheory CategoryTheory.Limits Opposite
structure JFIndCocLgQData (C : Type) [Leanify.Types.SmallCategory C] where
  I : Type
  [h : Category.{0} I]
  [f : IsFiltered I]
  F : I ⥤ C
  d : Cocone (F ⋙ yoneda)
  hd : IsColimit d
  i : I
abbrev JFIndCocLgQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFIndCocLgQData C
open Classical in
noncomputable abbrev JFIndCocLgQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFIndCocLgQInputOf C) : Prop := letI := S.h; letI := S.f; (IndObjectPresentation.ofCocone (F := S.F) S.d S.hd).ι.app S.i = S.d.ι.app S.i
end IndCoconeLegs
section RepresentableIndLegs
open CategoryTheory CategoryTheory.Limits Opposite
structure JFRepIndLgQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
abbrev JFRepIndLgQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFRepIndLgQData C
open Classical in
noncomputable abbrev JFRepIndLgQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFRepIndLgQInputOf C) : Prop := (IndObjectPresentation.yoneda S.X).ι.app ⟨PUnit.unit⟩ = 𝟙 (yoneda.obj S.X)
end RepresentableIndLegs
section IndExtensionLegs
open CategoryTheory CategoryTheory.Limits Opposite
structure JFIndExtLgQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Cᵒᵖ ⥤ Type
  B : Cᵒᵖ ⥤ Type
  P : IndObjectPresentation A
  i : P.I
  e : A ≅ B
abbrev JFIndExtLgQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFIndExtLgQData C
open Classical in
noncomputable abbrev JFIndExtLgQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFIndExtLgQInputOf C) : Prop := (S.P.extend S.e.hom).ι.app S.i = S.P.ι.app S.i ≫ S.e.hom
end IndExtensionLegs
section ReflexionForgettingVertices
open CategoryTheory CategoryTheory.Limits Opposite
structure JFRefFoVtxQData (C : Type) [Leanify.Types.SmallCategory C] where
  F : WalkingReflexivePair ⥤ C
  s : ReflexiveCofork F
abbrev JFRefFoVtxQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFRefFoVtxQData C
open Classical in
noncomputable abbrev JFRefFoVtxQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFRefFoVtxQInputOf C) : Prop := ((reflexiveCoforkEquivCofork S.F).functor.obj S.s).pt = S.s.pt
end ReflexionForgettingVertices
section BeckCoforkStructureMaps
open CategoryTheory CategoryTheory.Limits Opposite
structure JFBeCofStQData (C : Type) [Leanify.Types.SmallCategory C] where
  T : CategoryTheory.Monad C
  X : T.Algebra
abbrev JFBeCofStQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFBeCofStQData C
open Classical in
noncomputable abbrev JFBeCofStQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFBeCofStQInputOf C) : S.T.obj S.X.A ⟶ S.X.A :=  (CategoryTheory.Monad.beckCofork S.X).π
open Classical in
noncomputable abbrev JFBeCofStQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFBeCofStQInputOf C) : S.T.obj S.X.A ⟶ S.X.A := S.X.a
end BeckCoforkStructureMaps
section MonadHomEqualityValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFMndHEqVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  T : CategoryTheory.Monad C
  U : CategoryTheory.Monad C
  f : T ⟶ U
  g : T ⟶ U
  e : f = g
  X : U.Algebra
abbrev JFMndHEqVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFMndHEqVlQData C
open Classical in
noncomputable abbrev JFMndHEqVlQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFMndHEqVlQInputOf C) : S.X.A ⟶ S.X.A := ((CategoryTheory.Monad.algebraFunctorOfMonadHomEq S.e).hom.app S.X).f
open Classical in
noncomputable abbrev JFMndHEqVlQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFMndHEqVlQInputOf C) : S.X.A ⟶ S.X.A := 𝟙 S.X.A
end MonadHomEqualityValues
section StrictFilteredSquares
open CategoryTheory CategoryTheory.Limits Opposite
structure JFStFltSqQData (C : Type) [Leanify.Types.SmallCategory C] where
  I : Type
  [h : Category.{0} I]
  F : FilteredObject C I
  G : FilteredObject C I
  f : F ⟶ G
  [s : FilteredObject.IsStrictHom f]
  i : I
abbrev JFStFltSqQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFStFltSqQData C
open Classical in
noncomputable abbrev JFStFltSqQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFStFltSqQInputOf C) : Prop := letI := S.h; IsPullback (S.f.natTrans.app S.i) (S.F.filtration.ι.app S.i) (S.G.filtration.ι.app S.i) S.f.hom ∧ FilteredObject.IsStrictHom S.f
end StrictFilteredSquares
section FilteredUnderlyingArrows
open CategoryTheory CategoryTheory.Limits Opposite
structure JFFltUnArQData (C : Type) [Leanify.Types.SmallCategory C] where
  I : Type
  [h : Category.{0} I]
  F : FilteredObject C I
  G : FilteredObject C I
  f : F.X ⟶ G.X
  a : ∀ i, F.filtration.obj i ⟶ G.filtration.obj i
  w : ∀ i, a i ≫ G.filtration.ι.app i = F.filtration.ι.app i ≫ f
abbrev JFFltUnArQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFFltUnArQData C
open Classical in
noncomputable abbrev JFFltUnArQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFltUnArQInputOf C) : letI := S.h; S.F.X ⟶ S.G.X := letI := S.h; (FilteredObject.homMk (F := S.F) (G := S.G) S.f S.a S.w).hom
open Classical in
noncomputable abbrev JFFltUnArQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFltUnArQInputOf C) : letI := S.h; S.F.X ⟶ S.G.X := S.f
end FilteredUnderlyingArrows
section TerminalFunctorArrowValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFTerFnArQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Category.{0} D]
  F : C ⥤ D
  [p : PreservesLimit (Functor.empty.{0} C) F]
  X : C
  h : IsTerminal X
  Y : D
  f : Y ⟶ F.obj X
abbrev JFTerFnArQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFTerFnArQData C
open Classical in
noncomputable abbrev JFTerFnArQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFTerFnArQInputOf C) : Prop := letI := S.d; letI := S.p; S.f = (IsTerminal.isTerminalObj S.F S.X S.h).from S.Y
end TerminalFunctorArrowValues
section MonFunctorCarrierValues
open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.MonoidalCategory
structure JFMonFnCaValQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [h : Category.{0} D]
  [m : MonoidalCategory D]
  F : C ⥤ D
  [a : MonObj F]
  X : C
abbrev JFMonFnCaValQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFMonFnCaValQData C
open Classical in
noncomputable abbrev JFMonFnCaValQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFMonFnCaValQInputOf C) : Prop := letI := S.h; letI := S.m; letI := S.a; (Monoidal.MonFunctorCategoryEquivalence.functorObjObj S.F S.X).X = S.F.obj S.X
end MonFunctorCarrierValues
section ComonFunctorCarrierValues
open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.MonoidalCategory
structure JFComonFnCaValQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [h : Category.{0} D]
  [m : MonoidalCategory D]
  F : C ⥤ D
  [a : ComonObj F]
  X : C
abbrev JFComonFnCaValQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFComonFnCaValQData C
open Classical in
noncomputable abbrev JFComonFnCaValQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFComonFnCaValQInputOf C) : Prop := letI := S.h; letI := S.m; letI := S.a; (Monoidal.ComonFunctorCategoryEquivalence.functorObjObj S.F S.X).X = S.F.obj S.X
end ComonFunctorCarrierValues
section RestrictedCommaIsoComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFRsComIsCpQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Type
  [a : Category.{0} A]
  B : Type
  [b : Category.{0} B]
  P : MorphismProperty C
  Q : MorphismProperty A
  W : MorphismProperty B
  [q : Q.IsMultiplicative]
  [w : W.IsMultiplicative]
  [u : Q.RespectsIso]
  [v : W.RespectsIso]
  L : A ⥤ C
  R : B ⥤ C
  X : P.Comma L R Q W
  Y : P.Comma L R Q W
  l : X.left ≅ Y.left
  r : X.right ≅ Y.right
  h : L.map l.hom ≫ Y.hom = X.hom ≫ R.map r.hom
abbrev JFRsComIsCpQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFRsComIsCpQData C
open Classical in
noncomputable abbrev JFRsComIsCpQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFRsComIsCpQInputOf C) : Prop := letI := S.a; letI := S.b; letI := S.q; letI := S.w; letI := S.u; letI := S.v; let e := MorphismProperty.Comma.isoMk (X := S.X) (Y := S.Y) S.l S.r S.h; e.hom.left = S.l.hom ∧ e.hom.right = S.r.hom
end RestrictedCommaIsoComponents
section RestrictedCommaLeftIdValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFRsCmLeftIdQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Type
  [a : Category.{0} A]
  B : Type
  [b : Category.{0} B]
  P : MorphismProperty C
  Q : MorphismProperty A
  W : MorphismProperty B
  [q : Q.IsMultiplicative]
  [w : W.IsMultiplicative]
  [u : Q.RespectsIso]
  [v : W.RespectsIso]
  L : A ⥤ C
  R : B ⥤ C
  X : P.Comma L R Q W
abbrev JFRsCmLeftIdQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFRsCmLeftIdQData C
open Classical in
noncomputable abbrev JFRsCmLeftIdQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFRsCmLeftIdQInputOf C) : Prop := letI := S.a; letI := S.b; letI := S.q; letI := S.w; letI := S.u; letI := S.v; ((MorphismProperty.Comma.mapLeftId (L := S.L) (R := S.R) (P := S.P) (Q := S.Q) (W := S.W)).hom.app S.X).left = 𝟙 S.X.left
end RestrictedCommaLeftIdValues
section RestrictedCommaLeftEqValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFRsCmLeftEqQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Type
  [a : Category.{0} A]
  B : Type
  [b : Category.{0} B]
  P : MorphismProperty C
  Q : MorphismProperty A
  W : MorphismProperty B
  [q : Q.IsMultiplicative]
  [w : W.IsMultiplicative]
  [u : Q.RespectsIso]
  [v : W.RespectsIso]
  L : A ⥤ C
  R : B ⥤ C
  U : A ⥤ C
  x : L ⟶ U
  y : L ⟶ U
  h : x = y
  p : ∀ X : P.Comma U R Q W, P (x.app X.left ≫ X.hom)
  X : P.Comma U R Q W
abbrev JFRsCmLeftEqQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFRsCmLeftEqQData C
open Classical in
noncomputable abbrev JFRsCmLeftEqQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFRsCmLeftEqQInputOf C) : Prop := letI := S.a; letI := S.b; letI := S.q; letI := S.w; letI := S.u; letI := S.v; ((MorphismProperty.Comma.mapLeftEq (P := S.P) (Q := S.Q) (W := S.W) (R := S.R) S.x S.y S.h S.p).hom.app S.X).left = 𝟙 S.X.left
end RestrictedCommaLeftEqValues
section RestrictedCommaLeftCompValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFRsCmLeftCompQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Type
  [a : Category.{0} A]
  B : Type
  [b : Category.{0} B]
  P : MorphismProperty C
  Q : MorphismProperty A
  W : MorphismProperty B
  [q : Q.IsMultiplicative]
  [w : W.IsMultiplicative]
  [u : Q.RespectsIso]
  [v : W.RespectsIso]
  L : A ⥤ C
  R : B ⥤ C
  U : A ⥤ C
  x : L ⟶ U
  V : A ⥤ C
  y : U ⟶ V
  p : ∀ X : P.Comma U R Q W, P (x.app X.left ≫ X.hom)
  t : ∀ X : P.Comma V R Q W, P (y.app X.left ≫ X.hom)
  z : ∀ X : P.Comma V R Q W, P ((x ≫ y).app X.left ≫ X.hom)
  X : P.Comma V R Q W
abbrev JFRsCmLeftCompQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFRsCmLeftCompQData C
open Classical in
noncomputable abbrev JFRsCmLeftCompQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFRsCmLeftCompQInputOf C) : Prop := letI := S.a; letI := S.b; letI := S.q; letI := S.w; letI := S.u; letI := S.v; ((MorphismProperty.Comma.mapLeftComp (P := S.P) (Q := S.Q) (W := S.W) (R := S.R) S.x S.y S.p S.t S.z).hom.app S.X).left = 𝟙 S.X.left
end RestrictedCommaLeftCompValues
section RestrictedCommaRightIdValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFRsCmRightIdQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Type
  [a : Category.{0} A]
  B : Type
  [b : Category.{0} B]
  P : MorphismProperty C
  Q : MorphismProperty A
  W : MorphismProperty B
  [q : Q.IsMultiplicative]
  [w : W.IsMultiplicative]
  [u : Q.RespectsIso]
  [v : W.RespectsIso]
  L : A ⥤ C
  R : B ⥤ C
  X : P.Comma L R Q W
abbrev JFRsCmRightIdQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFRsCmRightIdQData C
open Classical in
noncomputable abbrev JFRsCmRightIdQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFRsCmRightIdQInputOf C) : Prop := letI := S.a; letI := S.b; letI := S.q; letI := S.w; letI := S.u; letI := S.v; ((MorphismProperty.Comma.mapRightId (L := S.L) (R := S.R) (P := S.P) (Q := S.Q) (W := S.W)).hom.app S.X).right = 𝟙 S.X.right
end RestrictedCommaRightIdValues
section RestrictedCommaRightEqValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFRsCmRightEqQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Type
  [a : Category.{0} A]
  B : Type
  [b : Category.{0} B]
  P : MorphismProperty C
  Q : MorphismProperty A
  W : MorphismProperty B
  [q : Q.IsMultiplicative]
  [w : W.IsMultiplicative]
  [u : Q.RespectsIso]
  [v : W.RespectsIso]
  L : A ⥤ C
  R : B ⥤ C
  U : B ⥤ C
  x : R ⟶ U
  y : R ⟶ U
  h : x = y
  p : ∀ X : P.Comma L R Q W, P (X.hom ≫ x.app X.right)
  X : P.Comma L R Q W
abbrev JFRsCmRightEqQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFRsCmRightEqQData C
open Classical in
noncomputable abbrev JFRsCmRightEqQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFRsCmRightEqQInputOf C) : Prop := letI := S.a; letI := S.b; letI := S.q; letI := S.w; letI := S.u; letI := S.v; ((MorphismProperty.Comma.mapRightEq (P := S.P) (Q := S.Q) (W := S.W) (L := S.L) S.x S.y S.h S.p).hom.app S.X).right = 𝟙 S.X.right
end RestrictedCommaRightEqValues
section RestrictedCommaRightCompValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFRsCmRightCompQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Type
  [a : Category.{0} A]
  B : Type
  [b : Category.{0} B]
  P : MorphismProperty C
  Q : MorphismProperty A
  W : MorphismProperty B
  [q : Q.IsMultiplicative]
  [w : W.IsMultiplicative]
  [u : Q.RespectsIso]
  [v : W.RespectsIso]
  L : A ⥤ C
  R : B ⥤ C
  U : B ⥤ C
  x : R ⟶ U
  V : B ⥤ C
  y : U ⟶ V
  p : ∀ X : P.Comma L R Q W, P (X.hom ≫ x.app X.right)
  t : ∀ X : P.Comma L U Q W, P (X.hom ≫ y.app X.right)
  z : ∀ X : P.Comma L R Q W, P (X.hom ≫ (x ≫ y).app X.right)
  X : P.Comma L R Q W
abbrev JFRsCmRightCompQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFRsCmRightCompQData C
open Classical in
noncomputable abbrev JFRsCmRightCompQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFRsCmRightCompQInputOf C) : Prop := letI := S.a; letI := S.b; letI := S.q; letI := S.w; letI := S.u; letI := S.v; ((MorphismProperty.Comma.mapRightComp (P := S.P) (Q := S.Q) (W := S.W) (L := S.L) S.x S.y S.p S.t S.z).hom.app S.X).right = 𝟙 S.X.right
end RestrictedCommaRightCompValues
section TransformedSquareCorners
open CategoryTheory CategoryTheory.Limits Opposite
structure JFTrSqCorQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [h : Category.{0} D]
  F : C ⥤ D
  G : C ⥤ D
  a : F ⟶ G
  s : Square C
abbrev JFTrSqCorQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFTrSqCorQData C
open Classical in
noncomputable abbrev JFTrSqCorQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFTrSqCorQInputOf C) : Prop := letI := S.h; let f := S.a.mapSquare.app S.s; f.τ₁ = S.a.app S.s.X₁ ∧ f.τ₂ = S.a.app S.s.X₂ ∧ f.τ₃ = S.a.app S.s.X₃ ∧ f.τ₄ = S.a.app S.s.X₄
end TransformedSquareCorners
section OppositeFullCarriers
open CategoryTheory CategoryTheory.Limits Opposite
structure JFOpFuCarQData (C : Type) [Leanify.Types.SmallCategory C] where
  P : ObjectProperty C
  X : P.op.FullSubcategory
abbrev JFOpFuCarQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFOpFuCarQData C
open Classical in
noncomputable abbrev JFOpFuCarQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFOpFuCarQInputOf C) : Prop := (S.P.opEquivalence.functor.obj S.X).unop.obj = S.X.obj.unop
end OppositeFullCarriers
section LaxPseudoUnitComparisons
open CategoryTheory CategoryTheory.Limits Opposite
structure JFLaxPsUnQData (C : Type) [Leanify.Types.SmallBicategory C] where
  D : Type
  [h : Bicategory.{0,0} D]
  F : LaxFunctor C D
  [u : ∀ a, IsIso (F.mapId a)]
  [c : ∀ {a b c} (x : a ⟶ b) (y : b ⟶ c), IsIso (F.mapComp x y)]
  X : C
abbrev JFLaxPsUnQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFLaxPsUnQData C
open Classical in
noncomputable abbrev JFLaxPsUnQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFLaxPsUnQInputOf C) : Prop := letI := S.h; letI := S.u; letI : ∀ {a b c} (x : a ⟶ b) (y : b ⟶ c), IsIso (S.F.mapComp x y) := @S.c; ((Pseudofunctor.mkOfLax' S.F).mapId S.X).inv = S.F.mapId S.X
end LaxPseudoUnitComparisons
section OplaxPseudoUnitComparisons
open CategoryTheory CategoryTheory.Limits Opposite
structure JFOplaxPsUnQData (C : Type) [Leanify.Types.SmallBicategory C] where
  D : Type
  [h : Bicategory.{0,0} D]
  F : OplaxFunctor C D
  [u : ∀ a, IsIso (F.mapId a)]
  [c : ∀ {a b c} (x : a ⟶ b) (y : b ⟶ c), IsIso (F.mapComp x y)]
  X : C
abbrev JFOplaxPsUnQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFOplaxPsUnQData C
open Classical in
noncomputable abbrev JFOplaxPsUnQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFOplaxPsUnQInputOf C) : Prop := letI := S.h; letI := S.u; letI : ∀ {a b c} (x : a ⟶ b) (y : b ⟶ c), IsIso (S.F.mapComp x y) := @S.c; ((Pseudofunctor.mkOfOplax' S.F).mapId S.X).hom = S.F.mapId S.X
end OplaxPseudoUnitComparisons
section OplaxStrongComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFOplStCmQData (C : Type) [Leanify.Types.SmallBicategory C] where
  D : Type
  [h : Bicategory.{0,0} D]
  F : OplaxFunctor C D
  G : OplaxFunctor C D
  H : OplaxFunctor C D
  a : Oplax.StrongTrans F G
  b : Oplax.StrongTrans G H
  X : C
abbrev JFOplStCmQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFOplStCmQData C
open Classical in
noncomputable abbrev JFOplStCmQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFOplStCmQInputOf C) : Prop := letI := S.h; (Oplax.StrongTrans.vcomp S.a S.b).app S.X = S.a.app S.X ≫ S.b.app S.X ∧ (Oplax.StrongTrans.id S.F).app S.X = 𝟙 (S.F.obj S.X)
end OplaxStrongComponents
section PathFunctorEdgeValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPaFnEdQData (C : Type) [Leanify.Types.SmallQuiver C] where
  D : Type
  [h : Category.{0} D]
  F : Prefunctor C D
  X : C
  Y : C
  f : X ⟶ Y
abbrev JFPaFnEdQInputOf (C : Type) [Leanify.Types.SmallQuiver C] := JFPaFnEdQData C
open Classical in
noncomputable abbrev JFPaFnEdQLawOf {C : Type} [Leanify.Types.SmallQuiver C] (S : JFPaFnEdQInputOf C) : Prop := letI := S.h; (Paths.lift S.F).map S.f.toPath = S.F.map S.f
end PathFunctorEdgeValues
section PresheafClassifierArrows
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPresheafClArQData (C : Type) [Leanify.Types.SmallCategory C] where
  F : Cᵒᵖ ⥤ Type
  G : Cᵒᵖ ⥤ Type
  m : F ⟶ G
  [h : Mono m]
abbrev JFPresheafClArQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFPresheafClArQData C
open Classical in
noncomputable abbrev JFPresheafClArQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPresheafClArQInputOf C) : Prop := letI := S.h; (Presheaf.classifier C).χ S.m = Presheaf.χ S.m
end PresheafClassifierArrows
section SheafClassifierArrows
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSheafClArQData (C : Type) [Leanify.Types.SmallCategory C] where
  J : GrothendieckTopology C
  F : Sheaf J (Type)
  G : Sheaf J (Type)
  m : F ⟶ G
  [h : Mono m]
abbrev JFSheafClArQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSheafClArQData C
open Classical in
noncomputable abbrev JFSheafClArQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSheafClArQInputOf C) : Prop := letI := S.h; (Sheaf.classifier S.J).χ S.m = Sheaf.χ S.m
end SheafClassifierArrows
section GlobalRestrictionComposites
open CategoryTheory CategoryTheory.Limits Opposite
structure JFGlResCoQData (C : Type) [Leanify.Types.SmallCategory C] where
  J : GrothendieckTopology C
  A : Type
  [h : Category.{0} A]
  [w : HasWeakSheafify J A]
  [g : HasGlobalSectionsFunctor J A]
  F : Sheaf J A
  X : C
  Y : C
  f : X ⟶ Y
abbrev JFGlResCoQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFGlResCoQData C
open Classical in
noncomputable abbrev JFGlResCoQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFGlResCoQInputOf C) : Prop := letI := S.h; letI := S.w; letI := S.g; S.F.ΓRes (op S.Y) ≫ S.F.obj.map S.f.op = S.F.ΓRes (op S.X)
end GlobalRestrictionComposites
section MatchingSieveCompatibility
open CategoryTheory CategoryTheory.Limits Opposite
structure JFMtSiCpQData (C : Type) [Leanify.Types.SmallCategory C] where
  P : Cᵒᵖ ⥤ Type
  X : C
  R : Sieve X
  x : Presieve.FamilyOfElements P (R : Presieve X)
abbrev JFMtSiCpQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFMtSiCpQData C
open Classical in
noncomputable abbrev JFMtSiCpQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFMtSiCpQInputOf C) : Prop := S.x.Compatible ↔ Presieve.FamilyOfElements.SieveCompatible (S := S.R) S.x
end MatchingSieveCompatibility
section ObjectFamilyRefinements
open CategoryTheory CategoryTheory.Limits Opposite
structure JFObFaRefQData (C : Type) [Leanify.Types.SmallCategory C] where
  F : Cᵒᵖ ⥤ Type
  G : Cᵒᵖ ⥤ Type
  a : F ⟶ G
  I : Type
  Y : I → C
  x : Presheaf.FamilyOfElementsOnObjects F Y
abbrev JFObFaRefQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFObFaRefQData C
open Classical in
noncomputable abbrev JFObFaRefQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFObFaRefQInputOf C) : Prop := S.x.IsCompatible → Presheaf.FamilyOfElementsOnObjects.IsCompatible (F := S.G) (Y := S.Y) (fun i => S.a.app (op (S.Y i)) (S.x i))
end ObjectFamilyRefinements
section LiftedSieveArrowValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFLfSiArQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  Y : C
  S : Sieve X
  f : Y ⟶ X
  h : S f
abbrev JFLfSiArQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFLfSiArQData C
open Classical in
noncomputable abbrev JFLfSiArQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLfSiArQInputOf C) : Prop := (Sieve.uliftFunctorInclusion.{0} S.S |>.app (op S.Y) ⟨⟨S.f, S.h⟩⟩).down = S.f
end LiftedSieveArrowValues
section SheafForkProjectionValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFShFkPrQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Type
  [h : Category.{0} A]
  [p : HasProducts.{0} A]
  P : Cᵒᵖ ⥤ A
  X : C
  R : Presieve X
  Y : C
  f : Y ⟶ X
  w : R f
abbrev JFShFkPrQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFShFkPrQData C
open Classical in
noncomputable abbrev JFShFkPrQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFShFkPrQInputOf C) : Prop := letI := S.h; letI := S.p; let a : S.P.obj (op S.X) ⟶ Presheaf.firstObj S.R S.P := Presheaf.forkMap S.R S.P; a ≫ Limits.Pi.π (fun i : Σ V, { f : V ⟶ S.X // S.R f } => S.P.obj (op i.1)) ⟨S.Y, S.f, S.w⟩ = S.P.map S.f.op
end SheafForkProjectionValues
section MonicImageSetValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFMonImSetQData (C : Type) where
  m : MonoOver C
abbrev JFMonImSetQInputOf (C : Type) := JFMonImSetQData C
open Classical in
noncomputable abbrev JFMonImSetQLawOf {C : Type} (S : JFMonImSetQInputOf C) : Prop := (_root_.Types.monoOverEquivalenceSet C).functor.obj S.m = Set.range S.m.1.hom
end MonicImageSetValues
section SigmaCofanInjections
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSigCoInQData (C : Type) where
  F : C → Type
  i : C
  x : F i
abbrev JFSigCoInQInputOf (C : Type) := JFSigCoInQData C
open Classical in
noncomputable abbrev JFSigCoInQLawOf {C : Type} (S : JFSigCoInQInputOf C) : Prop := (CofanTypes.sigma S.F).ι ⟨S.i⟩ S.x = ⟨S.i, S.x⟩
end SigmaCofanInjections
section RelationConverseInvolution
open CategoryTheory CategoryTheory.Limits Opposite
structure JFRelConvInvQData (C : Type) where
  D : Type
  r : RelCat.Hom C D
abbrev JFRelConvInvQInputOf (C : Type) := JFRelConvInvQData C
open Classical in
noncomputable abbrev JFRelConvInvQLawOf {C : Type} (S : JFRelConvInvQInputOf C) : Prop := RelCat.unopFunctor.map (RelCat.opFunctor.map S.r) = S.r
end RelationConverseInvolution
section ReflexiveFreeAdjunctionValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFReFlAdjValQData (C : Type) [Leanify.Types.SmallCategory C] where
  V : Type
  [h : ReflQuiver.{0} V]
  F : Cat.FreeRefl V ⥤ C
abbrev JFReFlAdjValQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFReFlAdjValQData C
open Classical in
noncomputable abbrev JFReFlAdjValQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFReFlAdjValQInputOf C) : Prop := letI := S.h; ReflQuiv.adj.{0,0}.homEquiv (ReflQuiv.of S.V) (Cat.of C) ((Cat.Hom.equivFunctor _ _).symm S.F) = ReflQuiv.adj.homEquiv S.F
end ReflexiveFreeAdjunctionValues
section LaxBraidedUnderlyingObjects
open CategoryTheory CategoryTheory.Limits Opposite
structure JFLxBrUnObQData (C : Type) [Leanify.Types.SmallCategory C] where
  [m : MonoidalCategory C]
  [b : BraidedCategory C]
  D : Type
  [h : Category.{0} D]
  [n : MonoidalCategory D]
  [d : BraidedCategory D]
  F : LaxBraidedFunctor C D
  X : C
abbrev JFLxBrUnObQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFLxBrUnObQData C
open Classical in
noncomputable abbrev JFLxBrUnObQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLxBrUnObQInputOf C) : Prop := letI := S.m; letI := S.b; letI := S.h; letI := S.n; letI := S.d; (LaxBraidedFunctor.forget.obj S.F).obj S.X = S.F.obj S.X
end LaxBraidedUnderlyingObjects
section CategoricalSquareProjections
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCtgSqPrQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Type
  [a : Category.{0} A]
  B : Type
  [b : Category.{0} B]
  D : Type
  [d : Category.{0} D]
  F : A ⥤ B
  G : D ⥤ B
  S : CategoricalPullback.CatCommSqOver F G C
  T : CategoricalPullback.CatCommSqOver F G C
  f : S ⟶ T
abbrev JFCtgSqPrQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCtgSqPrQData C
open Classical in
noncomputable abbrev JFCtgSqPrQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCtgSqPrQInputOf C) : Prop := letI := S.a; letI := S.b; letI := S.d; (CategoricalPullback.CatCommSqOver.fstFunctor S.F S.G C).map S.f = S.f.fst ∧ (CategoricalPullback.CatCommSqOver.sndFunctor S.F S.G C).map S.f = S.f.snd
end CategoricalSquareProjections
section PresheafOverElementImages
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPrOvElImQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Cᵒᵖ ⥤ Type
  F : Cᵒᵖ ⥤ Type
  G : Cᵒᵖ ⥤ Type
  a : F ⟶ A
  b : G ⟶ A
  X : C
  t : yoneda.obj X ⟶ A
  x : OverPresheafAux.OverArrows a t
  f : F ⟶ G
  h : f ≫ b = a
abbrev JFPrOvElImQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFPrOvElImQData C
open Classical in
noncomputable abbrev JFPrOvElImQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPrOvElImQInputOf C) : Prop := (OverPresheafAux.OverArrows.map₁ (μ := S.b) S.x S.f S.h).val = S.f.app (op S.X) S.x.val
end PresheafOverElementImages
section PresheafOverElementRestrictions
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPrOvElReQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Cᵒᵖ ⥤ Type
  F : Cᵒᵖ ⥤ Type
  a : F ⟶ A
  X : C
  Y : C
  f : X ⟶ Y
  t : yoneda.obj Y ⟶ A
  x : OverPresheafAux.OverArrows a t
abbrev JFPrOvElReQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFPrOvElReQData C
open Classical in
noncomputable abbrev JFPrOvElReQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPrOvElReQInputOf C) : Prop := (OverPresheafAux.OverArrows.map₂ (s := yoneda.map S.f ≫ S.t) S.x S.f rfl).val = S.F.map S.f.op S.x.val
end PresheafOverElementRestrictions
section YonedaCollectionSectionValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFYoCollSeQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Cᵒᵖ ⥤ Type
  F : (CostructuredArrow yoneda A)ᵒᵖ ⥤ Type
  G : (CostructuredArrow yoneda A)ᵒᵖ ⥤ Type
  a : F ⟶ G
  X : C
  x : OverPresheafAux.YonedaCollection F X
abbrev JFYoCollSeQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFYoCollSeQData C
open Classical in
noncomputable abbrev JFYoCollSeQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFYoCollSeQInputOf C) : Prop := (OverPresheafAux.YonedaCollection.map₁ S.a S.x).snd = S.G.map (eqToHom (by rw [OverPresheafAux.YonedaCollection.map₁_fst])) (S.a.app (op (CostructuredArrow.mk S.x.fst)) S.x.snd)
end YonedaCollectionSectionValues
section LeftFractionCompositeNumerators
open CategoryTheory CategoryTheory.Limits Opposite
structure JFLfFrCoNuQData (C : Type) [Leanify.Types.SmallCategory C] where
  W : MorphismProperty C
  [h : W.HasLeftCalculusOfFractions]
  X : C
  Y : C
  Z : C
  a : W.LeftFraction X Y
  b : W.LeftFraction Y Z
  c : W.LeftFraction a.Y' b.Y'
  w : b.f ≫ c.s = a.s ≫ c.f
abbrev JFLfFrCoNuQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFLfFrCoNuQData C
open Classical in
noncomputable abbrev JFLfFrCoNuQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLfFrCoNuQInputOf C) : S.X ⟶ S.c.Y' := letI := S.h; (S.a.comp₀ S.b S.c).f
open Classical in
noncomputable abbrev JFLfFrCoNuQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLfFrCoNuQInputOf C) : S.X ⟶ S.c.Y' := S.a.f ≫ S.c.f
end LeftFractionCompositeNumerators
section ConcreteBinaryFirstProjections
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCoBiFstQData (C : Type) [Leanify.Types.SmallCategory C] where
  FC : C → C → Type
  CC : C → Type
  [u : ∀ X Y, FunLike (FC X Y) (CC X) (CC Y)]
  [c : ConcreteCategory.{0} C FC]
  X : C
  Y : C
  [p : HasBinaryProduct X Y]
  [h : PreservesLimit (pair X Y) (forget C)]
  x : ToType (X ⨯ Y)
abbrev JFCoBiFstQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCoBiFstQData C
open Classical in
noncomputable abbrev JFCoBiFstQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCoBiFstQInputOf C) : Prop := letI := S.u; letI := S.c; letI := S.p; letI := S.h; (Limits.Concrete.prodEquiv S.X S.Y S.x).fst = (Limits.prod.fst : (S.X ⨯ S.Y) ⟶ S.X) S.x
end ConcreteBinaryFirstProjections
section OppositeSquareCorners
open CategoryTheory CategoryTheory.Limits Opposite
structure JFOpSqCorQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : Square C
  Y : Square C
  f : X ⟶ Y
abbrev JFOpSqCorQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFOpSqCorQData C
open Classical in
noncomputable abbrev JFOpSqCorQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFOpSqCorQInputOf C) : Prop := (Square.opFunctor (C := C) |>.map S.f.op).τ₁ = S.f.τ₄.op
end OppositeSquareCorners
section CommaPropertyConditions
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCmPrCondQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Type
  [a : Category.{0} A]
  B : Type
  [b : Category.{0} B]
  F : A ⥤ C
  G : B ⥤ C
  P : ObjectProperty A
  Q : ObjectProperty B
  X : Comma F G
abbrev JFCmPrCondQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCmPrCondQData C
open Classical in
noncomputable abbrev JFCmPrCondQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCmPrCondQInputOf C) : Prop := letI := S.a; letI := S.b; ObjectProperty.comma S.F S.G S.P S.Q S.X ↔ S.P S.X.left ∧ S.Q S.X.right
end CommaPropertyConditions
section SubmonoidFunctorInclusions
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSubMoFnInQData (C : Type) [Leanify.Types.SmallCategory C] where
  M : C ⥤ MonCat.{0}
  P : SubmonoidFunctor M
  X : C
  x : P.obj X
abbrev JFSubMoFnInQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSubMoFnInQData C
open Classical in
noncomputable abbrev JFSubMoFnInQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSubMoFnInQInputOf C) : Prop := S.P.ι.app S.X S.x = S.x.val
end SubmonoidFunctorInclusions
section IdentityTransformationAssembly
open CategoryTheory CategoryTheory.Limits Opposite
structure JFIdTrAsQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Type
  [a : Category.{0} A]
  B : Type
  [b : Category.{0} B]
  F : A ⊕ B ⥤ C
abbrev JFIdTrAsQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFIdTrAsQData C
open Classical in
noncomputable abbrev JFIdTrAsQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFIdTrAsQInputOf C) : Prop := letI := S.a; letI := S.b; CategoryTheory.Sum.natTransOfWhiskerLeftInlInr (𝟙 (CategoryTheory.Sum.inl_ S.A S.B ⋙ S.F)) (𝟙 (CategoryTheory.Sum.inr_ S.A S.B ⋙ S.F)) = 𝟙 S.F
end IdentityTransformationAssembly
section StructuredIsoRightComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFStrIsoRiQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [h : Category.{0} D]
  F : C ⥤ D
  X : D
  A : StructuredArrow X F
  B : StructuredArrow X F
  e : A.right ≅ B.right
  w : A.hom ≫ F.map e.hom = B.hom
abbrev JFStrIsoRiQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFStrIsoRiQData C
open Classical in
noncomputable abbrev JFStrIsoRiQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFStrIsoRiQInputOf C) : Prop := letI := S.h; (StructuredArrow.isoMk (f := S.A) (f' := S.B) S.e S.w).hom.right = S.e.hom
end StructuredIsoRightComponents
section StructuredArrowPrecompositionValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFStrPreValQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [h : Category.{0} D]
  F : C ⥤ D
  E : Type
  [e : Category.{0} E]
  G : D ⥤ E
  X : E
  f : StructuredArrow X G
  Y : StructuredArrow f (StructuredArrow.pre X F G)
abbrev JFStrPreValQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFStrPreValQData C
open Classical in
noncomputable abbrev JFStrPreValQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFStrPreValQInputOf C) : Prop := letI := S.h; letI := S.e; ((StructuredArrow.preEquivalence S.F S.f).functor.obj S.Y).hom = S.Y.hom.right
end StructuredArrowPrecompositionValues
section CostructuredArrowPrecompositionValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCoStrPreValQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [h : Category.{0} D]
  F : C ⥤ D
  E : Type
  [e : Category.{0} E]
  G : D ⥤ E
  X : E
  f : CostructuredArrow G X
  Y : CostructuredArrow (CostructuredArrow.pre F G X) f
abbrev JFCoStrPreValQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCoStrPreValQData C
open Classical in
noncomputable abbrev JFCoStrPreValQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCoStrPreValQInputOf C) : Prop := letI := S.h; letI := S.e; ((CostructuredArrow.preEquivalence S.F S.f).functor.obj S.Y).hom = S.Y.hom.left
end CostructuredArrowPrecompositionValues
section StructuredArrowIdentityComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFStrIdValQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [h : Category.{0} D]
  F : C ⥤ D
  X : D
  Y : StructuredArrow X F
abbrev JFStrIdValQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFStrIdValQData C
open Classical in
noncomputable abbrev JFStrIdValQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFStrIdValQInputOf C) : Prop := letI := S.h; ((StructuredArrow.map₂IdIso S.X (𝟙 S.X) ((Functor.rightUnitor S.F).hom ≫ (Functor.leftUnitor S.F).inv) rfl rfl).hom.app S.Y).right = 𝟙 S.Y.right
end StructuredArrowIdentityComponents
section CostructuredArrowIdentityComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCoStrIdValQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [h : Category.{0} D]
  F : C ⥤ D
  X : D
  Y : CostructuredArrow F X
abbrev JFCoStrIdValQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCoStrIdValQData C
open Classical in
noncomputable abbrev JFCoStrIdValQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCoStrIdValQInputOf C) : Prop := letI := S.h; ((CostructuredArrow.map₂IdIso ((Functor.leftUnitor S.F).hom ≫ (Functor.rightUnitor S.F).inv) S.X (𝟙 S.X) rfl rfl).hom.app S.Y).left = 𝟙 S.Y.left
end CostructuredArrowIdentityComponents
section StructuredProductRecovery
open CategoryTheory CategoryTheory.Limits Opposite
structure JFStrPrRecQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [h : Category.{0} D]
  F : C ⥤ D
  A : Type
  [a : Category.{0} A]
  B : Type
  [b : Category.{0} B]
  G : A ⥤ B
  X : D
  Y : B
  p : StructuredArrow X F
  q : StructuredArrow Y G
abbrev JFStrPrRecQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFStrPrRecQData C
open Classical in
noncomputable abbrev JFStrPrRecQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFStrPrRecQInputOf C) : Prop := letI := S.h; letI := S.a; letI := S.b; (StructuredArrow.prodFunctor S.X S.Y S.F S.G).obj ((StructuredArrow.prodInverse S.X S.Y S.F S.G).obj (S.p, S.q)) = (S.p, S.q)
end StructuredProductRecovery
section ConstantSheafTransposeRecovery
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCtShTraReQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Type
  [h : Category.{0} A]
  J : GrothendieckTopology C
  [w : HasWeakSheafify J A]
  X : C
  t : IsTerminal X
  F : Sheaf J A
  Y : A
  f : (constantSheaf J A).obj Y ⟶ F
abbrev JFCtShTraReQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCtShTraReQData C
open Classical in
noncomputable abbrev JFCtShTraReQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCtShTraReQInputOf C) : Prop := letI := S.h; letI := S.w; let e := (constantSheafAdj S.J S.A S.t).homEquiv S.Y S.F; e.symm (e S.f) = S.f
end ConstantSheafTransposeRecovery
section BottomTopologyPresentations
open CategoryTheory CategoryTheory.Limits Opposite
structure JFBotToPrQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Type
  [h : Category.{0} A]
  P : Cᵒᵖ ⥤ A
abbrev JFBotToPrQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFBotToPrQData C
open Classical in
noncomputable abbrev JFBotToPrQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFBotToPrQInputOf C) : Prop := letI := S.h; let e := sheafBotEquivalence (C := C) (A := S.A); e.functor.obj (e.inverse.obj S.P) = S.P
end BottomTopologyPresentations
section SheafSectionRestrictionValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFShSeReVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Type
  [h : Category.{0} A]
  J : GrothendieckTopology C
  F : Sheaf J A
  E : A
  X : C
  Y : C
  f : X ⟶ Y
  g : E ⟶ F.obj.obj (op Y)
abbrev JFShSeReVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFShSeReVlQData C
open Classical in
noncomputable abbrev JFShSeReVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFShSeReVlQInputOf C) : Prop := letI := S.h; (sheafOver S.F S.E).obj.map S.f.op S.g = S.g ≫ S.F.obj.map S.f.op
end SheafSectionRestrictionValues
section TypeSectionRecovery
open CategoryTheory CategoryTheory.Limits Opposite
structure JFTySeReQData (C : Type) where
  P : (Type)ᵒᵖ ⥤ Type
  h : Presheaf.IsSheaf typesGrothendieckTopology P
  x : P.obj (op C)
abbrev JFTySeReQInputOf (C : Type) := JFTySeReQData C
open Classical in
noncomputable abbrev JFTySeReQLawOf {C : Type} (S : JFTySeReQInputOf C) : Prop := (CategoryTheory.evalEquiv S.P S.h C).symm (CategoryTheory.eval S.P C S.x) = S.x
end TypeSectionRecovery
section FunctorCategoryCoreObjects
open CategoryTheory CategoryTheory.Limits Opposite
structure JFFnCaCrObQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Type
  [h : Category.{0} A]
  F : Core (C ⥤ A)
  X : Core C
abbrev JFFnCaCrObQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFFnCaCrObQData C
open Classical in
noncomputable abbrev JFFnCaCrObQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFnCaCrObQInputOf C) : Prop := letI := S.h; (((coreFunctor C S.A).obj S.F).obj S.X).of = S.F.of.obj S.X.of
end FunctorCategoryCoreObjects
section TwoSquareTransformationValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFTwSqTrVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Type
  [a : Category.{0} A]
  B : Type
  [b : Category.{0} B]
  D : Type
  [d : Category.{0} D]
  T : C ⥤ A
  L : C ⥤ B
  R : A ⥤ D
  F : B ⥤ D
  x : T ⋙ R ⟶ L ⋙ F
abbrev JFTwSqTrVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFTwSqTrVlQData C
open Classical in
noncomputable abbrev JFTwSqTrVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFTwSqTrVlQInputOf C) : Prop := letI := S.a; letI := S.b; letI := S.d; TwoSquare.equivNatTrans S.T S.L S.R S.F (TwoSquare.mk S.T S.L S.R S.F S.x) = S.x
end TwoSquareTransformationValues

section
open LinearAlgebra.FreeProduct
open scoped DirectSum
structure JBAlgebraFamilyOf where
  R : CommRingCat.{0}
  n : ℕ
  A : Fin (n+1) → AlgCat.{0} R
  B : AlgCat.{0} R
  F : {i : Fin (n+1)} → A i →ₐ[R] B
  i : Fin (n+1)
  a : A i
  r : R
  w : B → ℝ
noncomputable abbrev JBAlgebraFamilyValueOf (z : JBAlgebraFamilyOf) : ℝ :=
  z.w (LinearAlgebra.FreeProduct.lift z.R (fun j => z.A j) z.F (ι z.R (fun j => z.A j) z.i z.a))
noncomputable abbrev JBAlgebraFamilyBaseOf (z : JBAlgebraFamilyOf) : ℝ :=
  z.w (z.F z.a)
noncomputable abbrev JBAlgebraFamilyLiftOf (z : JBAlgebraFamilyOf) : Prop :=
  (LinearAlgebra.FreeProduct.lift z.R (fun j => z.A j) z.F).comp (ι z.R (fun j => z.A j) z.i) = z.F (i := z.i)
noncomputable abbrev JBAlgebraFamilyScalarOf (z : JBAlgebraFamilyOf) : Prop :=
  LinearAlgebra.FreeProduct.lift z.R (fun j => z.A j) z.F (algebraMap z.R _ z.r) = algebraMap z.R z.B z.r
noncomputable abbrev JBAlgebraFamilyFactorOf (z : JBAlgebraFamilyOf) : Prop :=
  LinearAlgebra.FreeProduct.of (i := z.i) z.R (fun j => z.A j) 1 = 1
noncomputable abbrev JBAlgebraFamilyLinearOf (z : JBAlgebraFamilyOf) : Prop :=
  LinearAlgebra.FreeProduct.lof z.R (fun j => z.A j) z.i z.a = ι' z.R (fun j => z.A j) (DirectSum.lof z.R _ (fun j => z.A j) z.i z.a)
noncomputable abbrev JBAlgebraFamilyIdentityOf (z : JBAlgebraFamilyOf) : Prop :=
  LinearAlgebra.FreeProduct.lof z.R (fun j => z.A j) z.i 1 = 1
noncomputable abbrev JBAlgebraFamilyPowerOf (z : JBAlgebraFamilyOf) : Prop :=
  powerAlgebraEquivFreeTensorAlgebra z.R (fun j => z.A j) 1 = 1

end
section
open scoped TensorProduct
structure JBQuadraticTensorOf where
  R : CommRingCat.{0}
  hR : Invertible (2 : R)
  V : ModuleCat.{0} R
  W : ModuleCat.{0} R
  Q : QuadraticForm R V
  P : QuadraticForm R W
  f : Q.Isometry Q
  g : P.Isometry P
  x : V
  y : W
  w : R → ℝ
noncomputable abbrev JBQuadraticTensorValueOf (z : JBQuadraticTensorOf) : ℝ :=
  let _ := z.hR
  z.w ((QuadraticForm.tmul z.Q z.P) (z.x ⊗ₜ[z.R] z.y))
noncomputable abbrev JBQuadraticTensorBaseOf (z : JBQuadraticTensorOf) : ℝ :=
  z.w (z.P z.y * z.Q z.x)
noncomputable abbrev JBQuadraticTensorMapOf (z : JBQuadraticTensorOf) : Prop :=
  let _ := z.hR
  (QuadraticMap.tmul z.Q z.P) (z.x ⊗ₜ[z.R] z.y) = z.Q z.x ⊗ₜ[z.R] z.P z.y
noncomputable abbrev JBQuadraticTensorEqOf (z : JBQuadraticTensorOf) : Prop :=
  QuadraticMap.Isometry.ofEq (rfl : z.Q = z.Q) z.x = z.x
noncomputable abbrev JBQuadraticTensorSymmetryOf (z : JBQuadraticTensorOf) : Prop :=
  let _ := z.hR
  QuadraticForm.tensorComm z.Q z.P (z.x ⊗ₜ[z.R] z.y) = z.y ⊗ₜ[z.R] z.x
noncomputable abbrev JBQuadraticTensorProductOf (z : JBQuadraticTensorOf) : Prop :=
  let _ := z.hR
  (z.f.tmul z.g) (z.x ⊗ₜ[z.R] z.y) = z.f z.x ⊗ₜ[z.R] z.g z.y
noncomputable abbrev JBQuadraticTensorAssocOf (z : JBQuadraticTensorOf) : Prop :=
  let _ := z.hR
  QuadraticForm.tensorAssoc z.Q z.P z.Q ((z.x ⊗ₜ[z.R] z.y) ⊗ₜ[z.R] z.x) = z.x ⊗ₜ[z.R] (z.y ⊗ₜ[z.R] z.x)
noncomputable abbrev JBQuadraticTensorRightOf (z : JBQuadraticTensorOf) : Prop :=
  let _ := z.hR
  QuadraticForm.tensorRId z.Q (z.x ⊗ₜ[z.R] (1 : z.R)) = z.x
noncomputable abbrev JBQuadraticTensorLeftOf (z : JBQuadraticTensorOf) : Prop :=
  let _ := z.hR
  QuadraticForm.tensorLId z.P ((1 : z.R) ⊗ₜ[z.R] z.y) = z.y

end
section
open ContinuousMap
structure JBHomotopyFactorOf (E : Type) [TopologicalSpace E] where
  f : ContinuousMap.HomotopyEquiv E E
  g : ContinuousMap.HomotopyEquiv E E
  h : E ≃ₜ E
  x : E
  y : E
  a : ℕ → E
  n : ℕ
variable {E : Type} [TopologicalSpace E]
noncomputable abbrev JBHomotopyFactorPointOf (z : JBHomotopyFactorOf E) : E :=
  (z.f.trans z.g) z.x
noncomputable abbrev JBHomotopyFactorIterOf (z : JBHomotopyFactorOf E) : E :=
  ContinuousMap.HomotopyEquiv.Simps.apply z.g (ContinuousMap.HomotopyEquiv.Simps.apply z.f z.x)
noncomputable abbrev JBHomotopyFactorInvOf (z : JBHomotopyFactorOf E) : Prop :=
  ContinuousMap.HomotopyEquiv.Simps.symm_apply (z.f.trans z.g) z.y = z.f.symm (z.g.symm z.y)
noncomputable abbrev JBHomotopyFactorIdentityOf (z : JBHomotopyFactorOf E) : Prop :=
  ContinuousMap.HomotopyEquiv.refl E z.x = z.x
noncomputable abbrev JBHomotopyFactorHomeoOf (z : JBHomotopyFactorOf E) : Prop :=
  z.h.toHomotopyEquiv z.x = z.h z.x
noncomputable abbrev JBHomotopyFactorProductOf (z : JBHomotopyFactorOf E) : Prop :=
  z.f.prodCongr z.g (z.x,z.y) = (z.f z.x,z.g z.y)
noncomputable abbrev JBHomotopyFactorSequenceOf (z : JBHomotopyFactorOf E) : Prop :=
  ContinuousMap.HomotopyEquiv.piCongrRight (X := fun _ : ℕ => E) (Y := fun _ => E) (fun _ => z.f) z.a z.n = z.f (z.a z.n)
noncomputable abbrev JBHomotopyFactorSwapOf (z : JBHomotopyFactorOf E) : Prop :=
  (z.f.prodCongr z.g).symm (z.x,z.y) = (z.f.symm z.x,z.g.symm z.y)

end
section
structure JBCantorCodingOf where
  x : cantorSet
  n : ℕ
noncomputable abbrev JBCantorCodingValueOf (z : JBCantorCodingOf) : ℝ :=
  Real.ofDigits (cantorToTernary z.x).get
noncomputable abbrev JBCantorCodingPointOf (z : JBCantorCodingOf) : ℝ :=
  z.x.val
noncomputable abbrev JBCantorCodingStayOf (z : JBCantorCodingOf) : Prop :=
  (cantorSequence z.x).get z.n ∈ cantorSet
noncomputable abbrev JBCantorCodingDigitOf (z : JBCantorCodingOf) : Prop :=
  (cantorToTernary z.x).get z.n ≠ 1
noncomputable abbrev JBCantorCodingBinaryOf (z : JBCantorCodingOf) : Prop :=
  cantorSetEquivNatToBool z.x z.n = (cantorToBinary z.x).get z.n
noncomputable abbrev JBCantorCodingTopOf (z : JBCantorCodingOf) : Prop :=
  cantorSetHomeomorphNatToBool z.x = cantorSetEquivNatToBool z.x
noncomputable abbrev JBCantorCodingInverseOf (z : JBCantorCodingOf) : Prop :=
  cantorSetHomeomorphNatToBool.symm (cantorSetEquivNatToBool z.x) = z.x
noncomputable abbrev JBCantorCodingSquareOf (z : JBCantorCodingOf) : Prop :=
  cantorSpaceHomeomorphNatToCantorSpace.symm (cantorSpaceHomeomorphNatToCantorSpace (cantorSetEquivNatToBool z.x)) = cantorSetEquivNatToBool z.x

end
section
open scoped CompactlySupported NNReal
open CompactlySupportedContinuousMap
structure JBCompactPullOf (E : Type) [TopologicalSpace E] where
  f : C_c(E, ℝ)
  g : C_c(E, ℝ)
  h : CocompactMap E E
  x : E
  L : C_c(E, ℝ≥0) →ₗ[ℝ≥0] ℝ≥0
variable {E : Type} [TopologicalSpace E]
noncomputable abbrev JBCompactPullPointOf (z : JBCompactPullOf E) : ℝ :=
  (z.f.comp z.h) z.x
noncomputable abbrev JBCompactPullImageOf (z : JBCompactPullOf E) : ℝ :=
  z.f (z.h z.x)
noncomputable abbrev JBCompactPullAddOf (z : JBCompactPullOf E) : Prop :=
  compAddMonoidHom z.h (z.f + z.g) = z.f.comp z.h + z.g.comp z.h
noncomputable abbrev JBCompactPullMulOf (z : JBCompactPullOf E) : Prop :=
  compMulHom z.h (z.f * z.g) = z.f.comp z.h * z.g.comp z.h
noncomputable abbrev JBCompactPullLinearOf (z : JBCompactPullOf E) : Prop :=
  compLinearMap (R := ℝ) z.h z.f = z.f.comp z.h
noncomputable abbrev JBCompactPullAlgebraOf (z : JBCompactPullOf E) : Prop :=
  compNonUnitalAlgHom (R := ℝ) z.h z.f = z.f.comp z.h
noncomputable abbrev JBCompactPullExtendedOf (z : JBCompactPullOf E) : ℝ :=
  toRealPositiveLinear z.L z.f
noncomputable abbrev JBCompactPullDiffOf (z : JBCompactPullOf E) : ℝ :=
  (z.L (nnrealPart z.f) : ℝ) - z.L (nnrealPart (-z.f))
noncomputable abbrev JBCompactPullRestoreOf (z : JBCompactPullOf E) : Prop :=
  toNNRealLinear (toRealPositiveLinear z.L) = z.L

end
section
structure JBConeActionOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  C : ConvexCone ℝ E
  f : E →ₗ[ℝ] E
  U : Submodule ℝ E
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBConeActionCarrierOf (z : JBConeActionOf E) : Set E :=
  (z.C.map z.f : Set E)
noncomputable abbrev JBConeActionImageOf (z : JBConeActionOf E) : Set E :=
  z.f '' (z.C : Set E)
noncomputable abbrev JBConeActionReverseOf (z : JBConeActionOf E) : Set E :=
  (z.C.comap z.f : Set E)
noncomputable abbrev JBConeActionPreOf (z : JBConeActionOf E) : Set E :=
  z.f ⁻¹' (z.C : Set E)
noncomputable abbrev JBConeActionSubOf (z : JBConeActionOf E) : Prop :=
  (z.U.toConvexCone : Set E) = (z.U : Set E)
noncomputable abbrev JBConeActionFlatOf (z : JBConeActionOf E) : Prop :=
  z.C.Salient ↔ ¬ z.C.Flat
noncomputable abbrev JBConeActionSpanOf (z : JBConeActionOf E) : Prop :=
  z.C.IsReproducing → Submodule.span ℝ (z.C : Set E) = ⊤
noncomputable abbrev JBConeActionHullOf (z : JBConeActionOf E) : Prop :=
  let i := ConvexCone.gi (R := ℝ) (M := E)
  i.choice (z.C : Set E) (i.gc.monotone_u (i.gc.l_u_le z.C)) = z.C

end
section
open UnitAddTorus MeasureTheory
structure JBTorusHarmonicOf where
  d : ℕ
  a : Fin d → ℤ
  b : Fin d → ℤ
  p : UnitAddTorus (Fin d)
  l : Fin d → ℝ
  f : C(UnitAddTorus (Fin d), ℂ)
noncomputable abbrev JBTorusHarmonicPointOf (z : JBTorusHarmonicOf) : ℂ :=
  mFourier (z.a + z.b) z.p
noncomputable abbrev JBTorusHarmonicProdOf (z : JBTorusHarmonicOf) : ℂ :=
  mFourier z.a z.p * mFourier z.b z.p
noncomputable abbrev JBTorusHarmonicNormOf (z : JBTorusHarmonicOf) : Prop :=
  ‖mFourier z.a‖ = 1
noncomputable abbrev JBTorusHarmonicSeparateOf (z : JBTorusHarmonicOf) : Prop :=
  (mFourierSubalgebra (Fin z.d)).SeparatesPoints
noncomputable abbrev JBTorusHarmonicRecoverOf (z : JBTorusHarmonicOf) : Prop :=
  (measurableEquivPiIoc z.l).symm (measurableEquivPiIoc z.l z.p) = z.p
noncomputable abbrev JBTorusHarmonicBasisOf (z : JBTorusHarmonicOf) : ℂ :=
  let _ : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
  let _ : IsProbabilityMeasure (volume : Measure UnitAddCircle) := inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
  mFourierBasis.repr (z.f.toLp 2 volume ℂ) z.a
noncomputable abbrev JBTorusHarmonicIntegralOf (z : JBTorusHarmonicOf) : ℂ :=
  mFourierCoeff z.f z.a
noncomputable abbrev JBTorusHarmonicMonomialOf (z : JBTorusHarmonicOf) : Prop :=
  mFourierBasis z.a = mFourierLp 2 z.a
noncomputable abbrev JBTorusHarmonicOrthoOf (z : JBTorusHarmonicOf) : Prop :=
  Orthonormal ℂ (mFourierLp (d := Fin z.d) 2)

end
section
structure JBAlgebraGaugeOf where
  K : Type
  [hK : NormedField K]
  L : Type
  [hL : NormedField L]
  [a : NormedAlgebra K L]
  q : MulAlgebraNorm K L
  g : AlgebraNorm K L
  A : Subalgebra K L
  x : A
  r : K
noncomputable abbrev JBAlgebraGaugePointOf (z : JBAlgebraGaugeOf) : ℝ :=
  let _ := z.hK
  let _ := z.hL
  let _ := z.a
  z.g.restriction z.A z.x
noncomputable abbrev JBAlgebraGaugeImageOf (z : JBAlgebraGaugeOf) : ℝ :=
  let _ := z.hK
  let _ := z.hL
  let _ := z.a
  z.g z.x.val
noncomputable abbrev JBAlgebraGaugeTowerOf (z : JBAlgebraGaugeOf) : Prop :=
  let _ := z.hK
  let _ := z.hL
  let _ := z.a
  z.g.isScalarTower_restriction (algebraMap z.K z.L).injective z.r = z.g (algebraMap z.K z.L z.r)
noncomputable abbrev JBAlgebraGaugeRingOf (z : JBAlgebraGaugeOf) : Prop :=
  let _ := z.hK
  let _ := z.hL
  let _ := z.a
  z.g.toRingSeminorm' z.x.val = z.g z.x.val
noncomputable abbrev JBAlgebraGaugeSemiOf (z : JBAlgebraGaugeOf) : Prop :=
  let _ := z.hK
  let _ := z.hL
  let _ := z.a
  z.g.toSeminorm z.x.val = z.g z.x.val
noncomputable abbrev JBAlgebraGaugeAmbientOf (z : JBAlgebraGaugeOf) : ℝ :=
  let _ := z.hK
  let _ := z.hL
  let _ := z.a
  NormedAlgebra.toMulAlgebraNorm z.K z.L z.x.val
noncomputable abbrev JBAlgebraGaugeFieldOf (z : JBAlgebraGaugeOf) : ℝ :=
  let _ := z.hK
  let _ := z.hL
  let _ := z.a
  ‖z.x.val‖
noncomputable abbrev JBAlgebraGaugeForgetOf (z : JBAlgebraGaugeOf) : Prop :=
  let _ := z.hK
  let _ := z.hL
  let _ := z.a
  z.q.toAlgebraNorm z.x.val = z.q z.x.val
noncomputable abbrev JBAlgebraGaugeMultiOf (z : JBAlgebraGaugeOf) : Prop :=
  let _ := z.hK
  let _ := z.hL
  let _ := z.a
  z.q.toSeminorm z.x.val = z.q z.x.val

end
section
structure JBDiscEvaluationOf where
  x : Complex.UnitDisc
  y : Complex.UnitClosedDisc
  f : ∀ a : ℂ, ‖a‖ < 1 → ℂ
  g : ∀ b : ℂ, ‖b‖ ≤ 1 → ℂ
noncomputable abbrev JBDiscEvaluationOpenOf (z : JBDiscEvaluationOf) : ℂ :=
  Complex.UnitDisc.casesOn (motive := fun _ => ℂ) z.f z.x
noncomputable abbrev JBDiscEvaluationInteriorOf (z : JBDiscEvaluationOf) : ℂ :=
  z.f (Complex.UnitDisc.coe z.x) z.x.norm_lt_one
noncomputable abbrev JBDiscEvaluationBuildOf (z : JBDiscEvaluationOf) : Prop :=
  Complex.UnitDisc.mk z.x z.x.norm_lt_one = z.x
noncomputable abbrev JBDiscEvaluationInclusionOf (z : JBDiscEvaluationOf) : Prop :=
  Complex.UnitClosedDisc.coe (Complex.UnitClosedDisc.mk z.x z.x.norm_lt_one.le) = Complex.UnitDisc.coe z.x
noncomputable abbrev JBDiscEvaluationClosedOf (z : JBDiscEvaluationOf) : ℂ :=
  Complex.UnitClosedDisc.casesOn (motive := fun _ => ℂ) z.g z.y
noncomputable abbrev JBDiscEvaluationClosedRuleOf (z : JBDiscEvaluationOf) : ℂ :=
  z.g (Complex.UnitClosedDisc.coe z.y) z.y.norm_le_one
noncomputable abbrev JBDiscEvaluationRecoverOf (z : JBDiscEvaluationOf) : Prop :=
  Complex.UnitClosedDisc.mk z.y z.y.norm_le_one = z.y
noncomputable abbrev JBDiscEvaluationRestrictedOf (z : JBDiscEvaluationOf) : Prop :=
  Complex.UnitClosedDisc.casesOn (motive := fun _ => ℂ) z.g (Complex.UnitClosedDisc.mk z.x z.x.norm_lt_one.le) = z.g z.x z.x.norm_lt_one.le

end
section
structure JBContinuousAlgChainOf where
  R : Type
  [hR : CommSemiring R]
  I : Type
  A : I → Type
  [hA : ∀ i, Semiring (A i)]
  [tA : ∀ i, TopologicalSpace (A i)]
  [a : ∀ i, Algebra R (A i)]
  i : I
  j : I
  k : I
  l : I
  hl : k = l
  f : A i ≃A[R] A j
  g : A j ≃A[R] A k
  x : A i
  w : A k → ℝ
noncomputable abbrev JBContinuousAlgChainPointOf (z : JBContinuousAlgChainOf) : ℝ :=
  let _ := z.hR
  let _ := z.hA
  let _ := z.tA
  let _ := z.a
  z.w ((z.f.trans z.g) z.x)
noncomputable abbrev JBContinuousAlgChainImageOf (z : JBContinuousAlgChainOf) : ℝ :=
  let _ := z.hR
  let _ := z.hA
  let _ := z.tA
  let _ := z.a
  z.w (z.g (z.f z.x))
noncomputable abbrev JBContinuousAlgChainIdentityOf (z : JBContinuousAlgChainOf) : Prop :=
  let _ := z.hR
  let _ := z.hA
  let _ := z.tA
  let _ := z.a
  ContinuousAlgEquiv.refl z.R (z.A z.i) z.x = z.x
noncomputable abbrev JBContinuousAlgChainInverseOf (z : JBContinuousAlgChainOf) : Prop :=
  let _ := z.hR
  let _ := z.hA
  let _ := z.tA
  let _ := z.a
  (z.f.trans z.g).symm (z.g (z.f z.x)) = z.x
noncomputable abbrev JBContinuousAlgChainContinuousOf (z : JBContinuousAlgChainOf) : Prop :=
  let _ := z.hR
  let _ := z.hA
  let _ := z.tA
  let _ := z.a
  z.f.toContinuousAlgHom z.x = z.f z.x
noncomputable abbrev JBContinuousAlgChainLinearOf (z : JBContinuousAlgChainOf) : Prop :=
  let _ := z.hR
  let _ := z.hA
  let _ := z.tA
  let _ := z.a
  z.f.toContinuousLinearEquiv z.x = z.f z.x
noncomputable abbrev JBContinuousAlgChainHomeoOf (z : JBContinuousAlgChainOf) : Prop :=
  let _ := z.hR
  let _ := z.hA
  let _ := z.tA
  let _ := z.a
  z.f.toHomeomorph z.x = z.f z.x
noncomputable abbrev JBContinuousAlgChainCastOf (z : JBContinuousAlgChainOf) : Prop :=
  let _ := z.hR
  let _ := z.hA
  let _ := z.tA
  let _ := z.a
  ContinuousAlgEquiv.cast (A := z.A) (R := z.R) z.hl (z.g (z.f z.x)) = Equiv.cast (congrArg z.A z.hl) (z.g (z.f z.x))

end
section
structure JBDiskFacesOf where
  n : ℕ
  p : TopCat.sphere.{0} n
  x : TopCat.ball.{0} (n+1)
noncomputable abbrev JBDiskFacesPointOf (z : JBDiskFacesOf) : ℝ :=
  let p : ULift (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (z.n+1))) 1) := TopCat.diskBoundaryInclusion.{0} (z.n+1) z.p
  ‖p.down.val‖
noncomputable abbrev JBDiskFacesSphereOf (z : JBDiskFacesOf) : ℝ :=
  let p : ULift (Metric.sphere (0 : EuclideanSpace ℝ (Fin (z.n+1))) 1) := z.p
  ‖p.down.val‖
noncomputable abbrev JBDiskFacesBoundaryOf (z : JBDiskFacesOf) : Prop :=
  CompactSpace (TopCat.diskBoundary.{0} (z.n+1))
noncomputable abbrev JBDiskFacesInjectiveOf (z : JBDiskFacesOf) : Prop :=
  Function.Injective (TopCat.diskBoundaryInclusion.{0} (z.n+1))
noncomputable abbrev JBDiskFacesInteriorOf (z : JBDiskFacesOf) : ℝ :=
  let x : ULift (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (z.n+1))) 1) := TopCat.ballInclusion.{0} (z.n+1) z.x
  ‖x.down.val‖
noncomputable abbrev JBDiskFacesBallOf (z : JBDiskFacesOf) : ℝ :=
  let x : ULift (Metric.ball (0 : EuclideanSpace ℝ (Fin (z.n+1))) 1) := z.x
  ‖x.down.val‖
noncomputable abbrev JBDiskFacesDiskOf (z : JBDiskFacesOf) : Prop :=
  CompactSpace (TopCat.disk.{0} (z.n+1))
noncomputable abbrev JBDiskFacesInjOf (z : JBDiskFacesOf) : Prop :=
  Function.Injective (TopCat.ballInclusion.{0} (z.n+1))

end
section
structure JBCircleChartOf where
  p : ℝ
  q : ℝ
  hp : 0 < p
  hq : 0 < q
  a : ℝ
  t : Set.Ioo a (a + p)
  x : AddCircle p
  n : ℕ
  hn : 0 < n
  u : {u : AddCircle p | addOrderOf u = n}
  w : AddCircle q → ℝ
noncomputable abbrev JBCircleChartPointOf (z : JBCircleChartOf) : ℝ :=
  z.w (AddCircle.homeomorphAddCircle z.p z.q z.hp.ne' z.hq.ne' z.x)
noncomputable abbrev JBCircleChartImageOf (z : JBCircleChartOf) : ℝ :=
  z.w (AddCircle.equivAddCircle z.p z.q z.hp.ne' z.hq.ne' z.x)
noncomputable abbrev JBCircleChartIntervalOf (z : JBCircleChartOf) : Prop :=
  let _ : Fact (0 < z.p) := ⟨z.hp⟩
  AddCircle.openPartialHomeomorphCoe z.p z.a z.t.val = (z.t.val : AddCircle z.p)
noncomputable abbrev JBCircleChartReturnOf (z : JBCircleChartOf) : Prop :=
  let _ : Fact (0 < z.p) := ⟨z.hp⟩
  let e := AddCircle.openPartialHomeomorphCoe z.p z.a
  e.symm (e z.t.val) = z.t.val
noncomputable abbrev JBCircleChartEndpointsOf (z : JBCircleChartOf) : Prop :=
  let _ : Fact (0 < z.p) := ⟨z.hp⟩
  AddCircle.homeoIccQuot z.p z.a z.x = AddCircle.equivIccQuot z.p z.a z.x
noncomputable abbrev JBCircleChartRecoverOf (z : JBCircleChartOf) : Prop :=
  let _ : Fact (0 < z.p) := ⟨z.hp⟩
  (AddCircle.homeoIccQuot z.p z.a).symm (AddCircle.equivIccQuot z.p z.a z.x) = z.x
noncomputable abbrev JBCircleChartNumeratorOf (z : JBCircleChartOf) : Prop :=
  let _ : Fact (0 < z.p) := ⟨z.hp⟩
  (AddCircle.setAddOrderOfEquiv z.p z.hn z.u).val < z.n
noncomputable abbrev JBCircleChartCoprimeOf (z : JBCircleChartOf) : Prop :=
  let _ : Fact (0 < z.p) := ⟨z.hp⟩
  (AddCircle.setAddOrderOfEquiv z.p z.hn z.u).val.gcd z.n = 1

end
section
open CategoryTheory ModelWithCorners.MfldCat
open scoped Manifold ContDiff
structure JBManifoldChainOf where
  d : ℕ
  n : ℕ∞ω
  M : ModelWithCorners.MfldCat.{0} 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) n
  N : ModelWithCorners.MfldCat.{0} 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) n
  e : M ≅ N
  f : M ⟶ N
  x : M
  w : N → ℝ
noncomputable abbrev JBManifoldChainPointOf (z : JBManifoldChainOf) : ℝ :=
  z.w (z.f.hom z.x)
noncomputable abbrev JBManifoldChainImageOf (z : JBManifoldChainOf) : ℝ :=
  z.w (z.f z.x)
noncomputable abbrev JBManifoldChainMapOf (z : JBManifoldChainOf) : Prop :=
  ModelWithCorners.MfldCat.ofHom z.f.hom = z.f
noncomputable abbrev JBManifoldChainObjectOf (z : JBManifoldChainOf) : Prop :=
  ModelWithCorners.MfldCat.of (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin z.d))) (n := z.n) z.M.carrier = z.M
noncomputable abbrev JBManifoldChainForwardOf (z : JBManifoldChainOf) : Prop :=
  diffeomorphOfIso z.e z.x = z.e.hom z.x
noncomputable abbrev JBManifoldChainInverseOf (z : JBManifoldChainOf) : Prop :=
  z.e.inv (diffeomorphOfIso z.e z.x) = z.x
noncomputable abbrev JBManifoldChainRebuildOf (z : JBManifoldChainOf) : Prop :=
  isoOfDiffeomorph (diffeomorphOfIso z.e) = z.e
noncomputable abbrev JBManifoldChainEquivOf (z : JBManifoldChainOf) : Prop :=
  isoEquivDiffeomorph z.e = diffeomorphOfIso z.e

end
section
open scoped Manifold ContDiff
structure JBModelTransportOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  x : E
  y : E
  hxy : x = y
  v : TangentSpace 𝓘(ℝ, E) x
  h : E ≃ₜ E
  n : ℕ∞ω
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBModelTransportPointOf (z : JBModelTransportOf E) : E :=
  NormedSpace.fromTangentSpace (𝕜 := ℝ) z.x z.v
noncomputable abbrev JBModelTransportImageOf (z : JBModelTransportOf E) : E :=
  tangentSpaceCastModel 𝓘(ℝ, E) z.x z.v
noncomputable abbrev JBModelTransportTransportOf (z : JBModelTransportOf E) : Prop :=
  NormedSpace.fromTangentSpace (𝕜 := ℝ) z.y (tangentSpaceCast 𝓘(ℝ, E) z.x z.y z.v) = NormedSpace.fromTangentSpace (𝕜 := ℝ) z.x z.v
noncomputable abbrev JBModelTransportReturnOf (z : JBModelTransportOf E) : Prop :=
  let e := NormedSpace.fromTangentSpace (𝕜 := ℝ) z.x
  e.symm (e z.v) = z.v
noncomputable abbrev JBModelTransportChartOf (z : JBModelTransportOf E) : E :=
  ModelWithCorners.ofTargetUniv ℝ z.h.toEquiv.toPartialEquiv rfl rfl z.h.continuous z.h.symm.continuous z.x
noncomputable abbrev JBModelTransportConvexOf (z : JBModelTransportOf E) : E :=
  ModelWithCorners.ofConvexRange z.h.toEquiv.toPartialEquiv rfl (show Convex ℝ (Set.univ : Set E) from convex_univ) z.h.continuous z.h.symm.continuous (by change (interior (Set.univ : Set E)).Nonempty; rw [interior_univ]; exact Set.univ_nonempty) z.x
noncomputable abbrev JBModelTransportPiOf (z : JBModelTransportOf E) : Prop :=
  let a := ![z.x,z.y]
  (ModelWithCorners.pi (E := fun _ : Fin 2 => E) (H := fun _ => E) (fun _ => 𝓘(ℝ, E))) a = a
noncomputable abbrev JBModelTransportIdentityOf (z : JBModelTransportOf E) : Prop :=
  (contDiffPregroupoid z.n 𝓘(ℝ, E)).property id Set.univ

end
section
open CategoryTheory
structure JBLightComparisonOf where
  S : LightProfinite.{0}
  D : LightDiagram.{0}
  U : LightDiagram'.{0}
  w : Profinite.{0} → ℝ
noncomputable abbrev JBLightComparisonPointOf (z : JBLightComparisonOf) : ℝ :=
  z.w (lightDiagramToProfinite.obj z.D)
noncomputable abbrev JBLightComparisonImageOf (z : JBLightComparisonOf) : ℝ :=
  z.w z.D.cone.pt
noncomputable abbrev JBLightComparisonSequenceOf (z : JBLightComparisonOf) : Prop :=
  lightProfiniteToLightDiagram.obj z.S = z.S.toLightDiagram
noncomputable abbrev JBLightComparisonReturnOf (z : JBLightComparisonOf) : Prop :=
  lightDiagramToLightProfinite.obj z.S.toLightDiagram = z.S
noncomputable abbrev JBLightComparisonEquivOf (z : JBLightComparisonOf) : Prop :=
  LightProfinite.equivDiagram.functor.obj z.S = z.S.toLightDiagram
noncomputable abbrev JBLightComparisonInverseOf (z : JBLightComparisonOf) : Prop :=
  LightProfinite.equivDiagram.inverse.obj z.D = lightDiagramToLightProfinite.obj z.D
noncomputable abbrev JBLightComparisonSmallOf (z : JBLightComparisonOf) : Prop :=
  LightDiagram.equivSmall.inverse.obj z.U = LightDiagram'.toLightFunctor.obj z.U
noncomputable abbrev JBLightComparisonLimitOf (z : JBLightComparisonOf) : Prop :=
  lightDiagramToProfinite.obj (LightDiagram'.toLightFunctor.obj z.U) = z.U.toProfinite

end
section
open CategoryTheory SimplicialObject.Truncated SimplexCategory.Truncated
open SSet.Truncated SSet.Truncated.HomotopyCategory₂
structure JBQuasiEdgesOf where
  A : SSet.Truncated.{0} 2
  [hA : SSet.Truncated.Quasicategory₂ A]
  a : A _⦋0⦌₂
  b : A _⦋0⦌₂
  c : A _⦋0⦌₂
  f : Edge a b
  g : Edge b c
  h : Edge a c
  s : Edge.CompStruct f g h
  w : (HomotopyCategory₂.mk a ⟶ HomotopyCategory₂.mk c) → ℝ
noncomputable abbrev JBQuasiEdgesPointOf (z : JBQuasiEdgesOf) : ℝ :=
  let _ := z.hA
  z.w (homMk z.f ≫ homMk z.g)
noncomputable abbrev JBQuasiEdgesImageOf (z : JBQuasiEdgesOf) : ℝ :=
  let _ := z.hA
  z.w (homMk z.h)
noncomputable abbrev JBQuasiEdgesChosenOf (z : JBQuasiEdgesOf) : Prop :=
  let _ := z.hA
  homMk (z.f.comp z.g) = homMk z.f ≫ homMk z.g
noncomputable abbrev JBQuasiEdgesExistsOf (z : JBQuasiEdgesOf) : Prop :=
  let _ := z.hA
  Nonempty (Edge.CompStruct z.f z.g z.h) ↔ homMk z.f ≫ homMk z.g = homMk z.h
noncomputable abbrev JBQuasiEdgesLeftOf (z : JBQuasiEdgesOf) : Prop :=
  let _ := z.hA
  HomotopicL (z.f.comp z.g) z.h
noncomputable abbrev JBQuasiEdgesRightOf (z : JBQuasiEdgesOf) : Prop :=
  let _ := z.hA
  HomotopicR (z.f.comp z.g) z.h
noncomputable abbrev JBQuasiEdgesComparisonOf (z : JBQuasiEdgesOf) : Prop :=
  let _ := z.hA
  HomotopicL (z.f.comp z.g) z.h ↔ HomotopicR (z.f.comp z.g) z.h
noncomputable abbrev JBQuasiEdgesRebuildOf (z : JBQuasiEdgesOf) : Prop :=
  let _ := z.hA
  let t := Edge.CompStruct.ofHomotopyCategory₂Fac z.s.homotopyCategory₂_fac
  z.A.map (δ₂ 1).op t.simplex = z.h.edge

end
section DownwardSquareFactorizations
open CategoryTheory CategoryTheory.Limits Opposite
structure JFDwSqFactQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Type
  [a : Category.{0} A]
  B : Type
  [b : Category.{0} B]
  D : Type
  [d : Category.{0} D]
  T : C ⥤ A
  L : C ⥤ B
  R : A ⥤ D
  F : B ⥤ D
  w : TwoSquare T L R F
  X : C
  Y : A
  Z : B
  g : R.obj Y ⟶ F.obj Z
  p : Y ⟶ T.obj X
  q : L.obj X ⟶ Z
  h : R.map p ≫ w.app X ≫ F.map q = g
abbrev JFDwSqFactQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFDwSqFactQData C
open Classical in
noncomputable abbrev JFDwSqFactQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFDwSqFactQInputOf C) : Prop := letI := S.a; letI := S.b; letI := S.d; let r := TwoSquare.CostructuredArrowDownwards.mk S.w S.g S.X S.p S.q S.h; r.left.hom = S.p ∧ r.hom.right = S.q
end DownwardSquareFactorizations
section HorizontalSquareExactnessCancellation
open CategoryTheory CategoryTheory.Limits Opposite
structure JFHSqExCanQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Type
  [a : Category.{0} A]
  B : Type
  [b : Category.{0} B]
  D : Type
  [d : Category.{0} D]
  E : Type
  [e : Category.{0} E]
  H : Type
  [h : Category.{0} H]
  T : C ⥤ A
  L : C ⥤ B
  R : A ⥤ D
  F : B ⥤ D
  w : TwoSquare T L R F
  U : A ⥤ E
  V : D ⥤ H
  B' : E ⥤ H
  t : TwoSquare U R B' V
  M : C ⥤ E
  N : B ⥤ H
  u : T ⋙ U ≅ M
  v : F ⋙ V ≅ N
  [s : F.EssSurj]
  [z : w.GuitartExact]
abbrev JFHSqExCanQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFHSqExCanQData C
open Classical in
noncomputable abbrev JFHSqExCanQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFHSqExCanQInputOf C) : Prop := letI := S.a; letI := S.b; letI := S.d; letI := S.e; letI := S.h; (S.w.hComp' S.t S.u S.v).GuitartExact ↔ S.t.GuitartExact
end HorizontalSquareExactnessCancellation
section VerticalSquareExactnessCancellation
open CategoryTheory CategoryTheory.Limits Opposite
structure JFVSqExCanQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Type
  [a : Category.{0} A]
  B : Type
  [b : Category.{0} B]
  D : Type
  [d : Category.{0} D]
  E : Type
  [e : Category.{0} E]
  H : Type
  [h : Category.{0} H]
  T : C ⥤ A
  L : C ⥤ B
  R : A ⥤ D
  F : B ⥤ D
  w : TwoSquare T L R F
  U : B ⥤ E
  V : D ⥤ H
  B' : E ⥤ H
  t : TwoSquare F U V B'
  M : C ⥤ E
  N : A ⥤ H
  u : L ⋙ U ≅ M
  v : R ⋙ V ≅ N
  [s : R.EssSurj]
  [z : w.GuitartExact]
abbrev JFVSqExCanQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFVSqExCanQData C
open Classical in
noncomputable abbrev JFVSqExCanQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFVSqExCanQInputOf C) : Prop := letI := S.a; letI := S.b; letI := S.d; letI := S.e; letI := S.h; (S.w.vComp' S.t S.u S.v).GuitartExact ↔ S.t.GuitartExact
end VerticalSquareExactnessCancellation
section EnrichedUnderlyingImages
open CategoryTheory CategoryTheory.Limits Opposite
structure JFEnUndImQData (C : Type) where
  [e : EnrichedCategory (Type) C]
  D : Type
  [h : EnrichedCategory (Type) D]
  F : EnrichedFunctor (Type) C D
  X : C
abbrev JFEnUndImQInputOf (C : Type) := JFEnUndImQData C
open Classical in
noncomputable abbrev JFEnUndImQLawOf {C : Type} (S : JFEnUndImQInputOf C) : Prop := letI := S.e; letI := S.h; letI := categoryOfEnrichedCategoryType C; letI := categoryOfEnrichedCategoryType S.D; (enrichedFunctorTypeEquivFunctor S.F).obj S.X = S.F.obj S.X
end EnrichedUnderlyingImages
section FiniteSetIsomorphismValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFFinSetIsoVlQData (C : Type) where
  [f : Fintype C]
  Y : FintypeCat.{0}
  e : C ≃ Y
  x : C
abbrev JFFinSetIsoVlQInputOf (C : Type) := JFFinSetIsoVlQData C
open Classical in
noncomputable abbrev JFFinSetIsoVlQLawOf {C : Type} (S : JFFinSetIsoVlQInputOf C) : Prop := letI := S.f; (FintypeCat.equivEquivIso (A := FintypeCat.of C) (B := S.Y) S.e).hom S.x = S.e S.x
end FiniteSetIsomorphismValues
section FiniteUniverseNaturality
open CategoryTheory CategoryTheory.Limits Opposite
structure JFFinUvNaQData (C : Type) where
  [f : Fintype C]
  Y : FintypeCat.{0}
  g : FintypeCat.of C ⟶ Y
  x : FintypeCat.uSwitch.{0,1}.obj (FintypeCat.of C)
abbrev JFFinUvNaQInputOf (C : Type) := JFFinUvNaQData C
open Classical in
noncomputable abbrev JFFinUvNaQLawOf {C : Type} (S : JFFinUvNaQInputOf C) : Prop := letI := S.f; S.g ((FintypeCat.of C).uSwitchEquiv S.x) = S.Y.uSwitchEquiv (FintypeCat.uSwitch.{0,1}.map S.g S.x)
end FiniteUniverseNaturality
section StrictlyUnitaryLaxFunctorArrowValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFStUnLaArQData (C : Type) [Leanify.Types.SmallBicategory C] where
  D : Type
  [h : Bicategory.{0,0} D]
  F : StrictlyUnitaryLaxFunctorCore C D
  X : C
  Y : C
  f : X ⟶ Y
abbrev JFStUnLaArQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFStUnLaArQData C
open Classical in
noncomputable abbrev JFStUnLaArQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFStUnLaArQInputOf C) : Prop := letI := S.h; (StrictlyUnitaryLaxFunctor.mk' S.F).map S.f = S.F.map S.f
end StrictlyUnitaryLaxFunctorArrowValues
section StrictlyUnitaryPseudofunctorArrowValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFStUnPsArQData (C : Type) [Leanify.Types.SmallBicategory C] where
  D : Type
  [h : Bicategory.{0,0} D]
  F : StrictlyUnitaryPseudofunctorCore C D
  X : C
  Y : C
  f : X ⟶ Y
abbrev JFStUnPsArQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFStUnPsArQData C
open Classical in
noncomputable abbrev JFStUnPsArQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFStUnPsArQInputOf C) : Prop := letI := S.h; (StrictlyUnitaryPseudofunctor.mk' S.F).map S.f = S.F.map S.f
end StrictlyUnitaryPseudofunctorArrowValues
section StrictPseudofunctorArrowValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFStPsArQData (C : Type) [Leanify.Types.SmallBicategory C] where
  D : Type
  [h : Bicategory.{0,0} D]
  [a : Bicategory.Strict C]
  [b : Bicategory.Strict D]
  F : StrictPseudofunctorPreCore C D
  X : C
  Y : C
  f : X ⟶ Y
abbrev JFStPsArQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFStPsArQData C
open Classical in
noncomputable abbrev JFStPsArQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFStPsArQInputOf C) : Prop := letI := S.h; letI := S.a; letI := S.b; (StrictPseudofunctor.mk'' S.F).map S.f = S.F.map S.f
end StrictPseudofunctorArrowValues
section ExtendedCofanSuccessors
open CategoryTheory CategoryTheory.Limits Opposite
structure JFExCfSuccQData (C : Type) [Leanify.Types.SmallCategory C] where
  n : ℕ
  F : Fin (n + 1) → C
  s : Cofan fun i : Fin n => F i.succ
  t : BinaryCofan (F 0) s.pt
  i : Fin n
abbrev JFExCfSuccQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFExCfSuccQData C
open Classical in
noncomputable abbrev JFExCfSuccQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFExCfSuccQInputOf C) : S.F S.i.succ ⟶ S.t.pt := (extendCofan (f := S.F) S.s S.t).ι.app ⟨S.i.succ⟩
open Classical in
noncomputable abbrev JFExCfSuccQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFExCfSuccQInputOf C) : S.F S.i.succ ⟶ S.t.pt := S.s.ι.app ⟨S.i⟩ ≫ S.t.inr
end ExtendedCofanSuccessors
section TransportedEnrichmentObjectRecovery
open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.MonoidalCategory
structure JFTrEnObReQData (C : Type) [Leanify.Types.SmallCategory C] where
  [m : MonoidalCategory C]
  W : Type
  [w : Category.{0} W]
  [n : MonoidalCategory W]
  F : C ⥤ W
  [u : F.LaxMonoidal]
  D : Type
  [d : EnrichedCategory C D]
  e : ∀ v : C, (𝟙_ C ⟶ v) ≃ (𝟙_ W ⟶ F.obj v)
  h : ∀ (v : C) (f : 𝟙_ C ⟶ v), e v f = Functor.LaxMonoidal.ε F ≫ F.map f
  X : TransportEnrichment F (ForgetEnrichment C D)
abbrev JFTrEnObReQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFTrEnObReQData C
open Classical in
noncomputable abbrev JFTrEnObReQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFTrEnObReQInputOf C) : Prop := letI := S.m; letI := S.w; letI := S.n; letI := S.u; letI := S.d; (TransportEnrichment.forgetEnrichmentEquivInverse S.F S.D S.e S.h).obj ((TransportEnrichment.forgetEnrichmentEquivFunctor S.F S.D S.e S.h).obj S.X) = S.X
end TransportedEnrichmentObjectRecovery
section ProjectiveResolutionComparisonNaturality
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPrResCNQData (C : Type) [Leanify.Types.SmallCategory C] where
  [a : Abelian C]
  [h : HasProjectiveResolutions C]
  D : Type
  [d : Category.{0} D]
  [b : Abelian D]
  F : C ⥤ D
  [u : F.Additive]
  X : C
  Y : C
  P : ProjectiveResolution X
  Q : ProjectiveResolution Y
  f : X ⟶ Y
  g : P.complex ⟶ Q.complex
  w : g.f 0 ≫ Q.π.f 0 = P.π.f 0 ≫ f
abbrev JFPrResCNQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFPrResCNQData C
open Classical in
noncomputable abbrev JFPrResCNQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPrResCNQInputOf C) : Prop := letI := S.a; letI := S.h; letI := S.d; letI := S.b; letI := S.u; S.F.leftDerivedToHomotopyCategory.map S.f ≫ (S.Q.isoLeftDerivedToHomotopyCategoryObj S.F).hom = (S.P.isoLeftDerivedToHomotopyCategoryObj S.F).hom ≫ (S.F.mapHomologicalComplex _ ⋙ HomotopyCategory.quotient _ _).map S.g
end ProjectiveResolutionComparisonNaturality
section InjectiveResolutionComparisonNaturality
open CategoryTheory CategoryTheory.Limits Opposite
structure JFInResCNQData (C : Type) [Leanify.Types.SmallCategory C] where
  [a : Abelian C]
  [h : HasInjectiveResolutions C]
  D : Type
  [d : Category.{0} D]
  [b : Abelian D]
  F : C ⥤ D
  [u : F.Additive]
  X : C
  Y : C
  P : InjectiveResolution X
  Q : InjectiveResolution Y
  f : X ⟶ Y
  g : P.cocomplex ⟶ Q.cocomplex
  w : P.ι.f 0 ≫ g.f 0 = f ≫ Q.ι.f 0
abbrev JFInResCNQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFInResCNQData C
open Classical in
noncomputable abbrev JFInResCNQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFInResCNQInputOf C) : Prop := letI := S.a; letI := S.h; letI := S.d; letI := S.b; letI := S.u; S.F.rightDerivedToHomotopyCategory.map S.f ≫ (S.Q.isoRightDerivedToHomotopyCategoryObj S.F).hom = (S.P.isoRightDerivedToHomotopyCategoryObj S.F).hom ≫ (S.F.mapHomologicalComplex _ ⋙ HomotopyCategory.quotient _ _).map S.g
end InjectiveResolutionComparisonNaturality
section FormalCoproductPowerMaps
open CategoryTheory CategoryTheory.Limits Opposite
structure JFFoCoPwMpQData (C : Type) [Leanify.Types.SmallCategory C] where
  I : Type
  [p : HasProductsOfShape I C]
  X : FormalCoproduct.{0} C
  Y : FormalCoproduct.{0} C
  f : X ⟶ Y
abbrev JFFoCoPwMpQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFFoCoPwMpQData C
open Classical in
noncomputable abbrev JFFoCoPwMpQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFoCoPwMpQInputOf C) : Prop := letI := S.p; (FormalCoproduct.powerFunctor (C := C) S.I).map S.f = FormalCoproduct.powerMap S.f S.I
end FormalCoproductPowerMaps
section FormalCoproductCosimplicialValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFFoCoCosVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Type
  [a : Category.{0} A]
  [p : HasProducts.{0} A]
  E : SimplicialObject (FormalCoproduct.{0} C)
  P : Cᵒᵖ ⥤ A
  i : SimplexCategory
abbrev JFFoCoCosVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFFoCoCosVlQData C
open Classical in
noncomputable abbrev JFFoCoCosVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFoCoCosVlQInputOf C) : Prop := letI := S.a; letI := S.p; ((FormalCoproduct.cosimplicialObjectFunctor (A := S.A) S.E).obj S.P).obj S.i = ((FormalCoproduct.evalOp C S.A).obj S.P).obj (S.E.rightOp.obj S.i)
end FormalCoproductCosimplicialValues
section ExtendedFunctorComponentIdentity
open CategoryTheory CategoryTheory.Limits Opposite
structure JFExFnCpIdQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Category.{0} D]
  [p : IsIdempotentComplete D]
  F : C ⥤ D
  X : Idempotents.Karoubi C
abbrev JFExFnCpIdQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFExFnCpIdQData C
open Classical in
noncomputable abbrev JFExFnCpIdQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFExFnCpIdQInputOf C) : Prop := letI := S.d; letI := S.p; ((Idempotents.functorExtension C S.D).map (𝟙 S.F)).app S.X = 𝟙 _
end ExtendedFunctorComponentIdentity
section PreimageDiagramRange
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPreImDgRaQData (C : Type) [Leanify.Types.SmallCategory C] where
  F : C ⥤ Type
  X : C
  Y : C
  s : Set (F.obj Y)
  x : (F.toPreimages s).obj X
  f : X ⟶ Y
abbrev JFPreImDgRaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFPreImDgRaQData C
open Classical in
noncomputable abbrev JFPreImDgRaQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPreImDgRaQInputOf C) : Prop := let a : (S.F.toPreimages S.s).obj S.X := S.x; S.F.map S.f a.val ∈ S.s
end PreimageDiagramRange
section MonoMeetFactorizations
open CategoryTheory CategoryTheory.Limits Opposite
structure JFMnMtFaQData (C : Type) [Leanify.Types.SmallCategory C] where
  [p : HasPullbacks C]
  X : C
  f : MonoOver X
  g : MonoOver X
abbrev JFMnMtFaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFMnMtFaQData C
open Classical in
noncomputable abbrev JFMnMtFaQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFMnMtFaQInputOf C) : letI := S.p; ((MonoOver.inf.obj S.f).obj S.g).obj.left ⟶ S.X := letI := S.p; (MonoOver.infLELeft S.f S.g).hom.left ≫ S.f.arrow
open Classical in
noncomputable abbrev JFMnMtFaQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFMnMtFaQInputOf C) : letI := S.p; ((MonoOver.inf.obj S.f).obj S.g).obj.left ⟶ S.X := letI := S.p; ((MonoOver.inf.obj S.f).obj S.g).arrow
end MonoMeetFactorizations
section GeneratorProductComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFGePrCpQData (C : Type) [Leanify.Types.SmallCategory C] where
  P : ObjectProperty C
  X : C
  [p : HasProduct (P.productToFamily X)]
  i : StructuredArrow X P.ι
abbrev JFGePrCpQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFGePrCpQData C
open Classical in
noncomputable abbrev JFGePrCpQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFGePrCpQInputOf C) : S.X ⟶ S.i.right.obj := letI := S.p; S.P.productTo S.X ≫ Limits.Pi.π (S.P.productToFamily S.X) S.i
open Classical in
noncomputable abbrev JFGePrCpQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFGePrCpQInputOf C) : S.X ⟶ S.i.right.obj := S.i.hom
end GeneratorProductComponents
end Leanify.Types
