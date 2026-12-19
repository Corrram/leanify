import Leanify.Library.TypesModel.Base

namespace Leanify.Types
variable {α β : Type}

section SheafificationPreservingComparisonValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFShPrCpVaQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  E : Type
  [e : Leanify.Types.SmallCategory E]
  J : GrothendieckTopology C
  F : D ⥤ E
  [s : J.HasSheafCompose F]
  [h : J.PreservesSheafification F]
  G : (Cᵒᵖ ⥤ D) ⥤ Sheaf J D
  H : (Cᵒᵖ ⥤ E) ⥤ Sheaf J E
  a : G ⊣ sheafToPresheaf J D
  b : H ⊣ sheafToPresheaf J E
abbrev JFShPrCpVaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFShPrCpVaQData C
open Classical in
noncomputable abbrev JFShPrCpVaQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFShPrCpVaQInputOf C) : Prop := letI := S.d; letI := S.e; letI := S.s; letI := S.h; (sheafComposeNatIso S.J S.F S.a S.b).hom = sheafComposeNatTrans S.J S.F S.a S.b
end SheafificationPreservingComparisonValues
section SitePointTerminalFiberValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSiPoTeFiVQData (C : Type) [Leanify.Types.SmallCategory C] where
  J : GrothendieckTopology C
  t : J.Point.{0}
  X : C
  h : IsTerminal X
  I : Type
  f : I ⟶ t.fiber.obj X
abbrev JFSiPoTeFiVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSiPoTeFiVQData C
open Classical in
noncomputable abbrev JFSiPoTeFiVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSiPoTeFiVQInputOf C) : Prop := S.f = (S.t.isTerminalFiberObj S.X S.h).from S.I
end SitePointTerminalFiberValues
section SitePointFiberCoconeValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSiPoFiCoVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  J : GrothendieckTopology C
  t : J.Point.{0}
  [l : HasColimitsOfSize.{0,0} D]
  P : Cᵒᵖ ⥤ D
abbrev JFSiPoFiCoVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSiPoFiCoVQData C
open Classical in
noncomputable abbrev JFSiPoFiCoVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSiPoFiCoVQInputOf C) : Prop := letI := S.d; letI := S.l; (S.t.isColimitPresheafFiberCocone S.P).desc (S.t.presheafFiberCocone S.P) = 𝟙 _
end SitePointFiberCoconeValues
section SitePointImageCoconeValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSiPoImCoVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  E : Type
  [e : Leanify.Types.SmallCategory E]
  J : GrothendieckTopology C
  t : J.Point.{0}
  K : GrothendieckTopology D
  F : C ⥤ D
  [h : F.IsCocontinuous J K]
  [l : HasColimitsOfSize.{0,0} E]
  P : Dᵒᵖ ⥤ E
abbrev JFSiPoImCoVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSiPoImCoVQData C
open Classical in
noncomputable abbrev JFSiPoImCoVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSiPoImCoVQInputOf C) : Prop := letI := S.d; letI := S.e; letI := S.h; letI := S.l; (S.t.isColimitPresheafFiberMapCocone S.F S.K S.P).desc (S.t.presheafFiberMapCocone S.F S.K S.P) = 𝟙 _
end SitePointImageCoconeValues
section SitePointImageSheafNaturality
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSiPoImShNaVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  E : Type
  [e : Leanify.Types.SmallCategory E]
  J : GrothendieckTopology C
  t : J.Point.{0}
  K : GrothendieckTopology D
  F : C ⥤ D
  [h : F.IsCocontinuous J K]
  [l : HasColimitsOfSize.{0,0} E]
  [a : F.IsContinuous J K]
  P : Sheaf K E
  Q : Sheaf K E
  f : P ⟶ Q
abbrev JFSiPoImShNaVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSiPoImShNaVQData C
open Classical in
noncomputable abbrev JFSiPoImShNaVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSiPoImShNaVQInputOf C) : Prop := letI := S.d; letI := S.e; letI := S.h; letI := S.l; letI := S.a; let t := S.t.sheafFiberMapIso S.F S.K S.E; (S.t.map S.F S.K).sheafFiber.map S.f ≫ t.hom.app S.Q = t.hom.app S.P ≫ S.t.sheafFiber.map ((S.F.sheafPushforwardContinuous S.E S.J S.K).map S.f)
end SitePointImageSheafNaturality

section
structure JBRealUniformComparisonOf where
  q : ℚ
  x : ℝ
  y : CompareReals.Bourbakiℝ
noncomputable abbrev JBRealUniformComparisonPointOf (z : JBRealUniformComparisonOf) : ℝ :=
  @AbstractCompletion.coe ℚ ((@AbsoluteValue.abs ℚ _).uniformSpace) rationalCauSeqPkg z.q
noncomputable abbrev JBRealUniformComparisonBaseOf (z : JBRealUniformComparisonOf) : ℝ :=
  (z.q : ℝ)
noncomputable abbrev JBRealUniformComparisonAgreementOf (z : JBRealUniformComparisonOf) : Prop :=
  (CompareReals.bourbakiPkg.compareEquiv rationalCauSeqPkg) z.y = CompareReals.compareEquiv z.y
noncomputable abbrev JBRealUniformComparisonReturnOf (z : JBRealUniformComparisonOf) : Prop :=
  CompareReals.compareEquiv (CompareReals.compareEquiv.symm z.x) = z.x
noncomputable abbrev JBRealUniformComparisonRecoverOf (z : JBRealUniformComparisonOf) : Prop :=
  CompareReals.compareEquiv.symm (CompareReals.compareEquiv z.y) = z.y

end
section
open CategoryTheory
structure JBCompactSurjectionOf (E : Type) [TopologicalSpace E] where
  [comp : CompactSpace E]
  [t2 : T2Space E]
  B : CompHaus.{0}
  f : CompHaus.of E ⟶ B
  surj : Function.Surjective f
  e : CompHaus.of E ⟶ CompHaus.of E
  h : ∀ {Z : CompHaus.{0}} (g₁ g₂ : Z ⟶ CompHaus.of E), g₁ ≫ f = g₂ ≫ f → g₁ ≫ e = g₂ ≫ e
  x : E
variable {E : Type} [TopologicalSpace E]
noncomputable abbrev JBCompactSurjectionPointOf (z : JBCompactSurjectionOf E) : E :=
  let _ := z.comp
  let _ := z.t2
  (CompHausLike.effectiveEpiStruct z.f z.surj).desc z.e z.h (z.f z.x)
noncomputable abbrev JBCompactSurjectionBaseOf (z : JBCompactSurjectionOf E) : E :=
  let _ := z.comp
  let _ := z.t2
  z.e z.x
noncomputable abbrev JBCompactSurjectionFactorOf (z : JBCompactSurjectionOf E) : Prop :=
  let _ := z.comp
  let _ := z.t2
  z.f ≫ (CompHausLike.effectiveEpiStruct z.f z.surj).desc z.e z.h = z.e
noncomputable abbrev JBCompactSurjectionUniqueOf (z : JBCompactSurjectionOf E) : Prop :=
  let _ := z.comp
  let _ := z.t2
  ∀ m : z.B ⟶ CompHaus.of E, z.f ≫ m = z.e → m = (CompHausLike.effectiveEpiStruct z.f z.surj).desc z.e z.h
noncomputable abbrev JBCompactSurjectionForgetOf (z : JBCompactSurjectionOf E) : Prop :=
  let _ := z.comp
  let _ := z.t2
  (compHausLikeToCompHaus (fun _ => True)).map z.f z.x = z.f z.x

end
section
open CategoryTheory
structure JBSigmaSectionsOf (E : Type) [TopologicalSpace E] where
  [comp : CompactSpace E]
  [t2 : T2Space E]
  ι : Type
  [fin : Finite ι]
  i : ι
  F : CompHaus.{0}ᵒᵖ ⥤ Type
  x : F.obj (Opposite.op (CompHaus.of (Σ _ : ι, E)))
  T : E → F.obj (Opposite.op (CompHaus.of E))
variable {E : Type} [TopologicalSpace E]
noncomputable abbrev JBSigmaSectionsPointOf (z : JBSigmaSectionsOf E) : Set E :=
  let _ := z.comp
  let _ := z.t2
  let _ := z.fin
  let σ := fun _ : z.ι => E
  {u : E | z.T u = (CompHausLike.sigmaComparison z.F σ) z.x z.i}
noncomputable abbrev JBSigmaSectionsBaseOf (z : JBSigmaSectionsOf E) : Set E :=
  let _ := z.comp
  let _ := z.t2
  let _ := z.fin
  let σ := fun _ : z.ι => E
  {u : E | z.T u = (z.F.map (CompHausLike.ofHom (fun _ => True) ⟨Sigma.mk z.i, continuous_sigmaMk⟩ : CompHaus.of (σ z.i) ⟶ CompHaus.of (Σ i, σ i)).op z.x)}
noncomputable abbrev JBSigmaSectionsRestrictOf (z : JBSigmaSectionsOf E) : Prop :=
  let _ := z.comp
  let _ := z.t2
  let _ := z.fin
  let σ := fun _ : z.ι => E
  (CompHausLike.sigmaComparison z.F σ) z.x z.i = (z.F.map (CompHausLike.ofHom (fun _ => True) ⟨Sigma.mk z.i, continuous_sigmaMk⟩ : CompHaus.of (σ z.i) ⟶ CompHaus.of (Σ i, σ i)).op z.x)
noncomputable abbrev JBSigmaSectionsPointwiseOf (z : JBSigmaSectionsOf E) : Prop :=
  let _ := z.comp
  let _ := z.t2
  let _ := z.fin
  let σ := fun _ : z.ι => E
  ∀ y, (CompHausLike.sigmaComparison z.F σ) z.x = (CompHausLike.sigmaComparison z.F σ) y ↔ ∀ i, (CompHausLike.sigmaComparison z.F σ) z.x i = (CompHausLike.sigmaComparison z.F σ) y i
noncomputable abbrev JBSigmaSectionsCoverOf (z : JBSigmaSectionsOf E) : Prop :=
  let _ := z.comp
  let _ := z.t2
  let _ := z.fin
  let σ := fun _ : z.ι => E
  ∀ y, (CompHausLike.sigmaComparison z.F σ) z.x = (CompHausLike.sigmaComparison z.F σ) y → (CompHausLike.sigmaComparison z.F σ) z.x z.i = (CompHausLike.sigmaComparison z.F σ) y z.i

end
section
open CategoryTheory
structure JBFlasqueSectionsOf where
  X : TopCat.{0}
  F : X.Presheaf Type
  fl : TopCat.Presheaf.IsFlasque F
  U : TopologicalSpace.Opens X
  V : TopologicalSpace.Opens X
  W : TopologicalSpace.Opens X
  h : V ≤ U
  k : W ≤ V
  s : F.obj (Opposite.op U)
  r : F.obj (Opposite.op W) → ℝ
noncomputable abbrev JBFlasqueSectionsPointOf (z : JBFlasqueSectionsOf) : ℝ :=
  z.r (z.F.map (CategoryTheory.homOfLE z.k).op (z.F.map (CategoryTheory.homOfLE z.h).op z.s))
noncomputable abbrev JBFlasqueSectionsBaseOf (z : JBFlasqueSectionsOf) : ℝ :=
  z.r (z.F.map (CategoryTheory.homOfLE (z.k.trans z.h)).op z.s)
noncomputable abbrev JBFlasqueSectionsFirstOf (z : JBFlasqueSectionsOf) : Prop :=
  Epi (z.F.map (CategoryTheory.homOfLE z.h).op)
noncomputable abbrev JBFlasqueSectionsSecondOf (z : JBFlasqueSectionsOf) : Prop :=
  Epi (z.F.map (CategoryTheory.homOfLE z.k).op)
noncomputable abbrev JBFlasqueSectionsSurjOf (z : JBFlasqueSectionsOf) : Prop :=
  Function.Surjective (z.F.map (CategoryTheory.homOfLE (z.k.trans z.h)).op)

end
section
open CategoryTheory
structure JBLocalGermComparisonOf where
  X : TopCat.{0}
  F : X.Presheaf Type
  G : X.Presheaf Type
  f : F ⟶ G
  h : TopCat.Presheaf.IsLocallySurjective f
  U : TopologicalSpace.Opens X
  x : X
  hx : x ∈ U
  s : F.obj (Opposite.op U)
  r : G.stalk x → ℝ
noncomputable abbrev JBLocalGermComparisonPointOf (z : JBLocalGermComparisonOf) : ℝ :=
  z.r ((TopCat.Presheaf.stalkFunctor (Type 0) z.x).map z.f (z.F.germ z.U z.x z.hx z.s))
noncomputable abbrev JBLocalGermComparisonBaseOf (z : JBLocalGermComparisonOf) : ℝ :=
  z.r (z.G.germ z.U z.x z.hx (z.f.app (Opposite.op z.U) z.s))
noncomputable abbrev JBLocalGermComparisonAgreementOf (z : JBLocalGermComparisonOf) : Prop :=
  (TopCat.Presheaf.stalkFunctor (Type 0) z.x).map z.f (z.F.germ z.U z.x z.hx z.s) = z.G.germ z.U z.x z.hx (z.f.app (Opposite.op z.U) z.s)
noncomputable abbrev JBLocalGermComparisonSurjectOf (z : JBLocalGermComparisonOf) : Prop :=
  Function.Surjective ((TopCat.Presheaf.stalkFunctor (Type 0) z.x).map z.f)
noncomputable abbrev JBLocalGermComparisonEveryOf (z : JBLocalGermComparisonOf) : Prop :=
  ∀ y : z.X, Function.Surjective ((TopCat.Presheaf.stalkFunctor (Type 0) y).map z.f)

end
section
structure JBFilledOrderPointsOf (E : Type) [TopologicalSpace E] where
  [lo : LinearOrder E]
  [ot : OrderTopology E]
  x : E
  y : E
variable {E : Type} [TopologicalSpace E]
noncomputable abbrev JBFilledOrderPointsPointOf (z : JBFilledOrderPointsOf E) : E :=
  let _ := z.lo
  (ofLex ((Order.Fill.some (α := E)) z.x).val).1
noncomputable abbrev JBFilledOrderPointsBaseOf (z : JBFilledOrderPointsOf E) : E :=
  z.x
noncomputable abbrev JBFilledOrderPointsZeroOf (z : JBFilledOrderPointsOf E) : Prop :=
  let _ := z.lo
  (ofLex ((Order.Fill.some (α := E)) z.x).val).2 = 0
noncomputable abbrev JBFilledOrderPointsOrderOf (z : JBFilledOrderPointsOf E) : Prop :=
  let _ := z.lo
  (Order.Fill.some (α := E)) z.x ≤ (Order.Fill.some (α := E)) z.y ↔ z.x ≤ z.y
noncomputable abbrev JBFilledOrderPointsEqualOf (z : JBFilledOrderPointsOf E) : Prop :=
  let _ := z.lo
  (Order.Fill.some (α := E)) z.x = (Order.Fill.some (α := E)) z.y ↔ z.x = z.y

end
section
structure JBSingularPathEdgeOf (E : Type) [TopologicalSpace E] where
  x : E
  y : E
  p : (TopCat.of E).Path x y
variable {E : Type} [TopologicalSpace E]
noncomputable abbrev JBSingularPathEdgePointOf (z : JBSingularPathEdgeOf E) : E :=
  ((TopCat.toSSetObjEdgeEquiv (X := TopCat.of E) (x := z.x) (y := z.y)) ((TopCat.toSSetObjEdgeEquiv (X := TopCat.of E) (x := z.x) (y := z.y)).symm z.p)).hom 0
noncomputable abbrev JBSingularPathEdgeBaseOf (z : JBSingularPathEdgeOf E) : E :=
  z.x
noncomputable abbrev JBSingularPathEdgeReturnOf (z : JBSingularPathEdgeOf E) : Prop :=
  (TopCat.toSSetObjEdgeEquiv (X := TopCat.of E) (x := z.x) (y := z.y)) ((TopCat.toSSetObjEdgeEquiv (X := TopCat.of E) (x := z.x) (y := z.y)).symm z.p) = z.p
noncomputable abbrev JBSingularPathEdgeComponentOf (z : JBSingularPathEdgeOf E) : Prop :=
  (TopCat.zerothHomotopyEquiv (X := TopCat.of E)) (ZerothHomotopy.mk z.x) = (TopCat.zerothHomotopyEquiv (X := TopCat.of E)) (ZerothHomotopy.mk z.y)
noncomputable abbrev JBSingularPathEdgeInverseOf (z : JBSingularPathEdgeOf E) : Prop :=
  (TopCat.zerothHomotopyEquiv (X := TopCat.of E)).symm ((TopCat.zerothHomotopyEquiv (X := TopCat.of E)) (ZerothHomotopy.mk z.x)) = ZerothHomotopy.mk z.x

end
section
structure JBHullInsertionOf (E : Type) [TopologicalSpace E] where
  [c : CompleteLattice E]
  T : Set E
  gen : PrimitiveSpectrum.OrderGenerates T
  u : E
  S : Set T
variable {E : Type} [TopologicalSpace E]
noncomputable abbrev JBHullInsertionPointOf (z : JBHullInsertionOf E) : E :=
  let _ := z.c
  PrimitiveSpectrum.kernel (PrimitiveSpectrum.hull z.T z.u)
noncomputable abbrev JBHullInsertionBaseOf (z : JBHullInsertionOf E) : E :=
  z.u
noncomputable abbrev JBHullInsertionRetractionOf (z : JBHullInsertionOf E) : Prop :=
  let _ := z.c
  OrderDual.toDual (PrimitiveSpectrum.kernel (PrimitiveSpectrum.hull z.T z.u)) = OrderDual.toDual z.u
noncomputable abbrev JBHullInsertionOrderOf (z : JBHullInsertionOf E) : Prop :=
  let _ := z.c
  z.u ≤ PrimitiveSpectrum.kernel z.S ↔ z.S ⊆ (PrimitiveSpectrum.hull z.T z.u)
noncomputable abbrev JBHullInsertionContainOf (z : JBHullInsertionOf E) : Prop :=
  let _ := z.c
  z.S ⊆ PrimitiveSpectrum.hull z.T (PrimitiveSpectrum.kernel z.S)

end
section
open CategoryTheory
structure JBEmptyNeighborhoodOf (E : Type) [TopologicalSpace E] where
  U : (⊥ : TopologicalSpace.Compacts E).openNhds
  V : (⊥ : TopologicalSpace.Compacts E).openNhds
  i : U ⟶ V
variable {E : Type} [TopologicalSpace E]
noncomputable abbrev JBEmptyNeighborhoodPointOf (_z : JBEmptyNeighborhoodOf E) : Set E :=
  (↑(⊥ : (⊥ : TopologicalSpace.Compacts E).openNhds).val : Set E)
noncomputable abbrev JBEmptyNeighborhoodBaseOf (_z : JBEmptyNeighborhoodOf E) : Set E :=
  ∅
noncomputable abbrev JBEmptyNeighborhoodInitialOf (z : JBEmptyNeighborhoodOf E) : Prop :=
  (⊥ : (⊥ : TopologicalSpace.Compacts E).openNhds) ≤ z.U
noncomputable abbrev JBEmptyNeighborhoodTriangleOf (z : JBEmptyNeighborhoodOf E) : Prop :=
  (TopologicalSpace.Compacts.isInitialBotOpensOpenNhdsBot (α := E)).to z.U ≫ z.i = (TopologicalSpace.Compacts.isInitialBotOpensOpenNhdsBot (α := E)).to z.V
noncomputable abbrev JBEmptyNeighborhoodUniqueOf (z : JBEmptyNeighborhoodOf E) : Prop :=
  ∀ f : (⊥ : (⊥ : TopologicalSpace.Compacts E).openNhds) ⟶ z.U, f = (TopologicalSpace.Compacts.isInitialBotOpensOpenNhdsBot (α := E)).to z.U

end
section
open CategoryTheory
structure JBSingularHomotopyFacesOf (E : Type) [TopologicalSpace E] where
  X : TopCat.{0}
  f : X ⟶ TopCat.of E
  g : X ⟶ TopCat.of E
  h : TopCat.Homotopy f g
  x : X
variable {E : Type} [TopologicalSpace E]
noncomputable abbrev JBSingularHomotopyFacesPointOf (z : JBSingularHomotopyFacesOf E) : E :=
  z.h (0, z.x)
noncomputable abbrev JBSingularHomotopyFacesBaseOf (z : JBSingularHomotopyFacesOf E) : E :=
  z.f z.x
noncomputable abbrev JBSingularHomotopyFacesEndOf (z : JBSingularHomotopyFacesOf E) : Prop :=
  z.h (1, z.x) = z.g z.x
noncomputable abbrev JBSingularHomotopyFacesInitialOf (z : JBSingularHomotopyFacesOf E) : Prop :=
  SSet.ι₀ ≫ z.h.toSSet.h = TopCat.toSSet.map z.f
noncomputable abbrev JBSingularHomotopyFacesFinalOf (z : JBSingularHomotopyFacesOf E) : Prop :=
  SSet.ι₁ ≫ z.h.toSSet.h = TopCat.toSSet.map z.g

end
section
open CategoryTheory
structure JBGeneratedCounitOf (E : Type) [TopologicalSpace E] where
  ι : Type
  X : ι → Type
  [tx : ∀ i, TopologicalSpace (X i)]
  x : E
variable {E : Type} [TopologicalSpace E]
noncomputable abbrev JBGeneratedCounitPointOf (z : JBGeneratedCounitOf E) : E :=
  let _ := z.tx
  ((GeneratedByTopCat.adjCounit (X := z.X)).app (TopCat.of E)) ((Topology.WithGeneratedByTopology.equiv (X := z.X) (Y := E)).symm z.x)
noncomputable abbrev JBGeneratedCounitBaseOf (z : JBGeneratedCounitOf E) : E :=
  z.x
noncomputable abbrev JBGeneratedCounitContinuousOf (z : JBGeneratedCounitOf E) : Prop :=
  let _ := z.tx
  Continuous ((GeneratedByTopCat.adjCounit (X := z.X)).app (TopCat.of E))
noncomputable abbrev JBGeneratedCounitPropertyOf (z : JBGeneratedCounitOf E) : Prop :=
  let _ := z.tx
  TopCat.morphismPropertyWithGeneratedByTopologyEquiv z.X ((GeneratedByTopCat.adjCounit (X := z.X)).app (TopCat.of E))
noncomputable abbrev JBGeneratedCounitSurjOf (z : JBGeneratedCounitOf E) : Prop :=
  let _ := z.tx
  Function.Surjective ((GeneratedByTopCat.adjCounit (X := z.X)).app (TopCat.of E))

end
section
open CategoryTheory
structure JBSimplicialDegreeMapOf where
  X : SSet.{0}
  Y : SSet.{0}
  f : X ⟶ Y
  s : X.S
noncomputable abbrev JBSimplicialDegreeMapPointOf (z : JBSimplicialDegreeMapOf) : ℝ :=
  ((SSet.S.map z.f z.s).dim : ℝ)
noncomputable abbrev JBSimplicialDegreeMapBaseOf (z : JBSimplicialDegreeMapOf) : ℝ :=
  (z.s.dim : ℝ)
noncomputable abbrev JBSimplicialDegreeMapIdentityOf (z : JBSimplicialDegreeMapOf) : Prop :=
  SSet.S.map (𝟙 z.X) z.s = z.s
noncomputable abbrev JBSimplicialDegreeMapElementsOf (z : JBSimplicialDegreeMapOf) : Prop :=
  (SSet.S.equivElements (X := z.X)).symm ((SSet.S.equivElements (X := z.X)) z.s) = z.s
noncomputable abbrev JBSimplicialDegreeMapOppositeOf (z : JBSimplicialDegreeMapOf) : Prop :=
  (SSet.S.opEquiv (X := z.X)) ((SSet.S.opEquiv (X := z.X)).symm z.s) = z.s

end
section
open CategoryTheory
structure JBOppositeTwiceOf where
  X : SSet.{0}
  Y : SSet.{0}
  f : X ⟶ Y
  s : X.S
noncomputable abbrev JBOppositeTwicePointOf (z : JBOppositeTwiceOf) : ℝ :=
  ((SSet.S.map (SSet.opFunctorCompOpFunctorIso.inv.app z.X) z.s).dim : ℝ)
noncomputable abbrev JBOppositeTwiceBaseOf (z : JBOppositeTwiceOf) : ℝ :=
  (z.s.dim : ℝ)
noncomputable abbrev JBOppositeTwiceUnitOf (z : JBOppositeTwiceOf) : Prop :=
  (SSet.opEquivalence.unitIso.hom.app z.X) = (SSet.opFunctorCompOpFunctorIso.inv.app z.X)
noncomputable abbrev JBOppositeTwiceMapOf (z : JBOppositeTwiceOf) : Prop :=
  SSet.opEquivalence.functor.map z.f = SSet.opFunctor.map z.f
noncomputable abbrev JBOppositeTwiceReturnOf (z : JBOppositeTwiceOf) : Prop :=
  (SSet.opFunctorCompOpFunctorIso.inv.app z.X) ≫ SSet.opFunctorCompOpFunctorIso.hom.app z.X = 𝟙 z.X

end
section
open CategoryTheory
structure JBSubdivisionTransposeOf where
  X : SSet.{0}
  Y : SSet.{0}
  f : SSet.sd.obj X ⟶ Y
  g : X ⟶ SSet.ex.obj Y
  s : X.S
noncomputable abbrev JBSubdivisionTransposePointOf (z : JBSubdivisionTransposeOf) : ℝ :=
  ((SSet.S.map ((SSet.sdExAdjunction.homEquiv z.X z.Y) z.f) z.s).dim : ℝ)
noncomputable abbrev JBSubdivisionTransposeBaseOf (z : JBSubdivisionTransposeOf) : ℝ :=
  (z.s.dim : ℝ)
noncomputable abbrev JBSubdivisionTransposeInvertOf (z : JBSubdivisionTransposeOf) : Prop :=
  (SSet.sdExAdjunction.homEquiv z.X z.Y).symm ((SSet.sdExAdjunction.homEquiv z.X z.Y) z.f) = z.f
noncomputable abbrev JBSubdivisionTransposeRecoverOf (z : JBSubdivisionTransposeOf) : Prop :=
  (SSet.sdExAdjunction.homEquiv z.X z.Y) ((SSet.sdExAdjunction.homEquiv z.X z.Y).symm z.g) = z.g
noncomputable abbrev JBSubdivisionTransposeEqualityOf (z : JBSubdivisionTransposeOf) : Prop :=
  (SSet.sdExAdjunction.homEquiv z.X z.Y) z.f = z.g ↔ z.f = (SSet.sdExAdjunction.homEquiv z.X z.Y).symm z.g

end
section
open CategoryTheory
structure JBSubdivisionChartOf where
  n : SimplexCategory
  m : SimplexCategory
  f : n ⟶ m
  s : (SSet.sd.obj (SSet.stdSimplex.{0}.obj n)).S
noncomputable abbrev JBSubdivisionChartPointOf (z : JBSubdivisionChartOf) : ℝ :=
  ((SSet.S.map (SSet.stdSimplex.sdIso.{0}.app z.n).hom z.s).dim : ℝ)
noncomputable abbrev JBSubdivisionChartBaseOf (z : JBSubdivisionChartOf) : ℝ :=
  (z.s.dim : ℝ)
noncomputable abbrev JBSubdivisionChartInverseOf (z : JBSubdivisionChartOf) : Prop :=
  (SSet.stdSimplex.sdIso.{0}.app z.n).hom ≫ (SSet.stdSimplex.sdIso.{0}.app z.n).inv = 𝟙 _
noncomputable abbrev JBSubdivisionChartRecoverOf (z : JBSubdivisionChartOf) : Prop :=
  (SSet.stdSimplex.sdIso.{0}.app z.n).inv ≫ (SSet.stdSimplex.sdIso.{0}.app z.n).hom = 𝟙 (SimplexCategory.sd.{0}.obj z.n)
noncomputable abbrev JBSubdivisionChartNaturalOf (z : JBSubdivisionChartOf) : Prop :=
  SSet.sd.map (SSet.stdSimplex.{0}.map z.f) ≫ SSet.stdSimplex.sdIso.{0}.hom.app z.m = SSet.stdSimplex.sdIso.{0}.hom.app z.n ≫ SimplexCategory.sd.map z.f

end
section
structure JBFiniteSimplicialDegreeOf where
  X : SSet.{0}
  d : ℕ
  [fin : X.Finite]
  [bd : X.HasDimensionLE d]
  s : X.N
noncomputable abbrev JBFiniteSimplicialDegreePointOf (z : JBFiniteSimplicialDegreeOf) : ℝ :=
  (z.s.dim : ℝ)
noncomputable abbrev JBFiniteSimplicialDegreeBaseOf (z : JBFiniteSimplicialDegreeOf) : ℝ :=
  (z.s.toS.dim : ℝ)
noncomputable abbrev JBFiniteSimplicialDegreeBoundOf (z : JBFiniteSimplicialDegreeOf) : Prop :=
  z.s.dim ≤ z.d
noncomputable abbrev JBFiniteSimplicialDegreeStrictOf (z : JBFiniteSimplicialDegreeOf) : Prop :=
  ∃ d : ℕ, z.X.HasDimensionLT d
noncomputable abbrev JBFiniteSimplicialDegreeFiniteOf (z : JBFiniteSimplicialDegreeOf) : Prop :=
  ∀ n : ℕ, Finite (z.X.nonDegenerate n)

end
section
structure JBOutsideSimplexCastOf where
  X : SSet.{0}
  A : X.Subcomplex
  s : A.N
  d : ℕ
  h : s.dim = d
noncomputable abbrev JBOutsideSimplexCastPointOf (z : JBOutsideSimplexCastOf) : ℝ :=
  ((z.s.cast z.h).dim : ℝ)
noncomputable abbrev JBOutsideSimplexCastBaseOf (z : JBOutsideSimplexCastOf) : ℝ :=
  (z.d : ℝ)
noncomputable abbrev JBOutsideSimplexCastSameOf (z : JBOutsideSimplexCastOf) : Prop :=
  (z.s.cast z.h) = z.s
noncomputable abbrev JBOutsideSimplexCastMakeOf (z : JBOutsideSimplexCastOf) : Prop :=
  (SSet.Subcomplex.N.mk (A := z.A) z.s.simplex z.s.nonDegenerate z.s.notMem) = z.s
noncomputable abbrev JBOutsideSimplexCastExcludedOf (z : JBOutsideSimplexCastOf) : Prop :=
  (z.s.cast z.h).simplex ∉ z.A.obj _

end
section
open CategoryTheory
structure JBOutsideSimplexTransportOf where
  X : SSet.{0}
  Y : SSet.{0}
  A : X.Subcomplex
  B : Y.Subcomplex
  e : X ≅ Y
  h : B.preimage e.hom = A
  s : A.N
  t : A.N
noncomputable abbrev JBOutsideSimplexTransportPointOf (z : JBOutsideSimplexTransportOf) : ℝ :=
  (((SSet.Subcomplex.N.orderIsoOfIso z.e z.h) z.s).dim : ℝ)
noncomputable abbrev JBOutsideSimplexTransportBaseOf (z : JBOutsideSimplexTransportOf) : ℝ :=
  (z.s.dim : ℝ)
noncomputable abbrev JBOutsideSimplexTransportOrderOf (z : JBOutsideSimplexTransportOf) : Prop :=
  (SSet.Subcomplex.N.orderIsoOfIso z.e z.h) z.s ≤ (SSet.Subcomplex.N.orderIsoOfIso z.e z.h) z.t ↔ z.s ≤ z.t
noncomputable abbrev JBOutsideSimplexTransportOppositeOf (z : JBOutsideSimplexTransportOf) : Prop :=
  (SSet.Subcomplex.N.opEquiv (A := z.A)) ((SSet.Subcomplex.N.opEquiv (A := z.A)).symm z.s) = z.s
noncomputable abbrev JBOutsideSimplexTransportUnderlyingOf (z : JBOutsideSimplexTransportOf) : Prop :=
  ((SSet.Subcomplex.N.opEquiv (A := z.A)).symm z.s).toN = (SSet.N.opEquiv (X := z.X)).symm z.s.toN

end
section
open CategoryTheory
structure JBNonsingularFacesOf where
  X : SSet.{0}
  [ns : X.Nonsingular]
  s : X.N
  t : X.N
  h : s ≤ t
noncomputable abbrev JBNonsingularFacesPointOf (z : JBNonsingularFacesOf) : ℝ :=
  let _ := z.ns
  (((SSet.N.toSemiSimplexCategory z.X).obj z.s).len : ℝ)
noncomputable abbrev JBNonsingularFacesBaseOf (z : JBNonsingularFacesOf) : ℝ :=
  (z.s.dim : ℝ)
noncomputable abbrev JBNonsingularFacesMapOf (z : JBNonsingularFacesOf) : Prop :=
  let _ := z.ns
  (SSet.N.toSemiSimplexCategory z.X).map (homOfLE z.h) = @SemiSimplexCategory.homOfMono ⟨z.s.dim⟩ ⟨z.t.dim⟩ (SSet.N.monoOfLE z.h) (inferInstanceAs (Mono (SSet.N.monoOfLE z.h)))
noncomputable abbrev JBNonsingularFacesIdentityOf (z : JBNonsingularFacesOf) : Prop :=
  let _ := z.ns
  (SSet.Nonsingular.iso z.s.simplex z.s.nonDegenerate).hom ≫ (SSet.Nonsingular.iso z.s.simplex z.s.nonDegenerate).inv = 𝟙 _
noncomputable abbrev JBNonsingularFacesRecoverOf (z : JBNonsingularFacesOf) : Prop :=
  let _ := z.ns
  (SSet.Nonsingular.iso z.s.simplex z.s.nonDegenerate).inv ≫ (SSet.Nonsingular.iso z.s.simplex z.s.nonDegenerate).hom = 𝟙 _

end
section
structure JBUniqueFaceIndexOf where
  X : SSet.{0}
  s : X.S
  t : X.S
  h : s.IsUniquelyCodimOneFace t
  i : Fin (s.dim + 2)
noncomputable abbrev JBUniqueFaceIndexPointOf (z : JBUniqueFaceIndexOf) : ℝ :=
  (z.t.dim : ℝ)
noncomputable abbrev JBUniqueFaceIndexBaseOf (z : JBUniqueFaceIndexOf) : ℝ :=
  ((z.s.dim + 1 : ℕ) : ℝ)
noncomputable abbrev JBUniqueFaceIndexBelowOf (z : JBUniqueFaceIndexOf) : Prop :=
  z.s ≤ z.t
noncomputable abbrev JBUniqueFaceIndexFaceOf (z : JBUniqueFaceIndexOf) : Prop :=
  z.X.δ (z.h.index rfl) (z.t.cast z.h.dim_eq).simplex = (z.s.cast rfl).simplex
noncomputable abbrev JBUniqueFaceIndexIndexOf (z : JBUniqueFaceIndexOf) : Prop :=
  z.X.δ z.i (z.t.cast z.h.dim_eq).simplex = (z.s.cast rfl).simplex ↔ z.i = z.h.index rfl

end
section
open CategoryTheory
structure JBBoundaryInclusionsOf where
  n : ℕ
  i : Fin (n + 2)
  s : (SSet.stdSimplex.{0}.obj (SimplexCategory.mk n)).S
noncomputable abbrev JBBoundaryInclusionsPointOf (z : JBBoundaryInclusionsOf) : ℝ :=
  ((SSet.S.map (SSet.boundary.ι.{0} z.i) z.s).dim : ℝ)
noncomputable abbrev JBBoundaryInclusionsBaseOf (z : JBBoundaryInclusionsOf) : ℝ :=
  (z.s.dim : ℝ)
noncomputable abbrev JBBoundaryInclusionsFaceOf (z : JBBoundaryInclusionsOf) : Prop :=
  (SSet.boundary.ι.{0} z.i) ≫ (SSet.boundary.{0} (z.n+1)).ι = SSet.stdSimplex.δ z.i
noncomputable abbrev JBBoundaryInclusionsIsoOf (z : JBBoundaryInclusionsOf) : Prop :=
  (SSet.stdSimplex.faceSingletonComplIso z.i).inv ≫ (SSet.boundary.ι.{0} z.i) = (SSet.boundary.faceι.{0} z.i)
noncomputable abbrev JBBoundaryInclusionsGeneratorOf (z : JBBoundaryInclusionsOf) : Prop :=
  SSet.modelCategoryQuillen.I (SSet.boundary.{0} (z.n+1)).ι
noncomputable abbrev JBBoundaryInclusionsHornOf (z : JBBoundaryInclusionsOf) : Prop :=
  SSet.modelCategoryQuillen.J (SSet.horn.{0} (z.n+1) z.i).ι

end
section
open CategoryTheory
structure JBAnodyneLiftOf where
  A : SSet.{0}
  B : SSet.{0}
  X : SSet.{0}
  Y : SSet.{0}
  i : A ⟶ B
  p : X ⟶ Y
  hi : SSet.innerAnodyneExtensions i
  hp : SSet.InnerFibration p
  s : A.S
noncomputable abbrev JBAnodyneLiftPointOf (z : JBAnodyneLiftOf) : ℝ :=
  ((SSet.S.map z.i z.s).dim : ℝ)
noncomputable abbrev JBAnodyneLiftBaseOf (z : JBAnodyneLiftOf) : ℝ :=
  (z.s.dim : ℝ)
noncomputable abbrev JBAnodyneLiftExtensionOf (z : JBAnodyneLiftOf) : Prop :=
  SSet.anodyneExtensions z.i
noncomputable abbrev JBAnodyneLiftFibrationOf (z : JBAnodyneLiftOf) : Prop :=
  SSet.innerFibrations z.p
noncomputable abbrev JBAnodyneLiftLiftOf (z : JBAnodyneLiftOf) : Prop :=
  HasLiftingProperty z.i z.p

end
section
structure JBInnerPairFaceOf where
  X : SSet.{0}
  A : X.Subcomplex
  P : A.Pairing
  [reg : P.IsRegular]
  [inn : P.IsInner]
  x : P.II
noncomputable abbrev JBInnerPairFacePointOf (z : JBInnerPairFaceOf) : ℝ :=
  ((z.P.p z.x).val.dim : ℝ)
noncomputable abbrev JBInnerPairFaceBaseOf (z : JBInnerPairFaceOf) : ℝ :=
  ((z.x.val.dim + 1 : ℕ) : ℝ)
noncomputable abbrev JBInnerPairFaceStrongOf (z : JBInnerPairFaceOf) : Prop :=
  SSet.strongAnodyneExtensions z.A.ι
noncomputable abbrev JBInnerPairFaceZeroOf (z : JBInnerPairFaceOf) : Prop :=
  let _ := z.reg
  (z.P.isUniquelyCodimOneFace z.x).index rfl ≠ 0
noncomputable abbrev JBInnerPairFaceLastOf (z : JBInnerPairFaceOf) : Prop :=
  let _ := z.reg
  (z.P.isUniquelyCodimOneFace z.x).index rfl ≠ Fin.last _

end
section
structure JBPairingNaturalRanksOf where
  X : SSet.{0}
  A : X.Subcomplex
  P : A.Pairing
  [reg : P.IsRegular]
  x : P.II
  y : P.II
noncomputable abbrev JBPairingNaturalRanksPointOf (z : JBPairingNaturalRanksOf) : ℝ :=
  let _ := z.reg
  (z.P.rank z.x : ℝ)
noncomputable abbrev JBPairingNaturalRanksBaseOf (z : JBPairingNaturalRanksOf) : ℝ :=
  let _ := z.reg
  (z.P.rank' (z.P.wf.apply z.x) : ℝ)
noncomputable abbrev JBPairingNaturalRanksOrderOf (z : JBPairingNaturalRanksOf) : Prop :=
  let _ := z.reg
  z.P.AncestralRel z.x z.y → z.P.rank z.x < z.P.rank z.y
noncomputable abbrev JBPairingNaturalRanksValueOf (z : JBPairingNaturalRanksOf) : Prop :=
  let _ := z.reg
  z.P.rankFunction.rank z.y = z.P.rank z.y
noncomputable abbrev JBPairingNaturalRanksWeakOf (z : JBPairingNaturalRanksOf) : Prop :=
  let _ := z.reg
  z.P.rankFunction.toWeakRankFunction.rank z.x = z.P.rank z.x

end
section
open CategoryTheory
structure JBPairingIsoOf where
  X : SSet.{0}
  Y : SSet.{0}
  A : X.Subcomplex
  B : Y.Subcomplex
  e : X ≅ Y
  h : B.preimage e.hom = A
  P : B.Pairing
  [reg : P.IsRegular]
  x : A.N
noncomputable abbrev JBPairingIsoPointOf (z : JBPairingIsoOf) : ℝ :=
  (((SSet.Subcomplex.N.orderIsoOfIso z.e z.h) z.x).dim : ℝ)
noncomputable abbrev JBPairingIsoBaseOf (z : JBPairingIsoOf) : ℝ :=
  (z.x.dim : ℝ)
noncomputable abbrev JBPairingIsoClassOf (z : JBPairingIsoOf) : Prop :=
  z.x ∈ (z.P.ofIso z.e z.h).I ↔ (SSet.Subcomplex.N.orderIsoOfIso z.e z.h) z.x ∈ z.P.I
noncomputable abbrev JBPairingIsoRegularOf (z : JBPairingIsoOf) : Prop :=
  (z.P.ofIso z.e z.h).IsRegular
noncomputable abbrev JBPairingIsoOppositeOf (z : JBPairingIsoOf) : Prop :=
  z.P.op.IsRegular

end
section
structure JBPairingCoreRanksOf where
  X : SSet.{0}
  A : X.Subcomplex
  P : A.PairingCore
  i : P.ι
  r : P.RankFunction ℕ
  s : P.pairing.RankFunction ℕ
noncomputable abbrev JBPairingCoreRanksPointOf (z : JBPairingCoreRanksOf) : ℝ :=
  (((z.P.rankFunctionEquiv ℕ).symm z.s).rank z.i : ℝ)
noncomputable abbrev JBPairingCoreRanksBaseOf (z : JBPairingCoreRanksOf) : ℝ :=
  (z.s.rank (z.P.equivII z.i) : ℝ)
noncomputable abbrev JBPairingCoreRanksRecoverOf (z : JBPairingCoreRanksOf) : Prop :=
  (z.P.rankFunctionEquiv ℕ).symm ((z.P.rankFunctionEquiv ℕ) z.r) = z.r
noncomputable abbrev JBPairingCoreRanksPairOf (z : JBPairingCoreRanksOf) : Prop :=
  (z.P.rankFunctionEquiv ℕ) ((z.P.rankFunctionEquiv ℕ).symm z.s) = z.s
noncomputable abbrev JBPairingCoreRanksIndexOf (z : JBPairingCoreRanksOf) : Prop :=
  ((z.P.rankFunctionEquiv ℕ) z.r).rank (z.P.equivII z.i) = z.r.rank z.i

end
section
open CategoryTheory
structure JBConstantSingularSetOf (E : Type) [TopologicalSpace E] where
  [disc : TotallyDisconnectedSpace E]
  x : E
  n : SimplexCategoryᵒᵖ
  s : (TopCat.toSSet.obj (TopCat.of E)).obj n
variable {E : Type} [TopologicalSpace E]
noncomputable abbrev JBConstantSingularSetPointOf (z : JBConstantSingularSetOf E) : E :=
  let _ := z.disc
  ((TopCat.toSSetIsoConst (TopCat.of E)).app z.n).toEquiv (((TopCat.toSSetIsoConst (TopCat.of E)).app z.n).toEquiv.symm z.x)
noncomputable abbrev JBConstantSingularSetBaseOf (z : JBConstantSingularSetOf E) : E :=
  z.x
noncomputable abbrev JBConstantSingularSetReconstructOf (z : JBConstantSingularSetOf E) : Prop :=
  let _ := z.disc
  ((TopCat.toSSetIsoConst (TopCat.of E)).app z.n).toEquiv.symm (((TopCat.toSSetIsoConst (TopCat.of E)).app z.n).toEquiv z.s) = z.s
noncomputable abbrev JBConstantSingularSetNaturalOf (z : JBConstantSingularSetOf E) : Prop :=
  let _ := z.disc
  (TopCat.toSSetIsoConst (TopCat.of E)).hom ≫ (TopCat.toSSetIsoConst (TopCat.of E)).inv = 𝟙 _
noncomputable abbrev JBConstantSingularSetInverseOf (z : JBConstantSingularSetOf E) : Prop :=
  let _ := z.disc
  (TopCat.toSSetIsoConst (TopCat.of E)).inv ≫ (TopCat.toSSetIsoConst (TopCat.of E)).hom = 𝟙 _

end
section
open CategoryTheory
structure JBRealizedIntervalOf where
  s : (SSet.stdSimplex.{0}.obj (SimplexCategory.mk 1)).S
noncomputable abbrev JBRealizedIntervalPointOf (z : JBRealizedIntervalOf) : ℝ :=
  ((SSet.S.map SSet.stdSimplex.toSSetObjI.{0} z.s).dim : ℝ)
noncomputable abbrev JBRealizedIntervalBaseOf (z : JBRealizedIntervalOf) : ℝ :=
  (z.s.dim : ℝ)
noncomputable abbrev JBRealizedIntervalAdjunctionOf (_z : JBRealizedIntervalOf) : Prop :=
  SSet.stdSimplex.toSSetObjI.{0} = sSetTopAdj.homEquiv _ _ SSet.stdSimplex.toTopObjIsoI.{0}.hom
noncomputable abbrev JBRealizedIntervalZeroOf (_z : JBRealizedIntervalOf) : Prop :=
  SSet.stdSimplex.δ 1 ≫ SSet.stdSimplex.toSSetObjI.{0} = SSet.const (TopCat.toSSetObj₀Equiv.symm 0)
noncomputable abbrev JBRealizedIntervalOneOf (_z : JBRealizedIntervalOf) : Prop :=
  SSet.stdSimplex.δ 0 ≫ SSet.stdSimplex.toSSetObjI.{0} = SSet.const (TopCat.toSSetObj₀Equiv.symm 1)

end
section
open CategoryTheory CategoryTheory.MonoidalCategory
structure JBSimplicialUnitArrowsOf where
  X : SSet.{0}
  f : 𝟙_ SSet.{0} ⟶ X
  s : (𝟙_ SSet.{0}).S
noncomputable abbrev JBSimplicialUnitArrowsPointOf (z : JBSimplicialUnitArrowsOf) : ℝ :=
  ((SSet.S.map z.f z.s).dim : ℝ)
noncomputable abbrev JBSimplicialUnitArrowsBaseOf (z : JBSimplicialUnitArrowsOf) : ℝ :=
  (z.s.dim : ℝ)
noncomputable abbrev JBSimplicialUnitArrowsRecoverOf (z : JBSimplicialUnitArrowsOf) : Prop :=
  (SSet.hoFunctor.unitHomEquiv.{0,0,0} z.X).symm ((SSet.hoFunctor.unitHomEquiv.{0,0,0} z.X) z.f) = z.f
noncomputable abbrev JBSimplicialUnitArrowsUnitOf (z : JBSimplicialUnitArrowsOf) : Prop :=
  (SSet.hoFunctor.unitHomEquiv.{0,0,0} z.X) z.f = (Functor.LaxMonoidal.ε SSet.hoFunctor.{0}).toFunctor ⋙ (SSet.hoFunctor.map z.f).toFunctor
noncomputable abbrev JBSimplicialUnitArrowsTerminalOf (_z : JBSimplicialUnitArrowsOf) : Prop :=
  (SSet.hoFunctor.terminalIso.{0}).hom ≫ (SSet.hoFunctor.terminalIso.{0}).inv = 𝟙 _

end
section
open CategoryTheory
structure JBSimplicialExtremeObjectsOf where
  X : SSet.{0}
  Y : SSet.{0}
  s : X.S
  h : ¬ Y.Nonempty
noncomputable abbrev JBSimplicialExtremeObjectsPointOf (z : JBSimplicialExtremeObjectsOf) : ℝ :=
  ((SSet.S.map (SSet.stdSimplex.isTerminalObj₀.{0}.from z.X) z.s).dim : ℝ)
noncomputable abbrev JBSimplicialExtremeObjectsBaseOf (z : JBSimplicialExtremeObjectsOf) : ℝ :=
  (z.s.dim : ℝ)
noncomputable abbrev JBSimplicialExtremeObjectsTerminalOf (z : JBSimplicialExtremeObjectsOf) : Prop :=
  ∀ f : z.X ⟶ SSet.stdSimplex.{0}.obj (SimplexCategory.mk 0), f = SSet.stdSimplex.isTerminalObj₀.{0}.from z.X
noncomputable abbrev JBSimplicialExtremeObjectsInitialOf (z : JBSimplicialExtremeObjectsOf) : Prop :=
  ∀ f : z.Y ⟶ z.X, f = (SSet.isInitialOfNotNonempty z.h).to z.X
noncomputable abbrev JBSimplicialExtremeObjectsHomotopyOf (z : JBSimplicialExtremeObjectsOf) : Prop :=
  SSet.hoFunctor.map (SSet.stdSimplex.isTerminalObj₀.{0}.from z.X) = SSet.isTerminalHoFunctorDeltaZero.from (SSet.hoFunctor.obj z.X)

end
section
structure JBOrderCopyEvaluationOf (E : Type) [TopologicalSpace E] where
  [po : Preorder E]
  f : E → ℝ
  x : E
  u : Topology.WithUpperSet E
  v : Topology.WithLowerSet E
variable {E : Type} [TopologicalSpace E]
noncomputable abbrev JBOrderCopyEvaluationPointOf (z : JBOrderCopyEvaluationOf E) : ℝ :=
  Topology.WithUpperSet.rec (motive := fun _ : Topology.WithUpperSet E => ℝ) z.f (Topology.WithUpperSet.toUpperSet z.x)
noncomputable abbrev JBOrderCopyEvaluationBaseOf (z : JBOrderCopyEvaluationOf E) : ℝ :=
  z.f z.x
noncomputable abbrev JBOrderCopyEvaluationUpperOf (z : JBOrderCopyEvaluationOf E) : Prop :=
  Topology.WithUpperSet.rec (motive := fun _ : Topology.WithUpperSet E => ℝ) z.f z.u = z.f (Topology.WithUpperSet.ofUpperSet z.u)
noncomputable abbrev JBOrderCopyEvaluationLowerOf (z : JBOrderCopyEvaluationOf E) : Prop :=
  Topology.WithLowerSet.rec (motive := fun _ : Topology.WithLowerSet E => ℝ) z.f z.v = z.f (Topology.WithLowerSet.ofLowerSet z.v)
noncomputable abbrev JBOrderCopyEvaluationBothOf (z : JBOrderCopyEvaluationOf E) : Prop :=
  Topology.WithUpperSet.rec (motive := fun _ : Topology.WithUpperSet E => ℝ) z.f (Topology.WithUpperSet.toUpperSet z.x) = Topology.WithLowerSet.rec (motive := fun _ : Topology.WithLowerSet E => ℝ) z.f (Topology.WithLowerSet.toLowerSet z.x)

end
section
structure JBRestrictedChartLiftsOf (E : Type) [TopologicalSpace E] where
  B : Type
  F : Type
  [tb : TopologicalSpace B]
  [tf : TopologicalSpace F]
  p : E → B
  e : Bundle.Trivialization F p
  U : Set B
  h : U ⊆ e.baseSet
  x : U
  f : F
variable {E : Type} [TopologicalSpace E]
noncomputable abbrev JBRestrictedChartLiftsPointOf (z : JBRestrictedChartLiftsOf E) : E :=
  let _ := z.tb
  let _ := z.tf
  ((Bundle.Trivialization.preimageHomeomorph_symm_apply.aux z.e z.h) (z.x, z.f)).val
noncomputable abbrev JBRestrictedChartLiftsBaseOf (z : JBRestrictedChartLiftsOf E) : E :=
  let _ := z.tb
  let _ := z.tf
  ((Bundle.Trivialization.sourceHomeomorphBaseSetProd_symm_apply.aux z.e) (⟨z.x.val, z.h z.x.property⟩, z.f)).val
noncomputable abbrev JBRestrictedChartLiftsRestrictedOf (z : JBRestrictedChartLiftsOf E) : Prop :=
  let _ := z.tb
  let _ := z.tf
  z.p ((Bundle.Trivialization.preimageHomeomorph_symm_apply.aux z.e z.h) (z.x, z.f)).val ∈ z.U
noncomputable abbrev JBRestrictedChartLiftsSourceOf (z : JBRestrictedChartLiftsOf E) : Prop :=
  let _ := z.tb
  let _ := z.tf
  ((Bundle.Trivialization.sourceHomeomorphBaseSetProd_symm_apply.aux z.e) (⟨z.x.val, z.h z.x.property⟩, z.f)).val ∈ z.e.source
noncomputable abbrev JBRestrictedChartLiftsRecoverOf (z : JBRestrictedChartLiftsOf E) : Prop :=
  let _ := z.tb
  let _ := z.tf
  z.e.preimageHomeomorph z.h ((Bundle.Trivialization.preimageHomeomorph_symm_apply.aux z.e z.h) (z.x, z.f)) = (z.x, z.f)

end
section
open CategoryTheory CategoryTheory.Limits
structure JBSimplicialPatchSquareOf where
  X : SSet.{0}
  A : X.Subcomplex
  B : X.Subcomplex
  C : X.Subcomplex
  D : X.Subcomplex
  h : SSet.Subcomplex.BicartSq A B C D
  s : (A : SSet.{0}).S
noncomputable abbrev JBSimplicialPatchSquarePointOf (z : JBSimplicialPatchSquareOf) : ℝ :=
  ((SSet.S.map ((SSet.Subcomplex.homOfLE z.h.le₁₂) ≫ (SSet.Subcomplex.homOfLE z.h.le₂₄)) z.s).dim : ℝ)
noncomputable abbrev JBSimplicialPatchSquareBaseOf (z : JBSimplicialPatchSquareOf) : ℝ :=
  ((SSet.S.map ((SSet.Subcomplex.homOfLE z.h.le₁₃) ≫ (SSet.Subcomplex.homOfLE z.h.le₃₄)) z.s).dim : ℝ)
noncomputable abbrev JBSimplicialPatchSquareCommuteOf (z : JBSimplicialPatchSquareOf) : Prop :=
  (SSet.Subcomplex.homOfLE z.h.le₁₂) ≫ (SSet.Subcomplex.homOfLE z.h.le₂₄) = (SSet.Subcomplex.homOfLE z.h.le₁₃) ≫ (SSet.Subcomplex.homOfLE z.h.le₃₄)
noncomputable abbrev JBSimplicialPatchSquarePushoutOf (z : JBSimplicialPatchSquareOf) : Prop :=
  IsPushout (SSet.Subcomplex.homOfLE z.h.le₁₂) (SSet.Subcomplex.homOfLE z.h.le₁₃) (SSet.Subcomplex.homOfLE z.h.le₂₄) (SSet.Subcomplex.homOfLE z.h.le₃₄)
noncomputable abbrev JBSimplicialPatchSquareMeetOf (z : JBSimplicialPatchSquareOf) : Prop :=
  z.B ⊓ z.C = z.A

end
section
structure JBUnionIntersectionsOf where
  X : SSet.{0}
  ι : Type
  A : X.Subcomplex
  U : ι → X.Subcomplex
  V : ι → ι → X.Subcomplex
  h : SSet.Subcomplex.MulticoequalizerDiagram A U V
  i : ι
  j : ι
  s : (U i : SSet.{0}).S
noncomputable abbrev JBUnionIntersectionsPointOf (z : JBUnionIntersectionsOf) : ℝ :=
  ((SSet.S.map (SSet.Subcomplex.homOfLE (show z.U z.i ≤ z.A from (le_iSup z.U z.i).trans_eq z.h.iSup_eq)) z.s).dim : ℝ)
noncomputable abbrev JBUnionIntersectionsBaseOf (z : JBUnionIntersectionsOf) : ℝ :=
  (z.s.dim : ℝ)
noncomputable abbrev JBUnionIntersectionsIntersectionOf (z : JBUnionIntersectionsOf) : Prop :=
  z.V z.i z.j = z.U z.i ⊓ z.U z.j
noncomputable abbrev JBUnionIntersectionsSymmetryOf (z : JBUnionIntersectionsOf) : Prop :=
  z.V z.i z.j = z.V z.j z.i
noncomputable abbrev JBUnionIntersectionsCoverOf (z : JBUnionIntersectionsOf) : Prop :=
  (⨆ i, z.U i) = z.A

end
section
open CategoryTheory CategoryTheory.Limits
structure JBSimplicialCircleProjectionOf where
  X : SSet.{0}
  f : SSet.S1 ⟶ X
  s : (SSet.stdSimplex.{0}.obj (SimplexCategory.mk 1)).S
noncomputable abbrev JBSimplicialCircleProjectionPointOf (z : JBSimplicialCircleProjectionOf) : ℝ :=
  ((SSet.S.map (coequalizer.π (SSet.stdSimplex.δ 0 : SSet.stdSimplex.{0}.obj (SimplexCategory.mk 0) ⟶ SSet.stdSimplex.obj (SimplexCategory.mk 1)) (SSet.stdSimplex.δ 1)) z.s).dim : ℝ)
noncomputable abbrev JBSimplicialCircleProjectionBaseOf (z : JBSimplicialCircleProjectionOf) : ℝ :=
  (z.s.dim : ℝ)
noncomputable abbrev JBSimplicialCircleProjectionEndpointsOf (z : JBSimplicialCircleProjectionOf) : Prop :=
  SSet.stdSimplex.δ 0 ≫ (coequalizer.π (SSet.stdSimplex.δ 0 : SSet.stdSimplex.{0}.obj (SimplexCategory.mk 0) ⟶ SSet.stdSimplex.obj (SimplexCategory.mk 1)) (SSet.stdSimplex.δ 1)) ≫ z.f = SSet.stdSimplex.δ 1 ≫ (coequalizer.π (SSet.stdSimplex.δ 0 : SSet.stdSimplex.{0}.obj (SimplexCategory.mk 0) ⟶ SSet.stdSimplex.obj (SimplexCategory.mk 1)) (SSet.stdSimplex.δ 1)) ≫ z.f
noncomputable abbrev JBSimplicialCircleProjectionFactorOf (z : JBSimplicialCircleProjectionOf) : Prop :=
  coequalizer.desc (f := SSet.stdSimplex.δ (0 : Fin 2)) (g := SSet.stdSimplex.δ (1 : Fin 2)) ((coequalizer.π (SSet.stdSimplex.δ 0 : SSet.stdSimplex.{0}.obj (SimplexCategory.mk 0) ⟶ SSet.stdSimplex.obj (SimplexCategory.mk 1)) (SSet.stdSimplex.δ 1)) ≫ z.f) (coequalizer.condition_assoc _ _ _) = z.f
noncomputable abbrev JBSimplicialCircleProjectionUniqueOf (z : JBSimplicialCircleProjectionOf) : Prop :=
  ∀ g : SSet.S1 ⟶ z.X, (coequalizer.π (SSet.stdSimplex.δ 0 : SSet.stdSimplex.{0}.obj (SimplexCategory.mk 0) ⟶ SSet.stdSimplex.obj (SimplexCategory.mk 1)) (SSet.stdSimplex.δ 1)) ≫ g = (coequalizer.π (SSet.stdSimplex.δ 0 : SSet.stdSimplex.{0}.obj (SimplexCategory.mk 0) ⟶ SSet.stdSimplex.obj (SimplexCategory.mk 1)) (SSet.stdSimplex.δ 1)) ≫ z.f → g = z.f

end
section
structure JBUnionProductArrowOf where
  X : SSet.{0}
  Y : SSet.{0}
  A : X.Subcomplex
  B : Y.Subcomplex
  s : (A.unionProd B : SSet.{0}).S
noncomputable abbrev JBUnionProductArrowPointOf (z : JBUnionProductArrowOf) : ℝ :=
  ((SSet.S.map (SSet.Subcomplex.unionProd.pushoutObjObj z.A z.B).ι z.s).dim : ℝ)
noncomputable abbrev JBUnionProductArrowBaseOf (z : JBUnionProductArrowOf) : ℝ :=
  ((SSet.S.map (z.A.unionProd z.B).ι z.s).dim : ℝ)
noncomputable abbrev JBUnionProductArrowArrowOf (z : JBUnionProductArrowOf) : Prop :=
  (SSet.Subcomplex.unionProd.pushoutObjObj z.A z.B).ι = (z.A.unionProd z.B).ι
noncomputable abbrev JBUnionProductArrowLeftOf (z : JBUnionProductArrowOf) : Prop :=
  (SSet.Subcomplex.unionProd.pushoutObjObj z.A z.B).inl = SSet.Subcomplex.unionProd.ι₁ z.A z.B
noncomputable abbrev JBUnionProductArrowRightOf (z : JBUnionProductArrowOf) : Prop :=
  (SSet.Subcomplex.unionProd.pushoutObjObj z.A z.B).inr = SSet.Subcomplex.unionProd.ι₂ z.A z.B

end
section
open CategoryTheory SimplicialObject.Truncated SimplexCategory.Truncated
open scoped Simplicial
structure JBTruncatedCompositionOf where
  X : SSet.Truncated.{0} 2
  Y : SSet.Truncated.{0} 2
  f : X ⟶ Y
  x : X _⦋0⦌₂
  s : X _⦋1⦌₂
  r : X _⦋1⦌₂ → ℝ
noncomputable abbrev JBTruncatedCompositionPointOf (z : JBTruncatedCompositionOf) : ℝ :=
  z.r (SSet.Truncated.Edge.mk' (X := z.X) z.s).edge
noncomputable abbrev JBTruncatedCompositionBaseOf (z : JBTruncatedCompositionOf) : ℝ :=
  z.r z.s
noncomputable abbrev JBTruncatedCompositionIdentityOf (z : JBTruncatedCompositionOf) : Prop :=
  z.X.map (δ₂ 1).op (SSet.Truncated.Edge.CompStruct.idComp (SSet.Truncated.Edge.mk' (X := z.X) z.s)).simplex = z.s
noncomputable abbrev JBTruncatedCompositionUnitOf (z : JBTruncatedCompositionOf) : Prop :=
  z.X.map (δ₂ 1).op (SSet.Truncated.Edge.CompStruct.idCompId (X := z.X) z.x).simplex = (SSet.Truncated.Edge.id (X := z.X) z.x).edge
noncomputable abbrev JBTruncatedCompositionMapOf (z : JBTruncatedCompositionOf) : Prop :=
  ((SSet.Truncated.Edge.CompStruct.idComp (SSet.Truncated.Edge.mk' (X := z.X) z.s)).map z.f).simplex = z.f.app _ (SSet.Truncated.Edge.CompStruct.idComp (SSet.Truncated.Edge.mk' (X := z.X) z.s)).simplex

end
section
open CategoryTheory SimplicialObject.Truncated SimplexCategory.Truncated
open scoped Simplicial
structure JBTruncatedUnitObjectOf where
  X : SSet.Truncated.{0} 2
  [v : Unique (X _⦋0⦌₂)]
  [e : Subsingleton (X _⦋1⦌₂)]
  x : X _⦋0⦌₂
  f : X _⦋0⦌₂ → ℝ
noncomputable abbrev JBTruncatedUnitObjectPointOf (z : JBTruncatedUnitObjectOf) : ℝ :=
  let _ := z.v
  let _ := z.e
  z.f default
noncomputable abbrev JBTruncatedUnitObjectBaseOf (z : JBTruncatedUnitObjectOf) : ℝ :=
  z.f z.x
noncomputable abbrev JBTruncatedUnitObjectInitialOf (z : JBTruncatedUnitObjectOf) : Prop :=
  let _ := z.v
  let _ := z.e
  (SSet.Truncated.HomotopyCategory.isoTerminal z.X).hom ≫ (SSet.Truncated.HomotopyCategory.isoTerminal z.X).inv = 𝟙 _
noncomputable abbrev JBTruncatedUnitObjectFinalOf (z : JBTruncatedUnitObjectOf) : Prop :=
  let _ := z.v
  let _ := z.e
  (SSet.Truncated.HomotopyCategory.isoTerminal z.X).inv ≫ (SSet.Truncated.HomotopyCategory.isoTerminal z.X).hom = 𝟙 _
noncomputable abbrev JBTruncatedUnitObjectArrowOf (z : JBTruncatedUnitObjectOf) : Prop :=
  let _ := z.v
  let _ := z.e
  (SSet.Truncated.HomotopyCategory.isoTerminal z.X).inv = (SSet.Truncated.HomotopyCategory.isTerminal z.X).from Cat.chosenTerminal

end
section
open CategoryTheory SimplicialObject.Truncated SimplexCategory.Truncated
open scoped Simplicial
structure JBTruncatedAssociatorOf where
  X : SSet.Truncated.{0} 2
  Y : SSet.Truncated.{0} 2
  Z : SSet.Truncated.{0} 2
  x : X _⦋0⦌₂
  y : Y _⦋0⦌₂
  z : Z _⦋0⦌₂
  f : X _⦋0⦌₂ × Y _⦋0⦌₂ × Z _⦋0⦌₂ → ℝ
noncomputable abbrev JBTruncatedAssociatorPointOf (z : JBTruncatedAssociatorOf) : ℝ :=
  z.f ((Equiv.prodAssoc _ _ _) ((z.x, z.y), z.z))
noncomputable abbrev JBTruncatedAssociatorBaseOf (z : JBTruncatedAssociatorOf) : ℝ :=
  z.f (z.x, z.y, z.z)
noncomputable abbrev JBTruncatedAssociatorInitialOf (z : JBTruncatedAssociatorOf) : Prop :=
  (SSet.Truncated.HomotopyCategory.BinaryProduct.associativityIso z.X z.Y z.Z).hom ≫ (SSet.Truncated.HomotopyCategory.BinaryProduct.associativityIso z.X z.Y z.Z).inv = 𝟙 _
noncomputable abbrev JBTruncatedAssociatorFinalOf (z : JBTruncatedAssociatorOf) : Prop :=
  (SSet.Truncated.HomotopyCategory.BinaryProduct.associativityIso z.X z.Y z.Z).inv ≫ (SSet.Truncated.HomotopyCategory.BinaryProduct.associativityIso z.X z.Y z.Z).hom = 𝟙 _
noncomputable abbrev JBTruncatedAssociatorOtherOf (z : JBTruncatedAssociatorOf) : Prop :=
  (SSet.Truncated.HomotopyCategory.BinaryProduct.associativity'Iso z.X z.Y z.Z).hom ≫ (SSet.Truncated.HomotopyCategory.BinaryProduct.associativity'Iso z.X z.Y z.Z).inv = 𝟙 _

end
section
open CategoryTheory CategoryTheory.Limits
structure JBSimplicialChainTransportOf where
  X : SSet.{0}
  Y : SSet.{0}
  f : X ⟶ Y
  g : X ⟶ Y
  h : SSet.Homotopy f g
  s : X.S
  R : AddCommGrpCat.{0}
noncomputable abbrev JBSimplicialChainTransportPointOf (z : JBSimplicialChainTransportOf) : ℝ :=
  ((SSet.S.map ((SSet.RelativeMorphism.botEquiv (X := z.X) (Y := z.Y)).symm z.f).map z.s).dim : ℝ)
noncomputable abbrev JBSimplicialChainTransportBaseOf (z : JBSimplicialChainTransportOf) : ℝ :=
  ((SSet.S.map z.f z.s).dim : ℝ)
noncomputable abbrev JBSimplicialChainTransportMapOf (z : JBSimplicialChainTransportOf) : Prop :=
  (SSet.RelativeMorphism.botEquiv (X := z.X) (Y := z.Y)) ((SSet.RelativeMorphism.botEquiv (X := z.X) (Y := z.Y)).symm z.f) = z.f
noncomputable abbrev JBSimplicialChainTransportHomotopyOf (z : JBSimplicialChainTransportOf) : Prop :=
  z.h.chainComplexMap z.R = z.h.toSimplicialObjectHomotopy.sSetChainComplexMap z.R
noncomputable abbrev JBSimplicialChainTransportComponentsOf (z : JBSimplicialChainTransportOf) : Prop :=
  (z.h.chainComplexMap z.R).hom 0 1 = (z.h.toSimplicialObjectHomotopy.sSetChainComplexMap z.R).hom 0 1

end
section
open CategoryTheory CategoryTheory.Limits
structure JBSingularAugmentationOf where
  X : TopCat.{0}
  R : AddCommGrpCat.{0}
  x : ((AlgebraicTopology.singularHomologyFunctor AddCommGrpCat 0).obj R).obj X
  f : R → ℝ
noncomputable abbrev JBSingularAugmentationPointOf (z : JBSingularAugmentationOf) : ℝ :=
  z.f (((z.X.singularHomology₀Iso z.R).hom ≫ (CategoryTheory.Limits.Sigma.desc (fun _ : ZerothHomotopy z.X => 𝟙 z.R))) z.x)
noncomputable abbrev JBSingularAugmentationBaseOf (z : JBSingularAugmentationOf) : ℝ :=
  z.f ((z.X.singularHomology₀ε z.R) z.x)
noncomputable abbrev JBSingularAugmentationSumOf (z : JBSingularAugmentationOf) : Prop :=
  (z.X.singularHomology₀Iso z.R).hom ≫ (CategoryTheory.Limits.Sigma.desc (fun _ : ZerothHomotopy z.X => 𝟙 z.R)) = (z.X.singularHomology₀ε z.R)
noncomputable abbrev JBSingularAugmentationInverseOf (z : JBSingularAugmentationOf) : Prop :=
  (z.X.singularHomology₀Iso z.R).inv ((z.X.singularHomology₀Iso z.R).hom z.x) = z.x
noncomputable abbrev JBSingularAugmentationRecoverOf (z : JBSingularAugmentationOf) : Prop :=
  (z.X.singularHomology₀Iso z.R).inv ≫ (z.X.singularHomology₀Iso z.R).hom = 𝟙 _

end
section
open CategoryTheory CategoryTheory.Limits
structure JBSimplicialComponentMapOf where
  X : SSet.{0}
  R : AddCommGrpCat.{0}
  x : (X.chainComplex R).X 0
  f : (∐ (fun _ : X.π₀ => R) : AddCommGrpCat.{0}) → ℝ
noncomputable abbrev JBSimplicialComponentMapPointOf (z : JBSimplicialComponentMapOf) : ℝ :=
  z.f ((SSet.π₀.fromChainComplexXZero z.X z.R) z.x)
noncomputable abbrev JBSimplicialComponentMapBaseOf (z : JBSimplicialComponentMapOf) : ℝ :=
  z.f ((z.X.homologyData₀ z.R).left.π z.x)
noncomputable abbrev JBSimplicialComponentMapProjectionOf (z : JBSimplicialComponentMapOf) : Prop :=
  (z.X.homologyData₀ z.R).left.π = (SSet.π₀.fromChainComplexXZero z.X z.R)
noncomputable abbrev JBSimplicialComponentMapIdentityOf (z : JBSimplicialComponentMapOf) : Prop :=
  (z.X.homology₀Iso z.R).hom ≫ (z.X.homology₀Iso z.R).inv = 𝟙 _
noncomputable abbrev JBSimplicialComponentMapInverseOf (z : JBSimplicialComponentMapOf) : Prop :=
  (z.X.homology₀Iso z.R).inv ≫ (z.X.homology₀Iso z.R).hom = 𝟙 _

end
section
open CategoryTheory
structure JBSingularChainComparisonOf (E : Type) [TopologicalSpace E] where
  X : TopCat.{0}
  f : X ⟶ TopCat.of E
  g : X ⟶ TopCat.of E
  h : TopCat.Homotopy f g
  x : X
  R : AddCommGrpCat.{0}
variable {E : Type} [TopologicalSpace E]
noncomputable abbrev JBSingularChainComparisonPointOf (z : JBSingularChainComparisonOf E) : E :=
  z.h (1, z.x)
noncomputable abbrev JBSingularChainComparisonBaseOf (z : JBSingularChainComparisonOf E) : E :=
  z.g z.x
noncomputable abbrev JBSingularChainComparisonTransportOf (z : JBSingularChainComparisonOf E) : Prop :=
  (z.h.singularChainComplexFunctorObjMap z.R) = (z.h.toSSet.chainComplexMap z.R)
noncomputable abbrev JBSingularChainComparisonDegreeOf (z : JBSingularChainComparisonOf E) : Prop :=
  (z.h.singularChainComplexFunctorObjMap z.R).hom 0 1 = (z.h.toSSet.chainComplexMap z.R).hom 0 1
noncomputable abbrev JBSingularChainComparisonMapsOf (z : JBSingularChainComparisonOf E) : Prop :=
  ∀ n : ℕ, HomologicalComplex.homologyMap (((AlgebraicTopology.singularChainComplexFunctor AddCommGrpCat).obj z.R).map z.f) n = HomologicalComplex.homologyMap (((AlgebraicTopology.singularChainComplexFunctor AddCommGrpCat).obj z.R).map z.g) n

end
section
open CategoryTheory CategoryTheory.Limits
structure JBDiscreteSingularHomologyOf where
  X : TopCat.{0}
  [disc : TotallyDisconnectedSpace X]
  R : AddCommGrpCat.{0}
  x : ((AlgebraicTopology.singularHomologyFunctor AddCommGrpCat 0).obj R).obj X
  f : ((AlgebraicTopology.singularHomologyFunctor AddCommGrpCat 0).obj R).obj X → ℝ
  n : ℕ
  hn : n ≠ 0
noncomputable abbrev JBDiscreteSingularHomologyPointOf (z : JBDiscreteSingularHomologyOf) : ℝ :=
  let _ := z.disc
  z.f ((AlgebraicTopology.singularHomologyFunctorZeroOfTotallyDisconnectedSpace AddCommGrpCat z.R z.X).inv ((AlgebraicTopology.singularHomologyFunctorZeroOfTotallyDisconnectedSpace AddCommGrpCat z.R z.X).hom z.x))
noncomputable abbrev JBDiscreteSingularHomologyBaseOf (z : JBDiscreteSingularHomologyOf) : ℝ :=
  z.f z.x
noncomputable abbrev JBDiscreteSingularHomologySumOf (z : JBDiscreteSingularHomologyOf) : Prop :=
  let _ := z.disc
  (AlgebraicTopology.singularHomologyFunctorZeroOfTotallyDisconnectedSpace AddCommGrpCat z.R z.X).inv ≫ (AlgebraicTopology.singularHomologyFunctorZeroOfTotallyDisconnectedSpace AddCommGrpCat z.R z.X).hom = 𝟙 _
noncomputable abbrev JBDiscreteSingularHomologyZeroOf (z : JBDiscreteSingularHomologyOf) : Prop :=
  IsZero (((AlgebraicTopology.singularHomologyFunctor AddCommGrpCat z.n).obj z.R).obj z.X)
noncomputable abbrev JBDiscreteSingularHomologyOneOf (z : JBDiscreteSingularHomologyOf) : Prop :=
  IsZero (((AlgebraicTopology.singularHomologyFunctor AddCommGrpCat 1).obj z.R).obj z.X)

end
section
open CategoryTheory CategoryTheory.Limits
open scoped Simplicial
noncomputable abbrev JBChainAdjunctionFunctorL {C D : Type*} [Category* C] [Category* D] {L : C ⥤ D} {R : D ⥤ C} (_ : L ⊣ R) := L
noncomputable abbrev JBChainAdjunctionFunctorR {C D : Type*} [Category* C] [Category* D] {L : C ⥤ D} {R : D ⥤ C} (_ : L ⊣ R) := R
structure JBChainAdjunctionsOf where
  n : ℕ
  R : AddCommGrpCat.{0}
  x : R
  r : ((JBChainAdjunctionFunctorR (SSet.chainComplexFunctorAdjunction.{0} AddCommGrpCat.{0} n)).obj ((JBChainAdjunctionFunctorL (SSet.chainComplexFunctorAdjunction.{0} AddCommGrpCat.{0} n)).obj R)) → ℝ
noncomputable abbrev JBChainAdjunctionsPointOf (z : JBChainAdjunctionsOf) : ℝ :=
  z.r ((SSet.chainComplexFunctorAdjunction.{0} AddCommGrpCat.{0} z.n).unit.app z.R z.x)
noncomputable abbrev JBChainAdjunctionsBaseOf (z : JBChainAdjunctionsOf) : ℝ :=
  z.r (CategoryTheory.Limits.Sigma.ι (fun _ : SSet.stdSimplex.{0}.obj ⦋z.n⦌ _⦋z.n⦌ ↦ z.R) (SSet.stdSimplex.objEquiv (n := ⦋z.n⦌).symm (𝟙 ⦋z.n⦌)) z.x)
noncomputable abbrev JBChainAdjunctionsTriangleOf (z : JBChainAdjunctionsOf) : Prop :=
  (JBChainAdjunctionFunctorL (SSet.chainComplexFunctorAdjunction.{0} AddCommGrpCat.{0} z.n)).map ((SSet.chainComplexFunctorAdjunction.{0} AddCommGrpCat.{0} z.n).unit.app z.R) ≫ (SSet.chainComplexFunctorAdjunction.{0} AddCommGrpCat.{0} z.n).counit.app ((JBChainAdjunctionFunctorL (SSet.chainComplexFunctorAdjunction.{0} AddCommGrpCat.{0} z.n)).obj z.R) = 𝟙 _
noncomputable abbrev JBChainAdjunctionsSingularOf (z : JBChainAdjunctionsOf) : Prop :=
  (JBChainAdjunctionFunctorL (AlgebraicTopology.singularChainComplexFunctorAdjunction.{0} AddCommGrpCat.{0} z.n)).map ((AlgebraicTopology.singularChainComplexFunctorAdjunction.{0} AddCommGrpCat.{0} z.n).unit.app z.R) ≫ (AlgebraicTopology.singularChainComplexFunctorAdjunction.{0} AddCommGrpCat.{0} z.n).counit.app ((JBChainAdjunctionFunctorL (AlgebraicTopology.singularChainComplexFunctorAdjunction.{0} AddCommGrpCat.{0} z.n)).obj z.R) = 𝟙 _
noncomputable abbrev JBChainAdjunctionsOtherOf (z : JBChainAdjunctionsOf) : Prop :=
  (AlgebraicTopology.singularChainComplexFunctorAdjunction.{0} AddCommGrpCat.{0} z.n).unit.app ((JBChainAdjunctionFunctorR (AlgebraicTopology.singularChainComplexFunctorAdjunction.{0} AddCommGrpCat.{0} z.n)).obj ((JBChainAdjunctionFunctorL (AlgebraicTopology.singularChainComplexFunctorAdjunction.{0} AddCommGrpCat.{0} z.n)).obj z.R)) ≫ (JBChainAdjunctionFunctorR (AlgebraicTopology.singularChainComplexFunctorAdjunction.{0} AddCommGrpCat.{0} z.n)).map ((AlgebraicTopology.singularChainComplexFunctorAdjunction.{0} AddCommGrpCat.{0} z.n).counit.app ((JBChainAdjunctionFunctorL (AlgebraicTopology.singularChainComplexFunctorAdjunction.{0} AddCommGrpCat.{0} z.n)).obj z.R)) = 𝟙 _

end
section
structure JBBaseChangeLoopOf (E : Type) [TopologicalSpace E] where
  [pc : PathConnectedSpace E]
  x : E
  y : E
  p : FundamentalGroup E x
  q : FundamentalGroup E x
  f : FundamentalGroup E y → ℝ
variable {E : Type} [TopologicalSpace E]
noncomputable abbrev JBBaseChangeLoopPointOf (z : JBBaseChangeLoopOf E) : ℝ :=
  let _ := z.pc
  z.f ((FundamentalGroup.fundamentalGroupMulEquivOfPathConnected z.x z.y) (z.p * z.q))
noncomputable abbrev JBBaseChangeLoopBaseOf (z : JBBaseChangeLoopOf E) : ℝ :=
  let _ := z.pc
  z.f ((FundamentalGroup.fundamentalGroupMulEquivOfPathConnected z.x z.y) z.p * (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected z.x z.y) z.q)
noncomputable abbrev JBBaseChangeLoopUnitOf (z : JBBaseChangeLoopOf E) : Prop :=
  let _ := z.pc
  (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected z.x z.y) 1 = 1
noncomputable abbrev JBBaseChangeLoopBackOf (z : JBBaseChangeLoopOf E) : Prop :=
  let _ := z.pc
  (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected z.x z.y).symm ((FundamentalGroup.fundamentalGroupMulEquivOfPathConnected z.x z.y) z.p) = z.p
noncomputable abbrev JBBaseChangeLoopInverseOf (z : JBBaseChangeLoopOf E) : Prop :=
  let _ := z.pc
  (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected z.x z.y) z.p⁻¹ = ((FundamentalGroup.fundamentalGroupMulEquivOfPathConnected z.x z.y) z.p)⁻¹

end
section
open CategoryTheory
structure JBPointGroupoidOf where
  x : FundamentalGroupoid PUnit.{1}
  f : FundamentalGroupoid PUnit.{1} → ℝ
noncomputable abbrev JBPointGroupoidPointOf (z : JBPointGroupoidOf) : ℝ :=
  z.f (FundamentalGroupoid.punitEquivDiscretePUnit.{0,0}.inverse.obj (FundamentalGroupoid.punitEquivDiscretePUnit.{0,0}.functor.obj z.x))
noncomputable abbrev JBPointGroupoidBaseOf (z : JBPointGroupoidOf) : ℝ :=
  z.f z.x
noncomputable abbrev JBPointGroupoidReturnOf (z : JBPointGroupoidOf) : Prop :=
  FundamentalGroupoid.punitEquivDiscretePUnit.{0,0}.inverse.obj (FundamentalGroupoid.punitEquivDiscretePUnit.{0,0}.functor.obj z.x) = z.x
noncomputable abbrev JBPointGroupoidIdentityOf (z : JBPointGroupoidOf) : Prop :=
  (FundamentalGroupoid.punitEquivDiscretePUnit.{0,0}.unitIso.app z.x).hom ≫ (FundamentalGroupoid.punitEquivDiscretePUnit.{0,0}.unitIso.app z.x).inv = 𝟙 _
noncomputable abbrev JBPointGroupoidMapOf (z : JBPointGroupoidOf) : Prop :=
  FundamentalGroupoid.punitEquivDiscretePUnit.{0,0}.functor.map (𝟙 z.x) = 𝟙 _

end
section
open CategoryTheory CategoryTheory.Limits
structure JBSimplicialHomologyDegreeMapOf where
  X : SSet.{0}
  Y : SSet.{0}
  Z : SSet.{0}
  f : X ⟶ Y
  g : Y ⟶ Z
  R : AddCommGrpCat.{0}
  n : ℕ
  x : X.homology (C := AddCommGrpCat.{0}) R n
  v : Y.homology (C := AddCommGrpCat.{0}) R n → ℝ
noncomputable abbrev JBSimplicialHomologyDegreeMapPointOf (z : JBSimplicialHomologyDegreeMapOf) : ℝ :=
  z.v ((SSet.homologyFunctor.{0} z.R z.n).map z.f z.x)
noncomputable abbrev JBSimplicialHomologyDegreeMapBaseOf (z : JBSimplicialHomologyDegreeMapOf) : ℝ :=
  z.v ((SSet.homologyMap z.f z.R z.n) z.x)
noncomputable abbrev JBSimplicialHomologyDegreeMapMapOf (z : JBSimplicialHomologyDegreeMapOf) : Prop :=
  (SSet.homologyFunctor.{0} z.R z.n).map z.f = (SSet.homologyMap z.f z.R z.n)
noncomputable abbrev JBSimplicialHomologyDegreeMapIdentityOf (z : JBSimplicialHomologyDegreeMapOf) : Prop :=
  (SSet.homologyFunctor.{0} z.R z.n).map (𝟙 z.X) = 𝟙 _
noncomputable abbrev JBSimplicialHomologyDegreeMapCompositionOf (z : JBSimplicialHomologyDegreeMapOf) : Prop :=
  (SSet.homologyFunctor.{0} z.R z.n).map (z.f ≫ z.g) = (SSet.homologyFunctor.{0} z.R z.n).map z.f ≫ (SSet.homologyFunctor.{0} z.R z.n).map z.g

end
section
open CategoryTheory CategoryTheory.Limits
structure JBSimplicialCoefficientIdentityOf where
  X : SSet.{0}
  R : AddCommGrpCat.{0}
  Y : SimplicialObject AddCommGrpCat.{0}
  n : ℕ
  x : (X.chainComplex R).X n
  v : (X.chainComplex R).X n → ℝ
noncomputable abbrev JBSimplicialCoefficientIdentityPointOf (z : JBSimplicialCoefficientIdentityOf) : ℝ :=
  z.v ((((SSet.chainComplexFunctorObjCompMapIso (𝟭 AddCommGrpCat.{0}) z.R).app z.X).inv ≫ ((SSet.chainComplexFunctorObjCompMapIso (𝟭 AddCommGrpCat.{0}) z.R).app z.X).hom).f z.n z.x)
noncomputable abbrev JBSimplicialCoefficientIdentityBaseOf (z : JBSimplicialCoefficientIdentityOf) : ℝ :=
  z.v z.x
noncomputable abbrev JBSimplicialCoefficientIdentityMapOf (z : JBSimplicialCoefficientIdentityOf) : Prop :=
  ((SSet.chainComplexFunctorObjCompMapIso (𝟭 AddCommGrpCat.{0}) z.R).app z.X).hom ≫ ((SSet.chainComplexFunctorObjCompMapIso (𝟭 AddCommGrpCat.{0}) z.R).app z.X).inv = 𝟙 _
noncomputable abbrev JBSimplicialCoefficientIdentityIdentityOf (z : JBSimplicialCoefficientIdentityOf) : Prop :=
  ((AlgebraicTopology.alternatingFaceMapComplexCompMapHomologicalComplexIso (𝟭 AddCommGrpCat.{0})).app z.Y).hom ≫ ((AlgebraicTopology.alternatingFaceMapComplexCompMapHomologicalComplexIso (𝟭 AddCommGrpCat.{0})).app z.Y).inv = 𝟙 _
noncomputable abbrev JBSimplicialCoefficientIdentityInverseOf (z : JBSimplicialCoefficientIdentityOf) : Prop :=
  ((AlgebraicTopology.alternatingFaceMapComplexCompMapHomologicalComplexIso (𝟭 AddCommGrpCat.{0})).app z.Y).inv ≫ ((AlgebraicTopology.alternatingFaceMapComplexCompMapHomologicalComplexIso (𝟭 AddCommGrpCat.{0})).app z.Y).hom = 𝟙 _

end
section
open CategoryTheory CategoryTheory.Limits
structure JBTransportAttachedCellsOf where
  A : ℕ → TopCat.{0}
  B : ℕ → TopCat.{0}
  g : ∀ i, A i ⟶ B i
  X : TopCat.{0}
  Y : TopCat.{0}
  f : X ⟶ Y
  c : HomotopicalAlgebra.AttachCells.{0} g f
  e : Equiv.Perm c.ι
  j : c.ι
  a : ℕ → ℕ
  h : ∀ i, Arrow.mk (g i) ≅ Arrow.mk (g (a i))
  U : TopCat.{0}
  V : TopCat.{0}
  t : U ⟶ V
  b : Arrow.mk f ≅ Arrow.mk t
noncomputable abbrev JBTransportAttachedCellsPointOf (z : JBTransportAttachedCellsOf) : ℝ :=
  ((z.c.reindex z.e).π z.j : ℝ)
noncomputable abbrev JBTransportAttachedCellsBaseOf (z : JBTransportAttachedCellsOf) : ℝ :=
  (z.c.π (z.e z.j) : ℝ)
noncomputable abbrev JBTransportAttachedCellsMapOf (z : JBTransportAttachedCellsOf) : Prop :=
  (z.c.reindexCellTypes z.g z.a z.h).π z.j = z.a (z.c.π z.j)
noncomputable abbrev JBTransportAttachedCellsIdentityOf (z : JBTransportAttachedCellsOf) : Prop :=
  (z.c.ofArrowIso z.b).π z.j = z.c.π z.j
noncomputable abbrev JBTransportAttachedCellsPostOf (z : JBTransportAttachedCellsOf) : Prop :=
  (z.c.ofArrowIso z.b).g₂ = z.c.g₂ ≫ Arrow.rightFunc.map z.b.hom

end
section
open CategoryTheory CategoryTheory.Limits
structure JBCellTowerComparisonOf where
  A : ℕ → TopCat.{0}
  B : ℕ → TopCat.{0}
  g : ∀ i, A i ⟶ B i
  X : TopCat.{0}
  Y : TopCat.{0}
  f : X ⟶ Y
  c : HomotopicalAlgebra.RelativeCellComplex.{0} (fun (_ : ℕ) ↦ g) f
  I : MorphismProperty TopCat.{0}
  h : ∀ s : c.Cells, I (g s.i)
  n : ℕ
  v : TopCat.{0} → ℝ
noncomputable abbrev JBCellTowerComparisonPointOf (z : JBCellTowerComparisonOf) : ℝ :=
  z.v ((HomotopicalAlgebra.RelativeCellComplex.transfiniteCompositionOfShape z.g z.c).F.obj z.n)
noncomputable abbrev JBCellTowerComparisonBaseOf (z : JBCellTowerComparisonOf) : ℝ :=
  z.v (z.c.F.obj z.n)
noncomputable abbrev JBCellTowerComparisonMapOf (z : JBCellTowerComparisonOf) : Prop :=
  (HomotopicalAlgebra.RelativeCellComplex.transfiniteCompositionOfShape z.g z.c).F = z.c.F
noncomputable abbrev JBCellTowerComparisonIdentityOf (z : JBCellTowerComparisonOf) : Prop :=
  (HomotopicalAlgebra.RelativeCellComplex.transfiniteCompositionOfShape' z.c z.h).F = z.c.F
noncomputable abbrev JBCellTowerComparisonPostOf (z : JBCellTowerComparisonOf) : Prop :=
  (HomotopicalAlgebra.RelativeCellComplex.transfiniteCompositionOfShape' z.c z.h).F.map (homOfLE (Order.le_succ z.n)) = (HomotopicalAlgebra.RelativeCellComplex.transfiniteCompositionOfShape z.g z.c).F.map (homOfLE (Order.le_succ z.n))

end
section
open CategoryTheory
structure JBQuiverDegeneracyOf where
  n : ℕ
  i : Fin (n + 1)
  v : (SimplexCategoryGenRel.mk n ⟶ SimplexCategoryGenRel.mk n) → ℝ
noncomputable abbrev JBQuiverDegeneracyPointOf (z : JBQuiverDegeneracyOf) : ℝ :=
  z.v (((CategoryTheory.Quotient.functor FreeSimplexQuiver.homRel).map ((CategoryTheory.Paths.of FreeSimplexQuiver).map (FreeSimplexQuiver.δ z.i.castSucc))) ≫ ((CategoryTheory.Quotient.functor FreeSimplexQuiver.homRel).map ((CategoryTheory.Paths.of FreeSimplexQuiver).map (FreeSimplexQuiver.σ z.i))))
noncomputable abbrev JBQuiverDegeneracyBaseOf (z : JBQuiverDegeneracyOf) : ℝ :=
  z.v (𝟙 _)
noncomputable abbrev JBQuiverDegeneracyMapOf (z : JBQuiverDegeneracyOf) : Prop :=
  ((CategoryTheory.Quotient.functor FreeSimplexQuiver.homRel).map ((CategoryTheory.Paths.of FreeSimplexQuiver).map (FreeSimplexQuiver.δ z.i.succ))) ≫ ((CategoryTheory.Quotient.functor FreeSimplexQuiver.homRel).map ((CategoryTheory.Paths.of FreeSimplexQuiver).map (FreeSimplexQuiver.σ z.i))) = 𝟙 _
noncomputable abbrev JBQuiverDegeneracyFaceOf (z : JBQuiverDegeneracyOf) : Prop :=
  ((CategoryTheory.Quotient.functor FreeSimplexQuiver.homRel).map ((CategoryTheory.Paths.of FreeSimplexQuiver).map (FreeSimplexQuiver.δ z.i.castSucc))) = SimplexCategoryGenRel.δ z.i.castSucc
noncomputable abbrev JBQuiverDegeneracyDegeneracyOf (z : JBQuiverDegeneracyOf) : Prop :=
  ((CategoryTheory.Quotient.functor FreeSimplexQuiver.homRel).map ((CategoryTheory.Paths.of FreeSimplexQuiver).map (FreeSimplexQuiver.σ z.i))) = SimplexCategoryGenRel.σ z.i

end
section
open CategoryTheory
structure JBCosimplicialOppositeOf where
  X : SimplexCategory
  Y : SimplexCategory
  Z : SimplexCategory
  f : X ⟶ Y
  g : Y ⟶ Z
noncomputable abbrev JBCosimplicialOppositePointOf (z : JBCosimplicialOppositeOf) : ℝ :=
  ((SimplexCategory.II.obj z.X).unop.len : ℝ)
noncomputable abbrev JBCosimplicialOppositeBaseOf (z : JBCosimplicialOppositeOf) : ℝ :=
  ((z.X.len + 1 : ℕ) : ℝ)
noncomputable abbrev JBCosimplicialOppositeMapOf (z : JBCosimplicialOppositeOf) : Prop :=
  (SimplexCategory.II.obj z.Y).unop = SimplexCategory.mk (z.Y.len + 1)
noncomputable abbrev JBCosimplicialOppositeIdentityOf (z : JBCosimplicialOppositeOf) : Prop :=
  SimplexCategory.II.map (𝟙 z.X) = 𝟙 _
noncomputable abbrev JBCosimplicialOppositePostOf (z : JBCosimplicialOppositeOf) : Prop :=
  SimplexCategory.II.map (z.f ≫ z.g) = SimplexCategory.II.map z.f ≫ SimplexCategory.II.map z.g

end
section
open CategoryTheory
structure JBTruncatedCollapseOf where
  n : ℕ
  i : Fin (n + 1)
  m : ℕ
  h : n + 1 ≤ m
  j : Fin (n + 2)
noncomputable abbrev JBTruncatedCollapsePointOf (z : JBTruncatedCollapseOf) : ℝ :=
  (((SimplexCategory.Truncated.σ z.m z.i z.h (Nat.le_of_succ_le z.h)).hom.toOrderHom z.j).val : ℝ)
noncomputable abbrev JBTruncatedCollapseBaseOf (z : JBTruncatedCollapseOf) : ℝ :=
  (((SimplexCategory.σ z.i).toOrderHom z.j).val : ℝ)
noncomputable abbrev JBTruncatedCollapseMapOf (z : JBTruncatedCollapseOf) : Prop :=
  (SimplexCategory.Truncated.inclusion z.m).map (SimplexCategory.Truncated.σ z.m z.i z.h (Nat.le_of_succ_le z.h)) = SimplexCategory.σ z.i
noncomputable abbrev JBTruncatedCollapseIdentityOf (z : JBTruncatedCollapseOf) : Prop :=
  (SimplexCategory.Truncated.inclusion.fullyFaithful z.m).preimage ((SimplexCategory.Truncated.inclusion z.m).op.map (SimplexCategory.Truncated.σ z.m z.i z.h (Nat.le_of_succ_le z.h)).op) = (SimplexCategory.Truncated.σ z.m z.i z.h (Nat.le_of_succ_le z.h)).op
noncomputable abbrev JBTruncatedCollapsePostOf (z : JBTruncatedCollapseOf) : Prop :=
  (SimplexCategory.Truncated.inclusion z.m).op.map ((SimplexCategory.Truncated.inclusion.fullyFaithful z.m).preimage ((SimplexCategory.Truncated.inclusion z.m).op.map (SimplexCategory.Truncated.σ z.m z.i z.h (Nat.le_of_succ_le z.h)).op)) = (SimplexCategory.Truncated.inclusion z.m).op.map (SimplexCategory.Truncated.σ z.m z.i z.h (Nat.le_of_succ_le z.h)).op

end
section
open CategoryTheory
structure JBTensorOrdinalPairOf where
  X : SimplexCategory
  Y : SimplexCategory
  f : X ⟶ X
  g : Y ⟶ Y
  i : Fin ((AugmentedSimplexCategory.tensorObjOf X Y).len + 1)
noncomputable abbrev JBTensorOrdinalPairPointOf (z : JBTensorOrdinalPairOf) : ℝ :=
  (((AugmentedSimplexCategory.tensorHomOf (𝟙 z.X) (𝟙 z.Y)).toOrderHom z.i).val : ℝ)
noncomputable abbrev JBTensorOrdinalPairBaseOf (z : JBTensorOrdinalPairOf) : ℝ :=
  (z.i.val : ℝ)
noncomputable abbrev JBTensorOrdinalPairMapOf (z : JBTensorOrdinalPairOf) : Prop :=
  (AugmentedSimplexCategory.tensorHomOf (𝟙 z.X) (𝟙 z.Y)) = 𝟙 _
noncomputable abbrev JBTensorOrdinalPairIdentityOf (z : JBTensorOrdinalPairOf) : Prop :=
  (AugmentedSimplexCategory.tensorHomOf z.f z.g) ≫ (AugmentedSimplexCategory.tensorHomOf z.f z.g) = AugmentedSimplexCategory.tensorHomOf (z.f ≫ z.f) (z.g ≫ z.g)
noncomputable abbrev JBTensorOrdinalPairPostOf (z : JBTensorOrdinalPairOf) : Prop :=
  (AugmentedSimplexCategory.tensorObjOf z.X z.Y).len = z.X.len + z.Y.len + 1

end
section PrecoverageFamilyRecoveryValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPrCoFaReVQData (C : Type) [Leanify.Types.SmallCategory C] where
  K : Precoverage C
abbrev JFPrCoFaReVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFPrCoFaReVQData C
open Classical in
noncomputable abbrev JFPrCoFaReVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPrCoFaReVQInputOf C) : Prop := let u := Precoverage.equivPreZeroHypercoverFamily C; u.symm (u S.K) = S.K
end PrecoverageFamilyRecoveryValues
section SheafImageMonoRecoveryValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFShImMoReVQData (C : Type) [Leanify.Types.SmallCategory C] where
  J : GrothendieckTopology C
  P : Sheaf J (Type 0)
  Q : Sheaf J (Type 0)
  f : P ⟶ Q
abbrev JFShImMoReVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFShImMoReVQData C
open Classical in
noncomputable abbrev JFShImMoReVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFShImMoReVQInputOf C) : Prop := (imageFactorization S.f).F = imageMonoFactorization S.f
end SheafImageMonoRecoveryValues
section PresheafHomSectionComponentValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPrHoSeCoVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  F : Cᵒᵖ ⥤ D
  G : Cᵒᵖ ⥤ D
  x : (presheafHom F G).sections
  X : C
abbrev JFPrHoSeCoVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFPrHoSeCoVQData C
open Classical in
noncomputable abbrev JFPrHoSeCoVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPrHoSeCoVQInputOf C) : Prop := letI := S.d; (presheafHomSectionsEquiv S.F S.G S.x).app (op S.X) = (S.x.val (op S.X)).app (op (Over.mk (𝟙 S.X)))
end PresheafHomSectionComponentValues
section SheafHomComparisonComponentValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFShHoCoCoVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  J : GrothendieckTopology C
  F : Sheaf J D
  G : Sheaf J D
  X : C
  x : (sheafHom' F G).obj (op X)
abbrev JFShHoCoCoVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFShHoCoCoVQData C
open Classical in
noncomputable abbrev JFShHoCoCoVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFShHoCoCoVQInputOf C) : Prop := letI := S.d; (sheafHom'Iso S.F S.G).hom.app (op S.X) S.x = S.x.1
end SheafHomComparisonComponentValues
section PresheafHomDescentComponentValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPrHoDeCoVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  F : Cᵒᵖ ⥤ D
  G : Cᵒᵖ ⥤ D
  X : C
  V : Sieve X
  h : ∀ ⦃W : C⦄ (f : W ⟶ X), IsLimit (G.mapCone (V.pullback f).arrows.cocone.op)
  x : Presieve.FamilyOfElements (presheafHom F G) V.arrows
  a : x.Compatible
  Y : C
  Z : C
  g : Y ⟶ X
  p : Z ⟶ Y
  b : V (p ≫ g)
abbrev JFPrHoDeCoVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFPrHoDeCoVQData C
open Classical in
noncomputable abbrev JFPrHoDeCoVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPrHoDeCoVQInputOf C) : Prop := letI := S.d; PresheafHom.IsSheafFor.app S.h S.x S.a S.g ≫ S.G.map S.p.op = S.F.map S.p.op ≫ (S.x (S.p ≫ S.g) S.b).app (op (Over.mk (𝟙 S.Z)))
end PresheafHomDescentComponentValues
section CoverMultiequalizerProjectionValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCoMuPrVaQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  J : GrothendieckTopology C
  P : Cᵒᵖ ⥤ D
  X : C
  V : J.Cover X
  i : V.Arrow
  [h : HasMultiequalizer (V.index P)]
abbrev JFCoMuPrVaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCoMuPrVaQData C
open Classical in
noncomputable abbrev JFCoMuPrVaQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCoMuPrVaQInputOf C) : Prop := letI := S.d; letI := S.h; S.V.toMultiequalizer S.P ≫ Multiequalizer.ι (S.V.index S.P) S.i = S.P.map S.i.f.op
end CoverMultiequalizerProjectionValues
section PlusDiagramTransformationValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPlDiTrVaQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  J : GrothendieckTopology C
  [h : ∀ (P : Cᵒᵖ ⥤ D) (X : C) (S : J.Cover X), HasMultiequalizer (S.index P)]
  P : Cᵒᵖ ⥤ D
  Q : Cᵒᵖ ⥤ D
  R : Cᵒᵖ ⥤ D
  a : P ⟶ Q
  b : Q ⟶ R
  X : C
abbrev JFPlDiTrVaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFPlDiTrVaQData C
open Classical in
noncomputable abbrev JFPlDiTrVaQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPlDiTrVaQInputOf C) : Prop := letI := S.d; letI := S.h; S.J.diagramNatTrans (S.a ≫ S.b) S.X = S.J.diagramNatTrans S.a S.X ≫ S.J.diagramNatTrans S.b S.X
end PlusDiagramTransformationValues
section PlusDiagramPullbackValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPlDiPuVaQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  J : GrothendieckTopology C
  [h : ∀ (P : Cᵒᵖ ⥤ D) (X : C) (S : J.Cover X), HasMultiequalizer (S.index P)]
  P : Cᵒᵖ ⥤ D
  X : C
  Y : C
  f : Y ⟶ X
  V : J.Cover X
  i : (V.pullback f).Arrow
abbrev JFPlDiPuVaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFPlDiPuVaQData C
open Classical in
noncomputable abbrev JFPlDiPuVaQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPlDiPuVaQInputOf C) : Prop := letI := S.d; letI := S.h; (S.J.diagramPullback S.P S.f).app (op S.V) ≫ Multiequalizer.ι ((S.V.pullback S.f).index S.P) S.i = Multiequalizer.ι (S.V.index S.P) S.i.base
end PlusDiagramPullbackValues
section ConstantSheafInverseComparisonValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCoShInCpVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  E : Type
  [e : Leanify.Types.SmallCategory E]
  J : GrothendieckTopology C
  K : GrothendieckTopology D
  G : C ⥤ D
  [a : HasWeakSheafify J E]
  [b : HasWeakSheafify K E]
  [l : ∀ X : Dᵒᵖ, HasLimitsOfShape (StructuredArrow X G.op) E]
  [q : G.IsDenseSubsite J K]
  T : C
  u : IsTerminal T
  v : IsTerminal (G.obj T)
abbrev JFCoShInCpVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCoShInCpVQData C
open Classical in
noncomputable abbrev JFCoShInCpVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCoShInCpVQInputOf C) : Prop := letI := S.d; letI := S.e; letI := S.a; letI := S.b; letI := S.l; letI := S.q; let e := Functor.IsDenseSubsite.sheafEquiv S.J S.K S.G S.E; equivCommuteConstant' S.J S.E S.K S.G S.u S.v = Functor.isoWhiskerLeft (constantSheaf S.J S.E) e.unitIso ≪≫ Functor.isoWhiskerRight (equivCommuteConstant S.J S.E S.K S.G S.u S.v) e.inverse
end ConstantSheafInverseComparisonValues
section CompatibleYonedaCoconeValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCoYoCoVaQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  R : Presieve X
  W : C
  x : Presieve.FamilyOfElements (yoneda.obj W) R
  h : x.Compatible
  Y : C
  f : Y ⟶ X
  a : R f
abbrev JFCoYoCoVaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCoYoCoVaQData C
open Classical in
noncomputable abbrev JFCoYoCoVaQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCoYoCoVaQInputOf C) : Prop := (Presieve.compatibleYonedaFamily_toCocone S.R S.W S.x S.h).ι.app ⟨Over.mk S.f, S.a⟩ = S.x S.f S.a
end CompatibleYonedaCoconeValues
section EmptyPresieveTerminalValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFEmPrTeVaQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  F : Cᵒᵖ ⥤ Type
  h : (Presieve.ofArrows (X := X) Empty.elim Empty.instIsEmpty.elim).IsSheafFor F
  I : Type
  f : I ⟶ F.obj (op X)
abbrev JFEmPrTeVaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFEmPrTeVaQData C
open Classical in
noncomputable abbrev JFEmPrTeVaQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFEmPrTeVaQInputOf C) : Prop := S.f = (Presieve.isTerminal_of_isSheafFor_empty_presieve S.X S.F S.h).from S.I
end EmptyPresieveTerminalValues
section CoherentSheafComparisonTriangleValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCoherentShCpTrVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  E : Type
  [e : Leanify.Types.SmallCategory E]
  F : C ⥤ D
  [p : F.PreservesFiniteEffectiveEpiFamilies]
  [r : F.ReflectsFiniteEffectiveEpiFamilies]
  [f : F.Full]
  [a : F.Faithful]
  [b : Precoherent D]
  [q : F.EffectivelyEnough]
  [l : ∀ X : Dᵒᵖ, HasLimitsOfShape (StructuredArrow X F.op) E]
  P : Sheaf (coherentTopology D) E
abbrev JFCoherentShCpTrVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCoherentShCpTrVQData C
open Classical in
noncomputable abbrev JFCoherentShCpTrVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCoherentShCpTrVQInputOf C) : Prop := letI := S.d; letI := S.e; letI := S.p; letI := S.r; letI := S.f; letI := S.a; letI := S.b; letI := S.q; letI := S.l; let e := coherentTopology.equivalence S.F S.E; e.counitIso.hom.app S.P ≫ e.counitIso.inv.app S.P = 𝟙 _
end CoherentSheafComparisonTriangleValues
section RegularSheafComparisonTriangleValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFRegularShCpTrVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  E : Type
  [e : Leanify.Types.SmallCategory E]
  F : C ⥤ D
  [p : F.PreservesEffectiveEpis]
  [r : F.ReflectsEffectiveEpis]
  [f : F.Full]
  [a : F.Faithful]
  [b : Preregular D]
  [q : F.EffectivelyEnough]
  [l : ∀ X : Dᵒᵖ, HasLimitsOfShape (StructuredArrow X F.op) E]
  P : Sheaf (regularTopology D) E
abbrev JFRegularShCpTrVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFRegularShCpTrVQData C
open Classical in
noncomputable abbrev JFRegularShCpTrVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFRegularShCpTrVQInputOf C) : Prop := letI := S.d; letI := S.e; letI := S.p; letI := S.r; letI := S.f; letI := S.a; letI := S.b; letI := S.q; letI := S.l; let e := regularTopology.equivalence S.F S.E; e.counitIso.hom.app S.P ≫ e.counitIso.inv.app S.P = 𝟙 _
end RegularSheafComparisonTriangleValues
section ExtensiveSheafComparisonTriangleValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFExtensiveShCpTrVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  E : Type
  [e : Leanify.Types.SmallCategory E]
  F : C ⥤ D
  [p : F.PreservesEffectiveEpis]
  [r : F.ReflectsEffectiveEpis]
  [f : F.Full]
  [a : F.Faithful]
  [b : FinitaryExtensive D]
  [i : Preregular D]
  [j : FinitaryPreExtensive C]
  [k : PreservesFiniteCoproducts F]
  [q : F.EffectivelyEnough]
  [l : ∀ X : Dᵒᵖ, HasLimitsOfShape (StructuredArrow X F.op) E]
  P : Sheaf (coherentTopology D) E
abbrev JFExtensiveShCpTrVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFExtensiveShCpTrVQData C
open Classical in
noncomputable abbrev JFExtensiveShCpTrVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFExtensiveShCpTrVQInputOf C) : Prop := letI := S.d; letI := S.e; letI := S.p; letI := S.r; letI := S.f; letI := S.a; letI := S.b; letI := S.i; letI := S.j; letI := S.k; letI := S.q; letI := S.l; let e := coherentTopology.equivalence' S.F S.E; e.counitIso.hom.app S.P ≫ e.counitIso.inv.app S.P = 𝟙 _
end ExtensiveSheafComparisonTriangleValues
section MappedHypercoverMultiforkValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFMaHyMuVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  E : Type
  [e : Leanify.Types.SmallCategory E]
  X : C
  V : PreOneHypercover.{0} X
  F : C ⥤ D
  P : Dᵒᵖ ⥤ E
  h : IsLimit ((V.map F).multifork P)
abbrev JFMaHyMuVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFMaHyMuVQData C
open Classical in
noncomputable abbrev JFMaHyMuVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFMaHyMuVQInputOf C) : Prop := letI := S.d; letI := S.e; let t := S.V.isLimitMapMultiforkEquiv S.F S.P; t.symm (t S.h) = S.h
end MappedHypercoverMultiforkValues
section RegularForkLimitRecoveryValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFReFoLiReVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  P : Cᵒᵖ ⥤ D
  X : C
  Y : C
  f : X ⟶ Y
  c : PullbackCone f f
  h : IsLimit c
  u : IsLimit (Fork.ofι (P.map f.op) (regularTopology.equalizerCondition_w P c))
abbrev JFReFoLiReVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFReFoLiReVQData C
open Classical in
noncomputable abbrev JFReFoLiReVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFReFoLiReVQInputOf C) : Prop := letI := S.d; let t := regularTopology.isLimit_forkOfι_equiv S.P S.f S.c S.h; t.symm (t S.u) = S.u
end RegularForkLimitRecoveryValues
section PrestackHomPresheafValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPrStHoPrVQData (C : Type) [Leanify.Types.SmallCategory C] where
  F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{0,0}
  X : C
  M : F.obj (.mk (op X))
  N : F.obj (.mk (op X))
  J : GrothendieckTopology C
  [h : F.IsPrestack J]
abbrev JFPrStHoPrVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFPrStHoPrVQData C
open Classical in
noncomputable abbrev JFPrStHoPrVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPrStHoPrVQInputOf C) : Prop := letI := S.h; (S.F.sheafHom S.J S.M S.N).obj = S.F.presheafHom S.M S.N
end PrestackHomPresheafValues
section PrestackRestrictionRecoveryValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPrStReReVQData (C : Type) [Leanify.Types.SmallCategory C] where
  F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{0,0}
  X : C
  M : F.obj (.mk (op X))
  N : F.obj (.mk (op X))
  Y : C
  g : Y ⟶ X
  Z : (Over Y)ᵒᵖ
abbrev JFPrStReReVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFPrStReReVQData C
open Classical in
noncomputable abbrev JFPrStReReVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPrStReReVQInputOf C) : Prop := let i := S.F.overMapCompPresheafHomIso S.M S.N S.g; i.hom.app S.Z ≫ i.inv.app S.Z = 𝟙 _
end PrestackRestrictionRecoveryValues
section PresieveDescentArrowRecoveryValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPrSiDeArReVQData (C : Type) [Leanify.Types.SmallCategory C] where
  F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{0,0}
  X : C
  M : F.obj (.mk (op X))
  N : F.obj (.mk (op X))
  u : M ⟶ N
  R : Presieve X
  h : F.IsPrestackFor R
abbrev JFPrSiDeArReVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFPrSiDeArReVQData C
open Classical in
noncomputable abbrev JFPrSiDeArReVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPrSiDeArReVQInputOf C) : Prop := S.h.fullyFaithful.preimage ((S.F.toDescentData (fun i : S.R.category => i.obj.hom)).map S.u) = S.u
end PresieveDescentArrowRecoveryValues
section CoveringDescentArrowRecoveryValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCoDeArReVQData (C : Type) [Leanify.Types.SmallCategory C] where
  F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{0,0}
  X : C
  M : F.obj (.mk (op X))
  N : F.obj (.mk (op X))
  u : M ⟶ N
  J : GrothendieckTopology C
  [h : F.IsPrestack J]
  I : Type
  Y : I → C
  a : ∀ i, Y i ⟶ X
  k : Sieve.ofArrows Y a ∈ J X
abbrev JFCoDeArReVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCoDeArReVQData C
open Classical in
noncomputable abbrev JFCoDeArReVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCoDeArReVQInputOf C) : Prop := letI := S.h; (S.F.fullyFaithfulToDescentData S.a S.k).preimage ((S.F.toDescentData S.a).map S.u) = S.u
end CoveringDescentArrowRecoveryValues
section CompatibleDescentHomRecoveryValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCoDeHoReVQData (C : Type) [Leanify.Types.SmallCategory C] where
  F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{0,0}
  X : C
  M : F.obj (.mk (op X))
  N : F.obj (.mk (op X))
  I : Type
  Y : I → C
  a : ∀ i, Y i ⟶ X
  u : (F.toDescentData a).obj M ⟶ (F.toDescentData a).obj N
abbrev JFCoDeHoReVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCoDeHoReVQData C
open Classical in
noncomputable abbrev JFCoDeHoReVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCoDeHoReVQInputOf C) : Prop := let i := Pseudofunctor.DescentData.subtypeCompatibleHomEquiv S.F S.a (M := S.M) (N := S.N); i (i.symm S.u) = S.u
end CompatibleDescentHomRecoveryValues
section DescentPullComparisonNaturality
open CategoryTheory CategoryTheory.Limits Opposite
structure JFDePuCpNaVQData (C : Type) [Leanify.Types.SmallCategory C] where
  F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{0,0}
  X : C
  M : F.obj (.mk (op X))
  N : F.obj (.mk (op X))
  I : Type
  Y : I → C
  a : ∀ i, Y i ⟶ X
  u : M ⟶ N
  T : C
  p : T ⟶ X
  J : Type
  Z : J → C
  g : ∀ j, Z j ⟶ T
  k : J → I
  q : ∀ j, Z j ⟶ Y (k j)
  w : ∀ j, q j ≫ a (k j) = g j ≫ p
abbrev JFDePuCpNaVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFDePuCpNaVQData C
open Classical in
noncomputable abbrev JFDePuCpNaVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFDePuCpNaVQInputOf C) : Prop := let i := Pseudofunctor.DescentData.toDescentDataCompPullFunctorIso S.F (α := S.k) S.w; ((S.F.toDescentData S.a ⋙ Pseudofunctor.DescentData.pullFunctor S.F (α := S.k) S.w).map S.u) ≫ i.hom.app S.N = i.hom.app S.M ≫ (((S.F.map S.p.op.toLoc).toFunctor ⋙ S.F.toDescentData S.g).map S.u)
end DescentPullComparisonNaturality
section HypercoverCoproductLimitValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFHyCpLiVaQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  X : C
  E : PreOneHypercover.{0} X
  a : Cofan E.X
  b : Cofan E.Y'
  u : IsColimit a
  v : IsColimit b
  P : Cᵒᵖ ⥤ D
  [l : PreservesLimit (Discrete.functor fun i => op (E.X i)) P]
  [r : PreservesLimit (Discrete.functor fun i => op (E.Y' i)) P]
  h : IsLimit (E.multifork P)
abbrev JFHyCpLiVaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFHyCpLiVaQData C
open Classical in
noncomputable abbrev JFHyCpLiVaQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFHyCpLiVaQInputOf C) : Prop := letI := S.d; letI := S.l; letI := S.r; let a := S.E.isLimitMultiforkEquivIsLimitFork S.u S.v S.P; let b := S.E.isLimitSigmaOfIsColimitEquiv S.u S.v S.P; a.symm (a S.h) = S.h ∧ b (b.symm S.h) = S.h
end HypercoverCoproductLimitValues
section UniversalCoproductDescentValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFUnCpDeVaQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  [p : HasPullbacks C]
  X : C
  E : PreZeroHypercover.{0} X
  a : Cofan E.X
  u : IsColimit a
  v : IsUniversalColimit a
  P : Cᵒᵖ ⥤ D
  [l : PreservesLimit (Discrete.functor fun i => op (E.toPreOneHypercover.X i)) P]
  [r : PreservesLimit (Discrete.functor fun i => op (E.toPreOneHypercover.Y' i)) P]
  h : IsLimit (E.toPreOneHypercover.multifork P)
abbrev JFUnCpDeVaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFUnCpDeVaQData C
open Classical in
noncomputable abbrev JFUnCpDeVaQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFUnCpDeVaQInputOf C) : Prop := letI := S.d; letI := S.p; letI := S.l; letI := S.r; let t := S.E.isLimitSigmaOfIsColimitEquiv S.u S.v S.P; t (t.symm S.h) = S.h
end UniversalCoproductDescentValues
section SubcanonicalCoproductDescentValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSuCpDeVaQData (C : Type) [Leanify.Types.SmallCategory C] where
  J : GrothendieckTopology C
  [s : J.Subcanonical]
  I : Type
  X : I → C
  a : Cofan X
  u : Sieve.ofArrows X a.inj ∈ J a.pt
  [m : ∀ i, Mono (a.inj i)]
  h : ∀ Y : C, IsInitial Y → ⊥ ∈ J Y
  v : ∀ {i j : I}, i ≠ j → ∀ {Y : C} (f : Y ⟶ X i) (g : Y ⟶ X j), f ≫ a.inj i = g ≫ a.inj j → Nonempty (IsInitial Y)
abbrev JFSuCpDeVaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSuCpDeVaQData C
open Classical in
noncomputable abbrev JFSuCpDeVaQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSuCpDeVaQInputOf C) : Prop := letI := S.s; letI := S.m; (S.J.isColimitCofanMkYoneda S.X S.u S.h S.v).desc (Cofan.mk _ fun i => S.J.yoneda.map (S.a.inj i)) = 𝟙 _
end SubcanonicalCoproductDescentValues
section SheafCohomologyPresheafValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFShCoPrVaQData (C : Type) [Leanify.Types.SmallCategory C] where
  J : GrothendieckTopology C
  [h : HasSheafify J AddCommGrpCat.{0}]
  [a : CategoryTheory.HasExt.{0} (Sheaf J AddCommGrpCat.{0})]
  n : ℕ
  F : Sheaf J AddCommGrpCat.{0}
abbrev JFShCoPrVaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFShCoPrVaQData C
open Classical in
noncomputable abbrev JFShCoPrVaQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFShCoPrVaQInputOf C) : Prop := letI := S.h; letI := S.a; (Sheaf.cohomologyPresheafFunctor.{0} S.J S.n).obj S.F = S.F.cohomologyPresheaf S.n
end SheafCohomologyPresheafValues
section SheafLongSequenceFunctorValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFShLoSeFuVQData (C : Type) [Leanify.Types.SmallCategory C] where
  J : GrothendieckTopology C
  [h : HasSheafify J AddCommGrpCat.{0}]
  [a : CategoryTheory.HasExt.{0} (Sheaf J AddCommGrpCat.{0})]
  n : ℕ
  A : ShortExactSequence (Sheaf J AddCommGrpCat.{0})
abbrev JFShLoSeFuVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFShLoSeFuVQData C
open Classical in
noncomputable abbrev JFShLoSeFuVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFShLoSeFuVQInputOf C) : Prop := letI := S.h; letI := S.a; (Sheaf.H.longSequenceFunctor.{0,0} (J := S.J) S.n (S.n + 1) rfl).obj S.A = Sheaf.H.longSequence S.A.property S.n (S.n + 1) rfl
end SheafLongSequenceFunctorValues
section SheafMayerVietorisSequenceValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFShMaViSeVQData (C : Type) [Leanify.Types.SmallCategory C] where
  J : GrothendieckTopology C
  [h : HasSheafify J AddCommGrpCat.{0}]
  [a : CategoryTheory.HasExt.{0} (Sheaf J AddCommGrpCat.{0})]
  n : ℕ
  [t : HasWeakSheafify J (Type 0)]
  V : J.MayerVietorisSquare
  F : Sheaf J AddCommGrpCat.{0}
abbrev JFShMaViSeVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFShMaViSeVQData C
open Classical in
noncomputable abbrev JFShMaViSeVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFShMaViSeVQInputOf C) : Prop := letI := S.h; letI := S.a; letI := S.t; let e := S.V.sequenceIso S.F S.n (S.n + 1) rfl; e.hom ≫ e.inv = 𝟙 _
end SheafMayerVietorisSequenceValues
section CechFormalCoproductComplexValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCeFoCoCoVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  [p : HasFiniteProducts C]
  [a : Preadditive D]
  [q : HasProducts.{0} D]
  I : Type
  U : I → C
  F : Cᵒᵖ ⥤ D
abbrev JFCeFoCoCoVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCeFoCoCoVQData C
open Classical in
noncomputable abbrev JFCeFoCoCoVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCeFoCoCoVQInputOf C) : Prop := letI := S.d; letI := S.p; letI := S.a; letI := S.q; (cechComplexFunctor S.U).obj S.F = (FormalCoproduct.cochainComplexFunctor (FormalCoproduct.mk _ S.U).cech).obj S.F
end CechFormalCoproductComplexValues
section SheafMultiforkEvaluationVertices
open CategoryTheory CategoryTheory.Limits Opposite
structure JFShMuEvVeVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  E : Type
  [e : Leanify.Types.SmallCategory E]
  J : GrothendieckTopology C
  F : E ⥤ Sheaf J D
  A : Cone (F ⋙ sheafToPresheaf J D)
  X : C
  V : J.Cover X
  B : Multifork (V.index A.pt)
abbrev JFShMuEvVeVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFShMuEvVeVQData C
open Classical in
noncomputable abbrev JFShMuEvVeVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFShMuEvVeVQInputOf C) : Prop := letI := S.d; letI := S.e; (Sheaf.multiforkEvaluationCone S.F S.A S.X S.V S.B).pt = S.B.pt
end SheafMultiforkEvaluationVertices
section SheafLimitMultiforkRecovery
open CategoryTheory CategoryTheory.Limits Opposite
structure JFShLiMuReVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  E : Type
  [e : Leanify.Types.SmallCategory E]
  J : GrothendieckTopology C
  F : E ⥤ Sheaf J D
  A : Cone (F ⋙ sheafToPresheaf J D)
  X : C
  V : J.Cover X
  [l : HasLimitsOfShape E D]
  h : IsLimit A
abbrev JFShLiMuReVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFShLiMuReVQData C
open Classical in
noncomputable abbrev JFShLiMuReVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFShLiMuReVQInputOf C) : Prop := letI := S.d; letI := S.e; letI := S.l; (Sheaf.isLimitMultiforkOfIsLimit S.F S.A S.h S.X S.V).lift (S.V.multifork S.A.pt) = 𝟙 _
end SheafLimitMultiforkRecovery
section SheafifiedColimitRecovery
open CategoryTheory CategoryTheory.Limits Opposite
structure JFShFiCoReVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  E : Type
  [e : Leanify.Types.SmallCategory E]
  J : GrothendieckTopology C
  F : E ⥤ Sheaf J D
  [l : HasWeakSheafify J D]
  A : Cocone (F ⋙ sheafToPresheaf J D)
  h : IsColimit A
abbrev JFShFiCoReVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFShFiCoReVQData C
open Classical in
noncomputable abbrev JFShFiCoReVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFShFiCoReVQInputOf C) : Prop := letI := S.d; letI := S.e; letI := S.l; (Sheaf.isColimitSheafifyCocone S.A S.h).desc (Sheaf.sheafifyCocone S.A) = 𝟙 _
end SheafifiedColimitRecovery
section ConcreteSheafUnderlyingSections
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCnShUnSeVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  J : GrothendieckTopology C
  R : D → D → Type
  U : D → Type
  [l : ∀ X Y : D, FunLike (R X Y) (U X) (U Y)]
  [c : ConcreteCategory.{0} D R]
  [h : J.HasSheafCompose (forget D)]
  F : Sheaf J D
  X : C
abbrev JFCnShUnSeVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCnShUnSeVQData C
open Classical in
noncomputable abbrev JFCnShUnSeVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCnShUnSeVQInputOf C) : Prop := letI := S.d; letI := S.l; letI := S.c; letI := S.h; ((sheafForget S.J (D := S.D)).obj S.F).obj.obj (op S.X) = (forget S.D).obj (S.F.obj.obj (op S.X))
end ConcreteSheafUnderlyingSections
section ConcretePlusRepresentativeValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCnPlReVaQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  J : GrothendieckTopology C
  R : D → D → Type
  U : D → Type
  [l : ∀ X Y : D, FunLike (R X Y) (U X) (U Y)]
  [c : ConcreteCategory.{0} D R]
  [a : ∀ {X : C} (V : J.Cover X), PreservesLimitsOfShape (WalkingMulticospan V.shape) (forget D)]
  [b : ∀ (P : Cᵒᵖ ⥤ D) (X : C) (V : J.Cover X), HasMultiequalizer (V.index P)]
  [p : ∀ X : C, HasColimitsOfShape (J.Cover X)ᵒᵖ D]
  X : C
  P : Cᵒᵖ ⥤ D
  V : J.Cover X
  x : Meq P V
abbrev JFCnPlReVaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCnPlReVaQData C
open Classical in
noncomputable abbrev JFCnPlReVaQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCnPlReVaQInputOf C) : Prop := letI := S.d; letI := S.l; letI := S.c; letI : ∀ {X : C} (V : S.J.Cover X), PreservesLimitsOfShape (WalkingMulticospan V.shape) (forget S.D) := S.a; letI := S.b; letI := S.p; GrothendieckTopology.Plus.mk S.x = colimit.ι (S.J.diagram S.P S.X) (op S.V) ((Meq.equiv S.P S.V).symm S.x)
end ConcretePlusRepresentativeValues
section SeparatedMatchingFamilyValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSeMaFaVaQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  J : GrothendieckTopology C
  R : D → D → Type
  U : D → Type
  [l : ∀ X Y : D, FunLike (R X Y) (U X) (U Y)]
  [c : ConcreteCategory.{0} D R]
  [a : ∀ {X : C} (V : J.Cover X), PreservesLimitsOfShape (WalkingMulticospan V.shape) (forget D)]
  [b : ∀ (P : Cᵒᵖ ⥤ D) (X : C) (V : J.Cover X), HasMultiequalizer (V.index P)]
  [p : ∀ X : C, HasColimitsOfShape (J.Cover X)ᵒᵖ D]
  [g : ∀ X : C, PreservesColimitsOfShape (J.Cover X)ᵒᵖ (forget D)]
  X : C
  P : Cᵒᵖ ⥤ D
  h : ∀ (Y : C) (V : J.Cover Y) (x y : ToType (P.obj (op Y))), (∀ i : V.Arrow, P.map i.f.op x = P.map i.f.op y) → x = y
  V : J.Cover X
  s : Meq (J.plusObj P) V
  T : ∀ i : V.Arrow, J.Cover i.Y
  t : ∀ i : V.Arrow, Meq P (T i)
  k : ∀ i : V.Arrow, s i = GrothendieckTopology.Plus.mk (t i)
  j : (V.bind T).Arrow
abbrev JFSeMaFaVaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSeMaFaVaQData C
open Classical in
noncomputable abbrev JFSeMaFaVaQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSeMaFaVaQInputOf C) : Prop := letI := S.d; letI := S.l; letI := S.c; letI : ∀ {X : C} (V : S.J.Cover X), PreservesLimitsOfShape (WalkingMulticospan V.shape) (forget S.D) := S.a; letI := S.b; letI := S.p; letI := S.g; GrothendieckTopology.Plus.meqOfSep S.P S.h S.X S.V S.s S.T S.t S.k S.j = S.t S.j.fromMiddle S.j.toMiddle
end SeparatedMatchingFamilyValues
section DoublePlusSheafificationValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFDoPlShVaQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  J : GrothendieckTopology C
  R : D → D → Type
  U : D → Type
  [l : ∀ X Y : D, FunLike (R X Y) (U X) (U Y)]
  [c : ConcreteCategory.{0} D R]
  [a : ∀ {X : C} (V : J.Cover X), PreservesLimitsOfShape (WalkingMulticospan V.shape) (forget D)]
  [b : ∀ (P : Cᵒᵖ ⥤ D) (X : C) (V : J.Cover X), HasMultiequalizer (V.index P)]
  [p : ∀ X : C, HasColimitsOfShape (J.Cover X)ᵒᵖ D]
  [g : ∀ X : C, PreservesColimitsOfShape (J.Cover X)ᵒᵖ (forget D)]
  [r : (forget D).ReflectsIsomorphisms]
  [h : HasWeakSheafify J D]
  P : Cᵒᵖ ⥤ D
abbrev JFDoPlShVaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFDoPlShVaQData C
open Classical in
noncomputable abbrev JFDoPlShVaQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFDoPlShVaQInputOf C) : Prop := letI := S.d; letI := S.l; letI := S.c; letI : ∀ {X : C} (V : S.J.Cover X), PreservesLimitsOfShape (WalkingMulticospan V.shape) (forget S.D) := S.a; letI := S.b; letI := S.p; letI := S.g; letI := S.r; letI := S.h; let i := plusPlusSheafIsoPresheafToSheaf S.J S.D; ((plusPlusSheaf S.J S.D).obj S.P).obj = S.J.sheafify S.P ∧ i = (plusPlusAdjunction S.J S.D).leftAdjointUniq (sheafificationAdjunction S.J S.D)
end DoublePlusSheafificationValues
section CoverDiagramConeEvaluationValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCoDiCnEvVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  E : Type
  [e : Leanify.Types.SmallCategory E]
  J : GrothendieckTopology C
  [h : ∀ (P : Cᵒᵖ ⥤ D) (X : C) (V : J.Cover X), HasMultiequalizer (V.index P)]
  X : C
  F : E ⥤ Cᵒᵖ ⥤ D
  V : J.Cover X
  i : V.Arrow
  A : Cone (F ⋙ J.diagramFunctor D X ⋙ (evaluation (J.Cover X)ᵒᵖ D).obj (op V))
abbrev JFCoDiCnEvVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCoDiCnEvVQData C
open Classical in
noncomputable abbrev JFCoDiCnEvVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCoDiCnEvVQInputOf C) : Prop := letI := S.d; letI := S.e; letI := S.h; (GrothendieckTopology.coneCompEvaluationOfConeCompDiagramFunctorCompEvaluation S.i S.A).pt = S.A.pt
end CoverDiagramConeEvaluationValues
section EnrichedCoyonedaValueRecoveries
open CategoryTheory CategoryTheory.Limits Opposite CategoryTheory.MonoidalCategory CategoryTheory.MonoidalClosed CategoryTheory.Enriched.FunctorCategory
structure JFEnCoVlRyQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  [a : MonoidalCategory D]
  [b : MonoidalClosed D]
  M : D
  F : Cᵒᵖ ⥤ D
  G : Cᵒᵖ ⥤ D
  [h : HasFunctorEnrichedHom D F G]
  X : C
abbrev JFEnCoVlRyQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFEnCoVlRyQData C
open Classical in
noncomputable abbrev JFEnCoVlRyQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFEnCoVlRyQInputOf C) : Prop := letI := S.d; letI := S.a; letI := S.b; letI := S.h; let i := (Presheaf.functorEnrichedHomCoyonedaObjEquiv S.M S.F S.G S.X); ∀ x, i.symm (i x) = x
end EnrichedCoyonedaValueRecoveries
section PresieveEqualizerValueRecoveries
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPvEqVlRyQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  [u : HasPullbacks C]
  [a : HasProducts.{0} D]
  P : Cᵒᵖ ⥤ D
  s : D ⥤ Type
  [b : ∀ J : Type, PreservesLimitsOfShape (Discrete.{0} J) s]
  X : C
  R : Presieve X
abbrev JFPvEqVlRyQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFPvEqVlRyQData C
open Classical in
noncomputable abbrev JFPvEqVlRyQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPvEqVlRyQInputOf C) : Prop := letI := S.d; letI := S.u; letI := S.a; letI := S.b; let i := (Presheaf.isSheafForIsSheafFor' S.P S.s S.X S.R); ∀ x, i.symm (i x) = x
end PresieveEqualizerValueRecoveries
section PointwiseDescentLimitValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPtDeLiVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  E : Type
  [e : Leanify.Types.SmallCategory E]
  G : C ⥤ D
  J : GrothendieckTopology C
  K : GrothendieckTopology D
  [a : G.IsCocontinuous J K]
  F : Cᵒᵖ ⥤ E
  hF : Presheaf.IsSheaf J F
  R : Dᵒᵖ ⥤ E
  α : G.op ⋙ R ⟶ F
  hR : (Functor.RightExtension.mk _ α).IsPointwiseRightKanExtension
  X : D
  V : K.Cover X
abbrev JFPtDeLiVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFPtDeLiVlQData C
open Classical in
noncomputable abbrev JFPtDeLiVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPtDeLiVlQInputOf C) : Prop := letI := S.d; letI := S.e; letI := S.a; let i := RanIsSheafOfIsCocontinuous.isLimitMultifork S.hF S.hR S.V; ∀ j, i = j
end PointwiseDescentLimitValues
section StrictProductLocalizationValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFStPrLoVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  E : Type
  [e : Leanify.Types.SmallCategory E]
  W : MorphismProperty C
  V : MorphismProperty D
  [a : W.ContainsIdentities]
  [b : V.ContainsIdentities]
  F : C × D ⥤ E
  h : (W.prod V).IsInvertedBy F
abbrev JFStPrLoVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFStPrLoVlQData C
open Classical in
noncomputable abbrev JFStPrLoVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFStPrLoVlQInputOf C) : Prop := letI := S.d; letI := S.e; letI := S.a; letI := S.b; (S.W.Q.prod S.V.Q) ⋙ Localization.StrictUniversalPropertyFixedTarget.prodLift S.F S.h = S.F
end StrictProductLocalizationValues
section FiberwiseKanComparisonValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFFiKaCoVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  E : Type
  [e : Leanify.Types.SmallCategory E]
  L : C ⥤ D
  F : C ⥤ E
  [a : L.HasPointwiseLeftKanExtension F]
  [b : L.HasLeftKanExtension F]
abbrev JFFiKaCoVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFFiKaCoVlQData C
open Classical in
noncomputable abbrev JFFiKaCoVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFiKaCoVlQInputOf C) : Prop := letI := S.d; letI := S.e; letI := S.a; letI := S.b; let i := S.L.leftKanExtensionIsoFiberwiseColimit S.F; i.hom ≫ i.inv = 𝟙 _
end FiberwiseKanComparisonValues
section RightKanCounitUniquenessValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFRiKaCuUnVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  E : Type
  [e : Leanify.Types.SmallCategory E]
  L : C ⥤ D
  F : C ⥤ E
  [a : ∀ G : C ⥤ E, L.HasRightKanExtension G]
  [b : L.HasPointwiseRightKanExtension F]
abbrev JFRiKaCuUnVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFRiKaCuUnVlQData C
open Classical in
noncomputable abbrev JFRiKaCuUnVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFRiKaCuUnVlQInputOf C) : Prop := letI := S.d; letI := S.e; letI := S.a; letI := S.b; let i := S.L.isPointwiseRightKanExtensionRanCounit S.F; ∀ j, i = j
end RightKanCounitUniquenessValues
section CoalgebraColimitCoactionValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCoCgCoVaQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  T : Comonad C
  F : D ⥤ Comonad.Coalgebra T
  X : D
abbrev JFCoCgCoVaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCoCgCoVaQData C
open Classical in
noncomputable abbrev JFCoCgCoVaQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCoCgCoVaQInputOf C) : Prop := letI := S.d; (Comonad.ForgetCreatesColimits'.γ S.F).app S.X = (S.F.obj S.X).a
end CoalgebraColimitCoactionValues
section CoalgebraLiftedColimitValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCoCgLiCoVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  T : Comonad C
  F : D ⥤ Comonad.Coalgebra T
  V : Cocone (F ⋙ T.forget)
  t : IsColimit V
abbrev JFCoCgLiCoVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCoCgLiCoVlQData C
open Classical in
noncomputable abbrev JFCoCgLiCoVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCoCgLiCoVlQInputOf C) : Prop := letI := S.d; let i := Comonad.ForgetCreatesColimits'.liftedCoconeIsColimit S.F S.V S.t; ∀ j, i = j
end CoalgebraLiftedColimitValues
section CoalgebraLiftedLimitValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCoCgLiLiVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  T : Comonad C
  F : D ⥤ Comonad.Coalgebra T
  V : Cone (F ⋙ T.forget)
  t : IsLimit V
  [a : PreservesLimit (F ⋙ T.forget) T.toFunctor]
  [b : PreservesLimit ((F ⋙ T.forget) ⋙ T.toFunctor) T.toFunctor]
abbrev JFCoCgLiLiVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCoCgLiLiVlQData C
open Classical in
noncomputable abbrev JFCoCgLiLiVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCoCgLiLiVlQInputOf C) : Prop := letI := S.d; letI := S.a; letI := S.b; let i := Comonad.ForgetCreatesLimits'.liftedConeIsLimit S.V S.t; ∀ j, i = j
end CoalgebraLiftedLimitValues
section TrifunctorLocalizedComparisonValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFTrLoCoVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  E : Type
  [e : Leanify.Types.SmallCategory E]
  H : Type
  [h : Leanify.Types.SmallCategory H]
  I : Type
  [i : Leanify.Types.SmallCategory I]
  J : Type
  [j : Leanify.Types.SmallCategory J]
  K : Type
  [k : Leanify.Types.SmallCategory K]
  L : C ⥤ D
  M : E ⥤ H
  N : I ⥤ J
  W : MorphismProperty C
  V : MorphismProperty E
  U : MorphismProperty I
  [o : L.IsLocalization W]
  [p : M.IsLocalization V]
  [q : N.IsLocalization U]
  [a : W.ContainsIdentities]
  [b : V.ContainsIdentities]
  [r : U.ContainsIdentities]
  F : C ⥤ E ⥤ I ⥤ K
  G : C ⥤ E ⥤ I ⥤ K
  A : D ⥤ H ⥤ J ⥤ K
  B : D ⥤ H ⥤ J ⥤ K
  [x : Localization.Lifting₃ L M N W V U F A]
  [y : Localization.Lifting₃ L M N W V U G B]
  α : F ≅ G
abbrev JFTrLoCoVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFTrLoCoVlQData C
open Classical in
noncomputable abbrev JFTrLoCoVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFTrLoCoVlQInputOf C) : Prop := letI := S.d; letI := S.e; letI := S.h; letI := S.i; letI := S.j; letI := S.k; letI := S.o; letI := S.p; letI := S.q; letI := S.a; letI := S.b; letI := S.r; letI := S.x; letI := S.y; let i := Localization.lift₃NatIso S.L S.M S.N S.W S.V S.U S.F S.G S.A S.B S.α; i.hom ≫ i.inv = 𝟙 _
end TrifunctorLocalizedComparisonValues
section LeftPointwiseUniversalWitnesses
open CategoryTheory CategoryTheory.Limits Opposite
structure JFLePtUnWiQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  E : Type
  [e : Leanify.Types.SmallCategory E]
  L : C ⥤ D
  F : C ⥤ E
  [a : L.HasPointwiseLeftKanExtension F]
abbrev JFLePtUnWiQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFLePtUnWiQData C
open Classical in
noncomputable abbrev JFLePtUnWiQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLePtUnWiQInputOf C) : Prop := letI := S.d; letI := S.e; letI := S.a; (S.L.pointwiseLeftKanExtensionIsPointwiseLeftKanExtension S.F).isUniversal = S.L.pointwiseLeftKanExtensionIsUniversal S.F
end LeftPointwiseUniversalWitnesses
section RightPointwiseUniversalWitnesses
open CategoryTheory CategoryTheory.Limits Opposite
structure JFRiPtUnWiQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  E : Type
  [e : Leanify.Types.SmallCategory E]
  L : C ⥤ D
  F : C ⥤ E
  [a : L.HasPointwiseRightKanExtension F]
abbrev JFRiPtUnWiQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFRiPtUnWiQData C
open Classical in
noncomputable abbrev JFRiPtUnWiQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFRiPtUnWiQInputOf C) : Prop := letI := S.d; letI := S.e; letI := S.a; (S.L.pointwiseRightKanExtensionIsPointwiseRightKanExtension S.F).isUniversal = S.L.pointwiseRightKanExtensionIsUniversal S.F
end RightPointwiseUniversalWitnesses
section LeftKanUniversalAgreements
open CategoryTheory CategoryTheory.Limits Opposite
structure JFLeKaUnAgQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  E : Type
  [e : Leanify.Types.SmallCategory E]
  L : C ⥤ D
  F : C ⥤ E
  [a : L.HasPointwiseLeftKanExtension F]
  [b : ∀ G : C ⥤ E, L.HasLeftKanExtension G]
abbrev JFLeKaUnAgQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFLeKaUnAgQData C
open Classical in
noncomputable abbrev JFLeKaUnAgQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLeKaUnAgQInputOf C) : Prop := letI := S.d; letI := S.e; letI := S.a; letI := S.b; (S.L.isPointwiseLeftKanExtensionLeftKanExtensionUnit S.F).isUniversal = (S.L.leftKanExtension S.F).isUniversalOfIsLeftKanExtension (S.L.leftKanExtensionUnit S.F)
end LeftKanUniversalAgreements
section RightKanUniversalAgreements
open CategoryTheory CategoryTheory.Limits Opposite
structure JFRiKaUnAgQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  E : Type
  [e : Leanify.Types.SmallCategory E]
  L : C ⥤ D
  F : C ⥤ E
  [a : L.HasPointwiseRightKanExtension F]
  R : D ⥤ E
  α : L ⋙ R ⟶ F
  [h : R.IsRightKanExtension α]
abbrev JFRiKaUnAgQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFRiKaUnAgQData C
open Classical in
noncomputable abbrev JFRiKaUnAgQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFRiKaUnAgQInputOf C) : Prop := letI := S.d; letI := S.e; letI := S.a; letI := S.h; (Functor.isPointwiseRightKanExtensionOfIsRightKanExtension S.R S.α).isUniversal = S.R.isUniversalOfIsRightKanExtension S.α
end RightKanUniversalAgreements
section SmallLocalizedInversionValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSmLoInVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  W : MorphismProperty C
  X : C
  Y : C
  [a : Localization.HasSmallLocalizedHom.{0} W X Y]
  [b : Localization.HasSmallLocalizedHom.{0} W Y X]
  [u : Localization.HasSmallLocalizedHom.{0} W Y Y]
  f : Y ⟶ X
  h : W f
abbrev JFSmLoInVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSmLoInVlQData C
open Classical in
noncomputable abbrev JFSmLoInVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSmLoInVlQInputOf C) : Prop := letI := S.a; letI := S.b; letI := S.u; Localization.SmallHom.comp (Localization.SmallHom.mk S.W S.f) (Localization.SmallHom.mkInv S.f S.h) = Localization.SmallHom.mk S.W (𝟙 S.Y)
end SmallLocalizedInversionValues
section DirectLocalizedMapValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFDiLoMapVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  W : MorphismProperty C
  X : C
  Y : C
  [a : Localization.HasSmallLocalizedHom.{0} W X Y]
  f : X ⟶ Y
  V : MorphismProperty D
  Φ : LocalizerMorphism W V
  [b : Localization.HasSmallLocalizedHom.{0} V (Φ.functor.obj X) (Φ.functor.obj Y)]
abbrev JFDiLoMapVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFDiLoMapVlQData C
open Classical in
noncomputable abbrev JFDiLoMapVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFDiLoMapVlQInputOf C) : Prop := letI := S.d; letI := S.a; letI := S.b; LocalizerMorphism.smallHomMap S.Φ (Localization.SmallHom.mk S.W S.f) = Localization.SmallHom.mk S.V (S.Φ.functor.map S.f)
end DirectLocalizedMapValues
section TransportedLocalizedMapValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFTrLoMapVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  W : MorphismProperty C
  X : C
  Y : C
  [a : Localization.HasSmallLocalizedHom.{0} W X Y]
  f : X ⟶ Y
  V : MorphismProperty D
  Φ : LocalizerMorphism W V
  A : D
  B : D
  v : Φ.functor.obj X ≅ A
  w : Φ.functor.obj Y ≅ B
  [b : Localization.HasSmallLocalizedHom.{0} V A B]
  [u : Localization.HasSmallLocalizedHom.{0} V A A]
  [z : Localization.HasSmallLocalizedHom.{0} V B B]
abbrev JFTrLoMapVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFTrLoMapVlQData C
open Classical in
noncomputable abbrev JFTrLoMapVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFTrLoMapVlQInputOf C) : Prop := letI := S.d; letI := S.a; letI := S.b; letI := S.u; letI := S.z; LocalizerMorphism.smallHomMap' S.Φ S.v S.w (Localization.SmallHom.mk S.W S.f) = Localization.SmallHom.mk S.V (S.v.inv ≫ S.Φ.functor.map S.f ≫ S.w.hom)
end TransportedLocalizedMapValues
section SmallHomUniverseComparisonValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSmHoUnCoVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  W : MorphismProperty C
  X : C
  Y : C
  [a : Localization.HasSmallLocalizedHom.{0} W X Y]
  [b : Localization.HasSmallLocalizedHom.{1} W X Y]
  L : C ⥤ D
  [u : L.IsLocalization W]
  f : Localization.SmallHom.{0} W X Y
abbrev JFSmHoUnCoVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSmHoUnCoVlQData C
open Classical in
noncomputable abbrev JFSmHoUnCoVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSmHoUnCoVlQInputOf C) : Prop := letI := S.d; letI := S.a; letI := S.b; letI := S.u; Localization.SmallHom.equiv S.W S.L (Localization.SmallHom.chgUniv.{1} S.f) = Localization.SmallHom.equiv S.W S.L S.f
end SmallHomUniverseComparisonValues
section SmallHomShiftComparisonValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSmHoShCoVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  M : Type
  [u : AddMonoid M]
  [v : HasShift C M]
  [w : HasShift D M]
  W : MorphismProperty C
  [p : W.IsCompatibleWithShift M]
  L : C ⥤ D
  [q : L.IsLocalization W]
  [r : L.CommShift M]
  X : C
  Y : C
  a : M
  [b : Localization.HasSmallLocalizedHom.{0} W X Y]
  [z : Localization.HasSmallLocalizedHom.{0} W (X⟦a⟧) (Y⟦a⟧)]
  f : Localization.SmallHom.{0} W X Y
abbrev JFSmHoShCoVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSmHoShCoVlQData C
open Classical in
noncomputable abbrev JFSmHoShCoVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSmHoShCoVlQInputOf C) : Prop := letI := S.d; letI := S.u; letI := S.v; letI := S.w; letI := S.p; letI := S.q; letI := S.r; letI := S.b; letI := S.z; Localization.SmallHom.equiv S.W S.L (Localization.SmallHom.shift S.f S.a) = (S.L.commShiftIso S.a).hom.app S.X ≫ (Localization.SmallHom.equiv S.W S.L S.f)⟦S.a⟧' ≫ (S.L.commShiftIso S.a).inv.app S.Y
end SmallHomShiftComparisonValues
section BeckSplitEqualizerAgreementValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFBeSpEqAgVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  T : Comonad C
  X : Comonad.Coalgebra T
abbrev JFBeSpEqAgVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFBeSpEqAgVlQData C
open Classical in
noncomputable abbrev JFBeSpEqAgVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFBeSpEqAgVlQInputOf C) : Prop := (Comonad.beckSplitEqualizer S.X).isEqualizer = Comonad.beckEqualizer S.X
end BeckSplitEqualizerAgreementValues
section LeftLocalizedPointwiseValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFLeLoPtVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  E : Type
  [e : Leanify.Types.SmallCategory E]
  F : C ⥤ E
  L : C ⥤ D
  G : D ⥤ E
  W : MorphismProperty C
  [a : L.IsLocalization W]
  i : F ≅ L ⋙ G
  X : C
abbrev JFLeLoPtVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFLeLoPtVlQData C
open Classical in
noncomputable abbrev JFLeLoPtVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLeLoPtVlQInputOf C) : Prop := letI := S.d; letI := S.e; letI := S.a; Functor.isPointwiseLeftKanExtensionOfIsoOfIsLocalization S.W S.i (S.L.obj S.X) = Functor.isPointwiseLeftKanExtensionAtOfIsoOfIsLocalization S.W S.i S.X
end LeftLocalizedPointwiseValues
section RightLocalizedPointwiseValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFRiLoPtVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  E : Type
  [e : Leanify.Types.SmallCategory E]
  F : C ⥤ E
  L : C ⥤ D
  G : D ⥤ E
  W : MorphismProperty C
  [a : L.IsLocalization W]
  i : F ≅ L ⋙ G
  X : C
abbrev JFRiLoPtVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFRiLoPtVlQData C
open Classical in
noncomputable abbrev JFRiLoPtVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFRiLoPtVlQInputOf C) : Prop := letI := S.d; letI := S.e; letI := S.a; Functor.isPointwiseRightKanExtensionOfIsoOfIsLocalization S.W S.i (S.L.obj S.X) = Functor.isPointwiseRightKanExtensionAtOfIsoOfIsLocalization S.W S.i S.X
end RightLocalizedPointwiseValues
section LeftLocalizedIsoExtensionValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFLeLoIsExVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  E : Type
  [e : Leanify.Types.SmallCategory E]
  F : C ⥤ E
  L : C ⥤ D
  G : D ⥤ E
  W : MorphismProperty C
  [a : L.IsLocalization W]
  i : F ≅ L ⋙ G
abbrev JFLeLoIsExVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFLeLoIsExVlQData C
open Classical in
noncomputable abbrev JFLeLoIsExVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLeLoIsExVlQInputOf C) : Prop := letI := S.d; letI := S.e; letI := S.a; letI : IsIso (Functor.LeftExtension.mk S.G S.i.hom).hom := show IsIso S.i.hom from inferInstance; Functor.isPointwiseLeftKanExtensionOfIsoOfIsLocalization S.W S.i = Functor.LeftExtension.isPointwiseLeftKanExtensionOfIsIsoOfIsLocalization S.W (Functor.LeftExtension.mk S.G S.i.hom)
end LeftLocalizedIsoExtensionValues
section RightLocalizedIsoExtensionValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFRiLoIsExVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  E : Type
  [e : Leanify.Types.SmallCategory E]
  F : C ⥤ E
  L : C ⥤ D
  G : D ⥤ E
  W : MorphismProperty C
  [a : L.IsLocalization W]
  i : F ≅ L ⋙ G
abbrev JFRiLoIsExVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFRiLoIsExVlQData C
open Classical in
noncomputable abbrev JFRiLoIsExVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFRiLoIsExVlQInputOf C) : Prop := letI := S.d; letI := S.e; letI := S.a; letI : IsIso (Functor.RightExtension.mk S.G S.i.inv).hom := show IsIso S.i.inv from inferInstance; Functor.isPointwiseRightKanExtensionOfIsoOfIsLocalization S.W S.i = Functor.RightExtension.isPointwiseRightKanExtensionOfIsIsoOfIsLocalization S.W (Functor.RightExtension.mk S.G S.i.inv)
end RightLocalizedIsoExtensionValues
section RightDerivedPointwiseUniquenessValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFLeDePtUnVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  E : Type
  [e : Leanify.Types.SmallCategory E]
  F : C ⥤ E
  L : C ⥤ D
  G : D ⥤ E
  W : MorphismProperty C
  [a : L.IsLocalization W]
  α : F ⟶ L ⋙ G
  [b : F.HasPointwiseRightDerivedFunctor W]
  [z : G.IsRightDerivedFunctor α W]
abbrev JFLeDePtUnVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFLeDePtUnVlQData C
open Classical in
noncomputable abbrev JFLeDePtUnVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLeDePtUnVlQInputOf C) : Prop := letI := S.d; letI := S.e; letI := S.a; letI := S.b; letI := S.z; let i := Functor.isPointwiseLeftKanExtensionOfHasPointwiseRightDerivedFunctor S.G S.α S.W; ∀ j, i = j
end RightDerivedPointwiseUniquenessValues
section LeftDerivedPointwiseUniquenessValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFRiDePtUnVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  E : Type
  [e : Leanify.Types.SmallCategory E]
  F : C ⥤ E
  L : C ⥤ D
  G : D ⥤ E
  W : MorphismProperty C
  [a : L.IsLocalization W]
  α : L ⋙ G ⟶ F
  [b : F.HasPointwiseLeftDerivedFunctor W]
  [z : G.IsLeftDerivedFunctor α W]
abbrev JFRiDePtUnVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFRiDePtUnVlQData C
open Classical in
noncomputable abbrev JFRiDePtUnVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFRiDePtUnVlQInputOf C) : Prop := letI := S.d; letI := S.e; letI := S.a; letI := S.b; letI := S.z; let i := Functor.isPointwiseRightKanExtensionOfHasPointwiseLeftDerivedFunctor S.G S.α S.W; ∀ j, i = j
end LeftDerivedPointwiseUniquenessValues
section OppositeCommaComponentValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFOpCoCmVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  E : Type
  [e : Leanify.Types.SmallCategory E]
  R : C ⥤ E
  L : D ⥤ E
  X : Comma R L
  Y : Comma R L
  r : Y.right ⟶ X.right
  l : Y.left ⟶ X.left
  w : Y.hom ≫ L.map r = R.map l ≫ X.hom
abbrev JFOpCoCmVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFOpCoCmVlQData C
open Classical in
noncomputable abbrev JFOpCoCmVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFOpCoCmVlQInputOf C) : Prop := letI := S.d; letI := S.e; let f := CommaMorphism.mk' (X := S.X) (Y := S.Y) S.r S.l S.w; f.left = S.l ∧ f.right = S.r
end OppositeCommaComponentValues
section CostructuredPostMapComparisonValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCoPoMaCoVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  E : Type
  [e : Leanify.Types.SmallCategory E]
  F : C ⥤ D
  G : D ⥤ E
  X : D
abbrev JFCoPoMaCoVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCoPoMaCoVlQData C
open Classical in
noncomputable abbrev JFCoPoMaCoVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCoPoMaCoVlQInputOf C) : Prop := letI := S.d; letI := S.e; let i := CostructuredArrow.postIsoMap₂ S.X S.F S.G; i.hom ≫ i.inv = 𝟙 _
end CostructuredPostMapComparisonValues
section CostructuredPreProjectionComparisonValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCoPrPjCoVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  E : Type
  [e : Leanify.Types.SmallCategory E]
  F : C ⥤ D
  G : D ⥤ E
  X : D
  Y : E
  u : G.obj X ⟶ Y
abbrev JFCoPrPjCoVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCoPrPjCoVlQData C
open Classical in
noncomputable abbrev JFCoPrPjCoVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCoPrPjCoVlQInputOf C) : Prop := letI := S.d; letI := S.e; let i := CostructuredArrow.map₂IsoPreEquivalenceInverseCompProj S.F S.G S.X S.Y S.u; i.hom ≫ i.inv = 𝟙 _
end CostructuredPreProjectionComparisonValues
section CostructuredTerminalIdentities
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCoTeIdUnVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  F : C ⥤ D
  [a : F.Full]
  [b : F.Faithful]
  X : C
abbrev JFCoTeIdUnVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCoTeIdUnVlQData C
open Classical in
noncomputable abbrev JFCoTeIdUnVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCoTeIdUnVlQInputOf C) : Prop := letI := S.d; letI := S.a; letI := S.b; let i := CostructuredArrow.mkIdTerminal (S := S.F) (Y := S.X); i.from (CostructuredArrow.mk (𝟙 (S.F.obj S.X))) = 𝟙 _
end CostructuredTerminalIdentities
section LocalizedAssociativityTransformations
open CategoryTheory CategoryTheory.Limits Opposite
structure JFLoAsTrVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  E : Type
  [e : Leanify.Types.SmallCategory E]
  H : Type
  [h : Leanify.Types.SmallCategory H]
  I : Type
  [i : Leanify.Types.SmallCategory I]
  J : Type
  [j : Leanify.Types.SmallCategory J]
  K : Type
  [k : Leanify.Types.SmallCategory K]
  T : Type
  [t : Leanify.Types.SmallCategory T]
  X : Type
  [x : Leanify.Types.SmallCategory X]
  Y : Type
  [y : Leanify.Types.SmallCategory Y]
  Z : Type
  [z : Leanify.Types.SmallCategory Z]
  R : Type
  [r : Leanify.Types.SmallCategory R]
  L : C ⥤ D
  M : E ⥤ H
  N : I ⥤ J
  W : MorphismProperty C
  V : MorphismProperty E
  U : MorphismProperty I
  [o : L.IsLocalization W]
  [p : M.IsLocalization V]
  [q : N.IsLocalization U]
  [a : W.ContainsIdentities]
  [b : V.ContainsIdentities]
  [s : U.ContainsIdentities]
  𝒜 : K ⥤ T
  ℬ : X ⥤ Y
  𝒟 : Z ⥤ R
  W₁ : MorphismProperty K
  W₂ : MorphismProperty X
  F₁ : C ⥤ E ⥤ K
  G : K ⥤ I ⥤ Z
  F : C ⥤ X ⥤ Z
  G₂ : E ⥤ I ⥤ X
  α : bifunctorComp₁₂ F₁ G ≅ bifunctorComp₂₃ F G₂
  F₁' : D ⥤ H ⥤ T
  G' : T ⥤ J ⥤ R
  F' : D ⥤ Y ⥤ R
  G₂' : H ⥤ J ⥤ Y
  [μ : Localization.Lifting₂ L M W V (F₁ ⋙ (Functor.whiskeringRight _ _ _).obj 𝒜) F₁']
  [ν : Localization.Lifting₂ 𝒜 N W₁ U (G ⋙ (Functor.whiskeringRight _ _ _).obj 𝒟) G']
  [ξ : Localization.Lifting₂ L ℬ W W₂ (F ⋙ (Functor.whiskeringRight _ _ _).obj 𝒟) F']
  [ρ : Localization.Lifting₂ M N V U (G₂ ⋙ (Functor.whiskeringRight _ _ _).obj ℬ) G₂']
abbrev JFLoAsTrVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFLoAsTrVlQData C
open Classical in
noncomputable abbrev JFLoAsTrVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLoAsTrVlQInputOf C) : Prop := letI := S.d; letI := S.e; letI := S.h; letI := S.i; letI := S.j; letI := S.k; letI := S.t; letI := S.x; letI := S.y; letI := S.z; letI := S.r; letI := S.o; letI := S.p; letI := S.q; letI := S.a; letI := S.b; letI := S.s; letI := S.μ; letI := S.ν; letI := S.ξ; letI := S.ρ; let i := Localization.associator S.L S.M S.N S.𝒜 S.ℬ S.𝒟 S.W S.V S.U S.W₁ S.W₂ S.α S.F₁' S.G' S.F' S.G₂'; i.hom ≫ i.inv = 𝟙 _
end LocalizedAssociativityTransformations
section AlgebraLimitActionValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFAlLgLiAcVaQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  T : CategoryTheory.Monad C
  F : D ⥤ Monad.Algebra T
  X : D
abbrev JFAlLgLiAcVaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFAlLgLiAcVaQData C
open Classical in
noncomputable abbrev JFAlLgLiAcVaQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFAlLgLiAcVaQInputOf C) : Prop := letI := S.d; (Monad.ForgetCreatesLimits.γ S.F).app S.X = (S.F.obj S.X).a
end AlgebraLimitActionValues
section AlgebraLiftedLimitValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFAlLgLiLiVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  T : CategoryTheory.Monad C
  F : D ⥤ Monad.Algebra T
  V : Cone (F ⋙ T.forget)
  t : IsLimit V
abbrev JFAlLgLiLiVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFAlLgLiLiVlQData C
open Classical in
noncomputable abbrev JFAlLgLiLiVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFAlLgLiLiVlQInputOf C) : Prop := letI := S.d; let i := Monad.ForgetCreatesLimits.liftedConeIsLimit S.F S.V S.t; ∀ j, i = j
end AlgebraLiftedLimitValues
section AlgebraLiftedColimitValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFAlLgLiCoVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  T : CategoryTheory.Monad C
  F : D ⥤ Monad.Algebra T
  V : Cocone (F ⋙ T.forget)
  t : IsColimit V
  [a : PreservesColimit (F ⋙ T.forget) T.toFunctor]
  [b : PreservesColimit ((F ⋙ T.forget) ⋙ T.toFunctor) T.toFunctor]
abbrev JFAlLgLiCoVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFAlLgLiCoVlQData C
open Classical in
noncomputable abbrev JFAlLgLiCoVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFAlLgLiCoVlQInputOf C) : Prop := letI := S.d; letI := S.a; letI := S.b; let i := Monad.ForgetCreatesColimits.liftedCoconeIsColimit S.V S.t; ∀ j, i = j
end AlgebraLiftedColimitValues
section BeckCoalgebraEqualizerLifts
open CategoryTheory CategoryTheory.Limits Opposite
structure JFBeCoEqLiVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  T : Comonad C
  X : Comonad.Coalgebra T
abbrev JFBeCoEqLiVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFBeCoEqLiVlQData C
open Classical in
noncomputable abbrev JFBeCoEqLiVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFBeCoEqLiVlQInputOf C) : Prop := (Comonad.beckCoalgebraEqualizer S.X).lift (Comonad.beckCoalgebraFork S.X) = 𝟙 _
end BeckCoalgebraEqualizerLifts
section UnderProjectionIdentityValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFUndPrIdVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  G : C ⥤ D
  X : D
  f : (Y : C) → X ⟶ G.obj Y
  h : ∀ {Y Z : C} (g : Y ⟶ Z), f Y ≫ G.map g = f Z
  A : C
abbrev JFUndPrIdVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFUndPrIdVlQData C
open Classical in
noncomputable abbrev JFUndPrIdVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFUndPrIdVlQInputOf C) : Prop := letI := S.d; (Functor.toUnderCompForget S.G S.X S.f S.h).hom.app S.A = 𝟙 (S.G.obj S.A)
end UnderProjectionIdentityValues
section OverProjectionIdentityValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFOvePrIdVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  G : C ⥤ D
  X : D
  f : (Y : C) → G.obj Y ⟶ X
  h : ∀ {Y Z : C} (g : Y ⟶ Z), G.map g ≫ f Z = f Y
  A : C
abbrev JFOvePrIdVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFOvePrIdVlQData C
open Classical in
noncomputable abbrev JFOvePrIdVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFOvePrIdVlQInputOf C) : Prop := letI := S.d; (Functor.toOverCompForget S.G S.X S.f S.h).hom.app S.A = 𝟙 (S.G.obj S.A)
end OverProjectionIdentityValues
section StructuredArrowProjectionIdentityValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFStrPrIdVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  E : Type
  [e : Leanify.Types.SmallCategory E]
  G : C ⥤ D
  F : D ⥤ E
  X : E
  f : (Y : C) → X ⟶ F.obj (G.obj Y)
  h : ∀ {Y Z : C} (g : Y ⟶ Z), f Y ≫ F.map (G.map g) = f Z
  A : C
abbrev JFStrPrIdVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFStrPrIdVlQData C
open Classical in
noncomputable abbrev JFStrPrIdVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFStrPrIdVlQInputOf C) : Prop := letI := S.d; letI := S.e; (Functor.toStructuredArrowCompProj S.G S.X S.F S.f S.h).hom.app S.A = 𝟙 (S.G.obj S.A)
end StructuredArrowProjectionIdentityValues
section CostructuredArrowProjectionIdentityValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCosPrIdVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  E : Type
  [e : Leanify.Types.SmallCategory E]
  G : C ⥤ D
  F : D ⥤ E
  X : E
  f : (Y : C) → F.obj (G.obj Y) ⟶ X
  h : ∀ {Y Z : C} (g : Y ⟶ Z), F.map (G.map g) ≫ f Z = f Y
  A : C
abbrev JFCosPrIdVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCosPrIdVlQData C
open Classical in
noncomputable abbrev JFCosPrIdVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCosPrIdVlQInputOf C) : Prop := letI := S.d; letI := S.e; (Functor.toCostructuredArrowCompProj S.G S.F S.X S.f S.h).hom.app S.A = 𝟙 (S.G.obj S.A)
end CostructuredArrowProjectionIdentityValues
section StructuredPostMapComparisonValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFStPoMaCoVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  E : Type
  [e : Leanify.Types.SmallCategory E]
  F : C ⥤ D
  G : D ⥤ E
  X : D
abbrev JFStPoMaCoVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFStPoMaCoVlQData C
open Classical in
noncomputable abbrev JFStPoMaCoVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFStPoMaCoVlQInputOf C) : Prop := letI := S.d; letI := S.e; let i := StructuredArrow.postIsoMap₂ S.X S.F S.G; i.hom ≫ i.inv = 𝟙 _
end StructuredPostMapComparisonValues
section StructuredPreProjectionComparisonValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFStPrPjCoVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  E : Type
  [e : Leanify.Types.SmallCategory E]
  F : C ⥤ D
  G : D ⥤ E
  X : D
  Y : E
  u : Y ⟶ G.obj X
  H : C ⥤ E
  α : F ⋙ G ⟶ H
abbrev JFStPrPjCoVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFStPrPjCoVlQData C
open Classical in
noncomputable abbrev JFStPrPjCoVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFStPrPjCoVlQInputOf C) : Prop := letI := S.d; letI := S.e; let i := StructuredArrow.map₂IsoPreEquivalenceInverseCompProj S.X S.Y S.u S.α; i.hom ≫ i.inv = 𝟙 _
end StructuredPreProjectionComparisonValues
section StructuredPreMapComparisonValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFStPrMaCoVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  E : Type
  [e : Leanify.Types.SmallCategory E]
  F : C ⥤ D
  G : D ⥤ E
  X : E
abbrev JFStPrMaCoVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFStPrMaCoVlQData C
open Classical in
noncomputable abbrev JFStPrMaCoVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFStPrMaCoVlQInputOf C) : Prop := letI := S.d; letI := S.e; let i := StructuredArrow.preIsoMap₂ S.X S.F S.G; i.hom ≫ i.inv = 𝟙 _
end StructuredPreMapComparisonValues
section StructuredMapComparisonValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFStMaCoVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  F : C ⥤ D
  X : D
  Y : D
  f : X ⟶ Y
abbrev JFStMaCoVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFStMaCoVlQData C
open Classical in
noncomputable abbrev JFStMaCoVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFStMaCoVlQInputOf C) : Prop := letI := S.d; let i := StructuredArrow.mapIsoMap₂ (T := S.F) S.f; i.hom ≫ i.inv = 𝟙 _
end StructuredMapComparisonValues
section StructuredInitialIdentities
open CategoryTheory CategoryTheory.Limits Opposite
structure JFStInIdUnVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  F : C ⥤ D
  [a : F.Full]
  [b : F.Faithful]
  X : C
abbrev JFStInIdUnVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFStInIdUnVlQData C
open Classical in
noncomputable abbrev JFStInIdUnVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFStInIdUnVlQInputOf C) : Prop := letI := S.d; letI := S.a; letI := S.b; let i := StructuredArrow.mkIdInitial (T := S.F) (Y := S.X); i.to (StructuredArrow.mk (𝟙 (S.F.obj S.X))) = 𝟙 _
end StructuredInitialIdentities
section StructuredOppositeEquivalenceUnitValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFStOpEqUnVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  F : C ⥤ D
  X : D
abbrev JFStOpEqUnVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFStOpEqUnVlQData C
open Classical in
noncomputable abbrev JFStOpEqUnVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFStOpEqUnVlQInputOf C) : Prop := letI := S.d; let i := (structuredArrowOpEquivalence S.F S.X).unitIso; i.hom ≫ i.inv = 𝟙 _
end StructuredOppositeEquivalenceUnitValues
section CostructuredOppositeEquivalenceUnitValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCsOpEqUnVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  F : C ⥤ D
  X : D
abbrev JFCsOpEqUnVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCsOpEqUnVlQData C
open Classical in
noncomputable abbrev JFCsOpEqUnVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCsOpEqUnVlQInputOf C) : Prop := letI := S.d; let i := (costructuredArrowOpEquivalence S.F S.X).unitIso; i.hom ≫ i.inv = 𝟙 _
end CostructuredOppositeEquivalenceUnitValues
section StructuredDiscreteUnitValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFStDiUnVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  T : Type
  [a : Subsingleton T]
  F : C ⥤ Discrete T
  t : T
abbrev JFStDiUnVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFStDiUnVlQData C
open Classical in
noncomputable abbrev JFStDiUnVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFStDiUnVlQInputOf C) : Prop := letI := S.a; let i := (Discrete.structuredArrowEquivalenceOfUnique S.F S.t).unitIso; i.hom ≫ i.inv = 𝟙 _
end StructuredDiscreteUnitValues
section CostructuredDiscreteUnitValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCsDiUnVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  T : Type
  [a : Subsingleton T]
  F : C ⥤ Discrete T
  t : T
abbrev JFCsDiUnVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCsDiUnVlQData C
open Classical in
noncomputable abbrev JFCsDiUnVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCsDiUnVlQInputOf C) : Prop := letI := S.a; let i := (Discrete.costructuredArrowEquivalenceOfUnique S.F S.t).unitIso; i.hom ≫ i.inv = 𝟙 _
end CostructuredDiscreteUnitValues
section LeftExtensionIsoUnitValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFStExIsUnVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  E : Type
  [e : Leanify.Types.SmallCategory E]
  L : C ⥤ D
  F : C ⥤ E
  G : C ⥤ E
  i : F ≅ G
abbrev JFStExIsUnVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFStExIsUnVlQData C
open Classical in
noncomputable abbrev JFStExIsUnVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFStExIsUnVlQInputOf C) : Prop := letI := S.d; letI := S.e; let i := (Functor.leftExtensionEquivalenceOfIso₂ S.L S.i).unitIso; i.hom ≫ i.inv = 𝟙 _
end LeftExtensionIsoUnitValues
section RightExtensionIsoUnitValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCsExIsUnVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  E : Type
  [e : Leanify.Types.SmallCategory E]
  L : C ⥤ D
  F : C ⥤ E
  G : C ⥤ E
  i : F ≅ G
abbrev JFCsExIsUnVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCsExIsUnVlQData C
open Classical in
noncomputable abbrev JFCsExIsUnVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCsExIsUnVlQInputOf C) : Prop := letI := S.d; letI := S.e; let i := (Functor.rightExtensionEquivalenceOfIso₂ S.L S.i).unitIso; i.hom ≫ i.inv = 𝟙 _
end RightExtensionIsoUnitValues
section DiagonalLeftProjectionUnitValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFStDiPrUnVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  Y : C
abbrev JFStDiPrUnVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFStDiPrUnVlQData C
open Classical in
noncomputable abbrev JFStDiPrUnVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFStDiPrUnVlQInputOf C) : Prop := let i := (StructuredArrow.ofDiagEquivalence (S.X, S.Y)).unitIso; i.hom ≫ i.inv = 𝟙 _
end DiagonalLeftProjectionUnitValues
section DiagonalRightProjectionUnitValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCsDiPrUnVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  Y : C
abbrev JFCsDiPrUnVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCsDiPrUnVlQData C
open Classical in
noncomputable abbrev JFCsDiPrUnVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCsDiPrUnVlQInputOf C) : Prop := let i := (StructuredArrow.ofDiagEquivalence' (S.X, S.Y)).unitIso; i.hom ≫ i.inv = 𝟙 _
end DiagonalRightProjectionUnitValues
section StructuredProjectionEquivalenceUnitValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFStPrEqUnVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  F : C ⥤ D
  X : C
  Y : D
abbrev JFStPrEqUnVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFStPrEqUnVlQData C
open Classical in
noncomputable abbrev JFStPrEqUnVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFStPrEqUnVlQInputOf C) : Prop := letI := S.d; let i := (StructuredArrow.ofStructuredArrowProjEquivalence S.F S.Y S.X).unitIso; i.hom ≫ i.inv = 𝟙 _
end StructuredProjectionEquivalenceUnitValues
section LocalizationsEquivalenceUnitValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFLocsEqUnVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  E : Type
  [e : Leanify.Types.SmallCategory E]
  H : Type
  [h : Leanify.Types.SmallCategory H]
  L : C ⥤ D
  W : MorphismProperty C
  [a : L.IsLocalization W]
  M : E ⥤ H
  V : MorphismProperty E
  [b : M.IsLocalization V]
  G : C ⥤ H
  P : D ⥤ H
  [u : Localization.Lifting L W G P]
  F : E ⥤ D
  Q : H ⥤ D
  [v : Localization.Lifting M V F Q]
  α : G ⋙ Q ≅ L
  β : F ⋙ P ≅ M
abbrev JFLocsEqUnVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFLocsEqUnVlQData C
open Classical in
noncomputable abbrev JFLocsEqUnVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLocsEqUnVlQInputOf C) : Prop := letI := S.d; letI := S.e; letI := S.h; letI := S.a; letI := S.b; letI := S.u; letI := S.v; let i := (Localization.equivalence S.L S.W S.M S.V S.G S.P S.F S.Q S.α S.β).unitIso; i.hom ≫ i.inv = 𝟙 _
end LocalizationsEquivalenceUnitValues
section LawfulKleisliCategoryValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFLaKlCaVlQInputOf where
  m : Type → Type
  [a : _root_.Monad m]
  [b : LawfulMonad m]
  X : Type
open Classical in
noncomputable abbrev JFLaKlCaVlQLawOf (S : JFLaKlCaVlQInputOf) : Prop := letI := S.a; letI := S.b; ((kleisliCatEquivKleisli S.m).functor.obj (KleisliCat.mk S.m S.X)).of = S.X
end LawfulKleisliCategoryValues
section EquivalenceAdjunctionRecoveryValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFEqAdReVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  G : C ⥤ D
  [a : G.IsEquivalence]
  X : C
abbrev JFEqAdReVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFEqAdReVlQData C
open Classical in
noncomputable abbrev JFEqAdReVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFEqAdReVlQInputOf C) : Prop := letI := S.d; letI := S.a; let i := (Functor.adjunction S.G).homEquiv S.X (S.G.obj S.X); i.symm (i (𝟙 _)) = 𝟙 _
end EquivalenceAdjunctionRecoveryValues
section StructuredInitialAdjunctionRecoveryValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFStInAdReVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  G : D ⥤ C
  [a : ∀ X, HasInitial (StructuredArrow X G)]
  X : C
abbrev JFStInAdReVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFStInAdReVlQData C
open Classical in
noncomputable abbrev JFStInAdReVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFStInAdReVlQInputOf C) : Prop := letI := S.d; letI := S.a; let i := (adjunctionOfStructuredArrowInitials S.G).homEquiv S.X ((leftAdjointOfStructuredArrowInitials S.G).obj S.X); i.symm (i (𝟙 _)) = 𝟙 _
end StructuredInitialAdjunctionRecoveryValues
section CostructuredTerminalAdjunctionRecoveryValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCoTeAdReVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  G : C ⥤ D
  [a : ∀ X, HasTerminal (CostructuredArrow G X)]
  X : C
abbrev JFCoTeAdReVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCoTeAdReVlQData C
open Classical in
noncomputable abbrev JFCoTeAdReVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCoTeAdReVlQInputOf C) : Prop := letI := S.d; letI := S.a; let i := (adjunctionOfCostructuredArrowTerminals S.G).homEquiv S.X (S.G.obj S.X); i.symm (i (𝟙 _)) = 𝟙 _
end CostructuredTerminalAdjunctionRecoveryValues
section KleisliTriangleRecoveryValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFKlTrReVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  T : CategoryTheory.Monad C
  X : C
abbrev JFKlTrReVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFKlTrReVlQData C
open Classical in
noncomputable abbrev JFKlTrReVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFKlTrReVlQInputOf C) : Prop := let i := (Kleisli.Adjunction.adj S.T).homEquiv S.X ((Kleisli.Adjunction.toKleisli S.T).obj S.X); i.symm (i (𝟙 _)) = 𝟙 _
end KleisliTriangleRecoveryValues
section InitialAdjointArrowValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFInAdArVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  F : C ⥤ D
  G : D ⥤ C
  h : F ⊣ G
  X : C
abbrev JFInAdArVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFInAdArVlQData C
open Classical in
noncomputable abbrev JFInAdArVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFInAdArVlQInputOf C) : Prop := letI := S.d; (mkInitialOfLeftAdjoint S.G S.h S.X).to (StructuredArrow.mk (S.h.unit.app S.X)) = 𝟙 _
end InitialAdjointArrowValues
section TerminalAdjointArrowValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFTeAdArVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  F : C ⥤ D
  G : D ⥤ C
  h : F ⊣ G
  X : D
abbrev JFTeAdArVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFTeAdArVlQData C
open Classical in
noncomputable abbrev JFTeAdArVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFTeAdArVlQInputOf C) : Prop := letI := S.d; (mkTerminalOfRightAdjoint S.G S.h S.X).from (CostructuredArrow.mk (S.h.counit.app S.X)) = 𝟙 _
end TerminalAdjointArrowValues
section RegularCounitCoequalizerValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFReCuCoVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  F : C ⥤ D
  G : D ⥤ C
  h : F ⊣ G
  a : ∀ X, RegularEpi (h.counit.app X)
  X : D
abbrev JFReCuCoVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFReCuCoVlQData C
open Classical in
noncomputable abbrev JFReCuCoVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFReCuCoVlQInputOf C) : Prop := letI := S.d; let i := LiftLeftAdjoint.counitCoequalises S.h S.a S.X; ∀ j, i = j
end RegularCounitCoequalizerValues
section TransfiniteIterationDiagrams
open CategoryTheory CategoryTheory.Limits Opposite
structure JFTfItDiVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  I : MorphismProperty C
  κ : Cardinal.{0}
  [a : Fact κ.IsRegular]
  [b : OrderBot κ.ord.ToType]
  [u : I.IsCardinalForSmallObjectArgument κ]
abbrev JFTfItDiVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFTfItDiVlQData C
open Classical in
noncomputable abbrev JFTfItDiVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFTfItDiVlQInputOf C) : Prop := letI := S.a; letI := S.b; letI := S.u; (SmallObject.transfiniteCompositionOfShapeSuccStructPropιIteration S.I S.κ).F = SmallObject.iterationFunctor S.I S.κ
end TransfiniteIterationDiagrams
section TransfiniteTargetInclusions
open CategoryTheory CategoryTheory.Limits Opposite
structure JFTfTaInVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  I : MorphismProperty C
  κ : Cardinal.{0}
  [a : Fact κ.IsRegular]
  [b : OrderBot κ.ord.ToType]
  [u : I.IsCardinalForSmallObjectArgument κ]
  f : Arrow C
  j : κ.ord.ToType
abbrev JFTfTaInVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFTfTaInVlQData C
open Classical in
noncomputable abbrev JFTfTaInVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFTfTaInVlQInputOf C) : Prop := letI := S.a; letI := S.b; letI := S.u; (SmallObject.iterationFunctorObjObjRightIso S.I S.κ S.f S.j).hom ≫ ((SmallObject.ιIteration S.I S.κ).app S.f).right = (SmallObject.transfiniteCompositionOfShapeιIterationAppRight S.I S.κ S.f).incl.app S.j
end TransfiniteTargetInclusions
section TransfiniteSuccessorTargets
open CategoryTheory CategoryTheory.Limits Opposite
structure JFTfSuTaVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  I : MorphismProperty C
  κ : Cardinal.{0}
  [a : Fact κ.IsRegular]
  [b : OrderBot κ.ord.ToType]
  [u : I.IsCardinalForSmallObjectArgument κ]
  f : Arrow C
  j : κ.ord.ToType
abbrev JFTfSuTaVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFTfSuTaVlQData C
open Classical in
noncomputable abbrev JFTfSuTaVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFTfSuTaVlQInputOf C) : Prop := letI := S.a; letI := S.b; letI := S.u; (SmallObject.iterationFunctorMapSuccAppArrowIso S.I S.κ S.f S.j).hom.right.right ≫ (((SmallObject.iterationFunctor S.I S.κ).map (homOfLE (Order.le_succ S.j))).app S.f).right = 𝟙 _
end TransfiniteSuccessorTargets
section TransfiniteFunctorialFactorizations
open CategoryTheory CategoryTheory.Limits Opposite
structure JFTfFuFaVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  I : MorphismProperty C
  κ : Cardinal.{0}
  [a : Fact κ.IsRegular]
  [b : OrderBot κ.ord.ToType]
  [u : I.IsCardinalForSmallObjectArgument κ]
  f : Arrow C
abbrev JFTfFuFaVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFTfFuFaVlQData C
open Classical in
noncomputable abbrev JFTfFuFaVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFTfFuFaVlQInputOf C) : Prop := letI := S.a; letI := S.b; letI := S.u; let d := SmallObject.functorialFactorizationData S.I S.κ; d.i.app S.f ≫ d.p.app S.f = S.f.hom
end TransfiniteFunctorialFactorizations
section TransfiniteCellSuccessorComparisons
open CategoryTheory CategoryTheory.Limits Opposite
structure JFTfCeSuCoVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  I : MorphismProperty C
  κ : Cardinal.{0}
  [a : Fact κ.IsRegular]
  [b : OrderBot κ.ord.ToType]
  [u : I.IsCardinalForSmallObjectArgument κ]
  f : Arrow C
  j : κ.ord.ToType
abbrev JFTfCeSuCoVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFTfCeSuCoVlQData C
open Classical in
noncomputable abbrev JFTfCeSuCoVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFTfCeSuCoVlQInputOf C) : Prop := letI := S.a; letI := S.b; letI := S.u; let i := SmallObject.relativeCellComplexιObjFObjSuccIso S.I S.κ S.f.hom S.j; i.hom ≫ i.inv = 𝟙 ((SmallObject.relativeCellComplexιObj S.I S.κ S.f.hom).F.obj (Order.succ S.j))
end TransfiniteCellSuccessorComparisons
section SuccessorCellPushoutSquares
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSuCePuSqVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  I : MorphismProperty C
  κ : Cardinal.{0}
  [a : Fact κ.IsRegular]
  [b : OrderBot κ.ord.ToType]
  [u : I.IsCardinalForSmallObjectArgument κ]
  F : Arrow C ⥤ Arrow C
  G : Arrow C ⥤ Arrow C
  φ : F ⟶ G
  h : (SmallObject.succStruct I κ).prop φ
  f : Arrow C
abbrev JFSuCePuSqVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSuCePuSqVlQData C
open Classical in
noncomputable abbrev JFSuCePuSqVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSuCePuSqVlQInputOf C) : Prop := letI := S.a; letI := S.b; letI := S.u; let d := SmallObject.attachCellsOfSuccStructProp S.I S.κ S.h S.f; d.g₁ ≫ (S.φ.app S.f).left = d.m ≫ d.g₂
end SuccessorCellPushoutSquares
section CellFamilyPushoutProjections
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCeFaPuPjVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  I : Type
  A : I → C
  B : I → C
  f : ∀ i, A i ⟶ B i
  X : C
  Y : C
  p : X ⟶ Y
  [a : HasColimitsOfShape (Discrete (SmallObject.FunctorObjIndex f p)) C]
  [b : HasPushout (SmallObject.functorObjTop f p) (SmallObject.functorObjLeft f p)]
abbrev JFCeFaPuPjVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCeFaPuPjVlQData C
open Classical in
noncomputable abbrev JFCeFaPuPjVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCeFaPuPjVlQInputOf C) : Prop := letI := S.a; letI := S.b; SmallObject.ρFunctorObj S.f S.p ≫ SmallObject.πFunctorObj S.f S.p = SmallObject.π'FunctorObj S.f S.p
end CellFamilyPushoutProjections
section OrthogonalStepCoequalizations
open CategoryTheory CategoryTheory.Limits Opposite
structure JFOrStCoVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  W : MorphismProperty C
  Z : C
  [a : HasPushouts C]
  [b : ∀ X, HasCoproduct (OrthogonalReflection.D₁.obj₁ (W := W) (Z := X))]
  [d : ∀ X, HasCoproduct (OrthogonalReflection.D₁.obj₂ (W := W) (Z := X))]
  [e : ∀ X, HasMulticoequalizer (OrthogonalReflection.D₂.multispanIndex W X)]
  X : C
  Y : C
  f : X ⟶ Y
  hf : W f
  g : Y ⟶ OrthogonalReflection.step W Z
  h : Y ⟶ OrthogonalReflection.step W Z
  w : f ≫ g = f ≫ h
abbrev JFOrStCoVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFOrStCoVlQData C
open Classical in
noncomputable abbrev JFOrStCoVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFOrStCoVlQInputOf C) : Prop := letI := S.a; letI := S.b; letI := S.d; letI := S.e; S.g ≫ OrthogonalReflection.fromStep S.W S.Z = S.h ≫ OrthogonalReflection.fromStep S.W S.Z
end OrthogonalStepCoequalizations
section OrthogonalIterationComparisons
open CategoryTheory CategoryTheory.Limits Opposite
structure JFOrItCoVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  W : MorphismProperty C
  Z : C
  [a : HasPushouts C]
  [b : ∀ X, HasCoproduct (OrthogonalReflection.D₁.obj₁ (W := W) (Z := X))]
  [d : ∀ X, HasCoproduct (OrthogonalReflection.D₁.obj₂ (W := W) (Z := X))]
  [e : ∀ X, HasMulticoequalizer (OrthogonalReflection.D₂.multispanIndex W X)]
  κ : Cardinal.{0}
  [u : OrderBot κ.ord.ToType]
  [v : HasIterationOfShape κ.ord.ToType C]
  [z : Fact κ.IsRegular]
  j : κ.ord.ToType
abbrev JFOrItCoVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFOrItCoVlQData C
open Classical in
noncomputable abbrev JFOrItCoVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFOrItCoVlQInputOf C) : Prop := letI := S.a; letI := S.b; letI := S.d; letI := S.e; letI := S.u; letI := S.v; letI := S.z; (OrthogonalReflection.transfiniteCompositionOfShapeReflection S.W S.Z S.κ).F.map (homOfLE (Order.le_succ S.j)) = OrthogonalReflection.toSucc S.W ((OrthogonalReflection.iteration S.W S.Z S.κ).obj S.j) ≫ (OrthogonalReflection.iterationObjSuccIso S.W S.Z S.κ S.j).inv
end OrthogonalIterationComparisons
section OrthogonalCorepresentationValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFOrCoReVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  W : MorphismProperty C
  Z : C
  [a : HasPushouts C]
  [b : ∀ X, HasCoproduct (OrthogonalReflection.D₁.obj₁ (W := W) (Z := X))]
  [d : ∀ X, HasCoproduct (OrthogonalReflection.D₁.obj₂ (W := W) (Z := X))]
  [e : ∀ X, HasMulticoequalizer (OrthogonalReflection.D₂.multispanIndex W X)]
  κ : Cardinal.{0}
  [u : OrderBot κ.ord.ToType]
  [v : HasIterationOfShape κ.ord.ToType C]
  [z : Fact κ.IsRegular]
  h : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), W f → IsCardinalPresentable X κ ∧ IsCardinalPresentable Y κ
  A : W.isLocal.FullSubcategory
abbrev JFOrCoReVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFOrCoReVlQData C
open Classical in
noncomputable abbrev JFOrCoReVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFOrCoReVlQInputOf C) : Prop := letI := S.a; letI := S.b; letI := S.d; letI := S.e; letI := S.u; letI := S.v; letI := S.z; let i := (OrthogonalReflection.corepresentableBy S.Z S.h).homEquiv (Y := S.A); ∀ x, i.symm (i x) = x
end OrthogonalCorepresentationValues
section ChosenEffectivePresentationValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFChEfPrVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  F : C ⥤ D
  [a : F.EffectivelyEnough]
  X : D
abbrev JFChEfPrVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFChEfPrVlQData C
open Classical in
noncomputable abbrev JFChEfPrVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFChEfPrVlQInputOf C) : Prop := letI := S.d; letI := S.a; EffectiveEpi (S.F.effectiveEpiOver S.X : S.F.effectiveEpiOverObj S.X ⟶ S.X)
end ChosenEffectivePresentationValues
section EquivalencePresentationValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFEqPrEfVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  e : C ≌ D
  X : D
abbrev JFEqPrEfVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFEqPrEfVlQData C
open Classical in
noncomputable abbrev JFEqPrEfVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFEqPrEfVlQInputOf C) : Prop := letI := S.d; (Functor.equivalenceEffectivePresentation S.e S.X).f = S.e.counit.app S.X
end EquivalencePresentationValues
section InducedZeroShiftComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFInZeShCmVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  E : Type
  [e : Leanify.Types.SmallCategory E]
  M : Type
  [a : AddMonoid M]
  [b : HasShift C M]
  L : C ⥤ D
  G : C ⥤ E
  [u : G.ShiftSequence M]
  P : M → D ⥤ E
  β : ∀ m, L ⋙ P m ≅ G.shift m
  [v : ((Functor.whiskeringLeft C D E).obj L).Full]
  [w : ((Functor.whiskeringLeft C D E).obj L).Faithful]
  X : C
  F : D ⥤ E
  i : L ⋙ F ≅ G
abbrev JFInZeShCmVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFInZeShCmVlQData C
open Classical in
noncomputable abbrev JFInZeShCmVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFInZeShCmVlQInputOf C) : Prop := letI := S.d; letI := S.e; letI := S.a; letI := S.b; letI := S.u; letI := S.v; letI := S.w; (Functor.ShiftSequence.induced.isoZero S.i S.M S.P S.β).hom.app (S.L.obj S.X) = (S.β 0).hom.app S.X ≫ (S.G.isoShiftZero S.M).hom.app S.X ≫ S.i.inv.app S.X
end InducedZeroShiftComponents
section InducedSequenceShiftComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFInSeShCmVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  E : Type
  [e : Leanify.Types.SmallCategory E]
  M : Type
  [a : AddMonoid M]
  [b : HasShift C M]
  L : C ⥤ D
  G : C ⥤ E
  [u : G.ShiftSequence M]
  P : M → D ⥤ E
  β : ∀ m, L ⋙ P m ≅ G.shift m
  [v : ((Functor.whiskeringLeft C D E).obj L).Full]
  [w : ((Functor.whiskeringLeft C D E).obj L).Faithful]
  X : C
  [y : HasShift D M]
  [z : L.CommShift M]
  n : M
  i : M
  j : M
  h : n + i = j
abbrev JFInSeShCmVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFInSeShCmVlQData C
open Classical in
noncomputable abbrev JFInSeShCmVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFInSeShCmVlQInputOf C) : Prop := letI := S.d; letI := S.e; letI := S.a; letI := S.b; letI := S.u; letI := S.v; letI := S.w; letI := S.y; letI := S.z; (Functor.ShiftSequence.induced.shiftIso S.L S.G S.M S.P S.β S.n S.i S.j S.h).hom.app (S.L.obj S.X) = (S.P S.i).map ((S.L.commShiftIso S.n).inv.app S.X) ≫ (S.β S.i).hom.app (S.X⟦S.n⟧) ≫ (S.G.shiftIso S.n S.i S.j S.h).hom.app S.X ≫ (S.β S.j).inv.app S.X
end InducedSequenceShiftComponents
section PrecomposedDerivedShiftComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPrDeShCmVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  E : Type
  [e : Leanify.Types.SmallCategory E]
  M : Type
  [a : AddGroup M]
  L : C ⥤ D
  F : C ⥤ E
  G : D ⥤ E
  α : F ⟶ L ⋙ G
  i : M
  X : C
  [b : HasShift C M]
  [u : HasShift D M]
  [v : L.CommShift M]
abbrev JFPrDeShCmVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFPrDeShCmVlQData C
open Classical in
noncomputable abbrev JFPrDeShCmVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPrDeShCmVlQInputOf C) : Prop := letI := S.d; letI := S.e; letI := S.a; letI := S.b; letI := S.u; letI := S.v; (Functor.IsRightDerivedFunctor.precomposeShiftNatTrans S.G S.α S.i).app S.X = S.α.app (S.X⟦S.i⟧) ≫ S.G.map ((S.L.commShiftIso S.i).hom.app S.X)
end PrecomposedDerivedShiftComponents
section PostcomposedDerivedShiftComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPoDeShCmVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  E : Type
  [e : Leanify.Types.SmallCategory E]
  M : Type
  [a : AddGroup M]
  L : C ⥤ D
  F : C ⥤ E
  G : D ⥤ E
  α : F ⟶ L ⋙ G
  i : M
  X : C
  [b : HasShift E M]
abbrev JFPoDeShCmVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFPoDeShCmVlQData C
open Classical in
noncomputable abbrev JFPoDeShCmVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPoDeShCmVlQInputOf C) : Prop := letI := S.d; letI := S.e; letI := S.a; letI := S.b; (Functor.IsRightDerivedFunctor.postcomposeShiftNatTrans S.G S.α S.i).app S.X = (S.α.app S.X)⟦S.i⟧'
end PostcomposedDerivedShiftComponents
section SingleFunctorLiftedShifts
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSiFuLiShVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  E : Type
  [e : Leanify.Types.SmallCategory E]
  M : Type
  [a : AddMonoid M]
  [b : HasShift D M]
  [u : HasShift E M]
  F : SingleFunctors C E M
  G : D ⥤ E
  [v : G.CommShift M]
  [w : G.Full]
  [x : G.Faithful]
  P : M → C ⥤ D
  β : ∀ i, P i ⋙ G ≅ F.functor i
  n : M
  i : M
  j : M
  h : n + i = j
abbrev JFSiFuLiShVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSiFuLiShVlQData C
open Classical in
noncomputable abbrev JFSiFuLiShVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSiFuLiShVlQInputOf C) : Prop := letI := S.d; letI := S.e; letI := S.a; letI := S.b; letI := S.u; letI := S.v; letI := S.w; letI := S.x; let u := SingleFunctors.lift.shiftIso S.β S.n S.i S.j S.h; u.hom ≫ u.inv = 𝟙 _
end SingleFunctorLiftedShifts
section LeftAdjointConjugateShifts
open CategoryTheory CategoryTheory.Limits Opposite
structure JFLeAdCoShVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  M : Type
  [a : AddGroup M]
  [b : HasShift C M]
  [u : HasShift D M]
  F : C ⥤ D
  G : D ⥤ C
  q : F ⊣ G
  i : M
  j : M
  [z : G.CommShift M]
  h : i + j = 0
abbrev JFLeAdCoShVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFLeAdCoShVlQData C
open Classical in
noncomputable abbrev JFLeAdCoShVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLeAdCoShVlQInputOf C) : Prop := letI := S.d; letI := S.a; letI := S.b; letI := S.u; letI := S.z; let i := Adjunction.LeftAdjointCommShift.iso' S.q S.i S.j S.h; i.hom ≫ i.inv = 𝟙 _
end LeftAdjointConjugateShifts
section RightAdjointConjugateShifts
open CategoryTheory CategoryTheory.Limits Opposite
structure JFRiAdCoShVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  M : Type
  [a : AddGroup M]
  [b : HasShift C M]
  [u : HasShift D M]
  F : C ⥤ D
  G : D ⥤ C
  q : F ⊣ G
  i : M
  j : M
  [z : F.CommShift M]
  h : j + i = 0
abbrev JFRiAdCoShVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFRiAdCoShVlQData C
open Classical in
noncomputable abbrev JFRiAdCoShVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFRiAdCoShVlQInputOf C) : Prop := letI := S.d; letI := S.a; letI := S.b; letI := S.u; letI := S.z; let i := Adjunction.RightAdjointCommShift.iso' S.q S.i S.j S.h; i.hom ≫ i.inv = 𝟙 _
end RightAdjointConjugateShifts
section DialecticaArrowTensorComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFDiTeCmVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  [a : HasFiniteProducts C]
  [b : HasPullbacks C]
  X : Dial C
  Y : Dial C
  U : Dial C
  V : Dial C
  f : X ⟶ Y
  g : U ⟶ V
abbrev JFDiTeCmVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFDiTeCmVlQData C
open Classical in
noncomputable abbrev JFDiTeCmVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFDiTeCmVlQInputOf C) : Prop := letI := S.a; letI := S.b; (Dial.tensorHomImpl S.f S.g).f = Limits.prod.map S.f.f S.g.f
end DialecticaArrowTensorComponents
section OppositeSquareInverseValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFOpSqInVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  E : Type
  [e : Leanify.Types.SmallCategory E]
  H : Type
  [h : Leanify.Types.SmallCategory H]
  T : C ⥤ D
  L : C ⥤ E
  R : D ⥤ H
  B : E ⥤ H
  w : TwoSquare T L R B
  X : Eᵒᵖ
  Y : Dᵒᵖ
  g : B.op.obj X ⟶ R.op.obj Y
abbrev JFOpSqInVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFOpSqInVlQData C
open Classical in
noncomputable abbrev JFOpSqInVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFOpSqInVlQInputOf C) : Prop := letI := S.d; letI := S.e; letI := S.h; (S.w.structuredArrowRightwardsOpEquivalence S.g).inverse = TwoSquare.structuredArrowRightwardsOpEquivalence.inverse S.w S.g
end OppositeSquareInverseValues
section RestrictedPushoutCompositionValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFRePuCoVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  P : MorphismProperty C
  Q : MorphismProperty C
  [a : Q.IsMultiplicative]
  X : C
  Y : C
  f : X ⟶ Y
  Z : C
  g : Y ⟶ Z
  [b : P.IsStableUnderCobaseChangeAlong f]
  [c : P.IsStableUnderCobaseChangeAlong g]
  [d : P.HasPushoutsAlong f]
  [e : P.HasPushoutsAlong g]
  [u : Q.RespectsIso]
  [v : Q.IsStableUnderCobaseChange]
abbrev JFRePuCoVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFRePuCoVlQData C
open Classical in
noncomputable abbrev JFRePuCoVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFRePuCoVlQInputOf C) : Prop := letI := S.a; letI := S.b; letI := S.c; letI := S.d; letI := S.e; letI := S.u; letI := S.v; let i := MorphismProperty.Under.pushoutComp (P := S.P) (Q := S.Q) S.f S.g (S.f ≫ S.g) rfl; i.hom ≫ i.inv = 𝟙 _
end RestrictedPushoutCompositionValues
section RestrictedPushoutAdjunctionValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFRePuAdVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  P : MorphismProperty C
  Q : MorphismProperty C
  [a : Q.IsMultiplicative]
  X : C
  Y : C
  f : X ⟶ Y
  [b : P.IsStableUnderComposition]
  [c : Q.IsStableUnderCobaseChange]
  [d : P.HasPushoutsAlong f]
  [e : P.IsStableUnderCobaseChangeAlong f]
  [w : Q.HasOfPrecompProperty Q]
  u : P f
  v : Q f
  A : P.Under Q X
  B : P.Under Q Y
abbrev JFRePuAdVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFRePuAdVlQData C
open Classical in
noncomputable abbrev JFRePuAdVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFRePuAdVlQInputOf C) : Prop := letI := S.a; letI := S.b; letI := S.c; letI := S.d; letI := S.e; letI := S.w; let i := (MorphismProperty.Under.mapPushoutAdj S.P S.Q S.f S.u S.v).homEquiv S.A S.B; ∀ x, i.symm (i x) = x
end RestrictedPushoutAdjunctionValues
section RestrictedPullbackMapNaturality
open CategoryTheory CategoryTheory.Limits Opposite
structure JFRePlMaNaVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  P : MorphismProperty C
  Q : MorphismProperty C
  [a : Q.IsMultiplicative]
  X : C
  Y : C
  f : X ⟶ Y
  Z : C
  g : Y ⟶ Z
  [b : P.IsStableUnderComposition]
  [c : P.IsStableUnderBaseChangeAlong f]
  [d : P.IsStableUnderBaseChangeAlong g]
  [e : Q.IsStableUnderBaseChange]
  [w : HasPullbacks C]
  u : P f
  v : Q f
  A : P.Over Q Z
  B : P.Over Q Z
  h : A ⟶ B
abbrev JFRePlMaNaVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFRePlMaNaVlQData C
open Classical in
noncomputable abbrev JFRePlMaNaVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFRePlMaNaVlQInputOf C) : Prop := letI := S.a; letI := S.b; letI := S.c; letI := S.d; letI := S.e; letI := S.w; let i := MorphismProperty.Over.pullbackMapHomPullback S.f S.u S.v S.g (S.f ≫ S.g) rfl; let F := MorphismProperty.Over.pullback S.P S.Q (S.f ≫ S.g) ⋙ MorphismProperty.Over.map S.Q S.u; F.map S.h ≫ i.app S.B = i.app S.A ≫ (MorphismProperty.Over.pullback S.P S.Q S.g).map S.h
end RestrictedPullbackMapNaturality
section SeparatingComplexFamilies
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSeCoFaVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  I : Type
  c : ComplexShape I
  [a : c.HasNoLoop]
  [b : HasZeroMorphisms C]
  [u : HasZeroObject C]
  J : Type
  X : J → C
  h : ObjectProperty.IsSeparating (.ofObj X)
abbrev JFSeCoFaVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSeCoFaVlQData C
open Classical in
noncomputable abbrev JFSeCoFaVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSeCoFaVlQInputOf C) : Prop := letI := S.a; letI := S.b; letI := S.u; ObjectProperty.IsSeparating (.ofObj (HomologicalComplex.separatingFamily S.c S.X))
end SeparatingComplexFamilies
section ChosenSliceProductValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFChSlPrVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  Y : Over X
  Z : Over X
  [a : ChosenPullbacksAlong Z.hom]
abbrev JFChSlPrVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFChSlPrVlQData C
open Classical in
noncomputable abbrev JFChSlPrVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFChSlPrVlQInputOf C) : Prop := letI := S.a; Nonempty (IsLimit (ChosenPullbacksAlong.binaryFan S.Y S.Z))
end ChosenSliceProductValues
section FilteredIntermediateValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFFiInFaVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  [a : IsFilteredOrEmpty D]
  F : C ⥤ D
abbrev JFFiInFaVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFFiInFaVlQData C
open Classical in
noncomputable abbrev JFFiInFaVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFiInFaVlQInputOf C) : Prop := letI := S.d; letI := S.a; let i : IsFiltered.SmallFilteredIntermediate.factoring S.F ⋙ IsFiltered.SmallFilteredIntermediate.inclusion S.F ≅ S.F := IsFiltered.SmallFilteredIntermediate.factoringCompInclusion S.F; i.hom ≫ i.inv = 𝟙 _
end FilteredIntermediateValues
section CofilteredIntermediateValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCoFiInFaVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  [a : IsCofilteredOrEmpty D]
  F : C ⥤ D
abbrev JFCoFiInFaVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCoFiInFaVlQData C
open Classical in
noncomputable abbrev JFCoFiInFaVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCoFiInFaVlQInputOf C) : Prop := letI := S.d; letI := S.a; let i : IsCofiltered.SmallCofilteredIntermediate.factoring S.F ⋙ IsCofiltered.SmallCofilteredIntermediate.inclusion S.F ≅ S.F := IsCofiltered.SmallCofilteredIntermediate.factoringCompInclusion S.F; i.hom ≫ i.inv = 𝟙 _
end CofilteredIntermediateValues
section BoundedDiagramUnions
open CategoryTheory CategoryTheory.Limits Opposite
structure JFBoDiUnVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  κ : Cardinal.{0}
  [a : Fact κ.IsRegular]
  D : IsCardinalFiltered.exists_cardinal_directed.Diagram C κ
  E : IsCardinalFiltered.exists_cardinal_directed.Diagram C κ
abbrev JFBoDiUnVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFBoDiUnVlQData C
open Classical in
noncomputable abbrev JFBoDiUnVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFBoDiUnVlQInputOf C) : Prop := letI := S.a; (IsCardinalFiltered.exists_cardinal_directed.Diagram.sup S.D S.E).P = S.D.P ⊔ S.E.P
end BoundedDiagramUnions
section BoundedDiagramConeExtensions
open CategoryTheory CategoryTheory.Limits Opposite
structure JFBoDiCoExVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  κ : Cardinal.{0}
  [a : Fact κ.IsRegular]
  D : IsCardinalFiltered.exists_cardinal_directed.DiagramWithUniqueTerminal C κ
  X : C
  φ : ∀ x : Subtype D.P, x.val ⟶ X
abbrev JFBoDiCoExVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFBoDiCoExVlQData C
open Classical in
noncomputable abbrev JFBoDiCoExVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFBoDiCoExVlQInputOf C) : Prop := letI := S.a; (IsCardinalFiltered.exists_cardinal_directed.D₄ S.D S.φ).P = (IsCardinalFiltered.exists_cardinal_directed.D₃ S.D S.X).P
end BoundedDiagramConeExtensions
section SectionCorrespondenceValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSeCoOvVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  [a : CartesianMonoidalCategory C]
  I : C
  [b : Closed I]
  [u : ChosenPullbacksAlong (curryRightUnitorHom I)]
  [v : BraidedCategory C]
  A : C
  X : Over I
abbrev JFSeCoOvVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSeCoOvVlQData C
open Classical in
noncomputable abbrev JFSeCoOvVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSeCoOvVlQInputOf C) : Prop := letI := S.a; letI := S.b; letI := S.u; letI := S.v; let i := (Over.coreHomEquivToOverSections S.I).homEquiv S.A S.X; ∀ x, i.symm (i x) = x
end SectionCorrespondenceValues
section ParametrizedAdjointComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPaAdCoVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  E : Type
  [e : Leanify.Types.SmallCategory E]
  F : C ⥤ D ⥤ E
  G : Cᵒᵖ ⥤ E ⥤ D
  a : ∀ X, F.obj X ⊣ G.obj (op X)
  h : ∀ {X Y : C} (f : X ⟶ Y) {U : D} {V : E} (g : (F.obj Y).obj U ⟶ V), (a X).homEquiv U V ((F.map f).app U ≫ g) = (a Y).homEquiv U V g ≫ (G.map f.op).app V
  X : C
abbrev JFPaAdCoVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFPaAdCoVlQData C
open Classical in
noncomputable abbrev JFPaAdCoVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPaAdCoVlQInputOf C) : Prop := letI := S.d; letI := S.e; (ParametrizedAdjunction.mk' (F := S.F) (G := S.G) S.a S.h).adj S.X = S.a S.X
end ParametrizedAdjointComponents
section StrictTargetOplaxValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFStTaOpVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  B : Type
  [a : Bicategory.{0,0} B]
  [b : Bicategory.Strict B]
  F : C ⥤ B
  X : C
abbrev JFStTaOpVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFStTaOpVlQData C
open Classical in
noncomputable abbrev JFStTaOpVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFStTaOpVlQInputOf C) : Prop := letI := S.a; letI := S.b; (Functor.toOplaxFunctor' S.F).obj ⟨S.X⟩ = S.F.obj S.X
end StrictTargetOplaxValues
section FilteredTripleLegValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFFiTrLeVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  [a : IsFilteredOrEmpty C]
  X : C
  Y : C
  Z : C
abbrev JFFiTrLeVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFFiTrLeVlQData C
open Classical in
noncomputable abbrev JFFiTrLeVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFiTrLeVlQInputOf C) : Prop := letI := S.a; IsFiltered.firstToMax₃ S.X S.Y S.Z = IsFiltered.leftToMax S.X S.Y ≫ IsFiltered.leftToMax (IsFiltered.max S.X S.Y) S.Z ∧ IsFiltered.secondToMax₃ S.X S.Y S.Z = IsFiltered.rightToMax S.X S.Y ≫ IsFiltered.leftToMax (IsFiltered.max S.X S.Y) S.Z ∧ IsFiltered.thirdToMax₃ S.X S.Y S.Z = IsFiltered.rightToMax (IsFiltered.max S.X S.Y) S.Z
end FilteredTripleLegValues
section CofilteredConeLegValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCoFiCoLeVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  [a : IsCofilteredOrEmpty C]
  X : C
  Y : C
abbrev JFCoFiCoLeVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCoFiCoLeVlQData C
open Classical in
noncomputable abbrev JFCoFiCoLeVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCoFiCoLeVlQInputOf C) : Prop := letI := S.a; let u := IsCofiltered.minToLeft S.X S.Y; let v := IsCofiltered.minToRight S.X S.Y; (BinaryFan.mk u v).fst = u ∧ (BinaryFan.mk u v).snd = v
end CofilteredConeLegValues
section SingletonTerminalBoundedDiagrams
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSiTeBoDiQData (C : Type) [Leanify.Types.SmallCategory C] where
  κ : Cardinal.{0}
  [a : Fact κ.IsRegular]
  X : C
abbrev JFSiTeBoDiQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSiTeBoDiQData C
open Classical in
noncomputable abbrev JFSiTeBoDiQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSiTeBoDiQInputOf C) : Prop := letI := S.a; (IsCardinalFiltered.exists_cardinal_directed.DiagramWithUniqueTerminal.single (κ := S.κ) S.X).top = S.X
end SingletonTerminalBoundedDiagrams
section BoundedTerminalLiftValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFBoTeLiVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  κ : Cardinal.{0}
  D : IsCardinalFiltered.exists_cardinal_directed.Diagram C κ
  X : C
  a : D.W (𝟙 X)
  b : ∀ ⦃j : C⦄ (_ : D.P j), ∃ (f : j ⟶ X), D.W f
  u : ∀ ⦃j : C⦄ (_ : D.P j) (f g : j ⟶ X), D.W f → D.W g → f = g
  v : ∀ ⦃i j : C⦄ (f : i ⟶ j) (_ : D.W f), ∃ (p : i ⟶ X) (q : j ⟶ X), D.W p ∧ D.W q ∧ f ≫ q = p
  Y : C
  h : D.P Y
abbrev JFBoTeLiVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFBoTeLiVlQData C
open Classical in
noncomputable abbrev JFBoTeLiVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFBoTeLiVlQInputOf C) : Prop := let i := IsCardinalFiltered.exists_cardinal_directed.Diagram.IsTerminal.ofExistsUnique (D := S.D) S.a S.b S.u S.v; S.D.W (i.lift S.h)
end BoundedTerminalLiftValues
section BoundedFamilyCoconeValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFBoFaCoVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  κ : Cardinal.{0}
  [a : Fact κ.IsRegular]
  [b : IsCardinalFiltered C κ]
  I : Type
  X : I → C
  h : HasCardinalLT I κ
  i : I
abbrev JFBoFaCoVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFBoFaCoVlQData C
open Classical in
noncomputable abbrev JFBoFaCoVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFBoFaCoVlQInputOf C) : Prop := letI := S.a; letI := S.b; IsCardinalFiltered.toMax S.X S.h S.i = (IsCardinalFiltered.cocone (κ := S.κ) (Discrete.functor S.X) (by simpa using S.h)).ι.app ⟨S.i⟩
end BoundedFamilyCoconeValues
section TwoSidedIsoRecoveryValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFTwSiIsReVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : C
  B : C
  X : C
  Y : C
  f : A ≅ B
  g : X ≅ Y
  i : A ≅ X
abbrev JFTwSiIsReVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFTwSiIsReVlQData C
open Classical in
noncomputable abbrev JFTwSiIsReVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFTwSiIsReVlQInputOf C) : Prop := let e := (Iso.isoCongrLeft (Y := S.X) S.f).trans (Iso.isoCongrRight (X := S.B) S.g); e.symm (e S.i) = S.i
end TwoSidedIsoRecoveryValues
section LeftJoinArrowRecoveries
open CategoryTheory CategoryTheory.Limits Opposite
structure JFLeJoArReVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  X : C
  Y : C
  f : X ⟶ Y
abbrev JFLeJoArReVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFLeJoArReVlQData C
open Classical in
noncomputable abbrev JFLeJoArReVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLeJoArReVlQInputOf C) : Prop := letI := S.d; let e := (Join.inclLeftFullyFaithful C S.D).homEquiv (X := S.X) (Y := S.Y); e.symm (e S.f) = S.f
end LeftJoinArrowRecoveries
section RightJoinArrowRecoveries
open CategoryTheory CategoryTheory.Limits Opposite
structure JFRiJoArReVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  X : D
  Y : D
  f : X ⟶ Y
abbrev JFRiJoArReVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFRiJoArReVlQData C
open Classical in
noncomputable abbrev JFRiJoArReVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFRiJoArReVlQInputOf C) : Prop := letI := S.d; let e := (Join.inclRightFullyFaithful C S.D).homEquiv (X := S.X) (Y := S.Y); e.symm (e S.f) = S.f
end RightJoinArrowRecoveries
section LeftJoinProjectionEquivalences
open CategoryTheory CategoryTheory.Limits Opposite
structure JFLeJoPrEqVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  X : C
abbrev JFLeJoPrEqVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFLeJoPrEqVlQData C
open Classical in
noncomputable abbrev JFLeJoPrEqVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLeJoPrEqVlQInputOf C) : Prop := letI := S.d; let i := (Join.structuredArrowEquiv C S.D S.X).unitIso; i.hom ≫ i.inv = 𝟙 _
end LeftJoinProjectionEquivalences
section RightJoinProjectionEquivalences
open CategoryTheory CategoryTheory.Limits Opposite
structure JFRiJoPrEqVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  X : D
abbrev JFRiJoPrEqVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFRiJoPrEqVlQData C
open Classical in
noncomputable abbrev JFRiJoPrEqVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFRiJoPrEqVlQInputOf C) : Prop := letI := S.d; let i := (Join.costructuredArrowEquiv C S.D S.X).unitIso; i.hom ≫ i.inv = 𝟙 _
end RightJoinProjectionEquivalences

section
open CategoryTheory
open scoped Simplicial
structure JBDoldKanDecompositionOf where
  X : SimplicialObject AddCommGrpCat.{0}
  Y : SimplicialObject AddCommGrpCat.{0}
  g : Y ⟶ X
  n : ℕ
  Z : AddCommGrpCat.{0}
  W : AddCommGrpCat.{0}
  f : AlgebraicTopology.DoldKan.MorphComponents X n Z
  h : Z ⟶ W
  x : X _⦋n + 1⦌
  v : X _⦋n + 1⦌ → ℝ
noncomputable abbrev JBDoldKanDecompositionPointOf (z : JBDoldKanDecompositionOf) : ℝ :=
  z.v ((AlgebraicTopology.DoldKan.MorphComponents.id z.X z.n).φ z.x)
noncomputable abbrev JBDoldKanDecompositionBaseOf (z : JBDoldKanDecompositionOf) : ℝ :=
  z.v z.x
noncomputable abbrev JBDoldKanDecompositionMapOf (z : JBDoldKanDecompositionOf) : Prop :=
  (AlgebraicTopology.DoldKan.MorphComponents.id z.X z.n).φ = 𝟙 _
noncomputable abbrev JBDoldKanDecompositionPreOf (z : JBDoldKanDecompositionOf) : Prop :=
  (z.f.preComp z.g).φ = z.g.app (Opposite.op ⦋z.n + 1⦌) ≫ z.f.φ
noncomputable abbrev JBDoldKanDecompositionPostOf (z : JBDoldKanDecompositionOf) : Prop :=
  (z.f.postComp z.h).φ = z.f.φ ≫ z.h

end
section
open CategoryTheory CategoryTheory.Idempotents
structure JBDoldKanKaroubiOf where
  X : SimplicialObject AddCommGrpCat.{0}
  Y : Karoubi (SimplicialObject AddCommGrpCat.{0})
  v : ((toKaroubi _).obj X ⟶ (toKaroubi _).obj X) → ℝ
noncomputable abbrev JBDoldKanKaroubiPointOf (z : JBDoldKanKaroubiOf) : ℝ :=
  z.v (((AlgebraicTopology.DoldKan.Γ₂N₁ (C := AddCommGrpCat.{0})).app z.X).hom ≫ ((AlgebraicTopology.DoldKan.Γ₂N₁ (C := AddCommGrpCat.{0})).app z.X).inv)
noncomputable abbrev JBDoldKanKaroubiBaseOf (z : JBDoldKanKaroubiOf) : ℝ :=
  z.v (𝟙 _)
noncomputable abbrev JBDoldKanKaroubiMapOf (z : JBDoldKanKaroubiOf) : Prop :=
  ((AlgebraicTopology.DoldKan.Γ₂N₁ (C := AddCommGrpCat.{0})).app z.X).inv = (AlgebraicTopology.DoldKan.Γ₂N₁.natTrans (C := AddCommGrpCat.{0})).app z.X
noncomputable abbrev JBDoldKanKaroubiIdentityOf (z : JBDoldKanKaroubiOf) : Prop :=
  ((AlgebraicTopology.DoldKan.Γ₂N₂ (C := AddCommGrpCat.{0})).app z.Y).inv = (AlgebraicTopology.DoldKan.Γ₂N₂.natTrans (C := AddCommGrpCat.{0})).app z.Y
noncomputable abbrev JBDoldKanKaroubiPostOf (z : JBDoldKanKaroubiOf) : Prop :=
  ((AlgebraicTopology.DoldKan.Γ₂N₂ (C := AddCommGrpCat.{0})).app z.Y).hom ≫ ((AlgebraicTopology.DoldKan.Γ₂N₂ (C := AddCommGrpCat.{0})).app z.Y).inv = 𝟙 _
noncomputable abbrev JBDoldKanKaroubiBridgeOf (z : JBDoldKanKaroubiOf) : Prop :=
  ((AlgebraicTopology.DoldKan.Γ₂N₂ToKaroubiIso (C := AddCommGrpCat.{0})).app z.X).hom ≫ ((AlgebraicTopology.DoldKan.Γ₂N₂ToKaroubiIso (C := AddCommGrpCat.{0})).app z.X).inv = 𝟙 _

end
section
open CategoryTheory
open scoped Simplicial
structure JBDegenerateChainHomotopyOf where
  X : SimplicialObject AddCommGrpCat.{0}
  n : ℕ
  q : ℕ
  v : (X _⦋0⦌ ⟶ X _⦋0⦌) → ℝ
noncomputable abbrev JBDegenerateChainHomotopyPointOf (z : JBDegenerateChainHomotopyOf) : ℝ :=
  z.v ((AlgebraicTopology.DoldKan.Hσ (X := z.X) z.q).f 0)
noncomputable abbrev JBDegenerateChainHomotopyBaseOf (z : JBDegenerateChainHomotopyOf) : ℝ :=
  z.v 0
noncomputable abbrev JBDegenerateChainHomotopyMapOf (z : JBDegenerateChainHomotopyOf) : Prop :=
  (AlgebraicTopology.DoldKan.Hσ (X := z.X) z.q).f 0 = 0
noncomputable abbrev JBDegenerateChainHomotopyPreOf (z : JBDegenerateChainHomotopyOf) : Prop :=
  AlgebraicTopology.DoldKan.c.Rel (z.n + 1) z.n
noncomputable abbrev JBDegenerateChainHomotopyPostOf (z : JBDegenerateChainHomotopyOf) : Prop :=
  (AlgebraicTopology.DoldKan.homotopyHσToZero (X := z.X) z.q).hom z.n z.n = 0

end
section
open CategoryTheory
structure JBGammaSplitTermOf where
  K : ChainComplex AddCommGrpCat.{0} ℕ
  D : SimplexCategoryᵒᵖ
  a : SimplicialObject.Splitting.IndexSet D
  v : AddCommGrpCat.{0} → ℝ
noncomputable abbrev JBGammaSplitTermPointOf (z : JBGammaSplitTermOf) : ℝ :=
  z.v (AlgebraicTopology.DoldKan.Γ₀.Obj.summand z.K z.D z.a)
noncomputable abbrev JBGammaSplitTermBaseOf (z : JBGammaSplitTermOf) : ℝ :=
  z.v (z.K.X z.a.1.unop.len)
noncomputable abbrev JBGammaSplitTermMapOf (z : JBGammaSplitTermOf) : Prop :=
  (AlgebraicTopology.DoldKan.Γ₀.Obj.summand z.K z.D z.a) = z.K.X z.a.1.unop.len
noncomputable abbrev JBGammaSplitTermPreOf (z : JBGammaSplitTermOf) : Prop :=
  AlgebraicTopology.DoldKan.Γ₀.Obj.Termwise.mapMono z.K (𝟙 z.a.1.unop) = 𝟙 (AlgebraicTopology.DoldKan.Γ₀.Obj.summand z.K z.D z.a)
noncomputable abbrev JBGammaSplitTermPostOf (z : JBGammaSplitTermOf) : Prop :=
  AlgebraicTopology.DoldKan.Γ₀.Obj.Termwise.mapMono z.K (SimplexCategory.δ (0 : Fin (z.a.1.unop.len + 2))) = z.K.d (z.a.1.unop.len + 1) z.a.1.unop.len

end
section
open CategoryTheory
open scoped Simplicial
structure JBAlternatingAugmentationOf where
  X : SimplicialObject.Augmented AddCommGrpCat.{0}
  x : X.left _⦋0⦌
  n : ℕ
  v : X.right → ℝ
noncomputable abbrev JBAlternatingAugmentationPointOf (z : JBAlternatingAugmentationOf) : ℝ :=
  z.v ((AlgebraicTopology.AlternatingFaceMapComplex.ε.app z.X).f 0 z.x)
noncomputable abbrev JBAlternatingAugmentationBaseOf (z : JBAlternatingAugmentationOf) : ℝ :=
  z.v ((z.X.hom.app (Opposite.op ⦋0⦌)) z.x)
noncomputable abbrev JBAlternatingAugmentationMapOf (z : JBAlternatingAugmentationOf) : Prop :=
  (AlgebraicTopology.AlternatingFaceMapComplex.ε.app z.X).f 0 = (z.X.hom.app (Opposite.op ⦋0⦌))
noncomputable abbrev JBAlternatingAugmentationPreOf (z : JBAlternatingAugmentationOf) : Prop :=
  (AlgebraicTopology.AlternatingFaceMapComplex.ε.app z.X).f (z.n + 1) = 0
noncomputable abbrev JBAlternatingAugmentationPostOf (z : JBAlternatingAugmentationOf) : Prop :=
  ((AlgebraicTopology.alternatingFaceMapComplex _).obj z.X.left).d 1 0 ≫ (AlgebraicTopology.AlternatingFaceMapComplex.ε.app z.X).f 0 = 0

end
section
open CategoryTheory
open scoped Simplicial
structure JBSimplexZeroShiftOf where
  n : ℕ
  X : SimplexCategory
  f : ⦋n⦌ ⟶ X
  i : Fin (n + 1)
noncomputable abbrev JBSimplexZeroShiftPointOf (z : JBSimplexZeroShiftOf) : ℝ :=
  (((SSet.Augmented.StandardSimplex.shift z.f).toOrderHom z.i.succ).val : ℝ)
noncomputable abbrev JBSimplexZeroShiftBaseOf (z : JBSimplexZeroShiftOf) : ℝ :=
  ((z.f.toOrderHom z.i).val : ℝ)
noncomputable abbrev JBSimplexZeroShiftMapOf (z : JBSimplexZeroShiftOf) : Prop :=
  (SSet.Augmented.StandardSimplex.shift z.f).toOrderHom 0 = 0
noncomputable abbrev JBSimplexZeroShiftPreOf (z : JBSimplexZeroShiftOf) : Prop :=
  (SSet.Augmented.StandardSimplex.extraDegeneracy.{0} z.X).s z.n ≫ (SSet.Augmented.stdSimplex.obj z.X).left.δ 0 = 𝟙 _
noncomputable abbrev JBSimplexZeroShiftPostOf (z : JBSimplexZeroShiftOf) : Prop :=
  (SSet.Augmented.StandardSimplex.extraDegeneracy.{0} z.X).homotopy.h z.i = SimplicialObject.Augmented.ExtraDegeneracy.homotopy.h (SSet.Augmented.StandardSimplex.extraDegeneracy.{0} z.X) z.i

end
section
structure JBAbstractImageFaceOf where
  I : Type
  K : PreAbstractSimplicialComplex I
  h : ∀ i : I, {i} ∈ K.faces
  i : I
  s : Finset I
  hs : s ∈ K.faces
  f : I → ℕ
  v : Set (Finset I) → ℝ
noncomputable abbrev JBAbstractImageFacePointOf (z : JBAbstractImageFaceOf) : ℝ :=
  z.v (PreAbstractSimplicialComplex.toAbstractSimplicialComplex z.I z.K z.h).faces
noncomputable abbrev JBAbstractImageFaceBaseOf (z : JBAbstractImageFaceOf) : ℝ :=
  z.v z.K.faces
noncomputable abbrev JBAbstractImageFaceMapOf (z : JBAbstractImageFaceOf) : Prop :=
  {z.i} ∈ (PreAbstractSimplicialComplex.toAbstractSimplicialComplex z.I z.K z.h).faces
noncomputable abbrev JBAbstractImageFacePreOf (z : JBAbstractImageFaceOf) : Prop :=
  z.s.image z.f ∈ (z.K.map z.f).faces
noncomputable abbrev JBAbstractImageFacePostOf (z : JBAbstractImageFaceOf) : Prop :=
  (z.s.image z.f).Nonempty

end
section
open CategoryTheory CategoryTheory.MonoidalCategory
open scoped Simplicial
structure JBPrismFiltrationOf where
  n : ℕ
  i : Fin (n + 1)
  j : Fin (n + 1)
  h : i ≤ j
  v : (Δ[n] ⊗ Δ[1] : SSet.{0}).Subcomplex → ℝ
noncomputable abbrev JBPrismFiltrationPointOf (z : JBPrismFiltrationOf) : ℝ :=
  z.v (SSet.prodStdSimplex₁.filtration.{0} (Fin.last z.n))
noncomputable abbrev JBPrismFiltrationBaseOf (z : JBPrismFiltrationOf) : ℝ :=
  z.v ⊤
noncomputable abbrev JBPrismFiltrationMapOf (z : JBPrismFiltrationOf) : Prop :=
  SSet.prodStdSimplex₁.filtration.{0} z.i ≤ SSet.prodStdSimplex₁.filtration.{0} z.j
noncomputable abbrev JBPrismFiltrationPreOf (z : JBPrismFiltrationOf) : Prop :=
  SSet.prodStdSimplex₁.intersectionNondeg.{0} z.i z.j = SSet.prodStdSimplex₁.intersectionNondeg.{0} z.j z.i
noncomputable abbrev JBPrismFiltrationPostOf (z : JBPrismFiltrationOf) : Prop :=
  SSet.prodStdSimplex₁.intersectionNondeg.{0} z.i z.j ≤ SSet.prodStdSimplex₁.filtration.{0} z.i

end
section
open CategoryTheory CategoryTheory.MonoidalCategory
open scoped Simplicial
structure JBGridNerveComparisonOf where
  m : ℕ
  n : ℕ
  k : SimplexCategoryᵒᵖ
  x : (Δ[m] ⊗ Δ[n] : SSet.{0}).obj k
  v : (Δ[m] ⊗ Δ[n] : SSet.{0}).obj k → ℝ
noncomputable abbrev JBGridNerveComparisonPointOf (z : JBGridNerveComparisonOf) : ℝ :=
  z.v (((SSet.prodStdSimplex.isoNerve.{0} z.m z.n).app z.k).toEquiv.symm (((SSet.prodStdSimplex.isoNerve.{0} z.m z.n).app z.k).toEquiv z.x))
noncomputable abbrev JBGridNerveComparisonBaseOf (z : JBGridNerveComparisonOf) : ℝ :=
  z.v z.x
noncomputable abbrev JBGridNerveComparisonMapOf (z : JBGridNerveComparisonOf) : Prop :=
  ((SSet.prodStdSimplex.isoNerve.{0} z.m z.n).app z.k).inv ≫ ((SSet.prodStdSimplex.isoNerve.{0} z.m z.n).app z.k).hom = 𝟙 _
noncomputable abbrev JBGridNerveComparisonPreOf (z : JBGridNerveComparisonOf) : Prop :=
  (SSet.prodStdSimplex.isoNerve.{0} z.m z.n).hom ≫ (SSet.prodStdSimplex.isoNerve.{0} z.m z.n).inv = 𝟙 _
noncomputable abbrev JBGridNerveComparisonPostOf (z : JBGridNerveComparisonOf) : Prop :=
  (SSet.prodStdSimplex.isoNerve.{0} z.m z.n).inv ≫ (SSet.prodStdSimplex.isoNerve.{0} z.m z.n).hom = 𝟙 _

end
section
open CategoryTheory
structure JBRelativeHomotopyAxiomOf where
  H : TopPair.HomologyPretheory.{0} AddCommGrpCat.{0} (ComplexShape.down ℕ)
  h : H.IsHomotopyInvariant
  X : TopPair.{0}
  Y : TopPair.{0}
  f : X ⟶ Y
  g : X ⟶ Y
  F : TopPair.Homotopy f g
  n : ℕ
  v : ((H.Hₚ n).obj X ⟶ (H.Hₚ n).obj Y) → ℝ
noncomputable abbrev JBRelativeHomotopyAxiomPointOf (z : JBRelativeHomotopyAxiomOf) : ℝ :=
  z.v (((TopPair.HomologyPretheory.hₚFunctor z.n).obj z.H).map z.f)
noncomputable abbrev JBRelativeHomotopyAxiomBaseOf (z : JBRelativeHomotopyAxiomOf) : ℝ :=
  z.v (((TopPair.HomologyPretheory.hₚFunctor z.n).obj z.H).map z.g)
noncomputable abbrev JBRelativeHomotopyAxiomMapOf (z : JBRelativeHomotopyAxiomOf) : Prop :=
  ((TopPair.HomologyPretheory.hₚFunctor z.n).obj z.H).map z.f = ((TopPair.HomologyPretheory.hₚFunctor z.n).obj z.H).map z.g
noncomputable abbrev JBRelativeHomotopyAxiomPreOf (z : JBRelativeHomotopyAxiomOf) : Prop :=
  TopPair.HomologyPretheory.isHomotopyInvariant _ _ z.H
noncomputable abbrev JBRelativeHomotopyAxiomPostOf (z : JBRelativeHomotopyAxiomOf) : Prop :=
  (TopPair.HomologyPretheory.hFunctor z.n).obj z.H = z.H.H z.n

end
section
open CategoryTheory HomotopicalAlgebra
structure JBModelClassMapOf where
  C : Type
  [cat : SmallCategory C]
  [mc : ModelCategory C]
  D : Type
  [dst : SmallCategory D]
  L : C ⥤ D
  [loc : L.IsLocalization (weakEquivalences C)]
  X : C
  Y : C
  f : X ⟶ Y
  v : (L.obj X ⟶ L.obj Y) → ℝ
noncomputable abbrev JBModelClassMapPointOf (z : JBModelClassMapOf) : ℝ :=
  let _ := z.cat
  let _ := z.mc
  let _ := z.dst
  let _ := z.loc
  z.v (HomotopicalAlgebra.leftHomotopyClassToHom z.L (.mk z.f))
noncomputable abbrev JBModelClassMapBaseOf (z : JBModelClassMapOf) : ℝ :=
  let _ := z.cat
  let _ := z.mc
  let _ := z.dst
  let _ := z.loc
  z.v (HomotopicalAlgebra.rightHomotopyClassToHom z.L (.mk z.f))
noncomputable abbrev JBModelClassMapMapOf (z : JBModelClassMapOf) : Prop :=
  let _ := z.cat
  let _ := z.mc
  let _ := z.dst
  let _ := z.loc
  (HomotopicalAlgebra.leftHomotopyClassToHom z.L (.mk z.f)) = (HomotopicalAlgebra.rightHomotopyClassToHom z.L (.mk z.f))
noncomputable abbrev JBModelClassMapPreOf (z : JBModelClassMapOf) : Prop :=
  let _ := z.cat
  let _ := z.mc
  let _ := z.dst
  let _ := z.loc
  (HomotopicalAlgebra.leftHomotopyClassToHom z.L (.mk z.f)) = z.L.map z.f
noncomputable abbrev JBModelClassMapPostOf (z : JBModelClassMapOf) : Prop :=
  let _ := z.cat
  let _ := z.mc
  let _ := z.dst
  let _ := z.loc
  (HomotopicalAlgebra.rightHomotopyClassToHom z.L (.mk z.f)) = z.L.map z.f

end
section
open CategoryTheory HomotopicalAlgebra
structure JBBifibrantArrowsOf where
  C : Type
  [cat : SmallCategory C]
  [mc : ModelCategory C]
  X : C
  Y : C
  [cx : IsCofibrant X]
  [cy : IsCofibrant Y]
  [fx : IsFibrant X]
  [fy : IsFibrant Y]
  f : X ⟶ Y
  v : (BifibrantObject.toHoCat.obj (BifibrantObject.mk X) ⟶ BifibrantObject.toHoCat.obj (BifibrantObject.mk Y)) → ℝ
noncomputable abbrev JBBifibrantArrowsPointOf (z : JBBifibrantArrowsOf) : ℝ :=
  let _ := z.cat
  let _ := z.mc
  let _ := z.cx
  let _ := z.cy
  let _ := z.fx
  let _ := z.fy
  z.v (HomotopicalAlgebra.BifibrantObject.HoCat.homEquivLeft (.mk z.f))
noncomputable abbrev JBBifibrantArrowsBaseOf (z : JBBifibrantArrowsOf) : ℝ :=
  let _ := z.cat
  let _ := z.mc
  let _ := z.cx
  let _ := z.cy
  let _ := z.fx
  let _ := z.fy
  z.v (HomotopicalAlgebra.BifibrantObject.toHoCat.map (HomotopicalAlgebra.BifibrantObject.homMk z.f))
noncomputable abbrev JBBifibrantArrowsMapOf (z : JBBifibrantArrowsOf) : Prop :=
  let _ := z.cat
  let _ := z.mc
  let _ := z.cx
  let _ := z.cy
  let _ := z.fx
  let _ := z.fy
  HomotopicalAlgebra.BifibrantObject.HoCat.homEquivRight (.mk z.f) = (HomotopicalAlgebra.BifibrantObject.toHoCat.map (HomotopicalAlgebra.BifibrantObject.homMk z.f))
noncomputable abbrev JBBifibrantArrowsPreOf (z : JBBifibrantArrowsOf) : Prop :=
  let _ := z.cat
  let _ := z.mc
  let _ := z.cx
  let _ := z.cy
  let _ := z.fx
  let _ := z.fy
  (HomotopicalAlgebra.BifibrantObject.HoCat.homEquivLeft (X := z.X) (Y := z.Y)).symm (HomotopicalAlgebra.BifibrantObject.HoCat.homEquivLeft (.mk z.f)) = .mk z.f
noncomputable abbrev JBBifibrantArrowsPostOf (z : JBBifibrantArrowsOf) : Prop :=
  let _ := z.cat
  let _ := z.mc
  let _ := z.cx
  let _ := z.cy
  let _ := z.fx
  let _ := z.fy
  (HomotopicalAlgebra.BifibrantObject.HoCat.homEquivRight (X := z.X) (Y := z.Y)).symm (HomotopicalAlgebra.BifibrantObject.HoCat.homEquivRight (.mk z.f)) = .mk z.f

end
section
open CategoryTheory HomotopicalAlgebra
structure JBBifibrantFactorOf where
  C : Type
  [cat : SmallCategory C]
  [mc : ModelCategory C]
  D : Type
  [dst : SmallCategory D]
  F : BifibrantObject C ⥤ D
  h : (weakEquivalences _).IsInvertedBy F
  X : BifibrantObject C
  Y : BifibrantObject C
  f : X ⟶ Y
  v : D → ℝ
noncomputable abbrev JBBifibrantFactorPointOf (z : JBBifibrantFactorOf) : ℝ :=
  let _ := z.cat
  let _ := z.mc
  let _ := z.dst
  z.v ((HomotopicalAlgebra.BifibrantObject.toHoCat ⋙ (HomotopicalAlgebra.BifibrantObject.strictUniversalPropertyFixedTargetToHoCat (C := z.C) (D := z.D)).lift z.F z.h).obj z.X)
noncomputable abbrev JBBifibrantFactorBaseOf (z : JBBifibrantFactorOf) : ℝ :=
  let _ := z.cat
  let _ := z.mc
  let _ := z.dst
  z.v (z.F.obj z.X)
noncomputable abbrev JBBifibrantFactorMapOf (z : JBBifibrantFactorOf) : Prop :=
  let _ := z.cat
  let _ := z.mc
  let _ := z.dst
  (HomotopicalAlgebra.BifibrantObject.toHoCat ⋙ (HomotopicalAlgebra.BifibrantObject.strictUniversalPropertyFixedTargetToHoCat (C := z.C) (D := z.D)).lift z.F z.h) = z.F
noncomputable abbrev JBBifibrantFactorPreOf (z : JBBifibrantFactorOf) : Prop :=
  let _ := z.cat
  let _ := z.mc
  let _ := z.dst
  (HomotopicalAlgebra.BifibrantObject.toHoCat ⋙ (HomotopicalAlgebra.BifibrantObject.strictUniversalPropertyFixedTargetToHoCat (C := z.C) (D := z.D)).lift z.F z.h).obj z.Y = z.F.obj z.Y
noncomputable abbrev JBBifibrantFactorPostOf (z : JBBifibrantFactorOf) : Prop :=
  let _ := z.cat
  let _ := z.mc
  let _ := z.dst
  (HomotopicalAlgebra.BifibrantObject.toHoCat ⋙ (HomotopicalAlgebra.BifibrantObject.strictUniversalPropertyFixedTargetToHoCat (C := z.C) (D := z.D)).lift z.F z.h).map z.f = z.F.map z.f

end
section
open CategoryTheory HomotopicalAlgebra
structure JBFibrantResolutionArrowOf where
  C : Type
  [cat : SmallCategory C]
  [mc : ModelCategory C]
  X : FibrantObject C
  Y : FibrantObject C
  f : X ⟶ Y
  v : FibrantObject.HoCat C → ℝ
noncomputable abbrev JBFibrantResolutionArrowPointOf (z : JBFibrantResolutionArrowOf) : ℝ :=
  let _ := z.cat
  let _ := z.mc
  z.v ((HomotopicalAlgebra.FibrantObject.HoCat.localizerMorphismResolution z.C).functor.obj (FibrantObject.ι.obj z.X))
noncomputable abbrev JBFibrantResolutionArrowBaseOf (z : JBFibrantResolutionArrowOf) : ℝ :=
  let _ := z.cat
  let _ := z.mc
  z.v (FibrantObject.HoCat.resolution.obj (FibrantObject.ι.obj z.X))
noncomputable abbrev JBFibrantResolutionArrowMapOf (z : JBFibrantResolutionArrowOf) : Prop :=
  let _ := z.cat
  let _ := z.mc
  (HomotopicalAlgebra.FibrantObject.toHoCatLocalizerMorphism z.C).functor.map z.f = FibrantObject.toHoCat.map z.f
noncomputable abbrev JBFibrantResolutionArrowPreOf (z : JBFibrantResolutionArrowOf) : Prop :=
  let _ := z.cat
  let _ := z.mc
  (HomotopicalAlgebra.FibrantObject.toHoCatLocalizerMorphism z.C).functor.map z.f ≫ HomotopicalAlgebra.FibrantObject.HoCat.ιCompResolutionNatTrans.app z.Y = HomotopicalAlgebra.FibrantObject.HoCat.ιCompResolutionNatTrans.app z.X ≫ (HomotopicalAlgebra.FibrantObject.HoCat.localizerMorphismResolution z.C).functor.map (FibrantObject.ι.map z.f)
noncomputable abbrev JBFibrantResolutionArrowPostOf (z : JBFibrantResolutionArrowOf) : Prop :=
  let _ := z.cat
  let _ := z.mc
  WeakEquivalence (HomotopicalAlgebra.FibrantObject.HoCat.ιCompResolutionNatTrans.app z.X)

end
section
open CategoryTheory HomotopicalAlgebra
structure JBResolutionLocalizationOf where
  C : Type
  [cat : SmallCategory C]
  [mc : ModelCategory C]
  D : Type
  [dst : SmallCategory D]
  L : C ⥤ D
  [loc : L.IsLocalization (weakEquivalences C)]
  X : CofibrantObject C
  Y : FibrantObject C
  v : (L.obj (CofibrantObject.ι.obj X) ⟶ L.obj (CofibrantObject.ι.obj X)) → ℝ
noncomputable abbrev JBResolutionLocalizationPointOf (z : JBResolutionLocalizationOf) : ℝ :=
  let _ := z.cat
  let _ := z.mc
  let _ := z.dst
  let _ := z.loc
  z.v (((HomotopicalAlgebra.CofibrantObject.HoCat.toHoCatCompToLocalizationIso z.L).app z.X).inv ≫ ((HomotopicalAlgebra.CofibrantObject.HoCat.toHoCatCompToLocalizationIso z.L).app z.X).hom)
noncomputable abbrev JBResolutionLocalizationBaseOf (z : JBResolutionLocalizationOf) : ℝ :=
  let _ := z.cat
  let _ := z.mc
  let _ := z.dst
  let _ := z.loc
  z.v (𝟙 _)
noncomputable abbrev JBResolutionLocalizationMapOf (z : JBResolutionLocalizationOf) : Prop :=
  let _ := z.cat
  let _ := z.mc
  let _ := z.dst
  let _ := z.loc
  ((HomotopicalAlgebra.CofibrantObject.HoCat.toHoCatCompToLocalizationIso z.L).app z.X).hom ≫ ((HomotopicalAlgebra.CofibrantObject.HoCat.toHoCatCompToLocalizationIso z.L).app z.X).inv = 𝟙 _
noncomputable abbrev JBResolutionLocalizationPreOf (z : JBResolutionLocalizationOf) : Prop :=
  let _ := z.cat
  let _ := z.mc
  let _ := z.dst
  let _ := z.loc
  ((HomotopicalAlgebra.FibrantObject.HoCat.toHoCatCompToLocalizationIso z.L).app z.Y).hom ≫ ((HomotopicalAlgebra.FibrantObject.HoCat.toHoCatCompToLocalizationIso z.L).app z.Y).inv = 𝟙 _
noncomputable abbrev JBResolutionLocalizationPostOf (z : JBResolutionLocalizationOf) : Prop :=
  let _ := z.cat
  let _ := z.mc
  let _ := z.dst
  let _ := z.loc
  ((HomotopicalAlgebra.FibrantObject.HoCat.toHoCatCompToLocalizationIso z.L).app z.Y).inv ≫ ((HomotopicalAlgebra.FibrantObject.HoCat.toHoCatCompToLocalizationIso z.L).app z.Y).hom = 𝟙 _

end
section
open CategoryTheory HomotopicalAlgebra
structure JBFullHomotopyLiftOf where
  C : Type
  [cat : SmallCategory C]
  P : ObjectProperty C
  X : P.FullSubcategory
  Y : P.FullSubcategory
  f : X ⟶ Y
  g : X ⟶ Y
  Q : Precylinder X
  R : PrepathObject Y
  h : Q.LeftHomotopy f g
  k : R.RightHomotopy f g
  v : Q.LeftHomotopy f g → ℝ
noncomputable abbrev JBFullHomotopyLiftPointOf (z : JBFullHomotopyLiftOf) : ℝ :=
  let _ := z.cat
  z.v ((HomotopicalAlgebra.Precylinder.LeftHomotopy.fullSubcategoryEquiv (Q := z.Q) (f := z.f) (g := z.g)).symm ((HomotopicalAlgebra.Precylinder.LeftHomotopy.fullSubcategoryEquiv (Q := z.Q) (f := z.f) (g := z.g)) z.h))
noncomputable abbrev JBFullHomotopyLiftBaseOf (z : JBFullHomotopyLiftOf) : ℝ :=
  z.v z.h
noncomputable abbrev JBFullHomotopyLiftMapOf (z : JBFullHomotopyLiftOf) : Prop :=
  let _ := z.cat
  ((HomotopicalAlgebra.Precylinder.LeftHomotopy.fullSubcategoryEquiv (Q := z.Q) (f := z.f) (g := z.g)) z.h).h = z.h.h.hom
noncomputable abbrev JBFullHomotopyLiftPreOf (z : JBFullHomotopyLiftOf) : Prop :=
  let _ := z.cat
  ((HomotopicalAlgebra.PrepathObject.RightHomotopy.fullSubcategoryEquiv (Q := z.R) (f := z.f) (g := z.g)) z.k).h = z.k.h.hom
noncomputable abbrev JBFullHomotopyLiftPostOf (z : JBFullHomotopyLiftOf) : Prop :=
  let _ := z.cat
  (HomotopicalAlgebra.PrepathObject.RightHomotopy.fullSubcategoryEquiv (Q := z.R) (f := z.f) (g := z.g)).symm ((HomotopicalAlgebra.PrepathObject.RightHomotopy.fullSubcategoryEquiv (Q := z.R) (f := z.f) (g := z.g)) z.k) = z.k

end
section
open CategoryTheory
structure JBThickeningArrowsOf where
  X : SimplicialThickening ℕ
  Y : SimplicialThickening ℕ
  Z : SimplicialThickening ℕ
  f : X ⟶ Y
  g : Y ⟶ Z
  u : ℕ →o ℕ
noncomputable abbrev JBThickeningArrowsPointOf (z : JBThickeningArrowsOf) : ℝ :=
  ((CategoryTheory.SimplicialThickening.functor z.u).obj z.X).as
noncomputable abbrev JBThickeningArrowsBaseOf (z : JBThickeningArrowsOf) : ℝ :=
  z.u z.X.as
noncomputable abbrev JBThickeningArrowsMapOf (z : JBThickeningArrowsOf) : Prop :=
  (CategoryTheory.SimplicialThickening.functorMap z.u z.X z.Y |>.obj z.f).I = z.u '' z.f.I
noncomputable abbrev JBThickeningArrowsPreOf (z : JBThickeningArrowsOf) : Prop :=
  (CategoryTheory.SimplicialThickening.compFunctor z.X z.Y z.Z).obj (z.f, z.g) = z.f ≫ z.g
noncomputable abbrev JBThickeningArrowsPostOf (z : JBThickeningArrowsOf) : Prop :=
  CategoryTheory.SimplicialThickening.functor (z.u.comp z.u) = (CategoryTheory.SimplicialThickening.functor z.u).comp SSet (CategoryTheory.SimplicialThickening.functor z.u)

end
section
open CategoryTheory
structure JBEnrichedSimplicialNerveOf where
  C : Type
  [cat : SmallCategory C]
  [e : SimplicialCategory C]
  X : C
  Y : C
  Z : C
  n : SimplexCategoryᵒᵖ
  x : (SimplicialNerve C).obj n
  v : (SimplicialNerve C).obj n → ℝ
noncomputable abbrev JBEnrichedSimplicialNervePointOf (z : JBEnrichedSimplicialNerveOf) : ℝ :=
  let _ := z.cat
  let _ := z.e
  z.v ((CategoryTheory.SimplicialNerve z.C).map (𝟙 z.n) z.x)
noncomputable abbrev JBEnrichedSimplicialNerveBaseOf (z : JBEnrichedSimplicialNerveOf) : ℝ :=
  z.v z.x
noncomputable abbrev JBEnrichedSimplicialNerveMapOf (z : JBEnrichedSimplicialNerveOf) : Prop :=
  let _ := z.cat
  let _ := z.e
  (CategoryTheory.SimplicialNerve z.C).map (𝟙 z.n) = 𝟙 _
noncomputable abbrev JBEnrichedSimplicialNervePreOf (z : JBEnrichedSimplicialNerveOf) : Prop :=
  let _ := z.cat
  let _ := z.e
  ((CategoryTheory.SimplicialCategory.sHomFunctor z.C).obj (Opposite.op z.X)).obj z.Y = CategoryTheory.SimplicialCategory.sHom z.X z.Y
noncomputable abbrev JBEnrichedSimplicialNervePostOf (z : JBEnrichedSimplicialNerveOf) : Prop :=
  let _ := z.cat
  let _ := z.e
  CategoryTheory.SimplicialCategory.sHomComp z.X z.Y z.Z = eComp SSet z.X z.Y z.Z

end
section
open CategoryTheory
structure JBQuasicategoryCounitOf where
  X : SSet.QCat.{0}
  v : (X ⟶ X) → ℝ
noncomputable abbrev JBQuasicategoryCounitPointOf (z : JBQuasicategoryCounitOf) : ℝ :=
  z.v ((SSet.QCat.forgetEnrichment.equiv.{0}.counitIso.app z.X).inv ≫ (SSet.QCat.forgetEnrichment.equiv.{0}.counitIso.app z.X).hom)
noncomputable abbrev JBQuasicategoryCounitBaseOf (z : JBQuasicategoryCounitOf) : ℝ :=
  z.v (𝟙 _)
noncomputable abbrev JBQuasicategoryCounitMapOf (z : JBQuasicategoryCounitOf) : Prop :=
  (SSet.QCat.forgetEnrichment.equiv.{0}.counitIso.app z.X).hom ≫ (SSet.QCat.forgetEnrichment.equiv.{0}.counitIso.app z.X).inv = 𝟙 _
noncomputable abbrev JBQuasicategoryCounitPreOf (z : JBQuasicategoryCounitOf) : Prop :=
  SSet.QCat.forgetEnrichment.equiv.{0}.inverse.map (𝟙 z.X) = 𝟙 _
noncomputable abbrev JBQuasicategoryCounitPostOf (z : JBQuasicategoryCounitOf) : Prop :=
  SSet.QCat.forgetEnrichment.equiv.{0}.functor.map (𝟙 (SSet.QCat.forgetEnrichment.equiv.{0}.inverse.obj z.X)) = 𝟙 _

end
section
open CategoryTheory CategoryTheory.Limits
structure JBCechFinitePowerOf where
  X : Type
  n : ℕ
  v : ((∏ᶜ fun _ : Fin (n + 1) => X) ⟶ (∏ᶜ fun _ : Fin (n + 1) => X)) → ℝ
noncomputable abbrev JBCechFinitePowerPointOf (z : JBCechFinitePowerOf) : ℝ :=
  z.v ((CategoryTheory.CechNerveTerminalFrom.wideCospan.limitIsoPi (Fin (z.n + 1)) z.X).inv ≫ (CategoryTheory.CechNerveTerminalFrom.wideCospan.limitIsoPi (Fin (z.n + 1)) z.X).hom)
noncomputable abbrev JBCechFinitePowerBaseOf (z : JBCechFinitePowerOf) : ℝ :=
  z.v (𝟙 _)
noncomputable abbrev JBCechFinitePowerMapOf (z : JBCechFinitePowerOf) : Prop :=
  (CategoryTheory.CechNerveTerminalFrom.wideCospan.limitCone (Fin (z.n + 1)) z.X).cone.pt = (∏ᶜ fun _ : Fin (z.n + 1) => z.X)
noncomputable abbrev JBCechFinitePowerPreOf (z : JBCechFinitePowerOf) : Prop :=
  (CategoryTheory.CechNerveTerminalFrom.iso z.X).hom ≫ (CategoryTheory.CechNerveTerminalFrom.iso z.X).inv = 𝟙 _
noncomputable abbrev JBCechFinitePowerPostOf (z : JBCechFinitePowerOf) : Prop :=
  (CategoryTheory.CechNerveTerminalFrom.iso z.X).inv ≫ (CategoryTheory.CechNerveTerminalFrom.iso z.X).hom = 𝟙 _

end
section
open CategoryTheory
structure JBCechAdjointMapsOf where
  X : SimplicialObject.Augmented (Type 0)
  Y : CosimplicialObject.Augmented (Type 0)
  f : SimplicialObject.Augmented.toArrow.obj X ⟶ SimplicialObject.Augmented.toArrow.obj X
  g : CosimplicialObject.Augmented.toArrow.obj Y ⟶ CosimplicialObject.Augmented.toArrow.obj Y
  v : (SimplicialObject.Augmented.toArrow.obj X ⟶ SimplicialObject.Augmented.toArrow.obj X) → ℝ
noncomputable abbrev JBCechAdjointMapsPointOf (z : JBCechAdjointMapsOf) : ℝ :=
  z.v ((CategoryTheory.SimplicialObject.cechNerveAdjunction.homEquiv z.X (SimplicialObject.Augmented.toArrow.obj z.X)).symm ((CategoryTheory.SimplicialObject.cechNerveAdjunction.homEquiv z.X (SimplicialObject.Augmented.toArrow.obj z.X)) z.f))
noncomputable abbrev JBCechAdjointMapsBaseOf (z : JBCechAdjointMapsOf) : ℝ :=
  z.v z.f
noncomputable abbrev JBCechAdjointMapsMapOf (z : JBCechAdjointMapsOf) : Prop :=
  (CategoryTheory.SimplicialObject.cechNerveAdjunction.homEquiv z.X (SimplicialObject.Augmented.toArrow.obj z.X)).symm ((CategoryTheory.SimplicialObject.cechNerveAdjunction.homEquiv z.X (SimplicialObject.Augmented.toArrow.obj z.X)) z.f) = z.f
noncomputable abbrev JBCechAdjointMapsPreOf (z : JBCechAdjointMapsOf) : Prop :=
  (CategoryTheory.CosimplicialObject.cechConerveAdjunction.homEquiv (CosimplicialObject.Augmented.toArrow.obj z.Y) z.Y) ((CategoryTheory.CosimplicialObject.cechConerveAdjunction.homEquiv (CosimplicialObject.Augmented.toArrow.obj z.Y) z.Y).symm z.g) = z.g
noncomputable abbrev JBCechAdjointMapsPostOf (z : JBCechAdjointMapsOf) : Prop :=
  (CategoryTheory.CosimplicialObject.cechConerveAdjunction.homEquiv (CosimplicialObject.Augmented.toArrow.obj z.Y) z.Y).symm ((CategoryTheory.CosimplicialObject.cechConerveAdjunction.homEquiv (CosimplicialObject.Augmented.toArrow.obj z.Y) z.Y) ((CategoryTheory.CosimplicialObject.cechConerveAdjunction.homEquiv (CosimplicialObject.Augmented.toArrow.obj z.Y) z.Y).symm z.g)) = (CategoryTheory.CosimplicialObject.cechConerveAdjunction.homEquiv (CosimplicialObject.Augmented.toArrow.obj z.Y) z.Y).symm z.g

end
section
open CategoryTheory CategoryTheory.Limits
structure JBCoskeletalTerminalOf where
  X : SimplicialObject (Type 0)
  n : ℕ
  [h : X.IsCoskeletal n]
  f : SimplicialObject.Truncated.rightExtensionInclusion X n ⟶ SimplicialObject.Truncated.rightExtensionInclusion X n
  v : (SimplicialObject.Truncated.rightExtensionInclusion X n ⟶ SimplicialObject.Truncated.rightExtensionInclusion X n) → ℝ
noncomputable abbrev JBCoskeletalTerminalPointOf (z : JBCoskeletalTerminalOf) : ℝ :=
  let _ := z.h
  z.v ((CategoryTheory.SimplicialObject.IsCoskeletal.isUniversalOfIsRightKanExtension z.X z.n).from (CategoryTheory.SimplicialObject.Truncated.rightExtensionInclusion z.X z.n))
noncomputable abbrev JBCoskeletalTerminalBaseOf (z : JBCoskeletalTerminalOf) : ℝ :=
  z.v z.f
noncomputable abbrev JBCoskeletalTerminalMapOf (z : JBCoskeletalTerminalOf) : Prop :=
  z.f = 𝟙 _
noncomputable abbrev JBCoskeletalTerminalPreOf (z : JBCoskeletalTerminalOf) : Prop :=
  (CategoryTheory.SimplicialObject.Truncated.rightExtensionInclusion z.X z.n).left = z.X
noncomputable abbrev JBCoskeletalTerminalPostOf (z : JBCoskeletalTerminalOf) : Prop :=
  (CategoryTheory.SimplicialObject.Truncated.rightExtensionInclusion z.X z.n).hom = 𝟙 _

end
section NonemptyObjectSelections
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNeObSeVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  P : ObjectProperty C
  [a : P.Nonempty]
abbrev JFNeObSeVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNeObSeVlQData C
open Classical in
noncomputable abbrev JFNeObSeVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNeObSeVlQInputOf C) : Prop := letI := S.a; S.P (ObjectProperty.arbitrary S.P)
end NonemptyObjectSelections
section UniverseEmbeddingFaithfulness
open CategoryTheory CategoryTheory.Limits Opposite
structure JFUnEmFaVlQInputOf where
  X : Type
  Y : Type
  f : X ⟶ Y
  g : X ⟶ Y
open Classical in
noncomputable abbrev JFUnEmFaVlQLawOf (S : JFUnEmFaVlQInputOf) : Prop := UnivLE.witness.{0,1}.map S.f = UnivLE.witness.{0,1}.map S.g → S.f = S.g
end UniverseEmbeddingFaithfulness
section GrothendieckIdentityCompositionValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFGrIdCoVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  F : C ⥤ Cat.{0,0}
  X : Grothendieck F
  Y : Grothendieck F
  f : X ⟶ Y
abbrev JFGrIdCoVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFGrIdCoVlQData C
open Classical in
noncomputable abbrev JFGrIdCoVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFGrIdCoVlQInputOf C) : Prop := Grothendieck.comp (Grothendieck.id S.X) S.f = S.f
end GrothendieckIdentityCompositionValues
section GrothendieckOverCategoryValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFGrOvCaVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  F : C ⥤ Cat.{0,0}
abbrev JFGrOvCaVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFGrOvCaVlQData C
open Classical in
noncomputable abbrev JFGrOvCaVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFGrOvCaVlQInputOf C) : Prop := ((Grothendieck.functor (E := Cat.of C)).obj S.F).hom = (Grothendieck.forget S.F).toCatHom
end GrothendieckOverCategoryValues
section GrothendieckCompositionComparisonInverses
open CategoryTheory CategoryTheory.Limits Opposite
structure JFGrCpCoInVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  F : C ⥤ Cat.{0,0}
  H : C ⥤ Cat.{0,0}
  α : F ⟶ H
  K : C ⥤ Cat.{0,0}
  β : H ⟶ K
abbrev JFGrCpCoInVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFGrCpCoInVlQData C
open Classical in
noncomputable abbrev JFGrCpCoInVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFGrCpCoInVlQInputOf C) : Prop := let i := Grothendieck.mapCompIso S.α S.β; i.hom ≫ i.inv = 𝟙 _
end GrothendieckCompositionComparisonInverses
section GrothendieckIdentityComparisonInverses
open CategoryTheory CategoryTheory.Limits Opposite
structure JFGrIdCoInVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  F : C ⥤ Cat.{0,0}
abbrev JFGrIdCoInVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFGrIdCoInVlQData C
open Classical in
noncomputable abbrev JFGrIdCoInVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFGrIdCoInVlQInputOf C) : Prop := let i := Grothendieck.mapIdIso (F := S.F); i.hom ≫ i.inv = 𝟙 _
end GrothendieckIdentityComparisonInverses
section GrothendieckSmallWhiskeringComparisonInverses
open CategoryTheory CategoryTheory.Limits Opposite
structure JFGrSmWhCoInVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  F : C ⥤ Cat.{0,0}
  H : C ⥤ Cat.{0,0}
  α : F ⟶ H
abbrev JFGrSmWhCoInVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFGrSmWhCoInVlQData C
open Classical in
noncomputable abbrev JFGrSmWhCoInVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFGrSmWhCoInVlQInputOf C) : Prop := let i := Grothendieck.mapWhiskerRightAsSmallFunctor.{0} S.α; i.hom ≫ i.inv = 𝟙 _
end GrothendieckSmallWhiskeringComparisonInverses
section GrothendieckPrecompositionComparisonInverses
open CategoryTheory CategoryTheory.Limits Opposite
structure JFGrPrCoInVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  F : C ⥤ Cat.{0,0}
  G : D ⥤ C
  H : D ⥤ C
  i : G ≅ H
abbrev JFGrPrCoInVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFGrPrCoInVlQData C
open Classical in
noncomputable abbrev JFGrPrCoInVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFGrPrCoInVlQInputOf C) : Prop := letI := S.d; let i := Grothendieck.preNatIso S.F S.i; i.hom ≫ i.inv = 𝟙 _
end GrothendieckPrecompositionComparisonInverses
section GrothendieckBaseUnitComparisonInverses
open CategoryTheory CategoryTheory.Limits Opposite
structure JFGrBaUnCoInVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  F : C ⥤ Cat.{0,0}
  G : D ≌ C
abbrev JFGrBaUnCoInVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFGrBaUnCoInVlQData C
open Classical in
noncomputable abbrev JFGrBaUnCoInVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFGrBaUnCoInVlQInputOf C) : Prop := letI := S.d; let i := Grothendieck.preUnitIso S.F S.G; i.hom ≫ i.inv = 𝟙 _
end GrothendieckBaseUnitComparisonInverses
section GrothendieckBaseWhiskeringComparisonInverses
open CategoryTheory CategoryTheory.Limits Opposite
structure JFGrBaWhCoInVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  F : C ⥤ Cat.{0,0}
  H : C ⥤ Cat.{0,0}
  α : F ⟶ H
  G : D ≌ C
abbrev JFGrBaWhCoInVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFGrBaWhCoInVlQData C
open Classical in
noncomputable abbrev JFGrBaWhCoInVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFGrBaWhCoInVlQInputOf C) : Prop := letI := S.d; let i := Grothendieck.mapWhiskerLeftIsoConjPreMap (F := S.F) S.G S.α; i.hom ≫ i.inv = 𝟙 _
end GrothendieckBaseWhiskeringComparisonInverses
section GrothendieckBaseInverseValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFGrBaInVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  F : C ⥤ Cat.{0,0}
  G : D ≌ C
abbrev JFGrBaInVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFGrBaInVlQData C
open Classical in
noncomputable abbrev JFGrBaInVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFGrBaInVlQInputOf C) : Prop := letI := S.d; (Grothendieck.preEquivalence S.F S.G).inverse = Grothendieck.preInv S.F S.G
end GrothendieckBaseInverseValues
section GrothendieckFiberRestrictionValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFGrFiReVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  F : C ⥤ Cat.{0,0}
  fib : ∀ c, F.obj c ⥤ D
  h : ∀ {c c' : C} (f : c ⟶ c'), fib c ⟶ (F.map f).toFunctor ⋙ fib c'
  u : ∀ c : C, h (𝟙 c) = eqToHom (show fib c = (F.map (𝟙 c)).toFunctor ⋙ fib c from by rw [F.map_id]; rfl)
  v : ∀ i j k (f : i ⟶ j) (g : j ⟶ k), h (f ≫ g) = h f ≫ Functor.whiskerLeft (F.map f).toFunctor (h g) ≫ eqToHom (by simp only [Functor.map_comp]; rfl)
  X : C
abbrev JFGrFiReVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFGrFiReVlQData C
open Classical in
noncomputable abbrev JFGrFiReVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFGrFiReVlQInputOf C) : Prop := letI := S.d; let i := Grothendieck.ιCompFunctorFrom (F := S.F) S.fib S.h S.u S.v S.X; i.hom ≫ i.inv = 𝟙 _
end GrothendieckFiberRestrictionValues
section NestedSubcategoryHomValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNeSuHoVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  P : ObjectProperty C
  Q : ObjectProperty C
  h : P ≤ Q
  X : P.FullSubcategory
  Y : P.FullSubcategory
  f : X ⟶ Y
abbrev JFNeSuHoVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNeSuHoVlQData C
open Classical in
noncomputable abbrev JFNeSuHoVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNeSuHoVlQInputOf C) : Prop := let e := (ObjectProperty.fullyFaithfulιOfLE S.h).homEquiv (X := S.X) (Y := S.Y); e.symm (e S.f) = S.f
end NestedSubcategoryHomValues
section NestedSubcategoryComponentValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNeSuCmVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  P : ObjectProperty C
  Q : ObjectProperty C
  h : P ≤ Q
  X : P.FullSubcategory
abbrev JFNeSuCmVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNeSuCmVlQData C
open Classical in
noncomputable abbrev JFNeSuCmVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNeSuCmVlQInputOf C) : Prop := (ObjectProperty.ιOfLECompιIso S.h).hom.app S.X = 𝟙 S.X.obj
end NestedSubcategoryComponentValues
section NestedSubcategoryLiftValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNeSuLiVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  P : ObjectProperty C
  Q : ObjectProperty C
  h : P ≤ Q
  F : D ⥤ C
  u : ∀ X, P (F.obj X)
  A : D
abbrev JFNeSuLiVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNeSuLiVlQData C
open Classical in
noncomputable abbrev JFNeSuLiVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNeSuLiVlQInputOf C) : Prop := letI := S.d; (ObjectProperty.liftCompιOfLEIso S.P S.F S.u S.h).hom.app S.A = 𝟙 _
end NestedSubcategoryLiftValues
section OppositeObjectClassValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFOpObClVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  P : ObjectProperty C
  X : Subtype P.op
abbrev JFOpObClVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFOpObClVlQData C
open Classical in
noncomputable abbrev JFOpObClVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFOpObClVlQInputOf C) : Prop := let e := ObjectProperty.subtypeOpEquiv S.P; e.symm (e S.X) = S.X
end OppositeObjectClassValues
section LimitPresentationObjectValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFLiPrObVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  P : ObjectProperty C
  F : D ⥤ C
  [a : HasLimit F]
  h : ∀ X, P (F.obj X)
abbrev JFLiPrObVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFLiPrObVlQData C
open Classical in
noncomputable abbrev JFLiPrObVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLiPrObVlQInputOf C) : Prop := letI := S.d; letI := S.a; (ObjectProperty.LimitOfShape.limit (P := S.P) S.F S.h).diag = S.F
end LimitPresentationObjectValues
section ArChosenFactorizationValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFArChFaVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  P : MorphismProperty C
  Q : MorphismProperty C
  [a : MorphismProperty.HasFactorization P Q]
  X : C
  Y : C
  f : X ⟶ Y
abbrev JFArChFaVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFArChFaVlQData C
open Classical in
noncomputable abbrev JFArChFaVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFArChFaVlQInputOf C) : Prop := letI := S.a; let x := MorphismProperty.factorizationData S.P S.Q S.f; x.i ≫ x.p = S.f
end ArChosenFactorizationValues
section FuChosenFactorizationValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFFuChFaVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  P : MorphismProperty C
  Q : MorphismProperty C
  [a : MorphismProperty.HasFunctorialFactorization P Q]
  X : C
  Y : C
  f : X ⟶ Y
abbrev JFFuChFaVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFFuChFaVlQData C
open Classical in
noncomputable abbrev JFFuChFaVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFuChFaVlQInputOf C) : Prop := letI := S.a; let x := MorphismProperty.functorialFactorizationData S.P S.Q; x.i.app (Arrow.mk S.f) ≫ x.p.app (Arrow.mk S.f) = S.f
end FuChosenFactorizationValues
section SingleArrowTransfiniteRecoveryValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSinTfReVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  W : MorphismProperty C
  X : C
  Y : C
  f : X ⟶ Y
  h : W f
abbrev JFSinTfReVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSinTfReVlQData C
open Classical in
noncomputable abbrev JFSinTfReVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSinTfReVlQInputOf C) : Prop := let i := MorphismProperty.TransfiniteCompositionOfShape.ofMem (W := S.W) S.f S.h; i.isoBot.inv ≫ i.incl.app ⊥ = S.f
end SingleArrowTransfiniteRecoveryValues
section ReindexedTransfiniteRecoveryValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFReiTfReVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  W : MorphismProperty C
  X : C
  Y : C
  f : X ⟶ Y
  I : Type
  J : Type
  [a : LinearOrder I]
  [b : OrderBot I]
  [c : SuccOrder I]
  [d : WellFoundedLT I]
  [u : LinearOrder J]
  [v : OrderBot J]
  [w : SuccOrder J]
  [z : WellFoundedLT J]
  h : W.TransfiniteCompositionOfShape J f
  e : I ≃o J
abbrev JFReiTfReVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFReiTfReVlQData C
open Classical in
noncomputable abbrev JFReiTfReVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFReiTfReVlQInputOf C) : Prop := letI := S.a; letI := S.b; letI := S.c; letI := S.d; letI := S.u; letI := S.v; letI := S.w; letI := S.z; let i := MorphismProperty.TransfiniteCompositionOfShape.ofOrderIso S.h S.e; i.isoBot.inv ≫ i.incl.app ⊥ = S.f
end ReindexedTransfiniteRecoveryValues
section YonedaPairingComponentRecoveries
open CategoryTheory CategoryTheory.Limits Opposite
structure JFYoPaCmReVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  P : Cᵒᵖ ⥤ Type
  X : Cᵒᵖ
abbrev JFYoPaCmReVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFYoPaCmReVlQData C
open Classical in
noncomputable abbrev JFYoPaCmReVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFYoPaCmReVlQInputOf C) : Prop := let i := (yonedaLemma C).app (S.X, S.P); ∀ x, i.inv (i.hom x) = x
end YonedaPairingComponentRecoveries
section CoyonedaPairingComponentRecoveries
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCoYoPaCmReVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  P : C ⥤ Type
  X : C
abbrev JFCoYoPaCmReVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCoYoPaCmReVlQData C
open Classical in
noncomputable abbrev JFCoYoPaCmReVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCoYoPaCmReVlQInputOf C) : Prop := let i := (coyonedaLemma C).app (S.X, S.P); ∀ x, i.inv (i.hom x) = x
end CoyonedaPairingComponentRecoveries
section CurriedYonedaComponentRecoveries
open CategoryTheory CategoryTheory.Limits Opposite
structure JFYoCuCmReVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  P : Cᵒᵖ ⥤ Type
  X : Cᵒᵖ
abbrev JFYoCuCmReVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFYoCuCmReVlQData C
open Classical in
noncomputable abbrev JFYoCuCmReVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFYoCuCmReVlQInputOf C) : Prop := let i := ((curriedYonedaLemma (C := C)).app S.X).app S.P; ∀ x, i.inv (i.hom x) = x
end CurriedYonedaComponentRecoveries
section CurriedCoyonedaComponentRecoveries
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCoYoCuCmReVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  P : C ⥤ Type
  X : C
abbrev JFCoYoCuCmReVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCoYoCuCmReVlQData C
open Classical in
noncomputable abbrev JFCoYoCuCmReVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCoYoCuCmReVlQInputOf C) : Prop := let i := ((curriedCoyonedaLemma (C := C)).app S.X).app S.P; ∀ x, i.inv (i.hom x) = x
end CurriedCoyonedaComponentRecoveries
section ReorderedYonedaComponentRecoveries
open CategoryTheory CategoryTheory.Limits Opposite
structure JFYoReCmReVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  P : Cᵒᵖ ⥤ Type
  X : Cᵒᵖ
abbrev JFYoReCmReVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFYoReCmReVlQData C
open Classical in
noncomputable abbrev JFYoReCmReVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFYoReCmReVlQInputOf C) : Prop := let i := ((curriedYonedaLemma' (C := C)).app S.P).app S.X; ∀ x, i.inv (i.hom x) = x
end ReorderedYonedaComponentRecoveries
section ReorderedCoyonedaComponentRecoveries
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCoYoReCmReVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  P : C ⥤ Type
  X : C
abbrev JFCoYoReCmReVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCoYoReCmReVlQData C
open Classical in
noncomputable abbrev JFCoYoReCmReVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCoYoReCmReVlQInputOf C) : Prop := let i := ((curriedCoyonedaLemma' (C := C)).app S.P).app S.X; ∀ x, i.inv (i.hom x) = x
end ReorderedCoyonedaComponentRecoveries
section RepresentableYonedaComponentRecoveries
open CategoryTheory CategoryTheory.Limits Opposite
structure JFYoReprCmReVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  P : Cᵒᵖ ⥤ Type
  X : Cᵒᵖ
abbrev JFYoReprCmReVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFYoReprCmReVlQData C
open Classical in
noncomputable abbrev JFYoReprCmReVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFYoReprCmReVlQInputOf C) : Prop := let i := (yonedaOpCompYonedaObj S.P).app S.X; ∀ x, i.inv (i.hom x) = x
end RepresentableYonedaComponentRecoveries
section RepresentableCoyonedaComponentRecoveries
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCoYoReprCmReVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  P : C ⥤ Type
  X : C
abbrev JFCoYoReprCmReVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCoYoReprCmReVlQData C
open Classical in
noncomputable abbrev JFCoYoReprCmReVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCoYoReprCmReVlQInputOf C) : Prop := let i := (coyonedaCompYonedaObj S.P).app S.X; ∀ x, i.inv (i.hom x) = x
end RepresentableCoyonedaComponentRecoveries
section LargeCurriedCoyonedaComponentRecoveries
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCoYoLaCuCmReVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  P : C ⥤ Type
  X : C
abbrev JFCoYoLaCuCmReVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCoYoLaCuCmReVlQData C
open Classical in
noncomputable abbrev JFCoYoLaCuCmReVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCoYoLaCuCmReVlQInputOf C) : Prop := let i := ((largeCurriedCoyonedaLemma (C := C)).app S.X).app S.P; ∀ x, i.inv (i.hom x) = x
end LargeCurriedCoyonedaComponentRecoveries
section LiftedCoyonedaComponentRecoveries
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCoYoLiCmReVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  P : C ⥤ Type 1
  X : C
abbrev JFCoYoLiCmReVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCoYoLiCmReVlQData C
open Classical in
noncomputable abbrev JFCoYoLiCmReVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCoYoLiCmReVlQInputOf C) : Prop := let i := ((uliftCoyonedaRightOpCompCoyoneda.{1} (C := C)).app S.X).app S.P; ∀ x, i.inv (i.hom x) = x
end LiftedCoyonedaComponentRecoveries
section YonedaExtensionInverses
open CategoryTheory CategoryTheory.Limits Opposite
structure JFYoExInVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  Y : C
  p : ∀ {Z : C}, (Z ⟶ X) → (Z ⟶ Y)
  q : ∀ {Z : C}, (Z ⟶ Y) → (Z ⟶ X)
  a : ∀ {Z : C} (f : Z ⟶ X), q (p f) = f
  b : ∀ {Z : C} (f : Z ⟶ Y), p (q f) = f
  h : ∀ {Z Z' : C} (f : Z' ⟶ Z) (g : Z ⟶ X), p (f ≫ g) = f ≫ p g
abbrev JFYoExInVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFYoExInVlQData C
open Classical in
noncomputable abbrev JFYoExInVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFYoExInVlQInputOf C) : Prop := let i := Yoneda.ext S.X S.Y S.p S.q S.a S.b S.h; i.hom ≫ i.inv = 𝟙 _
end YonedaExtensionInverses
section YonedaLiftShrinkRecoveries
open CategoryTheory CategoryTheory.Limits Opposite
structure JFYoLiShVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  Y : Cᵒᵖ
abbrev JFYoLiShVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFYoLiShVlQData C
open Classical in
noncomputable abbrev JFYoLiShVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFYoLiShVlQInputOf C) : Prop := let i := ((uliftYonedaIsoShrinkYoneda.{1} (C := C)).app S.X).app S.Y; i.hom ≫ i.inv = 𝟙 _
end YonedaLiftShrinkRecoveries
section CoyonedaLiftShrinkRecoveries
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCoYoLiShVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : Cᵒᵖ
  Y : C
abbrev JFCoYoLiShVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCoYoLiShVlQData C
open Classical in
noncomputable abbrev JFCoYoLiShVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCoYoLiShVlQInputOf C) : Prop := let i := ((uliftYonedaIsoShrinkCoyoneda.{1} (C := C)).app S.X).app S.Y; i.hom ≫ i.inv = 𝟙 _
end CoyonedaLiftShrinkRecoveries
section YonedaShrinkEvaluationRecoveries
open CategoryTheory CategoryTheory.Limits Opposite
structure JFYoShEvVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  Y : Cᵒᵖ
abbrev JFYoShEvVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFYoShEvVlQData C
open Classical in
noncomputable abbrev JFYoShEvVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFYoShEvVlQInputOf C) : Prop := let i := (shrinkYonedaCompEvaluationCompUliftFunctorIsoUliftFunctor.{0} (C := C) S.Y).app S.X; i.hom ≫ i.inv = 𝟙 _
end YonedaShrinkEvaluationRecoveries
section CoyonedaShrinkEvaluationRecoveries
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCoYoShEvVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : Cᵒᵖ
  Y : C
abbrev JFCoYoShEvVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCoYoShEvVlQData C
open Classical in
noncomputable abbrev JFCoYoShEvVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCoYoShEvVlQInputOf C) : Prop := let i := (shrinkCoyonedaCompEvaluationCompUliftFunctorIsoUliftFunctor.{0} (C := C) S.Y).app S.X; i.hom ≫ i.inv = 𝟙 _
end CoyonedaShrinkEvaluationRecoveries
section CoyonedaShrinkLiftRecoveries
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCoYoShLiVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  Y : Cᵒᵖ
abbrev JFCoYoShLiVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCoYoShLiVlQData C
open Classical in
noncomputable abbrev JFCoYoShLiVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCoYoShLiVlQInputOf C) : Prop := let i := ((shrinkCoyonedaUliftFunctorIso.{0,1} (C := C)).app (Opposite.op (Opposite.op S.X))).app S.Y; i.hom ≫ i.inv = 𝟙 _
end CoyonedaShrinkLiftRecoveries
section WithTerminalArrowCompositionValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFWiTeArCoVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : WithTerminal C
  Y : WithTerminal C
  f : X ⟶ Y
abbrev JFWiTeArCoVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFWiTeArCoVlQData C
open Classical in
noncomputable abbrev JFWiTeArCoVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFWiTeArCoVlQInputOf C) : Prop := WithTerminal.comp (X := S.X) (Y := S.X) (Z := S.Y) (WithTerminal.id S.X) S.f = S.f
end WithTerminalArrowCompositionValues
section WithInitialArrowCompositionValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFWiInArCoVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : WithInitial C
  Y : WithInitial C
  f : X ⟶ Y
abbrev JFWiInArCoVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFWiInArCoVlQData C
open Classical in
noncomputable abbrev JFWiInArCoVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFWiInArCoVlQInputOf C) : Prop := WithInitial.comp (X := S.X) (Y := S.X) (Z := S.Y) (WithInitial.id S.X) S.f = S.f
end WithInitialArrowCompositionValues
section WithTerminalOptionRecoveries
open CategoryTheory CategoryTheory.Limits Opposite
structure JFWiTeOpReVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : WithTerminal C
abbrev JFWiTeOpReVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFWiTeOpReVlQData C
open Classical in
noncomputable abbrev JFWiTeOpReVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFWiTeOpReVlQInputOf C) : Prop := let e := WithTerminal.optionEquiv C; e (e.symm S.X) = S.X
end WithTerminalOptionRecoveries
section WithInitialOptionRecoveries
open CategoryTheory CategoryTheory.Limits Opposite
structure JFWiInOpReVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : WithInitial C
abbrev JFWiInOpReVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFWiInOpReVlQData C
open Classical in
noncomputable abbrev JFWiInOpReVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFWiInOpReVlQInputOf C) : Prop := let e := WithInitial.optionEquiv C; e (e.symm S.X) = S.X
end WithInitialOptionRecoveries
section WithTerminalLiftComparisons
open CategoryTheory CategoryTheory.Limits Opposite
structure JFWiTeLiCoVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  F : C ⥤ D
  Z : D
  M : ∀ x : C, F.obj x ⟶ Z
  u : ∀ (x y : C) (f : x ⟶ y), F.map f ≫ M y = M x
  G : WithTerminal C ⥤ D
  h : WithTerminal.incl ⋙ G ≅ F
  v : G.obj WithTerminal.star ≅ Z
  w : ∀ x : C, G.map (WithTerminal.starTerminal.from (WithTerminal.incl.obj x)) ≫ v.hom = h.hom.app x ≫ M x
abbrev JFWiTeLiCoVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFWiTeLiCoVlQData C
open Classical in
noncomputable abbrev JFWiTeLiCoVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFWiTeLiCoVlQInputOf C) : Prop := letI := S.d; let i := WithTerminal.liftUnique S.F S.M S.u S.G S.h S.v S.w; i.hom ≫ i.inv = 𝟙 _
end WithTerminalLiftComparisons
section WithInitialLiftComparisons
open CategoryTheory CategoryTheory.Limits Opposite
structure JFWiInLiCoVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  F : C ⥤ D
  Z : D
  M : ∀ x : C, Z ⟶ F.obj x
  u : ∀ (x y : C) (f : x ⟶ y), M x ≫ F.map f = M y
  G : WithInitial C ⥤ D
  h : WithInitial.incl ⋙ G ≅ F
  v : G.obj WithInitial.star ≅ Z
  w : ∀ x : C, v.symm.hom ≫ G.map (WithInitial.starInitial.to (WithInitial.incl.obj x)) = M x ≫ h.symm.hom.app x
abbrev JFWiInLiCoVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFWiInLiCoVlQData C
open Classical in
noncomputable abbrev JFWiInLiCoVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFWiInLiCoVlQInputOf C) : Prop := letI := S.d; let i := WithInitial.liftUnique S.F S.M S.u S.G S.h S.v S.w; i.hom ≫ i.inv = 𝟙 _
end WithInitialLiftComparisons
section ReflexiveMappedRelationValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFReMaReVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  R : C
  X : C
  f : R ⟶ X
  g : R ⟶ X
  u : ReflexiveRelation f g
  F : C ⥤ D
  [a : JointlyMono₂ (F.map f) (F.map g)]
abbrev JFReMaReVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFReMaReVlQData C
open Classical in
noncomputable abbrev JFReMaReVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFReMaReVlQInputOf C) : Prop := letI := S.d; letI := S.a; (ReflexiveRelation.map S.u S.F).r = S.F.map S.u.r
end ReflexiveMappedRelationValues
section SymmetricMappedRelationValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSyMaReVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  R : C
  X : C
  f : R ⟶ X
  g : R ⟶ X
  u : SymmetricRelation f g
  F : C ⥤ D
  [a : JointlyMono₂ (F.map f) (F.map g)]
abbrev JFSyMaReVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSyMaReVlQData C
open Classical in
noncomputable abbrev JFSyMaReVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSyMaReVlQInputOf C) : Prop := letI := S.d; letI := S.a; (SymmetricRelation.map S.u S.F).s = S.F.map S.u.s
end SymmetricMappedRelationValues
section TransitiveMappedRelationValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFTrMaReVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  R : C
  X : C
  f : R ⟶ X
  g : R ⟶ X
  u : TransitiveRelation f g
  F : C ⥤ D
  [a : JointlyMono₂ (F.map f) (F.map g)]
  [b : PreservesLimitsOfShape WalkingCospan F]
abbrev JFTrMaReVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFTrMaReVlQData C
open Classical in
noncomputable abbrev JFTrMaReVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFTrMaReVlQInputOf C) : Prop := letI := S.d; letI := S.a; letI := S.b; (TransitiveRelation.map S.u S.F).t = S.F.map S.u.t
end TransitiveMappedRelationValues
section ReflexiveInternalTypeValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFReInTyVlQInputOf where
  X : Type
  φ : X → X → Prop
  a : Std.Refl φ
open Classical in
noncomputable abbrev JFReInTyVlQLawOf (S : JFReInTyVlQInputOf) : Prop := let i := TypeCat.ReflexiveRelation.ofRefl S.a; i.r ≫ TypeCat.p₁OfRel S.φ = 𝟙 _
end ReflexiveInternalTypeValues
section SymmetricInternalTypeValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSyInTyVlQInputOf where
  X : Type
  φ : X → X → Prop
  [a : Std.Symm φ]
open Classical in
noncomputable abbrev JFSyInTyVlQLawOf (S : JFSyInTyVlQInputOf) : Prop := letI := S.a; let i := TypeCat.SymmetricRelation.ofSymmetric (φ := S.φ); i.s ≫ TypeCat.p₁OfRel S.φ = TypeCat.p₂OfRel S.φ
end SymmetricInternalTypeValues
section TransitiveInternalTypeValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFTrInTyVlQInputOf where
  X : Type
  φ : X → X → Prop
  a : IsTrans X φ
open Classical in
noncomputable abbrev JFTrInTyVlQLawOf (S : JFTrInTyVlQInputOf) : Prop := let i := TypeCat.TransitiveRelation.ofIsTrans S.a; i.t ≫ TypeCat.p₁OfRel S.φ = i.c.fst ≫ TypeCat.p₁OfRel S.φ
end TransitiveInternalTypeValues
section SetEquivalenceInternalValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSeEqInVlQInputOf where
  X : Type
  φ : X → X → Prop
  a : Equivalence φ
open Classical in
noncomputable abbrev JFSeEqInVlQLawOf (S : JFSeEqInVlQInputOf) : Prop := (TypeCat.EquivalenceRelation.ofEquivalence S.a).r ≫ TypeCat.p₁OfRel S.φ = 𝟙 _
end SetEquivalenceInternalValues
section InternalRelationComponentValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFInReCmVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  R : C
  X : C
  f : R ⟶ X
  g : R ⟶ X
  a : EquivalenceRelation f g
abbrev JFInReCmVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFInReCmVlQData C
open Classical in
noncomputable abbrev JFInReCmVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFInReCmVlQInputOf C) : Prop := let i := EquivalenceRelation.toSymmetricRelation S.a; let j := EquivalenceRelation.toTransitiveRelation S.a; i.s ≫ S.f = S.g ∧ j.t ≫ S.f = j.c.fst ≫ S.f
end InternalRelationComponentValues
section KernelPairRelationValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFKePaReVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  R : C
  X : C
  f : R ⟶ X
  g : R ⟶ X
  Y : C
  q : X ⟶ Y
  t : PullbackCone g f
  u : IsLimit t
  h : IsKernelPair q f g
abbrev JFKePaReVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFKePaReVlQData C
open Classical in
noncomputable abbrev JFKePaReVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFKePaReVlQInputOf C) : Prop := (IsKernelPair.equivalenceRelation S.q S.f S.g S.u S.h).r ≫ S.f = 𝟙 _
end KernelPairRelationValues
section EffectiveRelationCoequalizerValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFEfReCoVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  R : C
  X : C
  f : R ⟶ X
  g : R ⟶ X
  e : EffectiveEquivalenceRelation f g
abbrev JFEfReCoVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFEfReCoVlQData C
open Classical in
noncomputable abbrev JFEfReCoVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFEfReCoVlQInputOf C) : Prop := let i := EffectiveEquivalenceRelation.isCoequalizer S.f S.g S.e; ∀ j, i = j
end EffectiveRelationCoequalizerValues
section SkeletonEqualityIsomorphisms
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSkEqIsVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  Y : C
  h : toSkeleton X = toSkeleton Y
abbrev JFSkEqIsVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSkEqIsVlQData C
open Classical in
noncomputable abbrev JFSkEqIsVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSkEqIsVlQInputOf C) : Prop := let i := Skeleton.isoOfEq S.h; i.hom ≫ i.inv = 𝟙 _
end SkeletonEqualityIsomorphisms
section ThinSkeletonUnitComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFThSkUnCmVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  [a : Quiver.IsThin C]
  X : ThinSkeleton C
abbrev JFThSkUnCmVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFThSkUnCmVlQData C
open Classical in
noncomputable abbrev JFThSkUnCmVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFThSkUnCmVlQInputOf C) : Prop := letI := S.a; let i := (ThinSkeleton.equivalence C).unitIso.app S.X; i.hom ≫ i.inv = 𝟙 _
end ThinSkeletonUnitComponents
section ThinSkeletonDescentComparisons
open CategoryTheory CategoryTheory.Limits Opposite
structure JFThSkDeCoVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  [a : Quiver.IsThin C]
  F : C ⥤ D
abbrev JFThSkDeCoVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFThSkDeCoVlQData C
open Classical in
noncomputable abbrev JFThSkDeCoVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFThSkDeCoVlQInputOf C) : Prop := letI := S.d; letI := S.a; let i := ThinSkeleton.fromThinSkeletonCompToThinSkeletonIso S.F; i.hom ≫ i.inv = 𝟙 _
end ThinSkeletonDescentComparisons
section ThinSkeletonRepresentativeComparisons
open CategoryTheory CategoryTheory.Limits Opposite
structure JFThSkReCoVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  [a : Quiver.IsThin C]
  [b : Quiver.IsThin D]
  F : C ⥤ D
abbrev JFThSkReCoVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFThSkReCoVlQData C
open Classical in
noncomputable abbrev JFThSkReCoVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFThSkReCoVlQInputOf C) : Prop := letI := S.d; letI := S.a; letI := S.b; let i := ThinSkeleton.mapCompFromThinSkeletonIso S.F; i.hom ≫ i.inv = 𝟙 _
end ThinSkeletonRepresentativeComparisons
section ThinSkeletonAdjointValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFThSkAdVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  [a : Quiver.IsThin C]
  [b : Quiver.IsThin D]
  L : C ⥤ D
  R : D ⥤ C
  q : L ⊣ R
  X : ThinSkeleton C
  Y : ThinSkeleton D
abbrev JFThSkAdVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFThSkAdVlQData C
open Classical in
noncomputable abbrev JFThSkAdVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFThSkAdVlQInputOf C) : Prop := letI := S.d; letI := S.a; letI := S.b; let i := (ThinSkeleton.lowerAdjunction S.R S.L S.q).homEquiv S.X S.Y; ∀ x, i.symm (i x) = x
end ThinSkeletonAdjointValues
section ThinSkeletonArrowNaturality
open CategoryTheory CategoryTheory.Limits Opposite
structure JFThSkArNaVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  F : C ⥤ D
  G : C ⥤ D
  α : F ⟶ G
  X : ThinSkeleton C
  Y : ThinSkeleton C
  f : X ⟶ Y
abbrev JFThSkArNaVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFThSkArNaVlQData C
open Classical in
noncomputable abbrev JFThSkArNaVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFThSkArNaVlQInputOf C) : Prop := letI := S.d; let i := ThinSkeleton.mapNatTrans S.α; (ThinSkeleton.map S.F).map S.f ≫ i.app S.Y = i.app S.X ≫ (ThinSkeleton.map S.G).map S.f
end ThinSkeletonArrowNaturality
section ThinSkeletonBifunctorObjectValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFThSkBiVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  E : Type
  [e : Leanify.Types.SmallCategory E]
  F : C ⥤ D ⥤ E
  X : C
  Y : D
abbrev JFThSkBiVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFThSkBiVlQData C
open Classical in
noncomputable abbrev JFThSkBiVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFThSkBiVlQInputOf C) : Prop := letI := S.d; letI := S.e; ThinSkeleton.map₂ObjMap S.F (ThinSkeleton.mk S.X) (ThinSkeleton.mk S.Y) = ThinSkeleton.mk ((S.F.obj S.X).obj S.Y)
end ThinSkeletonBifunctorObjectValues
section HoUniverseLiftComparisonValues
open CategoryTheory CategoryTheory.Limits Opposite
attribute [local instance] uliftCategory
structure JFHoUnLiCoVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
abbrev JFHoUnLiCoVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFHoUnLiCoVlQData C
open Classical in
noncomputable abbrev JFHoUnLiCoVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFHoUnLiCoVlQInputOf C) : Prop := (ULiftHom.equiv (C := C) : C ≌ ULiftHom.{1} C).functor.obj S.X = (ULiftHom.objEquiv : C ≃ ULiftHom.{1} C) S.X
end HoUniverseLiftComparisonValues
section CaUniverseLiftComparisonValues
open CategoryTheory CategoryTheory.Limits Opposite
attribute [local instance] uliftCategory
structure JFCaUnLiCoVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
abbrev JFCaUnLiCoVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCaUnLiCoVlQData C
open Classical in
noncomputable abbrev JFCaUnLiCoVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCaUnLiCoVlQInputOf C) : Prop := (ULiftHomULiftCategory.equiv.{1,1} C).functor.obj S.X = ULiftHomULiftCategory.objEquiv.{1,1} S.X
end CaUniverseLiftComparisonValues
section LiftedFunctorCategoryValues
open CategoryTheory CategoryTheory.Limits Opposite
attribute [local instance] uliftCategory
structure JFLiFuCaVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  F : C ⥤ D
abbrev JFLiFuCaVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFLiFuCaVlQData C
open Classical in
noncomputable abbrev JFLiFuCaVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLiFuCaVlQInputOf C) : Prop := letI := S.d; let e := (ULiftHomULiftCategory.equivCongrLeft (C := C) (D := S.D) : (C ⥤ S.D) ≃ (C ⥤ ULiftHom.{1} (ULift.{1} S.D))); e.symm (e S.F) = S.F
end LiftedFunctorCategoryValues
section PointedBundlingValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPtBuVlQInputOf where
  X : Type
  p : X
open Classical in
noncomputable abbrev JFPtBuVlQLawOf (S : JFPtBuVlQInputOf) : Prop := (Prod.Pointed S.p).point = S.p
end PointedBundlingValues
section BipointedBundlingValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFBiBuVlQInputOf where
  X : Type
  p : X × X
open Classical in
noncomputable abbrev JFBiBuVlQLawOf (S : JFBiBuVlQInputOf) : Prop := (Prod.Bipointed S.p).toProd = S.p
end BipointedBundlingValues
section DistinctPointBundlingValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFTwBuVlQInputOf where
  X : Type
  p : TwoPointing X
open Classical in
noncomputable abbrev JFTwBuVlQLawOf (S : JFTwBuVlQInputOf) : Prop := (TwoPointing.TwoP S.p).toTwoPointing = S.p
end DistinctPointBundlingValues
section FreePointedForgetfulAdjunctionValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFFrPoFoAdVlQInputOf where
  X : Type
  Y : Pointed.{0}
open Classical in
noncomputable abbrev JFFrPoFoAdVlQLawOf (S : JFFrPoFoAdVlQInputOf) : Prop := let i := typeToPointedForgetAdjunction.homEquiv S.X S.Y; ∀ x, i.symm (i x) = x
end FreePointedForgetfulAdjunctionValues
section FstBipointedForgetfulAdjunctionValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFFBiFoAdVlQInputOf where
  X : Pointed.{0}
  Y : Bipointed.{0}
open Classical in
noncomputable abbrev JFFBiFoAdVlQLawOf (S : JFFBiFoAdVlQInputOf) : Prop := let i := pointedToBipointedFstBipointedToPointedFstAdjunction.homEquiv S.X S.Y; ∀ x, i.symm (i x) = x
end FstBipointedForgetfulAdjunctionValues
section FstTwoPForgetfulAdjunctionValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFFTwFoAdVlQInputOf where
  X : Pointed.{0}
  Y : TwoP.{0}
open Classical in
noncomputable abbrev JFFTwFoAdVlQLawOf (S : JFFTwFoAdVlQInputOf) : Prop := let i := pointedToTwoPFstForgetCompBipointedToPointedFstAdjunction.homEquiv S.X S.Y; ∀ x, i.symm (i x) = x
end FstTwoPForgetfulAdjunctionValues
section SndBipointedForgetfulAdjunctionValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSBiFoAdVlQInputOf where
  X : Pointed.{0}
  Y : Bipointed.{0}
open Classical in
noncomputable abbrev JFSBiFoAdVlQLawOf (S : JFSBiFoAdVlQInputOf) : Prop := let i := pointedToBipointedSndBipointedToPointedSndAdjunction.homEquiv S.X S.Y; ∀ x, i.symm (i x) = x
end SndBipointedForgetfulAdjunctionValues
section SndTwoPForgetfulAdjunctionValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSTwFoAdVlQInputOf where
  X : Pointed.{0}
  Y : TwoP.{0}
open Classical in
noncomputable abbrev JFSTwFoAdVlQLawOf (S : JFSTwFoAdVlQInputOf) : Prop := let i := pointedToTwoPSndForgetCompBipointedToPointedSndAdjunction.homEquiv S.X S.Y; ∀ x, i.symm (i x) = x
end SndTwoPForgetfulAdjunctionValues
section QuiverIsoFromEquivalenceValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFQuIsEqVlQInputOf where
  V : Type
  W : Type
  [a : Quiver.{0} V]
  [b : Quiver.{0} W]
  e : V ≃ W
  h : ∀ X Y : V, (X ⟶ Y) ≃ (e X ⟶ e Y)
open Classical in
noncomputable abbrev JFQuIsEqVlQLawOf (S : JFQuIsEqVlQInputOf) : Prop := letI := S.a; letI := S.b; let i := Quiv.isoOfEquiv S.e S.h; i.hom ≫ i.inv = 𝟙 _
end QuiverIsoFromEquivalenceValues
section ReflexiveQuiverIsoFromEquivalenceValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFReQuIsEqVlQInputOf where
  V : Type
  W : Type
  [a : ReflQuiver.{0} V]
  [b : ReflQuiver.{0} W]
  e : V ≃ W
  h : ∀ X Y : V, (X ⟶ Y) ≃ (e X ⟶ e Y)
  u : ∀ X : V, h _ _ (ReflQuiver.id X) = ReflQuiver.id (obj := W) (e X)
open Classical in
noncomputable abbrev JFReQuIsEqVlQLawOf (S : JFReQuIsEqVlQInputOf) : Prop := letI := S.a; letI := S.b; let i := ReflQuiv.isoOfEquiv S.e S.h S.u; i.hom ≫ i.inv = 𝟙 _
end ReflexiveQuiverIsoFromEquivalenceValues
section ReflexiveQuiverIsoFromQuiverIsoValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFReQuIsQiVlQInputOf where
  V : Type
  W : Type
  [a : ReflQuiver.{0} V]
  [b : ReflQuiver.{0} W]
  e : Quiv.of V ≅ Quiv.of W
  u : ∀ X : V, e.hom.map (ReflQuiver.id X) = ReflQuiver.id (obj := W) (e.hom.obj X)
open Classical in
noncomputable abbrev JFReQuIsQiVlQLawOf (S : JFReQuIsQiVlQInputOf) : Prop := letI := S.a; letI := S.b; let i := ReflQuiv.isoOfQuivIso (V := S.V) (W := S.W) S.e S.u; i.hom ≫ i.inv = 𝟙 _
end ReflexiveQuiverIsoFromQuiverIsoValues
section PathCompositionNaturalityValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPaCoNaVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  F : C ⥤ D
abbrev JFPaCoNaVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFPaCoNaVlQData C
open Classical in
noncomputable abbrev JFPaCoNaVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPaCoNaVlQInputOf C) : Prop := letI := S.d; let i := Quiv.pathCompositionNaturality S.F; i.hom ≫ i.inv = 𝟙 _
end PathCompositionNaturalityValues
section FreePathCompositionValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFFrPaCoVlQInputOf where
  V : Type
  [a : Quiver.{0} V]
open Classical in
noncomputable abbrev JFFrPaCoVlQLawOf (S : JFFrPaCoVlQInputOf) : Prop := letI := S.a; let i := Quiv.freeMapPathsOfCompPathCompositionIso S.V; i.hom ≫ i.inv = 𝟙 _
end FreePathCompositionValues
section ReflexiveFreeQuotientValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFReFrQuVlQInputOf where
  V : ReflQuiv.{0,0}
open Classical in
noncomputable abbrev JFReFrQuVlQLawOf (S : JFReFrQuVlQInputOf) : Prop := Cat.freeReflNatTrans.app S.V = (Cat.FreeRefl.quotientFunctor S.V).toCatHom
end ReflexiveFreeQuotientValues
section ReflexiveFunctorValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFReFuPrVlQInputOf where
  C : Cat.{0,0}
  D : Cat.{0,0}
  F : ReflQuiv.of C ⟶ ReflQuiv.of D
  h : ∀ {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z), F.map (CategoryStruct.comp (obj := C) f g) = CategoryStruct.comp (obj := D) (F.map f) (F.map g)
  X : C
open Classical in
noncomputable abbrev JFReFuPrVlQLawOf (S : JFReFuPrVlQInputOf) : Prop := (ReflPrefunctor.toFunctor (C := S.C) (D := S.D) S.F S.h).obj S.X = S.F.obj S.X
end ReflexiveFunctorValues
section InitialFactorisationEndomorphisms
open CategoryTheory CategoryTheory.Limits Opposite
structure JFInFaEnVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  Y : C
  f : X ⟶ Y
abbrev JFInFaEnVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFInFaEnVlQData C
open Classical in
noncomputable abbrev JFInFaEnVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFInFaEnVlQInputOf C) : Prop := (Factorisation.IsInitial_initial (f := S.f)).to (Factorisation.initial : Factorisation S.f) = 𝟙 _
end InitialFactorisationEndomorphisms
section TerminalFactorisationEndomorphisms
open CategoryTheory CategoryTheory.Limits Opposite
structure JFTeFaEnVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  Y : C
  f : X ⟶ Y
abbrev JFTeFaEnVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFTeFaEnVlQData C
open Classical in
noncomputable abbrev JFTeFaEnVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFTeFaEnVlQInputOf C) : Prop := (Factorisation.IsTerminal_terminal (f := S.f)).from (Factorisation.terminal : Factorisation S.f) = 𝟙 _
end TerminalFactorisationEndomorphisms
section PairwiseIdentityCompositionValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPaIdCoVlQInputOf where
  I : Type
  X : Pairwise I
  Y : Pairwise I
  f : X ⟶ Y
open Classical in
noncomputable abbrev JFPaIdCoVlQLawOf (S : JFPaIdCoVlQInputOf) : Prop := Pairwise.comp (o₁ := S.X) (o₂ := S.X) (o₃ := S.Y) (Pairwise.id S.X) S.f = S.f
end PairwiseIdentityCompositionValues
section OppositeOrderMapValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFOpOrMaVlQInputOf where
  X : Type
  [a : Preorder X]
  i : X
  j : X
  h : i ≤ j
open Classical in
noncomputable abbrev JFOpOrMaVlQLawOf (S : JFOpOrMaVlQInputOf) : Prop := letI := S.a; (opHomOfLE (x := op S.i) (y := op S.j) S.h).unop = homOfLE S.h
end OppositeOrderMapValues
section OrderGaloisAdjointValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFOrGaAdVlQInputOf where
  X : Type
  Y : Type
  [a : Preorder X]
  [b : Preorder Y]
  f : X → Y
  g : Y → X
  h : GaloisConnection f g
  i : X
  j : Y
open Classical in
noncomputable abbrev JFOrGaAdVlQLawOf (S : JFOrGaAdVlQInputOf) : Prop := letI := S.a; letI := S.b; let e := (GaloisConnection.adjunction S.h).homEquiv S.i S.j; ∀ x, e.symm (e x) = x
end OrderGaloisAdjointValues
section SingletonEffectiveDescentIdentities
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSiEfDeIdVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  B : C
  f : X ⟶ B
  [a : EffectiveEpi f]
abbrev JFSiEfDeIdVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSiEfDeIdVlQData C
open Classical in
noncomputable abbrev JFSiEfDeIdVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSiEfDeIdVlQInputOf C) : Prop := letI := S.a; (effectiveEpiFamilyStructSingletonOfEffectiveEpi S.f).desc (fun (_ : Unit) => S.f) (fun _ _ _ _ h => h) = 𝟙 _
end SingletonEffectiveDescentIdentities
section CoproductIsoEffectiveDescentIdentities
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCoIsEfDeIdVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  I : Type
  X : I → C
  B : C
  f : ∀ i, X i ⟶ B
  [a : HasCoproduct X]
  [b : IsIso (Limits.Sigma.desc f)]
abbrev JFCoIsEfDeIdVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCoIsEfDeIdVlQData C
open Classical in
noncomputable abbrev JFCoIsEfDeIdVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCoIsEfDeIdVlQInputOf C) : Prop := letI := S.a; letI := S.b; (effectiveEpiFamilyStructOfIsIsoDesc S.X S.f).desc S.f (fun _ _ _ _ h => h) = 𝟙 _
end CoproductIsoEffectiveDescentIdentities
section CoproductEpiEffectiveDescentIdentities
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCoEpEfDeIdVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  I : Type
  X : I → C
  B : C
  f : ∀ i, X i ⟶ B
  [a : HasCoproduct X]
  [b : EffectiveEpi (Limits.Sigma.desc f)]
  [c : ∀ {Z : C} (g : Z ⟶ ∐ X) (i : I), HasPullback g (Limits.Sigma.ι X i)]
  [u : ∀ {Z : C} (g : Z ⟶ ∐ X), HasCoproduct (fun i ↦ pullback g (Limits.Sigma.ι X i))]
  [v : ∀ {Z : C} (g : Z ⟶ ∐ X), Epi (Limits.Sigma.desc (fun i ↦ pullback.fst g (Limits.Sigma.ι X i)))]
abbrev JFCoEpEfDeIdVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCoEpEfDeIdVlQData C
open Classical in
noncomputable abbrev JFCoEpEfDeIdVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCoEpEfDeIdVlQInputOf C) : Prop := letI := S.a; letI := S.b; letI : ∀ {Z : C} (g : Z ⟶ ∐ S.X) (i : S.I), HasPullback g (Limits.Sigma.ι S.X i) := S.c; letI : ∀ {Z : C} (g : Z ⟶ ∐ S.X), HasCoproduct (fun i ↦ pullback g (Limits.Sigma.ι S.X i)) := S.u; letI : ∀ {Z : C} (g : Z ⟶ ∐ S.X), Epi (Limits.Sigma.desc (fun i ↦ pullback.fst g (Limits.Sigma.ι S.X i))) := S.v; (effectiveEpiFamilyStructOfEffectiveEpiDesc S.X S.f).desc S.f (fun _ _ _ _ h => h) = 𝟙 _
end CoproductEpiEffectiveDescentIdentities
section EquivalenceEffectiveDescentIdentities
open CategoryTheory CategoryTheory.Limits Opposite
structure JFEqEfDeIdVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  I : Type
  X : I → C
  B : C
  f : ∀ i, X i ⟶ B
  [a : EffectiveEpiFamily X f]
  e : C ≌ D
abbrev JFEqEfDeIdVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFEqEfDeIdVlQData C
open Classical in
noncomputable abbrev JFEqEfDeIdVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFEqEfDeIdVlQInputOf C) : Prop := letI := S.d; letI := S.a; (effectiveEpiFamilyStructOfEquivalence S.e S.X S.f).desc (fun i => S.e.functor.map (S.f i)) (fun _ _ _ _ h => h) = 𝟙 _
end EquivalenceEffectiveDescentIdentities
section PostIsoEffectiveDescentIdentities
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPoIsEfDeIdVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  I : Type
  X : I → C
  B : C
  f : ∀ i, X i ⟶ B
  [a : EffectiveEpiFamily X f]
  Y : C
  g : B ⟶ Y
  [b : IsIso g]
abbrev JFPoIsEfDeIdVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFPoIsEfDeIdVlQData C
open Classical in
noncomputable abbrev JFPoIsEfDeIdVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPoIsEfDeIdVlQInputOf C) : Prop := letI := S.a; letI := S.b; (effectiveEpiFamilyStructCompIso S.X S.f S.g).desc (fun i => S.f i ≫ S.g) (fun _ _ _ _ h => h) = 𝟙 _
end PostIsoEffectiveDescentIdentities
section SplitEffectiveDescentIdentities
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSpEfDeIdVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  I : Type
  X : I → C
  B : C
  f : ∀ i, X i ⟶ B
  [a : EffectiveEpiFamily X f]
  Y : I → C
  g : ∀ i, Y i ⟶ X i
  [b : ∀ i, IsSplitEpi (g i)]
abbrev JFSpEfDeIdVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSpEfDeIdVlQData C
open Classical in
noncomputable abbrev JFSpEfDeIdVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSpEfDeIdVlQInputOf C) : Prop := letI := S.a; letI := S.b; (effectiveEpiFamilyStructCompOfEffectiveEpiSplitEpi S.f S.g).desc (fun i => S.g i ≫ S.f i) (fun _ _ _ _ h => h) = 𝟙 _
end SplitEffectiveDescentIdentities
section SplitChoiceEffectiveDescentIdentities
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSpChEfDeIdVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  I : Type
  X : I → C
  B : C
  f : ∀ i, X i ⟶ B
  [a : EffectiveEpiFamily X f]
  Y : I → C
  g : ∀ i, Y i ⟶ X i
  r : ∀ i, X i ⟶ Y i
  w : ∀ i, r i ≫ g i = 𝟙 _
abbrev JFSpChEfDeIdVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSpChEfDeIdVlQData C
open Classical in
noncomputable abbrev JFSpChEfDeIdVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSpChEfDeIdVlQInputOf C) : Prop := letI := S.a; (effectiveEpiFamilyStructCompOfEffectiveEpiSplitEpi' S.f S.g S.r S.w).desc (fun i => S.g i ≫ S.f i) (fun _ _ _ _ h => h) = 𝟙 _
end SplitChoiceEffectiveDescentIdentities
section CancellationEffectiveDescentIdentities
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCaEfDeIdVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  I : Type
  X : I → C
  B : C
  f : ∀ i, X i ⟶ B
  Y : I → C
  g : ∀ i, Y i ⟶ X i
  [a : EffectiveEpiFamily Y (fun i => g i ≫ f i)]
  [b : ∀ i, Epi (g i)]
abbrev JFCaEfDeIdVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCaEfDeIdVlQData C
open Classical in
noncomputable abbrev JFCaEfDeIdVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCaEfDeIdVlQInputOf C) : Prop := letI := S.a; letI := S.b; (effectiveEpiFamilyStructOfComp S.g S.f).desc S.f (fun _ _ _ _ h => h) = 𝟙 _
end CancellationEffectiveDescentIdentities
section ForwardModelLocalizationRecoveries
open CategoryTheory CategoryTheory.Limits Opposite
structure JFFoMoLoReVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  L : C ⥤ D
  W : MorphismProperty C
  [a : L.IsLocalization W]
abbrev JFFoMoLoReVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFFoMoLoReVlQData C
open Classical in
noncomputable abbrev JFFoMoLoReVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFoMoLoReVlQInputOf C) : Prop := letI := S.d; letI := S.a; let i := (Localization.qCompEquivalenceFromModelFunctorIso S.L S.W); i.hom ≫ i.inv = 𝟙 _
end ForwardModelLocalizationRecoveries
section InverseModelLocalizationRecoveries
open CategoryTheory CategoryTheory.Limits Opposite
structure JFInMoLoReVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  L : C ⥤ D
  W : MorphismProperty C
  [a : L.IsLocalization W]
abbrev JFInMoLoReVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFInMoLoReVlQData C
open Classical in
noncomputable abbrev JFInMoLoReVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFInMoLoReVlQInputOf C) : Prop := letI := S.d; letI := S.a; let i := (Localization.compEquivalenceFromModelInverseIso S.L S.W); i.hom ≫ i.inv = 𝟙 _
end InverseModelLocalizationRecoveries
section InverseUniquenessLocalizationRecoveries
open CategoryTheory CategoryTheory.Limits Opposite
structure JFInUnLoReVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  E : Type
  [e : Leanify.Types.SmallCategory E]
  L : C ⥤ D
  W : MorphismProperty C
  [a : L.IsLocalization W]
  M : C ⥤ E
  [b : M.IsLocalization W]
abbrev JFInUnLoReVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFInUnLoReVlQData C
open Classical in
noncomputable abbrev JFInUnLoReVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFInUnLoReVlQInputOf C) : Prop := letI := S.d; letI := S.e; letI := S.a; letI := S.b; let i := (Localization.compUniqInverse S.L S.M S.W); i.hom ≫ i.inv = 𝟙 _
end InverseUniquenessLocalizationRecoveries
section FunctorUniquenessLocalizationRecoveries
open CategoryTheory CategoryTheory.Limits Opposite
structure JFFuUnLoReVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  E : Type
  [e : Leanify.Types.SmallCategory E]
  L : C ⥤ D
  W : MorphismProperty C
  [a : L.IsLocalization W]
  M : C ⥤ E
  [b : M.IsLocalization W]
  F : D ⥤ E
  i : L ⋙ F ≅ M
abbrev JFFuUnLoReVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFFuUnLoReVlQData C
open Classical in
noncomputable abbrev JFFuUnLoReVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFuUnLoReVlQInputOf C) : Prop := letI := S.d; letI := S.e; letI := S.a; letI := S.b; let i := (Localization.isoUniqFunctor S.L S.M S.W S.F S.i); i.hom ≫ i.inv = 𝟙 _
end FunctorUniquenessLocalizationRecoveries
section LocalizationInvertingFunctorUnits
open CategoryTheory CategoryTheory.Limits Opposite
structure JFLoInFuUnVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  E : Type
  [e : Leanify.Types.SmallCategory E]
  L : C ⥤ D
  W : MorphismProperty C
  [a : L.IsLocalization W]
abbrev JFLoInFuUnVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFLoInFuUnVlQData C
open Classical in
noncomputable abbrev JFLoInFuUnVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLoInFuUnVlQInputOf C) : Prop := letI := S.d; letI := S.e; letI := S.a; let i := (Localization.functorEquivalence S.L S.W S.E).unitIso; i.hom ≫ i.inv = 𝟙 _
end LocalizationInvertingFunctorUnits
section OppositeStrictLocalizationLiftValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFOpStLoLiVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  E : Type
  [e : Leanify.Types.SmallCategory E]
  W : MorphismProperty C
  L : C ⥤ D
  a : Localization.StrictUniversalPropertyFixedTarget L W Eᵒᵖ
  F : Cᵒᵖ ⥤ E
  hF : W.op.IsInvertedBy F
abbrev JFOpStLoLiVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFOpStLoLiVlQData C
open Classical in
noncomputable abbrev JFOpStLoLiVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFOpStLoLiVlQInputOf C) : Prop := letI := S.d; letI := S.e; S.L.op ⋙ (Localization.StrictUniversalPropertyFixedTarget.op S.a).lift S.F S.hF = S.F
end OppositeStrictLocalizationLiftValues
section ProductStrictLocalizationLiftValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPrStLoLiVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  E : Type
  [e : Leanify.Types.SmallCategory E]
  W : MorphismProperty C
  V : MorphismProperty D
  [a : W.ContainsIdentities]
  [b : V.ContainsIdentities]
  F : C × D ⥤ E
  hF : (W.prod V).IsInvertedBy F
abbrev JFPrStLoLiVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFPrStLoLiVlQData C
open Classical in
noncomputable abbrev JFPrStLoLiVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPrStLoLiVlQInputOf C) : Prop := letI := S.d; letI := S.e; letI := S.a; letI := S.b; (S.W.Q.prod S.V.Q) ⋙ (Localization.StrictUniversalPropertyFixedTarget.prod (E := S.E) S.W S.V).lift S.F S.hF = S.F
end ProductStrictLocalizationLiftValues
section CompositeStrictLocalizationLiftValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCoStLoLiVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  H : Type
  [h : Leanify.Types.SmallCategory H]
  E : Type
  [e : Leanify.Types.SmallCategory E]
  W : MorphismProperty C
  V : MorphismProperty D
  U : MorphismProperty C
  L : C ⥤ D
  M : D ⥤ H
  a : Localization.StrictUniversalPropertyFixedTarget L W E
  b : Localization.StrictUniversalPropertyFixedTarget M V E
  u : U.IsInvertedBy (L ⋙ M)
  v : W ≤ U
  w : V ≤ U.map L
  F : C ⥤ E
  hF : U.IsInvertedBy F
abbrev JFCoStLoLiVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCoStLoLiVlQData C
open Classical in
noncomputable abbrev JFCoStLoLiVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCoStLoLiVlQInputOf C) : Prop := letI := S.d; letI := S.h; letI := S.e; (S.L ⋙ S.M) ⋙ (Localization.StrictUniversalPropertyFixedTarget.comp S.a S.b S.U S.u S.v S.w).lift S.F S.hF = S.F
end CompositeStrictLocalizationLiftValues
section QuotientStrictLocalizationLiftValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFQuStLoLiVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  E : Type
  [e : Leanify.Types.SmallCategory E]
  R : HomRel C
  W : MorphismProperty C
  V : MorphismProperty (CategoryTheory.Quotient R)
  a : R.FactorsThroughLocalization W
  b : W = V.inverseImage (CategoryTheory.Quotient.functor R)
  L : CategoryTheory.Quotient R ⥤ D
  u : Localization.StrictUniversalPropertyFixedTarget L V E
  F : C ⥤ E
  hF : W.IsInvertedBy F
abbrev JFQuStLoLiVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFQuStLoLiVlQData C
open Classical in
noncomputable abbrev JFQuStLoLiVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFQuStLoLiVlQInputOf C) : Prop := letI := S.d; letI := S.e; (CategoryTheory.Quotient.functor S.R ⋙ S.L) ⋙ (HomRel.FactorsThroughLocalization.strictUniversalPropertyFixedTarget S.a S.b S.L S.u).lift S.F S.hF = S.F
end QuotientStrictLocalizationLiftValues
section CanonicalQuotientStrictLocalizationLiftValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCaQuStLoLiVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  E : Type
  [e : Leanify.Types.SmallCategory E]
  R : HomRel C
  W : MorphismProperty C
  V : MorphismProperty (CategoryTheory.Quotient R)
  a : R.FactorsThroughLocalization W
  b : W = V.inverseImage (CategoryTheory.Quotient.functor R)
  F : C ⥤ E
  hF : W.IsInvertedBy F
abbrev JFCaQuStLoLiVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCaQuStLoLiVlQData C
open Classical in
noncomputable abbrev JFCaQuStLoLiVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCaQuStLoLiVlQInputOf C) : Prop := letI := S.e; (CategoryTheory.Quotient.functor S.R ⋙ S.V.Q) ⋙ (HomRel.FactorsThroughLocalization.strictUniversalPropertyFixedTarget' S.a S.b S.E).lift S.F S.hF = S.F
end CanonicalQuotientStrictLocalizationLiftValues
section IdentityTransfiniteRecoveryValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFIdTfReVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  W : MorphismProperty C
  X : C
abbrev JFIdTfReVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFIdTfReVlQData C
open Classical in
noncomputable abbrev JFIdTfReVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFIdTfReVlQInputOf C) : Prop := let i := MorphismProperty.TransfiniteCompositionOfShape.id S.W S.X; i.isoBot.inv ≫ i.incl.app ⊥ = 𝟙 S.X
end IdentityTransfiniteRecoveryValues
section CompositeTransfiniteRecoveryValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCoTfReVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  W : MorphismProperty C
  X : C
  Y : C
  Z : C
  f : X ⟶ Y
  g : Y ⟶ Z
  u : W f
  v : W g
abbrev JFCoTfReVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCoTfReVlQData C
open Classical in
noncomputable abbrev JFCoTfReVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCoTfReVlQInputOf C) : Prop := let i := MorphismProperty.TransfiniteCompositionOfShape.ofComp S.f S.g S.u S.v; i.isoBot.inv ≫ i.incl.app ⊥ = S.f ≫ S.g
end CompositeTransfiniteRecoveryValues
section InitialSegmentTransfiniteRecoveryValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFInSeTfReVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  W : MorphismProperty C
  X : C
  Y : C
  f : X ⟶ Y
  J : Type
  [a : LinearOrder J]
  [b : SuccOrder J]
  [u : OrderBot J]
  [v : WellFoundedLT J]
  t : W.TransfiniteCompositionOfShape J f
  j : J
abbrev JFInSeTfReVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFInSeTfReVlQData C
open Classical in
noncomputable abbrev JFInSeTfReVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFInSeTfReVlQInputOf C) : Prop := letI := S.a; letI := S.b; letI := S.u; letI := S.v; let i := MorphismProperty.TransfiniteCompositionOfShape.iic S.t S.j; i.isoBot.inv ≫ i.incl.app ⊥ = S.t.F.map (homOfLE bot_le : ⊥ ⟶ S.j)
end InitialSegmentTransfiniteRecoveryValues
section FinalSegmentTransfiniteRecoveryValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFFiSeTfReVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  W : MorphismProperty C
  X : C
  Y : C
  f : X ⟶ Y
  J : Type
  [a : LinearOrder J]
  [b : SuccOrder J]
  [u : OrderBot J]
  [v : WellFoundedLT J]
  t : W.TransfiniteCompositionOfShape J f
  j : J
abbrev JFFiSeTfReVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFFiSeTfReVlQData C
open Classical in
noncomputable abbrev JFFiSeTfReVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFiSeTfReVlQInputOf C) : Prop := letI := S.a; letI := S.b; letI := S.u; letI := S.v; let i := MorphismProperty.TransfiniteCompositionOfShape.ici S.t S.j; i.isoBot.inv ≫ i.incl.app ⊥ = S.t.incl.app S.j
end FinalSegmentTransfiniteRecoveryValues
section FractionTripleProjectionValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFFrTrPjVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  W : MorphismProperty C
  X : C
  Y : C
  t : W.LeftFraction₃ X Y
abbrev JFFrTrPjVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFFrTrPjVlQData C
open Classical in
noncomputable abbrev JFFrTrPjVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFrTrPjVlQInputOf C) : Prop := let a := MorphismProperty.LeftFraction₃.forgetFst S.t; let b := MorphismProperty.LeftFraction₃.forgetSnd S.t; let c := MorphismProperty.LeftFraction₃.forgetThd S.t; a.f = c.f' ∧ a.f' = b.f' ∧ b.f = c.f
end FractionTripleProjectionValues
section LeftFractionStrictLiftValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFLeFrStLiVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  W : MorphismProperty C
  [a : W.HasLeftCalculusOfFractions]
  F : C ⥤ D
  h : W.IsInvertedBy F
abbrev JFLeFrStLiVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFLeFrStLiVlQData C
open Classical in
noncomputable abbrev JFLeFrStLiVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLeFrStLiVlQInputOf C) : Prop := letI := S.d; letI := S.a; let i := MorphismProperty.LeftFraction.Localization.strictUniversalPropertyFixedTarget S.W S.D; MorphismProperty.LeftFraction.Localization.Q S.W ⋙ i.lift S.F S.h = S.F
end LeftFractionStrictLiftValues
section EnlargedFactorizationValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFEnFaVaVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  P : MorphismProperty C
  Q : MorphismProperty C
  u : MorphismProperty.FunctorialFactorizationData P Q
  V : MorphismProperty C
  W : MorphismProperty C
  a : P ≤ V
  b : Q ≤ W
abbrev JFEnFaVaVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFEnFaVaVlQData C
open Classical in
noncomputable abbrev JFEnFaVaVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFEnFaVaVlQInputOf C) : Prop := (MorphismProperty.FunctorialFactorizationData.ofLE S.u S.a S.b).Z = S.u.Z
end EnlargedFactorizationValues
section PointwiseFactorizationObjectValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPoFaObVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  P : MorphismProperty C
  Q : MorphismProperty C
  u : MorphismProperty.FunctorialFactorizationData P Q
  f : Arrow (D ⥤ C)
  X : D
abbrev JFPoFaObVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFPoFaObVlQData C
open Classical in
noncomputable abbrev JFPoFaObVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPoFaObVlQInputOf C) : Prop := letI := S.d; (((MorphismProperty.FunctorialFactorizationData.functorCategory S.u S.D).Z.obj S.f).obj S.X) = (S.u.factorizationData (S.f.hom.app S.X)).Z
end PointwiseFactorizationObjectValues
section InvertingFunctorBundleValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFInFuBuVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  W : MorphismProperty C
  F : C ⥤ D
  h : W.IsInvertedBy F
abbrev JFInFuBuVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFInFuBuVlQData C
open Classical in
noncomputable abbrev JFInFuBuVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFInFuBuVlQInputOf C) : Prop := letI := S.d; (MorphismProperty.FunctorsInverting.mk S.F S.h).obj = S.F
end InvertingFunctorBundleValues
section ForgetfulRestrictedCommaValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFFoReCoVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  E : Type
  [e : Leanify.Types.SmallCategory E]
  L : C ⥤ E
  R : D ⥤ E
  P : MorphismProperty E
  X : P.Comma L R ⊤ ⊤
  Y : P.Comma L R ⊤ ⊤
  f : X ⟶ Y
abbrev JFFoReCoVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFFoReCoVlQData C
open Classical in
noncomputable abbrev JFFoReCoVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFoReCoVlQInputOf C) : Prop := letI := S.d; letI := S.e; let i := (MorphismProperty.Comma.forgetFullyFaithful S.L S.R S.P).homEquiv (X := S.X) (Y := S.Y); i.symm (i S.f) = S.f
end ForgetfulRestrictedCommaValues
section EnlargementRestrictedCommaValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFEnReCoVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  E : Type
  [e : Leanify.Types.SmallCategory E]
  L : C ⥤ E
  R : D ⥤ E
  P : MorphismProperty E
  Q : MorphismProperty C
  W : MorphismProperty D
  [a : Q.IsMultiplicative]
  [b : W.IsMultiplicative]
  X : P.Comma L R Q W
  Y : P.Comma L R Q W
  f : X ⟶ Y
  V : MorphismProperty E
  i : P ≤ V
abbrev JFEnReCoVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFEnReCoVlQData C
open Classical in
noncomputable abbrev JFEnReCoVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFEnReCoVlQInputOf C) : Prop := letI := S.d; letI := S.e; letI := S.a; letI := S.b; let i := (MorphismProperty.Comma.fullyFaithfulChangeProp (Q := S.Q) (W := S.W) S.L S.R S.i).homEquiv (X := S.X) (Y := S.Y); i.symm (i S.f) = S.f
end EnlargementRestrictedCommaValues
section UnderlyingRestrictedCommaArrows
open CategoryTheory CategoryTheory.Limits Opposite
structure JFUnReCoArVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  E : Type
  [e : Leanify.Types.SmallCategory E]
  L : C ⥤ E
  R : D ⥤ E
  P : MorphismProperty E
  Q : MorphismProperty C
  W : MorphismProperty D
  [a : Q.IsMultiplicative]
  [b : W.IsMultiplicative]
  X : P.Comma L R Q W
  Y : P.Comma L R Q W
  f : X ⟶ Y
abbrev JFUnReCoArVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFUnReCoArVlQData C
open Classical in
noncomputable abbrev JFUnReCoArVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFUnReCoArVlQInputOf C) : Prop := letI := S.d; letI := S.e; letI := S.a; letI := S.b; (MorphismProperty.Comma.forget S.L S.R S.P S.Q S.W).map S.f = MorphismProperty.Comma.Hom.Simps.hom (X := S.X) (Y := S.Y) S.f
end UnderlyingRestrictedCommaArrows

section
open CategoryTheory CompHausLike
structure JBCompactLimitWitnessOf where
  P : TopCat.{0} → Prop
  [cop : HasExplicitFiniteCoproducts.{0} P]
  [pb : HasExplicitPullbacks P]
  n : ℕ
  D : Fin n → CompHausLike P
  X : CompHausLike P
  Y : CompHausLike P
  B : CompHausLike P
  f : X ⟶ B
  g : Y ⟶ B
  e : X ≅ Y
  x : X
  v : X → ℝ
noncomputable abbrev JBCompactLimitWitnessPointOf (z : JBCompactLimitWitnessOf) : ℝ :=
  z.v (((CompHausLike.isoEquivHomeo (X := z.X) (Y := z.Y)) z.e).symm (((CompHausLike.isoEquivHomeo (X := z.X) (Y := z.Y)) z.e) z.x))
noncomputable abbrev JBCompactLimitWitnessBaseOf (z : JBCompactLimitWitnessOf) : ℝ :=
  z.v z.x
noncomputable abbrev JBCompactLimitWitnessMapOf (z : JBCompactLimitWitnessOf) : Prop :=
  (CompHausLike.isoEquivHomeo (X := z.X) (Y := z.Y)).symm ((CompHausLike.isoEquivHomeo (X := z.X) (Y := z.Y)) z.e) = z.e
noncomputable abbrev JBCompactLimitWitnessPreOf (z : JBCompactLimitWitnessOf) : Prop :=
  CompHausLike.HasExplicitFiniteCoproduct z.D
noncomputable abbrev JBCompactLimitWitnessPostOf (z : JBCompactLimitWitnessOf) : Prop :=
  CompHausLike.HasExplicitPullback z.f z.g

end
section
open SSet SSet.prodStdSimplex SSet.prodStdSimplex.pairingCore
structure JBProductHornSuccessorIndexOf where
  m : ℕ
  k : Fin (m + 1)
  n : ℕ
  s : SSet.prodStdSimplex.pairingCore.Type₁.{0} k n
  j : Fin (s.d + 1)
  h : IsIndex s.x s.hd j.succ
noncomputable abbrev JBProductHornSuccessorIndexPointOf (z : JBProductHornSuccessorIndexOf) : ℝ :=
  ((SSet.prodStdSimplex.pairingCore.IsIndex.δ z.s.isIndex).dim : ℝ)
noncomputable abbrev JBProductHornSuccessorIndexBaseOf (z : JBProductHornSuccessorIndexOf) : ℝ :=
  (z.s.d : ℝ)
noncomputable abbrev JBProductHornSuccessorIndexMapOf (z : JBProductHornSuccessorIndexOf) : Prop :=
  SSet.prodStdSimplex.pairingCore.IsIndex z.s.x z.s.hd z.s.index.succ
noncomputable abbrev JBProductHornSuccessorIndexPreOf (z : JBProductHornSuccessorIndexOf) : Prop :=
  z.j = z.s.index
noncomputable abbrev JBProductHornSuccessorIndexPostOf (z : JBProductHornSuccessorIndexOf) : Prop :=
  SSet.prodStdSimplex.pairingCore.IsIndex.δ z.h = (SSet.prodStdSimplex.pairingCore.IsIndex.δ z.s.isIndex)

end
section
structure JBTensorGeneratorsOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  I : Type
  x : I → E
  f : MultilinearMap ℝ (fun _ : I => E) ℝ
  r : ℝ
  t : ℝ
  b : I → E →ₗ[ℝ] E →ₗ[ℝ] E
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBTensorGeneratorsPointOf (z : JBTensorGeneratorsOf E) : ℝ :=
  (PiTensorProduct.liftAddHom (R := ℝ) (s := fun _ : z.I => E)
    (fun p ↦ p.1 • z.f p.2)
    (fun r x i h ↦ by simp_rw [MultilinearMap.map_coord_zero z.f i h, smul_zero])
    (fun x ↦ by simp_rw [zero_smul])
    (fun r x i a b ↦ by simp_rw [← smul_add, z.f.map_update_add])
    (fun r t x ↦ by rw [← add_smul])
    (fun r x i t ↦ by simp [z.f.map_update_smul, ← mul_assoc, mul_comm t r])) (PiTensorProduct.tprod ℝ z.x)
noncomputable abbrev JBTensorGeneratorsBaseOf (z : JBTensorGeneratorsOf E) : ℝ :=
  z.f z.x
noncomputable abbrev JBTensorGeneratorsMapOf (z : JBTensorGeneratorsOf E) : Prop :=
  PiTensorProduct.Eqv ℝ (fun _ : z.I => E) (FreeAddMonoid.of (0, z.x)) 0
noncomputable abbrev JBTensorGeneratorsPreOf (z : JBTensorGeneratorsOf E) : Prop :=
  PiTensorProduct.Eqv ℝ (fun _ : z.I => E) (FreeAddMonoid.of (z.r, z.x) + FreeAddMonoid.of (z.t, z.x)) (FreeAddMonoid.of (z.r + z.t, z.x))
noncomputable abbrev JBTensorGeneratorsPostOf (z : JBTensorGeneratorsOf E) : Prop :=
  PiTensorProduct.piTensorHomMapFun₂ (z.r • (PiTensorProduct.tprod ℝ z.b)) = z.r • PiTensorProduct.piTensorHomMapFun₂ (PiTensorProduct.tprod ℝ z.b)

end
section
structure JBGraphDomainMapsOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  x : E
  y : E
  hx : x ≠ 0
  compat : ∀ r : ℝ, r • x = 0 → RingHom.id ℝ r • y = 0
  f : E →ₗ.[ℝ] E
  g : E →ₗ.[ℝ] E
  h : ∀ (u : f.domain) (v : g.domain), (u : E) = v → f u = g v
  G : Submodule ℝ (E × E)
  graph : ∀ u : E × E, u ∈ G → u.1 = 0 → u.2 = 0
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBGraphDomainMapsPointOf (z : JBGraphDomainMapsOf E) : E :=
  (LinearPMap.mkSpanSingleton (σ := RingHom.id ℝ) z.x z.y z.hx) ⟨z.x, Submodule.mem_span_singleton_self z.x⟩
noncomputable abbrev JBGraphDomainMapsBaseOf (z : JBGraphDomainMapsOf E) : E :=
  z.y
noncomputable abbrev JBGraphDomainMapsMapOf (z : JBGraphDomainMapsOf E) : Prop :=
  (LinearPMap.mkSpanSingleton' (σ := RingHom.id ℝ) z.x z.y z.compat) ⟨z.x, Submodule.mem_span_singleton_self z.x⟩ = z.y
noncomputable abbrev JBGraphDomainMapsPreOf (z : JBGraphDomainMapsOf E) : Prop :=
  (LinearPMap.sup z.f z.g z.h).domain = z.f.domain ⊔ z.g.domain
noncomputable abbrev JBGraphDomainMapsPostOf (z : JBGraphDomainMapsOf E) : Prop :=
  (Submodule.toLinearPMap z.G).graph = z.G

end
section
open TopologicalSpace
structure JBFixedSupportOperatorsOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  K : Compacts ℝ
  L : Compacts ℝ
  h : K ≤ L
  f : ContDiffMapSupportedIn ℝ E ⊤ K
  x : ℝ
  A : ContDiffMapSupportedIn ℝ E ⊤ K → ℝ → E
  add : ∀ f g x, A (f + g) x = A f x + A g x
  scale : ∀ (c : ℝ) f x, A (c • f) x = c • A f x
  smooth : ∀ f, ContDiff ℝ ((⊤ : ENat) : WithTop ENat) (A f)
  supp : ∀ f, Set.EqOn (A f) 0 (K : Set ℝ)ᶜ
  bound : ∀ i : ℕ, (i : ENat) ≤ ⊤ → ∃ (s : Finset ℕ) (C : ℝ), 0 ≤ C ∧ ∀ f, ∀ x ∈ K,
    ‖iteratedFDeriv ℝ i (A f) x‖ ≤ C * (s.sup fun j ↦ ContDiffMapSupportedIn.seminorm ℝ ℝ E ⊤ K j) f
  B : ContDiffMapSupportedIn ℝ E ⊤ K → E
  sum : ∀ f g, B (f + g) = B f + B g
  smul : ∀ (c : ℝ) f, B (c • f) = c • B f
  estimate : ∃ (s : Finset ℕ) (C : ℝ), 0 ≤ C ∧ ∀ f,
    ‖B f‖ ≤ C * (s.sup fun j ↦ ContDiffMapSupportedIn.seminorm ℝ ℝ E ⊤ K j) f
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBFixedSupportOperatorsPointOf (z : JBFixedSupportOperatorsOf E) : E :=
  (ContDiffMapSupportedIn.mkCLM ℝ (n₂ := ⊤) (K₂ := z.K) z.A z.add z.scale z.smooth z.supp z.bound) z.f z.x
noncomputable abbrev JBFixedSupportOperatorsBaseOf (z : JBFixedSupportOperatorsOf E) : E :=
  z.A z.f z.x
noncomputable abbrev JBFixedSupportOperatorsMapOf (z : JBFixedSupportOperatorsOf E) : Prop :=
  (ContDiffMapSupportedIn.mkCLMtoNormedSpace ℝ z.B z.sum z.smul z.estimate) z.f = z.B z.f
noncomputable abbrev JBFixedSupportOperatorsPreOf (z : JBFixedSupportOperatorsOf E) : Prop :=
  (ContDiffMapSupportedIn.monoLM ℝ z.f : ContDiffMapSupportedIn ℝ E ⊤ z.L) z.x = z.f z.x
noncomputable abbrev JBFixedSupportOperatorsPostOf (z : JBFixedSupportOperatorsOf E) : Prop :=
  Continuous z.B

end
section
open TopologicalSpace
structure JBOpenSupportOperatorsOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  U : Opens ℝ
  f : TestFunction U E ⊤
  A : TestFunction U E ⊤ → E
  add : ∀ f g, A (f + g) = A f + A g
  scale : ∀ (c : ℝ) f, A (c • f) = c • A f
  cont : ∀ (K : Compacts ℝ) (h : (K : Set ℝ) ⊆ U), Continuous (A ∘ TestFunction.ofSupportedIn h)
  T : ∀ K : Compacts ℝ, (K : Set ℝ) ⊆ U → ContDiffMapSupportedIn ℝ E ⊤ K →L[ℝ] E
  eqn : ∀ K h f, A (TestFunction.ofSupportedIn h f) = T K h f
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBOpenSupportOperatorsPointOf (z : JBOpenSupportOperatorsOf E) : E :=
  (TestFunction.limitCLM ℝ z.A z.T z.eqn) z.f
noncomputable abbrev JBOpenSupportOperatorsBaseOf (z : JBOpenSupportOperatorsOf E) : E :=
  (TestFunction.mkCLM ℝ z.A z.add z.scale z.cont) z.f
noncomputable abbrev JBOpenSupportOperatorsMapOf (z : JBOpenSupportOperatorsOf E) : Prop :=
  (TestFunction.limitCLM ℝ z.A z.T z.eqn) z.f = z.A z.f
noncomputable abbrev JBOpenSupportOperatorsPreOf (z : JBOpenSupportOperatorsOf E) : Prop :=
  Continuous z.A
noncomputable abbrev JBOpenSupportOperatorsPostOf (z : JBOpenSupportOperatorsOf E) : Prop :=
  (TestFunction.limitCLM ℝ z.A z.T z.eqn) = (TestFunction.mkCLM ℝ z.A z.add z.scale z.cont)

end
section
structure JBTransportPathSquareOf (E : Type) [TopologicalSpace E] where
  a : E
  b : E
  a' : E
  b' : E
  ha : a' = a
  hb : b' = b
  p : Path a b
  q : Path a b
  h : Path.Homotopy p q
  f : ContinuousMap E E
  t : unitInterval × unitInterval
variable {E : Type} [TopologicalSpace E]
noncomputable abbrev JBTransportPathSquarePointOf (z : JBTransportPathSquareOf E) : E :=
  Path.Homotopy.map z.h z.f z.t
noncomputable abbrev JBTransportPathSquareBaseOf (z : JBTransportPathSquareOf E) : E :=
  z.f (z.h z.t)
noncomputable abbrev JBTransportPathSquareMapOf (z : JBTransportPathSquareOf E) : Prop :=
  Path.Homotopy.symm₂ z.h z.t = z.h (z.t.1, unitInterval.symm z.t.2)
noncomputable abbrev JBTransportPathSquarePreOf (z : JBTransportPathSquareOf E) : Prop :=
  Path.Homotopy.pathCast z.h z.ha z.hb z.t = z.h z.t
noncomputable abbrev JBTransportPathSquarePostOf (z : JBTransportPathSquareOf E) : Prop :=
  Path.Homotopy.map (Path.Homotopy.symm₂ z.h) z.f z.t = Path.Homotopy.symm₂ (Path.Homotopy.map z.h z.f) z.t

end
section
structure JBRelativeHomotopyFamilyOf (E : Type) [TopologicalSpace E] where
  I : Type
  f : I → ContinuousMap E E
  g : I → ContinuousMap E E
  S : Set E
  h : ∀ i, ContinuousMap.HomotopyRel (f i) (g i) S
  i : I
  j : I
  t : unitInterval × E
variable {E : Type} [TopologicalSpace E]
noncomputable abbrev JBRelativeHomotopyFamilyPointOf (z : JBRelativeHomotopyFamilyOf E) : E :=
  (ContinuousMap.HomotopyRel.pi (f := z.f) (g := z.g) z.h) z.t z.i
noncomputable abbrev JBRelativeHomotopyFamilyBaseOf (z : JBRelativeHomotopyFamilyOf E) : E :=
  z.h z.i z.t
noncomputable abbrev JBRelativeHomotopyFamilyMapOf (z : JBRelativeHomotopyFamilyOf E) : Prop :=
  (ContinuousMap.HomotopyRel.prod (z.h z.i) (z.h z.j)) z.t = ((ContinuousMap.HomotopyRel.pi (f := z.f) (g := z.g) z.h) z.t z.i, (ContinuousMap.HomotopyRel.pi (f := z.f) (g := z.g) z.h) z.t z.j)
noncomputable abbrev JBRelativeHomotopyFamilyPreOf (z : JBRelativeHomotopyFamilyOf E) : Prop :=
  (ContinuousMap.HomotopyRel.prod (z.h z.i) (z.h z.j)).toHomotopy = (ContinuousMap.Homotopy.prod (z.h z.i).toHomotopy (z.h z.j).toHomotopy)
noncomputable abbrev JBRelativeHomotopyFamilyPostOf (z : JBRelativeHomotopyFamilyOf E) : Prop :=
  ((ContinuousMap.Homotopy.prod (z.h z.i).toHomotopy (z.h z.j).toHomotopy) z.t).2 = z.h z.j z.t

end
section
structure JBEmbeddedRootSumsOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  n : ℕ
  P : RootPairing (Fin n) ℝ E E
  [h : P.EmbeddedG2]
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBEmbeddedRootSumsPointOf (z : JBEmbeddedRootSumsOf E) : E :=
  let _ := z.h
  z.P.root (RootPairing.EmbeddedG2.shortAddLong z.P)
noncomputable abbrev JBEmbeddedRootSumsBaseOf (z : JBEmbeddedRootSumsOf E) : E :=
  let _ := z.h
  (RootPairing.EmbeddedG2.shortRoot z.P) + (RootPairing.EmbeddedG2.longRoot z.P)
noncomputable abbrev JBEmbeddedRootSumsMapOf (z : JBEmbeddedRootSumsOf E) : Prop :=
  let _ := z.h
  z.P.root (RootPairing.EmbeddedG2.twoShortAddLong z.P) = (2 : ℝ) • (RootPairing.EmbeddedG2.shortRoot z.P) + (RootPairing.EmbeddedG2.longRoot z.P)
noncomputable abbrev JBEmbeddedRootSumsPreOf (z : JBEmbeddedRootSumsOf E) : Prop :=
  let _ := z.h
  z.P.root (RootPairing.EmbeddedG2.threeShortAddLong z.P) = (3 : ℝ) • (RootPairing.EmbeddedG2.shortRoot z.P) + (RootPairing.EmbeddedG2.longRoot z.P)
noncomputable abbrev JBEmbeddedRootSumsPostOf (z : JBEmbeddedRootSumsOf E) : Prop :=
  let _ := z.h
  z.P.root (RootPairing.EmbeddedG2.threeShortAddTwoLong z.P) = (3 : ℝ) • (RootPairing.EmbeddedG2.shortRoot z.P) + (2 : ℝ) • (RootPairing.EmbeddedG2.longRoot z.P)

end
section
structure JBBlockDeletionOf where
  n : ℕ
  A : OrderedFinpartition (n + 1)
  B : OrderedFinpartition (n + 1)
  hA : Set.range (A.emb ⟨0, A.length_pos (Nat.zero_lt_succ n)⟩) = {0}
  hB : Set.range (B.emb ⟨0, B.length_pos (Nat.zero_lt_succ n)⟩) ≠ {0}
noncomputable abbrev JBBlockDeletionPointOf (z : JBBlockDeletionOf) : ℝ :=
  ((OrderedFinpartition.eraseLeft z.A z.hA).length : ℝ)
noncomputable abbrev JBBlockDeletionBaseOf (z : JBBlockDeletionOf) : ℝ :=
  ((z.A.length - 1 : ℕ) : ℝ)
noncomputable abbrev JBBlockDeletionMapOf (z : JBBlockDeletionOf) : Prop :=
  (OrderedFinpartition.eraseMiddle z.B z.hB).length = z.B.length
noncomputable abbrev JBBlockDeletionPreOf (z : JBBlockDeletionOf) : Prop :=
  OrderedFinpartition.extend (OrderedFinpartition.eraseLeft z.A z.hA) none = z.A
noncomputable abbrev JBBlockDeletionPostOf (z : JBBlockDeletionOf) : Prop :=
  OrderedFinpartition.extend (OrderedFinpartition.eraseMiddle z.B z.hB) (some (z.B.index 0)) = z.B

end
section
open CategoryTheory SSet
open scoped Simplicial
structure JBSegalSpineRecoveryOf where
  X : SSet.{0}
  h : ∀ n, X.StrictSegalCore n
  n : ℕ
  p : X.Path n
  s : X _⦋n⦌
  v : X _⦋n⦌ → ℝ
noncomputable abbrev JBSegalSpineRecoveryPointOf (z : JBSegalSpineRecoveryOf) : ℝ :=
  z.v (SSet.StrictSegalCore.spineToSimplex z.h z.p)
noncomputable abbrev JBSegalSpineRecoveryBaseOf (z : JBSegalSpineRecoveryOf) : ℝ :=
  z.v (((SSet.StrictSegal.ofCore z.h).spineEquiv z.n).symm z.p)
noncomputable abbrev JBSegalSpineRecoveryMapOf (z : JBSegalSpineRecoveryOf) : Prop :=
  (SSet.StrictSegalCore.spineToSimplex z.h z.p) = (SSet.StrictSegalCore.spineToSimplexAux z.h z.p).val
noncomputable abbrev JBSegalSpineRecoveryPreOf (z : JBSegalSpineRecoveryOf) : Prop :=
  z.X.spine z.n (SSet.StrictSegalCore.spineToSimplex z.h z.p) = z.p
noncomputable abbrev JBSegalSpineRecoveryPostOf (z : JBSegalSpineRecoveryOf) : Prop :=
  ((SSet.StrictSegal.ofCore z.h).spineEquiv z.n).symm (((SSet.StrictSegal.ofCore z.h).spineEquiv z.n) z.s) = z.s

end
section
open CategoryTheory CategoryTheory.Limits Opposite
open scoped Simplicial
structure JBSegalKanComponentsOf where
  X : SSet.{0}
  h : SSet.StrictSegal X
  n : ℕ
  s : Cone (StructuredArrow.proj (op ⦋n⦌) (SimplexCategory.Truncated.inclusion 2).op ⋙
      (SimplexCategory.Truncated.inclusion 2).op ⋙ X)
  x : s.pt
  v : X _⦋n⦌ → ℝ
noncomputable abbrev JBSegalKanComponentsPointOf (z : JBSegalKanComponentsOf) : ℝ :=
  z.v ((SSet.StrictSegal.isPointwiseRightKanExtensionAt z.h z.n).lift z.s z.x)
noncomputable abbrev JBSegalKanComponentsBaseOf (z : JBSegalKanComponentsOf) : ℝ :=
  z.v ((SSet.StrictSegal.isPointwiseRightKanExtension z.h (op ⦋z.n⦌)).lift z.s z.x)
noncomputable abbrev JBSegalKanComponentsMapOf (z : JBSegalKanComponentsOf) : Prop :=
  (SSet.StrictSegal.isPointwiseRightKanExtensionAt z.h z.n).lift z.s = (SSet.StrictSegal.isPointwiseRightKanExtension z.h (op ⦋z.n⦌)).lift z.s
noncomputable abbrev JBSegalKanComponentsPreOf (z : JBSegalKanComponentsOf) : Prop :=
  (SSet.StrictSegal.isPointwiseRightKanExtensionAt z.h z.n) = (SSet.StrictSegal.isPointwiseRightKanExtension z.h (op ⦋z.n⦌))
noncomputable abbrev JBSegalKanComponentsPostOf (z : JBSegalKanComponentsOf) : Prop :=
  (SSet.StrictSegal.isPointwiseRightKanExtensionAt z.h z.n).lift z.s z.x = SSet.StrictSegal.isPointwiseRightKanExtensionAt.lift z.h z.s z.x

end
section
open CategoryTheory CategoryTheory.Limits SSet
open scoped Simplicial
structure JBHornCoforkPairOf where
  X : SSet.{0}
  f₀ : Δ[2] ⟶ X
  f₁ : Δ[2] ⟶ X
  f₂ : Δ[2] ⟶ X
  f₃ : Δ[2] ⟶ X
  a : stdSimplex.δ 2 ≫ f₀ = stdSimplex.δ 0 ≫ f₃
  b : stdSimplex.δ 1 ≫ f₀ = stdSimplex.δ 0 ≫ f₂
  c : stdSimplex.δ 2 ≫ f₂ = stdSimplex.δ 2 ≫ f₃
  d : stdSimplex.δ 2 ≫ f₁ = stdSimplex.δ 1 ≫ f₃
  e : stdSimplex.δ 0 ≫ f₀ = stdSimplex.δ 0 ≫ f₁
  v : SSet.{0} → ℝ
noncomputable abbrev JBHornCoforkPairPointOf (z : JBHornCoforkPairOf) : ℝ :=
  z.v (SSet.horn₃₁.desc.multicofork z.f₀ z.f₂ z.f₃ z.a z.b z.c).pt
noncomputable abbrev JBHornCoforkPairBaseOf (z : JBHornCoforkPairOf) : ℝ :=
  z.v (SSet.horn₃₂.desc.multicofork z.f₀ z.f₁ z.f₃ z.d z.a z.e).pt
noncomputable abbrev JBHornCoforkPairMapOf (z : JBHornCoforkPairOf) : Prop :=
  (SSet.horn₃₁.desc.multicofork z.f₀ z.f₂ z.f₃ z.a z.b z.c).pt = z.X ∧ (SSet.horn₃₂.desc.multicofork z.f₀ z.f₁ z.f₃ z.d z.a z.e).pt = z.X
noncomputable abbrev JBHornCoforkPairPreOf (z : JBHornCoforkPairOf) : Prop :=
  (SSet.horn₃₁.desc.multicofork z.f₀ z.f₂ z.f₃ z.a z.b z.c).π ⟨2, by simp⟩ = (stdSimplex.faceSingletonComplIso 2).inv ≫ z.f₂
noncomputable abbrev JBHornCoforkPairPostOf (z : JBHornCoforkPairOf) : Prop :=
  (SSet.horn₃₂.desc.multicofork z.f₀ z.f₁ z.f₃ z.d z.a z.e).π ⟨1, by simp⟩ = (stdSimplex.faceSingletonComplIso 1).inv ≫ z.f₁

end
section
open CategoryTheory SimplicialObject.Truncated SimplexCategory.Truncated
open SSet.Truncated
open scoped Simplicial
structure JBTruncatedPathWindowOf where
  X : SSet.Truncated.{0} 2
  Y : SSet.Truncated.{0} 2
  f : X ⟶ Y
  n : ℕ
  p : X.Path n
  j : ℕ
  l : ℕ
  h : j + l ≤ n
  i : Fin (l + 1)
  v : Y _⦋0⦌₂ → ℝ
noncomputable abbrev JBTruncatedPathWindowPointOf (z : JBTruncatedPathWindowOf) : ℝ :=
  z.v ((SSet.Truncated.Path.interval (SSet.Truncated.Path.map z.p z.f) z.j z.l z.h).vertex z.i)
noncomputable abbrev JBTruncatedPathWindowBaseOf (z : JBTruncatedPathWindowOf) : ℝ :=
  z.v ((SSet.Truncated.Path.map (SSet.Truncated.Path.interval z.p z.j z.l z.h) z.f).vertex z.i)
noncomputable abbrev JBTruncatedPathWindowMapOf (z : JBTruncatedPathWindowOf) : Prop :=
  (SSet.Truncated.Path.interval (SSet.Truncated.Path.map z.p z.f) z.j z.l z.h) = (SSet.Truncated.Path.map (SSet.Truncated.Path.interval z.p z.j z.l z.h) z.f)
noncomputable abbrev JBTruncatedPathWindowPreOf (z : JBTruncatedPathWindowOf) : Prop :=
  (SSet.Truncated.Path.interval (SSet.Truncated.Path.map z.p z.f) z.j z.l z.h).vertex z.i = (SSet.Truncated.Path.map z.p z.f).vertex ⟨z.j + z.i.val, by have := z.i.isLt; have := z.h; omega⟩
noncomputable abbrev JBTruncatedPathWindowPostOf (z : JBTruncatedPathWindowOf) : Prop :=
  (SSet.Truncated.Path.interval (SSet.Truncated.Path.map z.p z.f) z.j z.l z.h).arrow = (SSet.Truncated.Path.map (SSet.Truncated.Path.interval z.p z.j z.l z.h) z.f).arrow

end
section
open CategoryTheory
open scoped Simplicial
structure JBPointedOppositeOf where
  X : SSet.{0}
  x : X _⦋0⦌
  n : ℕ
  f : X.PtSimplex (n + 1) x
  g : X.op.PtSimplex (n + 1) (SSet.opObjEquiv.symm x)
  i : Fin (n + 2)
  v : X.PtSimplex (n + 1) x → ℝ
noncomputable abbrev JBPointedOppositePointOf (z : JBPointedOppositeOf) : ℝ :=
  z.v ((SSet.PtSimplex.opEquiv (n := z.n + 1) (x := z.x)) ((SSet.PtSimplex.opEquiv (n := z.n + 1) (x := z.x)).symm z.f))
noncomputable abbrev JBPointedOppositeBaseOf (z : JBPointedOppositeOf) : ℝ :=
  z.v z.f
noncomputable abbrev JBPointedOppositeMapOf (z : JBPointedOppositeOf) : Prop :=
  (SSet.PtSimplex.opEquiv (n := z.n + 1) (x := z.x)).symm ((SSet.PtSimplex.opEquiv (n := z.n + 1) (x := z.x)) z.g) = z.g
noncomputable abbrev JBPointedOppositePreOf (z : JBPointedOppositeOf) : Prop :=
  SSet.stdSimplex.δ z.i ≫ ((SSet.PtSimplex.opEquiv (n := z.n + 1) (x := z.x)) z.g).map = SSet.const z.x
noncomputable abbrev JBPointedOppositePostOf (z : JBPointedOppositeOf) : Prop :=
  SSet.stdSimplex.δ z.i ≫ ((SSet.PtSimplex.opEquiv (n := z.n + 1) (x := z.x)).symm z.f).map = SSet.const (SSet.opObjEquiv.symm z.x)

end
section
open CategoryTheory SimplicialObject.Truncated SimplexCategory.Truncated SSet.Truncated
structure JBChosenEdgeFillOf where
  A : SSet.Truncated.{0} 2
  [q : SSet.Truncated.Quasicategory₂ A]
  a : A _⦋0⦌₂
  b : A _⦋0⦌₂
  c : A _⦋0⦌₂
  f : Edge a b
  g : Edge b c
  v : A _⦋1⦌₂ → ℝ
noncomputable abbrev JBChosenEdgeFillPointOf (z : JBChosenEdgeFillOf) : ℝ :=
  let _ := z.q
  z.v (z.A.map (δ₂ 1).op (SSet.Truncated.Edge.compStruct z.f z.g).simplex)
noncomputable abbrev JBChosenEdgeFillBaseOf (z : JBChosenEdgeFillOf) : ℝ :=
  let _ := z.q
  z.v (z.f.comp z.g).edge
noncomputable abbrev JBChosenEdgeFillMapOf (z : JBChosenEdgeFillOf) : Prop :=
  let _ := z.q
  z.A.map (δ₂ 1).op (SSet.Truncated.Edge.compStruct z.f z.g).simplex = (z.f.comp z.g).edge
noncomputable abbrev JBChosenEdgeFillPreOf (z : JBChosenEdgeFillOf) : Prop :=
  let _ := z.q
  z.A.map (δ₂ 2).op (SSet.Truncated.Edge.compStruct z.f z.g).simplex = z.f.edge
noncomputable abbrev JBChosenEdgeFillPostOf (z : JBChosenEdgeFillOf) : Prop :=
  let _ := z.q
  z.A.map (δ₂ 0).op (SSet.Truncated.Edge.compStruct z.f z.g).simplex = z.g.edge

end
section
open CategoryTheory CategoryTheory.MonoidalCategory SSet.Truncated
structure JBCurriedProductCategoryOf where
  X : SSet.Truncated.{0} 2
  Y : SSet.Truncated.{0} 2
  x : X.HomotopyCategory
  y : Y.HomotopyCategory
  v : (X ⊗ Y).HomotopyCategory → ℝ
noncomputable abbrev JBCurriedProductCategoryPointOf (z : JBCurriedProductCategoryOf) : ℝ :=
  z.v (((SSet.Truncated.HomotopyCategory.BinaryProduct.curriedInverse z.X z.Y).obj z.x).obj z.y)
noncomputable abbrev JBCurriedProductCategoryBaseOf (z : JBCurriedProductCategoryOf) : ℝ :=
  z.v ((SSet.Truncated.HomotopyCategory.BinaryProduct.inverse z.X z.Y).obj (z.x,z.y))
noncomputable abbrev JBCurriedProductCategoryMapOf (z : JBCurriedProductCategoryOf) : Prop :=
  Functor.uncurry.obj (SSet.Truncated.HomotopyCategory.BinaryProduct.curriedInverse z.X z.Y) = (SSet.Truncated.HomotopyCategory.BinaryProduct.inverse z.X z.Y)
noncomputable abbrev JBCurriedProductCategoryPreOf (z : JBCurriedProductCategoryOf) : Prop :=
  (SSet.Truncated.HomotopyCategory.BinaryProduct.curriedInverse z.X z.Y).map (𝟙 z.x) = 𝟙 _
noncomputable abbrev JBCurriedProductCategoryPostOf (z : JBCurriedProductCategoryOf) : Prop :=
  ((SSet.Truncated.HomotopyCategory.BinaryProduct.curriedInverse z.X z.Y).obj z.x).map (𝟙 z.y) = 𝟙 _

end
section
structure JBSpaceSpanChoicesOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  V : Submodule ℝ E
  A : AffineSubspace ℝ E
  f : E →ᵃ[ℝ] E
  h : Function.Injective f
  v : Submodule ℝ E → ℝ
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBSpaceSpanChoicesPointOf (z : JBSpaceSpanChoicesOf E) : ℝ :=
  z.v ((Submodule.gi ℝ E).choice (z.V : Set E) ((Submodule.gi ℝ E).gc.u_l_u_eq_u z.V).le)
noncomputable abbrev JBSpaceSpanChoicesBaseOf (z : JBSpaceSpanChoicesOf E) : ℝ :=
  z.v z.V
noncomputable abbrev JBSpaceSpanChoicesMapOf (z : JBSpaceSpanChoicesOf E) : Prop :=
  (Submodule.gi ℝ E).choice (z.V : Set E) ((Submodule.gi ℝ E).gc.u_l_u_eq_u z.V).le = z.V
noncomputable abbrev JBSpaceSpanChoicesPreOf (z : JBSpaceSpanChoicesOf E) : Prop :=
  (AffineSubspace.gi ℝ E E).choice (z.A : Set E) ((AffineSubspace.gi ℝ E E).gc.u_l_u_eq_u z.A).le = z.A
noncomputable abbrev JBSpaceSpanChoicesPostOf (z : JBSpaceSpanChoicesOf E) : Prop :=
  (AffineSubspace.gciMapComap z.h).choice (z.A.map z.f) ((AffineSubspace.gciMapComap z.h).gc.l_u_l_eq_l z.A).ge = z.A

end
end Leanify.Types
