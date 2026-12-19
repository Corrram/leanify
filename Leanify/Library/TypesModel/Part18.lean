import Leanify.Library.TypesModel.Base

namespace Leanify.Types
variable {α β : Type}

section
structure JBProjectiveDualSpansOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  S : Projectivization.Subspace ℝ E
  V : Submodule ℝ E
  v : Projectivization.Subspace ℝ E → ℝ
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBProjectiveDualSpansPointOf (z : JBProjectiveDualSpansOf E) : ℝ :=
  z.v ((Projectivization.Subspace.gi (K := ℝ) (V := E)).choice (z.S : Set (Projectivization ℝ E)) ((Projectivization.Subspace.gi (K := ℝ) (V := E)).gc.u_l_u_eq_u z.S).le)
noncomputable abbrev JBProjectiveDualSpansBaseOf (z : JBProjectiveDualSpansOf E) : ℝ :=
  z.v z.S
noncomputable abbrev JBProjectiveDualSpansMapOf (z : JBProjectiveDualSpansOf E) : Prop :=
  (Projectivization.Subspace.gi (K := ℝ) (V := E)).choice (z.S : Set (Projectivization ℝ E)) ((Projectivization.Subspace.gi (K := ℝ) (V := E)).gc.u_l_u_eq_u z.S).le = z.S
noncomputable abbrev JBProjectiveDualSpansPreOf (z : JBProjectiveDualSpansOf E) : Prop :=
  (Subspace.dualAnnihilatorGci ℝ E).choice (OrderDual.toDual (Submodule.dualAnnihilator z.V)) ((Subspace.dualAnnihilatorGci ℝ E).gc.l_u_l_eq_l z.V).ge = z.V
noncomputable abbrev JBProjectiveDualSpansPostOf (z : JBProjectiveDualSpansOf E) : Prop :=
  Submodule.dualCoannihilator (Submodule.dualAnnihilator z.V) = z.V

end
section
structure JBStructureGenerationOf where
  X : Type
  m : MeasurableSpace X
  d : DiffeologicalSpace X
  v : MeasurableSpace X → ℝ
noncomputable abbrev JBStructureGenerationPointOf (z : JBStructureGenerationOf) : ℝ :=
  z.v ((MeasurableSpace.giGenerateFrom (α := z.X)).choice ({s | @MeasurableSet z.X z.m s}) ((MeasurableSpace.giGenerateFrom (α := z.X)).gc.u_l_u_eq_u z.m).le)
noncomputable abbrev JBStructureGenerationBaseOf (z : JBStructureGenerationOf) : ℝ :=
  z.v z.m
noncomputable abbrev JBStructureGenerationMapOf (z : JBStructureGenerationOf) : Prop :=
  (MeasurableSpace.giGenerateFrom (α := z.X)).choice ({s | @MeasurableSet z.X z.m s}) ((MeasurableSpace.giGenerateFrom (α := z.X)).gc.u_l_u_eq_u z.m).le = z.m
noncomputable abbrev JBStructureGenerationPreOf (z : JBStructureGenerationOf) : Prop :=
  (DiffeologicalSpace.giGenerateFrom z.X).choice (z.d.toPlots) ((DiffeologicalSpace.giGenerateFrom z.X).gc.u_l_u_eq_u z.d).le = z.d
noncomputable abbrev JBStructureGenerationPostOf (z : JBStructureGenerationOf) : Prop :=
  DiffeologicalSpace.generateFrom z.d.toPlots = z.d

end
section
open CategoryTheory TopologicalSpace OpenNhds
structure JBOpenNeighborhoodChoicesOf where
  X : TopCat.{0}
  Y : TopCat.{0}
  f : X ⟶ Y
  h : _root_.Topology.IsOpenEmbedding f
  x : X
  U : OpenNhds x
  V : OpenNhds (f x)
  v : Opens X → ℝ
noncomputable abbrev JBOpenNeighborhoodChoicesPointOf (z : JBOpenNeighborhoodChoicesOf) : ℝ :=
  z.v ((_root_.Topology.IsInducing.opensGI z.h.isInducing).choice (z.h.isInducing.functorObj z.U.val) ((_root_.Topology.IsInducing.opensGI z.h.isInducing).gc.u_l_u_eq_u z.U.val).le)
noncomputable abbrev JBOpenNeighborhoodChoicesBaseOf (z : JBOpenNeighborhoodChoicesOf) : ℝ :=
  z.v z.U.val
noncomputable abbrev JBOpenNeighborhoodChoicesMapOf (z : JBOpenNeighborhoodChoicesOf) : Prop :=
  (_root_.Topology.IsInducing.opensGI z.h.isInducing).choice (z.h.isInducing.functorObj z.U.val) ((_root_.Topology.IsInducing.opensGI z.h.isInducing).gc.u_l_u_eq_u z.U.val).le = z.U.val
noncomputable abbrev JBOpenNeighborhoodChoicesPreOf (z : JBOpenNeighborhoodChoicesOf) : Prop :=
  (_root_.Topology.IsOpenEmbedding.adjunctionNhds z.h z.x).unit.app z.U = (IsOpenMap.adjunctionNhds z.h.isOpenMap z.x).unit.app z.U
noncomputable abbrev JBOpenNeighborhoodChoicesPostOf (z : JBOpenNeighborhoodChoicesOf) : Prop :=
  (OpenNhds.map z.f z.x).map ((_root_.Topology.IsInducing.adjunctionNhds z.h.isInducing z.x).unit.app z.V) ≫ (_root_.Topology.IsInducing.adjunctionNhds z.h.isInducing z.x).counit.app ((OpenNhds.map z.f z.x).obj z.V) = 𝟙 _

end
section
open MeasureTheory
open scoped ENNReal
structure JBTransferSpanningClassOf where
  X : Type
  [m : MeasurableSpace X]
  μ : Measure X
  C : Set (Set X)
  D : Set (Set X)
  w : μ.FiniteSpanningSetsIn C
  h : C ∩ {s | μ s < ∞} ⊆ D
  n : ℕ
  v : Set X → ℝ
noncomputable abbrev JBTransferSpanningClassPointOf (z : JBTransferSpanningClassOf) : ℝ :=
  let _ := z.m
  z.v ((MeasureTheory.Measure.FiniteSpanningSetsIn.mono' z.w z.h).set z.n)
noncomputable abbrev JBTransferSpanningClassBaseOf (z : JBTransferSpanningClassOf) : ℝ :=
  z.v (z.w.set z.n)
noncomputable abbrev JBTransferSpanningClassMapOf (z : JBTransferSpanningClassOf) : Prop :=
  let _ := z.m
  (MeasureTheory.Measure.FiniteSpanningSetsIn.mono' z.w z.h).set = z.w.set
noncomputable abbrev JBTransferSpanningClassPreOf (z : JBTransferSpanningClassOf) : Prop :=
  let _ := z.m
  (MeasureTheory.Measure.FiniteSpanningSetsIn.mono' z.w z.h).set z.n ∈ z.D
noncomputable abbrev JBTransferSpanningClassPostOf (z : JBTransferSpanningClassOf) : Prop :=
  let _ := z.m
  z.μ ((MeasureTheory.Measure.FiniteSpanningSetsIn.mono' z.w z.h).set z.n) < ∞

end
section
open Matrix
structure JBTriangularInverseOf (E : Type) [CommRing E] where
  m : ℕ
  n : ℕ
  A : Matrix (Fin m) (Fin m) E
  B : Matrix (Fin m) (Fin n) E
  C : Matrix (Fin n) (Fin m) E
  D : Matrix (Fin n) (Fin n) E
  lo : Invertible (fromBlocks A 0 C D)
  up : Invertible (fromBlocks A B 0 D)
  i : Fin m
  j : Fin m
variable {E : Type} [CommRing E]
noncomputable abbrev JBTriangularInversePointOf (z : JBTriangularInverseOf E) : E :=
  let _ := z.lo
  (Matrix.invertibleOfFromBlocksZero₁₂Invertible z.A z.C z.D).1.invOf z.i z.j
noncomputable abbrev JBTriangularInverseBaseOf (z : JBTriangularInverseOf E) : E :=
  let _ := z.up
  (Matrix.invertibleOfFromBlocksZero₂₁Invertible z.A z.B z.D).1.invOf z.i z.j
noncomputable abbrev JBTriangularInverseMapOf (z : JBTriangularInverseOf E) : Prop :=
  let _ := z.lo
  let _ := z.up
  (Matrix.invertibleOfFromBlocksZero₁₂Invertible z.A z.C z.D).2.invOf = (Matrix.invertibleOfFromBlocksZero₂₁Invertible z.A z.B z.D).2.invOf
noncomputable abbrev JBTriangularInversePreOf (z : JBTriangularInverseOf E) : Prop :=
  let _ := z.lo
  (Matrix.invertibleOfFromBlocksZero₁₂Invertible z.A z.C z.D).1.invOf * z.A = 1
noncomputable abbrev JBTriangularInversePostOf (z : JBTriangularInverseOf E) : Prop :=
  let _ := z.up
  z.D * (Matrix.invertibleOfFromBlocksZero₂₁Invertible z.A z.B z.D).2.invOf = 1

end
section
structure JBCliffordProductChangeOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  Q : QuadraticForm ℝ E
  P : QuadraticForm ℝ E
  f : E ≃ₗ[ℝ] E
  x : E
  a : CliffordAlgebra (Q.prod P)
  v : CliffordAlgebra (Q.prod P) → ℝ
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBCliffordProductChangePointOf (z : JBCliffordProductChangeOf E) : ℝ :=
  z.v ((CliffordAlgebra.prodEquiv z.Q z.P).symm ((CliffordAlgebra.prodEquiv z.Q z.P) z.a))
noncomputable abbrev JBCliffordProductChangeBaseOf (z : JBCliffordProductChangeOf E) : ℝ :=
  z.v z.a
noncomputable abbrev JBCliffordProductChangeMapOf (z : JBCliffordProductChangeOf E) : Prop :=
  (CliffordAlgebra.prodEquiv z.Q z.P) (z.a * z.a) = (CliffordAlgebra.prodEquiv z.Q z.P) z.a * (CliffordAlgebra.prodEquiv z.Q z.P) z.a
noncomputable abbrev JBCliffordProductChangePreOf (z : JBCliffordProductChangeOf E) : Prop :=
  (QuadraticMap.isometryEquivOfCompLinearEquiv z.Q z.f) z.x = z.f.symm z.x
noncomputable abbrev JBCliffordProductChangePostOf (z : JBCliffordProductChangeOf E) : Prop :=
  z.Q (z.f ((QuadraticMap.isometryEquivOfCompLinearEquiv z.Q z.f) z.x)) = z.Q z.x

end
section
open scoped TensorProduct
structure JBDistributeQuadraticOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  [two : Invertible (2 : ℝ)]
  x : E
  y : E
  Q : QuadraticForm ℝ E
  P : QuadraticForm ℝ E
  F : QuadraticMap ℝ E E
  G : QuadraticMap ℝ E E
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBDistributeQuadraticPointOf (z : JBDistributeQuadraticOf E) : ℝ :=
  let _ := z.two
  (QuadraticForm.tensorDistrib ℝ ℝ (z.Q ⊗ₜ[ℝ] z.P)) (z.x ⊗ₜ[ℝ] z.y)
noncomputable abbrev JBDistributeQuadraticBaseOf (z : JBDistributeQuadraticOf E) : ℝ :=
  z.P z.y * z.Q z.x
noncomputable abbrev JBDistributeQuadraticMapOf (z : JBDistributeQuadraticOf E) : Prop :=
  let _ := z.two
  (QuadraticForm.tensorDistrib ℝ ℝ (z.Q ⊗ₜ[ℝ] z.P)) = QuadraticForm.tmul z.Q z.P
noncomputable abbrev JBDistributeQuadraticPreOf (z : JBDistributeQuadraticOf E) : Prop :=
  let _ := z.two
  (QuadraticMap.tensorDistrib ℝ ℝ (z.F ⊗ₜ[ℝ] z.G)) (z.x ⊗ₜ[ℝ] z.y) = z.F z.x ⊗ₜ[ℝ] z.G z.y
noncomputable abbrev JBDistributeQuadraticPostOf (z : JBDistributeQuadraticOf E) : Prop :=
  let _ := z.two
  (QuadraticMap.tensorDistrib ℝ ℝ (z.F ⊗ₜ[ℝ] z.G)) = QuadraticMap.tmul z.F z.G

end
section
structure JBCartanWeightTransportOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  m : ℕ
  n : ℕ
  P : RootPairing (Fin m) ℝ E E
  Q : RootPairing (Fin n) ℝ E E
  [rs : P.IsRootSystem]
  [cr : P.IsCrystallographic]
  [red : P.IsReduced]
  [qs : Q.IsRootSystem]
  [qc : Q.IsCrystallographic]
  [qr : Q.IsReduced]
  b : P.Base
  c : Q.Base
  e : b.support ≃ c.support
  h : ∀ i j, c.cartanMatrix (e i) (e j) = b.cartanMatrix i j
  x : E
  y : E
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBCartanWeightTransportPointOf (z : JBCartanWeightTransportOf E) : E :=
  let _ := z.rs
  let _ := z.cr
  let _ := z.red
  let _ := z.qs
  let _ := z.qc
  let _ := z.qr
  (RootPairing.Base.equivOfCartanMatrixEq z.b z.c z.e z.h).weightEquiv.symm ((RootPairing.Base.equivOfCartanMatrixEq z.b z.c z.e z.h).weightEquiv z.x)
noncomputable abbrev JBCartanWeightTransportBaseOf (z : JBCartanWeightTransportOf E) : E :=
  z.x
noncomputable abbrev JBCartanWeightTransportMapOf (z : JBCartanWeightTransportOf E) : Prop :=
  let _ := z.rs
  let _ := z.cr
  let _ := z.red
  let _ := z.qs
  let _ := z.qc
  let _ := z.qr
  Function.Bijective (RootPairing.Base.equivOfCartanMatrixEq z.b z.c z.e z.h).weightMap
noncomputable abbrev JBCartanWeightTransportPreOf (z : JBCartanWeightTransportOf E) : Prop :=
  let _ := z.rs
  let _ := z.cr
  let _ := z.red
  let _ := z.qs
  let _ := z.qc
  let _ := z.qr
  (RootPairing.Base.equivOfCartanMatrixEq z.b z.c z.e z.h).coweightEquiv.symm ((RootPairing.Base.equivOfCartanMatrixEq z.b z.c z.e z.h).coweightEquiv z.y) = z.y
noncomputable abbrev JBCartanWeightTransportPostOf (z : JBCartanWeightTransportOf E) : Prop :=
  let _ := z.rs
  let _ := z.cr
  let _ := z.red
  let _ := z.qs
  let _ := z.qc
  let _ := z.qr
  Function.Bijective (RootPairing.Base.equivOfCartanMatrixEq z.b z.c z.e z.h).coweightMap

end
section
structure JBValuedIntegerRecoveryOf where
  K : Type
  [k : Field K]
  [nf : NumberField K]
  Γ : Type
  [g : LinearOrderedCommGroupWithZero Γ]
  v : Valuation K Γ
  x : NumberField.RingOfIntegers (WithVal v)
  y : NumberField.RingOfIntegers (WithVal v)
  w : NumberField.RingOfIntegers (WithVal v) → ℝ
noncomputable abbrev JBValuedIntegerRecoveryPointOf (z : JBValuedIntegerRecoveryOf) : ℝ :=
  let _ := z.k
  let _ := z.nf
  let _ := z.g
  z.w ((NumberField.RingOfIntegers.withValEquiv z.v (NumberField.RingOfIntegers z.K)).symm ((NumberField.RingOfIntegers.withValEquiv z.v (NumberField.RingOfIntegers z.K)) z.x))
noncomputable abbrev JBValuedIntegerRecoveryBaseOf (z : JBValuedIntegerRecoveryOf) : ℝ :=
  z.w z.x
noncomputable abbrev JBValuedIntegerRecoveryMapOf (z : JBValuedIntegerRecoveryOf) : Prop :=
  let _ := z.k
  let _ := z.nf
  let _ := z.g
  (NumberField.RingOfIntegers.withValEquiv z.v (NumberField.RingOfIntegers z.K)) 1 = 1
noncomputable abbrev JBValuedIntegerRecoveryPreOf (z : JBValuedIntegerRecoveryOf) : Prop :=
  let _ := z.k
  let _ := z.nf
  let _ := z.g
  (NumberField.RingOfIntegers.withValEquiv z.v (NumberField.RingOfIntegers z.K)) (z.x + z.y) = (NumberField.RingOfIntegers.withValEquiv z.v (NumberField.RingOfIntegers z.K)) z.x + (NumberField.RingOfIntegers.withValEquiv z.v (NumberField.RingOfIntegers z.K)) z.y
noncomputable abbrev JBValuedIntegerRecoveryPostOf (z : JBValuedIntegerRecoveryOf) : Prop :=
  let _ := z.k
  let _ := z.nf
  let _ := z.g
  (NumberField.RingOfIntegers.withValEquiv z.v (NumberField.RingOfIntegers z.K)) (z.x * z.y) = (NumberField.RingOfIntegers.withValEquiv z.v (NumberField.RingOfIntegers z.K)) z.x * (NumberField.RingOfIntegers.withValEquiv z.v (NumberField.RingOfIntegers z.K)) z.y

end
section
open Bundle
structure JBBundleAtlasChoiceOf where
  B : Type
  F : Type
  E : B → Type
  [tb : TopologicalSpace B]
  [tf : TopologicalSpace F]
  [total : TopologicalSpace (Bundle.TotalSpace F E)]
  [fiber : ∀ b, TopologicalSpace (E b)]
  fb : FiberBundle F E
  x : B
  v : Bundle.Trivialization F (π F E) → ℝ
noncomputable abbrev JBBundleAtlasChoicePointOf (z : JBBundleAtlasChoiceOf) : ℝ :=
  z.v (z.fb.trivializationAt' z.x)
noncomputable abbrev JBBundleAtlasChoiceBaseOf (z : JBBundleAtlasChoiceOf) : ℝ :=
  let _ := z.tb
  let _ := z.tf
  let _ := z.total
  let _ := z.fiber
  let _ := z.fb
  z.v (FiberBundle.trivializationAt z.F z.E z.x)
noncomputable abbrev JBBundleAtlasChoiceMapOf (z : JBBundleAtlasChoiceOf) : Prop :=
  let _ := z.tb
  let _ := z.tf
  let _ := z.total
  let _ := z.fiber
  let _ := z.fb
  z.x ∈ (z.fb.trivializationAt' z.x).baseSet
noncomputable abbrev JBBundleAtlasChoicePreOf (z : JBBundleAtlasChoiceOf) : Prop :=
  let _ := z.tb
  let _ := z.tf
  let _ := z.total
  let _ := z.fiber
  let _ := z.fb
  (z.fb.trivializationAt' z.x) ∈ z.fb.trivializationAtlas'
noncomputable abbrev JBBundleAtlasChoicePostOf (z : JBBundleAtlasChoiceOf) : Prop :=
  let _ := z.tb
  let _ := z.tf
  let _ := z.total
  let _ := z.fiber
  let _ := z.fb
  z.fb.trivializationAtlas' = FiberBundle.trivializationAtlas z.F z.E

end
section EmptyFunctorComparisons
open CategoryTheory CategoryTheory.Limits Opposite
structure JFEmFuCoVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  [a : IsEmpty C]
  F : C ⥤ D
abbrev JFEmFuCoVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFEmFuCoVlQData C
open Classical in
noncomputable abbrev JFEmFuCoVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFEmFuCoVlQInputOf C) : Prop := letI := S.d; letI := S.a; let i := Functor.isEmptyExt S.F (functorOfIsEmpty C S.D); i.hom ≫ i.inv = 𝟙 _
end EmptyFunctorComparisons
section EmptyEquivalenceUnitValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFEmEqUnVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  [a : IsEmpty C]
  [b : IsEmpty D]
abbrev JFEmEqUnVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFEmEqUnVlQData C
open Classical in
noncomputable abbrev JFEmEqUnVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFEmEqUnVlQInputOf C) : Prop := letI := S.d; letI := S.a; letI := S.b; let i := (equivalenceOfIsEmpty C S.D).unitIso; i.hom ≫ i.inv = 𝟙 _
end EmptyEquivalenceUnitValues
section ThinCategoryOpposingValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFThCaOpVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  [a : Quiver.IsThin C]
  X : C
  Y : C
  f : X ⟶ Y
  g : Y ⟶ X
abbrev JFThCaOpVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFThCaOpVlQData C
open Classical in
noncomputable abbrev JFThCaOpVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFThCaOpVlQInputOf C) : Prop := letI := S.a; let i := iso_of_both_ways S.f S.g; i.hom ≫ i.inv = 𝟙 _
end ThinCategoryOpposingValues
section DiscreteDiagramConstancyValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFDiDaCoVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  [a : IsPreconnected C]
  I : Type
  F : C ⥤ Discrete I
  X : C
abbrev JFDiDaCoVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFDiDaCoVlQData C
open Classical in
noncomputable abbrev JFDiDaCoVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFDiDaCoVlQInputOf C) : Prop := letI := S.a; let i := isoConstant S.F S.X; i.hom ≫ i.inv = 𝟙 _
end DiscreteDiagramConstancyValues
section DiscreteConnectedUnitValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFDiCnUnVlQInputOf where
  I : Type
  [a : IsConnected (Discrete I)]
  x : I
open Classical in
noncomputable abbrev JFDiCnUnVlQLawOf (S : JFDiCnUnVlQInputOf) : Prop := letI := S.a; let i := discreteIsConnectedEquivPUnit (α := S.I); i.symm (i S.x) = S.x
end DiscreteConnectedUnitValues
section InducedFunctorArrowRecoveries
open CategoryTheory CategoryTheory.Limits Opposite
structure JFInFuArReVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  I : Type
  F : I → C
  X : InducedCategory C F
  Y : InducedCategory C F
  f : X ⟶ Y
abbrev JFInFuArReVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFInFuArReVlQData C
open Classical in
noncomputable abbrev JFInFuArReVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFInFuArReVlQInputOf C) : Prop := let e := (fullyFaithfulInducedFunctor S.F).homEquiv (X := S.X) (Y := S.Y); e.symm (e S.f) = S.f
end InducedFunctorArrowRecoveries
section InducedCategoryUnitValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFInCaUnVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  I : Type
  e : I ≃ C
abbrev JFInCaUnVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFInCaUnVlQData C
open Classical in
noncomputable abbrev JFInCaUnVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFInCaUnVlQInputOf C) : Prop := let i := (InducedCategory.equivalence S.e).unitIso; i.hom ≫ i.inv = 𝟙 _
end InducedCategoryUnitValues
section SquareOppositeInverseValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSqOpInVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : Square Cᵒᵖ
abbrev JFSqOpInVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSqOpInVlQData C
open Classical in
noncomputable abbrev JFSqOpInVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSqOpInVlQInputOf C) : Prop := (Square.opEquivalence (C := C)).inverse.obj S.X = (Square.unopFunctor (C := C)).rightOp.obj S.X
end SquareOppositeInverseValues
section SquareComponentIsomorphismValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSqCmIsVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Square C
  B : Square C
  i : A.X₁ ≅ B.X₁
  j : A.X₂ ≅ B.X₂
  k : A.X₃ ≅ B.X₃
  l : A.X₄ ≅ B.X₄
  h : A.f₁₂ ≫ j.hom = i.hom ≫ B.f₁₂
  u : A.f₁₃ ≫ k.hom = i.hom ≫ B.f₁₃
  v : A.f₂₄ ≫ l.hom = j.hom ≫ B.f₂₄
  w : A.f₃₄ ≫ l.hom = k.hom ≫ B.f₃₄
abbrev JFSqCmIsVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSqCmIsVlQData C
open Classical in
noncomputable abbrev JFSqCmIsVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSqCmIsVlQInputOf C) : Prop := let i := Square.isoMk (sq₁ := S.A) (sq₂ := S.B) S.i S.j S.k S.l S.h S.u S.v S.w; i.hom ≫ i.inv = 𝟙 _
end SquareComponentIsomorphismValues
section EquivalenceFunctorCoreValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFEqFuCoVlQInputOf where
  M : Type → Type
  [a : EquivFunctor M]
  X : Type
open Classical in
noncomputable abbrev JFEqFuCoVlQLawOf (S : JFEqFuCoVlQInputOf) : Prop := letI := S.a; ((ofEquivFunctor S.M).obj (.mk S.X)).of = S.M S.X
end EquivalenceFunctorCoreValues
section ClassFunctorCompositionValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFClFuCoVlQInputOf where
  A : Cat.{0,0}
  B : Cat.{0,0}
  D : Cat.{0,0}
  F : A ⟶ B
  G : B ⟶ D
open Classical in
noncomputable abbrev JFClFuCoVlQLawOf (S : JFClFuCoVlQInputOf) : Prop := isomorphismClasses.map (S.F ≫ S.G) = isomorphismClasses.map S.F ≫ isomorphismClasses.map S.G
end ClassFunctorCompositionValues
section FiniteTypeUniverseUnitValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFFiTyUnUnVlQInputOf where
  X : FintypeCat.{0}
open Classical in
noncomputable abbrev JFFiTyUnUnVlQLawOf (S : JFFiTyUnUnVlQInputOf) : Prop := let i := FintypeCat.uSwitchEquivalence.{0,1}.unitIso.app S.X; i.hom ≫ i.inv = 𝟙 _
end FiniteTypeUniverseUnitValues
section TrivialLiftComponentValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFTrLiCmVlQInputOf where
  X : Type
open Classical in
noncomputable abbrev JFTrLiCmVlQLawOf (S : JFTrLiCmVlQInputOf) : Prop := uliftFunctorTrivial.app S.X = uliftTrivial S.X
end TrivialLiftComponentValues
section TypeCategoryArrowValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFTyCaArVlQInputOf where
  X : Type
  Y : Type
  f : X ⟶ Y
open Classical in
noncomputable abbrev JFTyCaArVlQLawOf (S : JFTyCaArVlQInputOf) : Prop := TypeCat.Fun.homEquiv S.X S.Y (TypeCat.Hom.Simps.hom S.X S.Y S.f) = TypeCat.homEquiv S.f
end TypeCategoryArrowValues
section FunctorialObjectValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFFuObMaVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  F : C → D
  [a : Functorial.{0,0} F]
  X : C
abbrev JFFuObMaVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFFuObMaVlQData C
open Classical in
noncomputable abbrev JFFuObMaVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFuObMaVlQInputOf C) : Prop := letI := S.d; letI := S.a; (Functor.of S.F).obj S.X = S.F S.X
end FunctorialObjectValues
section EssentialImageComparisonInverses
open CategoryTheory CategoryTheory.Limits Opposite
structure JFEsImCoInVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  F : C ⥤ D
  Y : D
  h : F.essImage Y
abbrev JFEsImCoInVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFEsImCoInVlQData C
open Classical in
noncomputable abbrev JFEsImCoInVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFEsImCoInVlQInputOf C) : Prop := letI := S.d; let i := Functor.essImage.getIso S.h; i.hom ≫ i.inv = 𝟙 _
end EssentialImageComparisonInverses
section ComposableArrowsOppositeComparisonInverses
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCoArOpCoInVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  F : C ⥤ D
  n : Nat
abbrev JFCoArOpCoInVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCoArOpCoInVlQData C
open Classical in
noncomputable abbrev JFCoArOpCoInVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCoArOpCoInVlQInputOf C) : Prop := letI := S.d; let i := Functor.mapComposableArrowsOpIso S.F S.n; i.hom ≫ i.inv = 𝟙 _
end ComposableArrowsOppositeComparisonInverses
section ProfunctorEvaluationValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPrFuEvVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  F : C ⥤ Dᵒᵖ ⥤ Type
  X : C
  Y : Dᵒᵖ
abbrev JFPrFuEvVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFPrFuEvVlQData C
open Classical in
noncomputable abbrev JFPrFuEvVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPrFuEvVlQInputOf C) : Prop := letI := S.d; ((Functor.profunctor S.F).obj S.X).obj S.Y = (S.F.obj S.X).obj S.Y
end ProfunctorEvaluationValues
section FreeGroupoidInverseValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFFrGrInVlQInputOf where
  V : Type
  [a : Quiver.{0} V]
  X : Quiver.FreeGroupoid V
  Y : Quiver.FreeGroupoid V
  f : X ⟶ Y
open Classical in
noncomputable abbrev JFFrGrInVlQLawOf (S : JFFrGrInVlQInputOf) : Prop := letI := S.a; S.f ≫ Quiver.FreeGroupoid.quotInv S.f = 𝟙 _
end FreeGroupoidInverseValues
section FreeGroupoidEdgeValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFFrGrEdVlQInputOf where
  V : Type
  [a : Quiver.{0} V]
  X : V
  Y : V
  f : X ⟶ Y
open Classical in
noncomputable abbrev JFFrGrEdVlQLawOf (S : JFFrGrEdVlQInputOf) : Prop := letI := S.a; (Quiver.Hom.toPosPath S.f).reverse = Quiver.Hom.toNegPath S.f
end FreeGroupoidEdgeValues
section GroupoidPathTransportValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFGrPaTrVlQInputOf where
  G : Type
  [a : Groupoid.{0} G]
  X : G
  Y : G
  p : Quiver.Path X Y
  f : X ⟶ X
open Classical in
noncomputable abbrev JFGrPaTrVlQLawOf (S : JFGrPaTrVlQInputOf) : Prop := letI := S.a; let e := Groupoid.vertexGroupIsomOfPath S.p; e.symm (e S.f) = S.f
end GroupoidPathTransportValues
section SubgroupoidMembershipValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSuGrMeVlQInputOf where
  G : Type
  [a : Groupoid.{0} G]
  X : G
  Y : G
  H : Subgroupoid G
  f : X ⟶ Y
open Classical in
noncomputable abbrev JFSuGrMeVlQLawOf (S : JFSuGrMeVlQInputOf) : Prop := letI := S.a; ⟨S.X, S.Y, S.f⟩ ∈ Subgroupoid.toSet S.H ↔ S.f ∈ S.H.arrows S.X S.Y
end SubgroupoidMembershipValues
section GroupoidObjectMapValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFGrObMaVlQInputOf where
  X : Grpd.{0,0}
  Y : Grpd.{0,0}
  F : X ⟶ Y
  x : X
open Classical in
noncomputable abbrev JFGrObMaVlQLawOf (S : JFGrObMaVlQInputOf) : Prop := Grpd.objects.map S.F S.x = S.F.obj S.x
end GroupoidObjectMapValues
section IndexedGroupoidFanValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFInGrFaVlQInputOf where
  I : Type
  F : I → Grpd.{0,0}
open Classical in
noncomputable abbrev JFInGrFaVlQLawOf (S : JFInGrFaVlQInputOf) : Prop := let i := Grpd.piLimitFanIsLimit S.F; ∀ j, i = j
end IndexedGroupoidFanValues
section YonedaDensityValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFBaYoDeVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : Cᵒᵖ ⥤ Type
abbrev JFBaYoDeVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFBaYoDeVlQData C
open Classical in
noncomputable abbrev JFBaYoDeVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFBaYoDeVlQInputOf C) : Prop := let i := denseAtYoneda S.X; ∀ j, i = j
end YonedaDensityValues
section UliftYonedaDensityValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFLiYoDeVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : Cᵒᵖ ⥤ Type 1
abbrev JFLiYoDeVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFLiYoDeVlQData C
open Classical in
noncomputable abbrev JFLiYoDeVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLiYoDeVlQInputOf C) : Prop := let i := denseAtUliftYoneda.{1} S.X; ∀ j, i = j
end UliftYonedaDensityValues
section DensityEquivalenceRecoveries
open CategoryTheory CategoryTheory.Limits Opposite
structure JFDeEqReVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  F : C ⥤ D
  Y : D
abbrev JFDeEqReVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFDeEqReVlQData C
open Classical in
noncomputable abbrev JFDeEqReVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFDeEqReVlQInputOf C) : Prop := letI := S.d; let e := Functor.denseAtEquiv S.F S.Y; ∀ x, e.symm (e x) = x
end DensityEquivalenceRecoveries
section LeftKanEvaluationColimitValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFLeKaEvCoVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  E : Type
  [e : Leanify.Types.SmallCategory E]
  F : C ⥤ D
  X : D
  [a : ∀ Y : D, HasColimitsOfShape (CostructuredArrow F Y) E]
abbrev JFLeKaEvCoVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFLeKaEvCoVlQData C
open Classical in
noncomputable abbrev JFLeKaEvCoVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLeKaEvCoVlQInputOf C) : Prop := letI := S.d; letI := S.e; letI := S.a; let i := lanEvaluationIsoColim S.E S.F S.X; i.hom ≫ i.inv = 𝟙 _
end LeftKanEvaluationColimitValues
section RelativeYonedaColimitValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFReYoCoVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  A : Cᵒᵖ ⥤ Type
  F : D ⥤ Over A
abbrev JFReYoCoVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFReYoCoVlQData C
open Classical in
noncomputable abbrev JFReYoCoVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFReYoCoVlQInputOf C) : Prop := letI := S.d; let i := CostructuredArrow.toOverCompYonedaColimit S.F; i.hom ≫ i.inv = 𝟙 _
end RelativeYonedaColimitValues
section LeftExtensionPostadjunctionValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFLeExPoAdVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  E : Type
  [e : Leanify.Types.SmallCategory E]
  H : Type
  [h : Leanify.Types.SmallCategory H]
  L : C ⥤ D
  F : C ⥤ E
  P : E ⥤ H
  Q : H ⥤ E
  a : P ⊣ Q
  X : Functor.LeftExtension L F
  Y : Functor.LeftExtension L (F ⋙ P)
abbrev JFLeExPoAdVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFLeExPoAdVlQData C
open Classical in
noncomputable abbrev JFLeExPoAdVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLeExPoAdVlQInputOf C) : Prop := letI := S.d; letI := S.e; letI := S.h; let i := (Adjunction.leftExtensionPostcompose₂ S.a S.F S.L).homEquiv S.X S.Y; ∀ x, i.symm (i x) = x
end LeftExtensionPostadjunctionValues
section RightExtensionPostadjunctionValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFRiExPoAdVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  E : Type
  [e : Leanify.Types.SmallCategory E]
  H : Type
  [h : Leanify.Types.SmallCategory H]
  L : C ⥤ D
  F : C ⥤ H
  P : E ⥤ H
  Q : H ⥤ E
  a : P ⊣ Q
  X : Functor.RightExtension L (F ⋙ Q)
  Y : Functor.RightExtension L F
abbrev JFRiExPoAdVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFRiExPoAdVlQData C
open Classical in
noncomputable abbrev JFRiExPoAdVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFRiExPoAdVlQInputOf C) : Prop := letI := S.d; letI := S.e; letI := S.h; let i := (Adjunction.rightExtensionPostcompose₂ S.a S.F S.L).homEquiv S.X S.Y; ∀ x, i.symm (i x) = x
end RightExtensionPostadjunctionValues
section PastedLeftExtensionUniversality
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPaLeExUnVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  E : Type
  [e : Leanify.Types.SmallCategory E]
  H : Type
  [h : Leanify.Types.SmallCategory H]
  L : C ⥤ D
  M : D ⥤ E
  F : C ⥤ H
  G : D ⥤ H
  α : F ⟶ L ⋙ G
  u : (Functor.LeftExtension.mk G α).IsUniversal
  B : Functor.LeftExtension M G
  v : ((Functor.LeftExtension.precomp₂ M α).obj B).IsUniversal
abbrev JFPaLeExUnVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFPaLeExUnVlQData C
open Classical in
noncomputable abbrev JFPaLeExUnVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPaLeExUnVlQInputOf C) : Prop := letI := S.d; letI := S.e; letI := S.h; let i := Functor.LeftExtension.isUniversalOfPrecomp₂ S.α S.u (b := S.B) S.v; ∀ j, i = j
end PastedLeftExtensionUniversality
section QuotientCategoryObjectRecoveries
open CategoryTheory CategoryTheory.Limits Opposite
structure JFQuCaObReVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  R : HomRel C
  X : CategoryTheory.Quotient R
abbrev JFQuCaObReVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFQuCaObReVlQData C
open Classical in
noncomputable abbrev JFQuCaObReVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFQuCaObReVlQInputOf C) : Prop := let e := CategoryTheory.Quotient.equiv S.R; e.symm (e S.X) = S.X
end QuotientCategoryObjectRecoveries
section CanonicalOverProjectionValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCaOvPrVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  B : C
  [a : CanonicallyOverClass X B]
abbrev JFCaOvPrVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCaOvPrVlQData C
open Classical in
noncomputable abbrev JFCaOvPrVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCaOvPrVlQInputOf C) : Prop := letI := S.a; CanonicallyOverClass.Simps.over S.X S.B = OverClass.Simps.over S.X S.B
end CanonicalOverProjectionValues
section DiscreteReverseArrowValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFDiReArVlQInputOf where
  X : Type
  a : X
  b : X
  h : b = a
open Classical in
noncomputable abbrev JFDiReArVlQLawOf (S : JFDiReArVlQInputOf) : Prop := Discrete.Hom.mk' S.h = Discrete.Hom.mk S.h.symm
end DiscreteReverseArrowValues
section IndexedCategoryIdentityValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFIxCaIdVlQInputOf where
  I : Type
  D : I → Type
  [a : ∀ i, CategoryTheory.Category.{0} (D i)]
  X : Σ i, D i
open Classical in
noncomputable abbrev JFIxCaIdVlQLawOf (S : JFIxCaIdVlQInputOf) : Prop := letI := S.a; CategoryTheory.Sigma.SigmaHom.id S.X = (𝟙 S.X : S.X ⟶ S.X)
end IndexedCategoryIdentityValues
section DoubleSumSwapValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFDoSuSwVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  X : C ⊕ D
abbrev JFDoSuSwVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFDoSuSwVlQData C
open Classical in
noncomputable abbrev JFDoSuSwVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFDoSuSwVlQInputOf C) : Prop := letI := S.d; let i := (CategoryTheory.Sum.Swap.symmetry C S.D).app S.X; i.hom ≫ i.inv = 𝟙 _
end DoubleSumSwapValues
section KaroubiComplementRecoveryValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFKaCoReVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  [a : Preadditive C]
  P : Idempotents.Karoubi C
abbrev JFKaCoReVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFKaCoReVlQData C
open Classical in
noncomputable abbrev JFKaCoReVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFKaCoReVlQInputOf C) : Prop := letI := S.a; let i := Idempotents.Karoubi.decomposition S.P; i.hom ≫ i.inv = 𝟙 _
end KaroubiComplementRecoveryValues
section KaroubiExtensionCompositionValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFKaExCoVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  E : Type
  [e : Leanify.Types.SmallCategory E]
  F : C ⥤ Idempotents.Karoubi D
  G : D ⥤ Idempotents.Karoubi E
abbrev JFKaExCoVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFKaExCoVlQData C
open Classical in
noncomputable abbrev JFKaExCoVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFKaExCoVlQInputOf C) : Prop := letI := S.d; letI := S.e; let i := Idempotents.functorExtension₁Comp C S.D S.E S.F S.G; i.hom ≫ i.inv = 𝟙 _
end KaroubiExtensionCompositionValues
section OppositeShiftCoreValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFOpShCrVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Type
  [a : AddMonoid A]
  [b : HasShift C A]
  j : A
abbrev JFOpShCrVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFOpShCrVlQData C
open Classical in
noncomputable abbrev JFOpShCrVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFOpShCrVlQInputOf C) : Prop := letI := S.a; letI := S.b; (HasShift.mkShiftCoreOp C S.A).F S.j = (shiftFunctor C S.j).op
end OppositeShiftCoreValues
section TwistedShiftCoreValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFTwShCrVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Type
  [a : AddMonoid A]
  [b : HasShift C A]
  j : A
  t : TwistShiftData C A
abbrev JFTwShCrVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFTwShCrVlQData C
open Classical in
noncomputable abbrev JFTwShCrVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFTwShCrVlQInputOf C) : Prop := letI := S.a; letI := S.b; (TwistShiftData.shiftMkCore S.t).F S.j = shiftFunctor C S.j
end TwistedShiftCoreValues
section MarkovTerminalUnitArrows
open CategoryTheory CategoryTheory.Limits Opposite
structure JFMaTeUnVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  [a : MonoidalCategory C]
  [b : MarkovCategory C]
  X : C
abbrev JFMaTeUnVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFMaTeUnVlQData C
open Classical in
noncomputable abbrev JFMaTeUnVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFMaTeUnVlQInputOf C) : Prop := letI := S.a; letI := S.b; let i := MarkovCategory.isTerminalUnit (C := C); ∀ f, i.from S.X = f
end MarkovTerminalUnitArrows
section GrothendieckIdentityPseudofunctorValues
open CategoryTheory CategoryTheory.Limits Opposite CategoryTheory.Pseudofunctor.StrongTrans
structure JFGrIdPsVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  F : Pseudofunctor (LocallyDiscrete C) Cat.{0,0}
abbrev JFGrIdPsVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFGrIdPsVlQData C
open Classical in
noncomputable abbrev JFGrIdPsVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFGrIdPsVlQInputOf C) : Prop := let i := Pseudofunctor.Grothendieck.mapIdIso S.F; i.hom ≫ i.inv = 𝟙 _
end GrothendieckIdentityPseudofunctorValues
section CoGrothendieckIdentityPseudofunctorValues
open CategoryTheory CategoryTheory.Limits Opposite CategoryTheory.Pseudofunctor.StrongTrans
structure JFCoGrIdPsVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{0,0}
abbrev JFCoGrIdPsVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCoGrIdPsVlQData C
open Classical in
noncomputable abbrev JFCoGrIdPsVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCoGrIdPsVlQInputOf C) : Prop := let i := Pseudofunctor.CoGrothendieck.mapIdIso S.F; i.hom ≫ i.inv = 𝟙 _
end CoGrothendieckIdentityPseudofunctorValues
section GrothendieckCompositionPseudofunctorValues
open CategoryTheory CategoryTheory.Limits Opposite CategoryTheory.Pseudofunctor.StrongTrans
structure JFGrCoPsVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  F : Pseudofunctor (LocallyDiscrete C) Cat.{0,0}
  G : Pseudofunctor (LocallyDiscrete C) Cat.{0,0}
  H : Pseudofunctor (LocallyDiscrete C) Cat.{0,0}
  α : F ⟶ G
  β : G ⟶ H
abbrev JFGrCoPsVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFGrCoPsVlQData C
open Classical in
noncomputable abbrev JFGrCoPsVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFGrCoPsVlQInputOf C) : Prop := let i := Pseudofunctor.Grothendieck.mapCompIso S.α S.β; i.hom ≫ i.inv = 𝟙 _
end GrothendieckCompositionPseudofunctorValues
section CoGrothendieckCompositionPseudofunctorValues
open CategoryTheory CategoryTheory.Limits Opposite CategoryTheory.Pseudofunctor.StrongTrans
structure JFCoGrCoPsVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{0,0}
  G : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{0,0}
  H : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{0,0}
  α : F ⟶ G
  β : G ⟶ H
abbrev JFCoGrCoPsVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCoGrCoPsVlQData C
open Classical in
noncomputable abbrev JFCoGrCoPsVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCoGrCoPsVlQInputOf C) : Prop := let i := Pseudofunctor.CoGrothendieck.mapCompIso S.α S.β; i.hom ≫ i.inv = 𝟙 _
end CoGrothendieckCompositionPseudofunctorValues
section StrongPseudofunctorLeftUnitorValues
open CategoryTheory CategoryTheory.Limits Opposite CategoryTheory.Bicategory CategoryTheory.Pseudofunctor.StrongTrans
structure JFStPsLeVlQData (C : Type) [Leanify.Types.SmallBicategory C] where
  D : Type
  [d : Leanify.Types.SmallBicategory D]
  F : Pseudofunctor C D
  G : Pseudofunctor C D
  η : F ⟶ G
abbrev JFStPsLeVlQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFStPsLeVlQData C
open Classical in
noncomputable abbrev JFStPsLeVlQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFStPsLeVlQInputOf C) : Prop := letI := S.d; let i := Pseudofunctor.StrongTrans.leftUnitor S.η; i.hom ≫ i.inv = 𝟙 _
end StrongPseudofunctorLeftUnitorValues
section StrongPseudofunctorRightUnitorValues
open CategoryTheory CategoryTheory.Limits Opposite CategoryTheory.Bicategory CategoryTheory.Pseudofunctor.StrongTrans
structure JFStPsRiVlQData (C : Type) [Leanify.Types.SmallBicategory C] where
  D : Type
  [d : Leanify.Types.SmallBicategory D]
  F : Pseudofunctor C D
  G : Pseudofunctor C D
  η : F ⟶ G
abbrev JFStPsRiVlQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFStPsRiVlQData C
open Classical in
noncomputable abbrev JFStPsRiVlQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFStPsRiVlQInputOf C) : Prop := letI := S.d; let i := Pseudofunctor.StrongTrans.rightUnitor S.η; i.hom ≫ i.inv = 𝟙 _
end StrongPseudofunctorRightUnitorValues
section StrongPseudofunctorAssociatorValues
open CategoryTheory CategoryTheory.Limits Opposite CategoryTheory.Bicategory CategoryTheory.Pseudofunctor.StrongTrans
structure JFStPsAsVlQData (C : Type) [Leanify.Types.SmallBicategory C] where
  D : Type
  [d : Leanify.Types.SmallBicategory D]
  F : Pseudofunctor C D
  G : Pseudofunctor C D
  η : F ⟶ G
  H : Pseudofunctor C D
  θ : G ⟶ H
  U : Pseudofunctor C D
  ι : H ⟶ U
abbrev JFStPsAsVlQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFStPsAsVlQData C
open Classical in
noncomputable abbrev JFStPsAsVlQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFStPsAsVlQInputOf C) : Prop := letI := S.d; let i := Pseudofunctor.StrongTrans.associator S.η S.θ S.ι; i.hom ≫ i.inv = 𝟙 _
end StrongPseudofunctorAssociatorValues
section StrongPseudofunctorWhiskerLeftValues
open CategoryTheory CategoryTheory.Limits Opposite CategoryTheory.Bicategory CategoryTheory.Pseudofunctor.StrongTrans
structure JFStPsWLVlQData (C : Type) [Leanify.Types.SmallBicategory C] where
  D : Type
  [d : Leanify.Types.SmallBicategory D]
  F : Pseudofunctor C D
  G : Pseudofunctor C D
  η : F ⟶ G
  H : Pseudofunctor C D
  θ : G ⟶ H
  ι : G ⟶ H
  Γ : θ ⟶ ι
  X : C
abbrev JFStPsWLVlQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFStPsWLVlQData C
open Classical in
noncomputable abbrev JFStPsWLVlQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFStPsWLVlQInputOf C) : Prop := letI := S.d; (Pseudofunctor.StrongTrans.whiskerLeft S.η S.Γ).as.app S.X = S.η.app S.X ◁ S.Γ.as.app S.X
end StrongPseudofunctorWhiskerLeftValues
section StrongPseudofunctorWhiskerRightValues
open CategoryTheory CategoryTheory.Limits Opposite CategoryTheory.Bicategory CategoryTheory.Pseudofunctor.StrongTrans
structure JFStPsWRVlQData (C : Type) [Leanify.Types.SmallBicategory C] where
  D : Type
  [d : Leanify.Types.SmallBicategory D]
  F : Pseudofunctor C D
  G : Pseudofunctor C D
  η : F ⟶ G
  H : Pseudofunctor C D
  θ : G ⟶ H
  ι : F ⟶ G
  Γ : η ⟶ ι
  X : C
abbrev JFStPsWRVlQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFStPsWRVlQData C
open Classical in
noncomputable abbrev JFStPsWRVlQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFStPsWRVlQInputOf C) : Prop := letI := S.d; (Pseudofunctor.StrongTrans.whiskerRight S.Γ S.θ).as.app S.X = S.Γ.as.app S.X ▷ S.θ.app S.X
end StrongPseudofunctorWhiskerRightValues
section StrongPseudofunctorVcompValues
open CategoryTheory CategoryTheory.Limits Opposite CategoryTheory.Bicategory CategoryTheory.Pseudofunctor.StrongTrans
structure JFStPsVCVlQData (C : Type) [Leanify.Types.SmallBicategory C] where
  D : Type
  [d : Leanify.Types.SmallBicategory D]
  F : Pseudofunctor C D
  G : Pseudofunctor C D
  η : F ⟶ G
  H : Pseudofunctor C D
  θ : G ⟶ H
  X : C
abbrev JFStPsVCVlQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFStPsVCVlQData C
open Classical in
noncomputable abbrev JFStPsVCVlQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFStPsVCVlQInputOf C) : Prop := letI := S.d; (Pseudofunctor.StrongTrans.vcomp S.η S.θ).app S.X = S.η.app S.X ≫ S.θ.app S.X
end StrongPseudofunctorVcompValues
section StrongPseudofunctorIdValues
open CategoryTheory CategoryTheory.Limits Opposite CategoryTheory.Bicategory CategoryTheory.Pseudofunctor.StrongTrans
structure JFStPsIdVlQData (C : Type) [Leanify.Types.SmallBicategory C] where
  D : Type
  [d : Leanify.Types.SmallBicategory D]
  F : Pseudofunctor C D
  X : C
abbrev JFStPsIdVlQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFStPsIdVlQData C
open Classical in
noncomputable abbrev JFStPsIdVlQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFStPsIdVlQInputOf C) : Prop := letI := S.d; (Pseudofunctor.StrongTrans.id S.F).app S.X = 𝟙 (S.F.obj S.X)
end StrongPseudofunctorIdValues
section IdentityOplaxOnLaxValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFIdOplaxOnLaxQData (C : Type) [Leanify.Types.SmallBicategory C] where
  D : Type
  [d : Leanify.Types.SmallBicategory D]
  F : LaxFunctor C D
  X : C
abbrev JFIdOplaxOnLaxQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFIdOplaxOnLaxQData C
open Classical in
noncomputable abbrev JFIdOplaxOnLaxQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFIdOplaxOnLaxQInputOf C) : Prop := letI := S.d; (Lax.OplaxTrans.id S.F).app S.X = 𝟙 (S.F.obj S.X)
end IdentityOplaxOnLaxValues
section StrengthenedLaxComponentValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFStrLaxCVlQData (C : Type) [Leanify.Types.SmallBicategory C] where
  D : Type
  [d : Leanify.Types.SmallBicategory D]
  F : LaxFunctor C D
  G : LaxFunctor C D
  η : Lax.LaxTrans F G
  [i : ∀ a b (f : a ⟶ b), IsIso (η.naturality f)]
  X : C
abbrev JFStrLaxCVlQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFStrLaxCVlQData C
open Classical in
noncomputable abbrev JFStrLaxCVlQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFStrLaxCVlQInputOf C) : Prop := letI := S.d; letI := S.i; (Lax.StrongTrans.mkOfLax' S.η).app S.X = S.η.app S.X
end StrengthenedLaxComponentValues
section IdentityLaxOnOplaxValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFIdLaxOnOplaxQData (C : Type) [Leanify.Types.SmallBicategory C] where
  D : Type
  [d : Leanify.Types.SmallBicategory D]
  F : OplaxFunctor C D
  X : C
abbrev JFIdLaxOnOplaxQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFIdLaxOnOplaxQData C
open Classical in
noncomputable abbrev JFIdLaxOnOplaxQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFIdLaxOnOplaxQInputOf C) : Prop := letI := S.d; (Oplax.LaxTrans.id S.F).app S.X = 𝟙 (S.F.obj S.X)
end IdentityLaxOnOplaxValues
section StrengthenedOplaxComponentValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFStrOplaxCVlQData (C : Type) [Leanify.Types.SmallBicategory C] where
  D : Type
  [d : Leanify.Types.SmallBicategory D]
  F : OplaxFunctor C D
  G : OplaxFunctor C D
  η : Oplax.OplaxTrans F G
  [i : ∀ a b (f : a ⟶ b), IsIso (η.naturality f)]
  X : C
abbrev JFStrOplaxCVlQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFStrOplaxCVlQData C
open Classical in
noncomputable abbrev JFStrOplaxCVlQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFStrOplaxCVlQInputOf C) : Prop := letI := S.d; letI := S.i; (Oplax.StrongTrans.mkOfOplax' S.η).app S.X = S.η.app S.X
end StrengthenedOplaxComponentValues
section CompositeOplaxFunctorObjectValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCoOpFnObVlQData (C : Type) [Leanify.Types.SmallBicategory C] where
  D : Type
  [d : Leanify.Types.SmallBicategory D]
  E : Type
  [e : Leanify.Types.SmallBicategory E]
  F : OplaxFunctor C D
  G : OplaxFunctor D E
  X : C
abbrev JFCoOpFnObVlQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFCoOpFnObVlQData C
open Classical in
noncomputable abbrev JFCoOpFnObVlQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFCoOpFnObVlQInputOf C) : Prop := letI := S.d; letI := S.e; (OplaxFunctor.comp S.F S.G).obj S.X = S.G.obj (S.F.obj S.X)
end CompositeOplaxFunctorObjectValues
section OppositeTwoCellopValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFOpTwClopVlQData (C : Type) [Leanify.Types.SmallBicategory C] where
  X : Cᵒᵖ
  Y : Cᵒᵖ
  f : X ⟶ Y
  g : X ⟶ Y
  i : f.unop ≅ g.unop
abbrev JFOpTwClopVlQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFOpTwClopVlQData C
open Classical in
noncomputable abbrev JFOpTwClopVlQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFOpTwClopVlQInputOf C) : Prop := let e := Iso.op2_unop (f := S.f) (g := S.g) S.i; e.hom ≫ e.inv = 𝟙 _
end OppositeTwoCellopValues
section OppositeTwoCellunopValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFOpTwClunopVlQData (C : Type) [Leanify.Types.SmallBicategory C] where
  X : C
  Y : C
  f : X ⟶ Y
  g : X ⟶ Y
  i : f.op ≅ g.op
abbrev JFOpTwClunopVlQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFOpTwClunopVlQData C
open Classical in
noncomputable abbrev JFOpTwClunopVlQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFOpTwClunopVlQInputOf C) : Prop := let e := Iso.unop2_op (f := S.f) (g := S.g) S.i; e.hom ≫ e.inv = 𝟙 _
end OppositeTwoCellunopValues
section OplaxComonadArrowValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFOpCoMoArVlQData (C : Type) [Leanify.Types.SmallBicategory C] where
  X : C
  t : X ⟶ X
  [h : Bicategory.Comonad t]
abbrev JFOpCoMoArVlQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFOpCoMoArVlQData C
open Classical in
noncomputable abbrev JFOpCoMoArVlQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFOpCoMoArVlQInputOf C) : Prop := letI := S.h; (Bicategory.Comonad.toOplax S.t).map (𝟙 ⟨⟨()⟩⟩) = S.t
end OplaxComonadArrowValues
section OplaxComonadBicategoryValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFOpCoMoBiVlQData (C : Type) [Leanify.Types.SmallBicategory C] where
  M : Bicategory.OplaxTrans.ComonadBicat C
abbrev JFOpCoMoBiVlQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFOpCoMoBiVlQData C
open Classical in
noncomputable abbrev JFOpCoMoBiVlQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFOpCoMoBiVlQInputOf C) : Prop := (Bicategory.OplaxTrans.ComonadBicat.toOplax S.M).obj ⟨⟨PUnit.unit⟩⟩ = S.M.obj
end OplaxComonadBicategoryValues
section PithPseudofunctorHomValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPiPsHomVlQData (C : Type) [Leanify.Types.SmallBicategory C] where
  [i : Bicategory.IsLocallyGroupoid C]
  D : Type
  [d : Leanify.Types.SmallBicategory D]
  F : Pseudofunctor C D
  X : C
abbrev JFPiPsHomVlQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFPiPsHomVlQData C
open Classical in
noncomputable abbrev JFPiPsHomVlQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFPiPsHomVlQInputOf C) : Prop := letI := S.i; letI := S.d; (Bicategory.Pith.pseudofunctorToPithCompInclusionStrongIsoHom S.F).app S.X = 𝟙 (S.F.obj S.X)
end PithPseudofunctorHomValues
section PithPseudofunctorInvValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPiPsInvVlQData (C : Type) [Leanify.Types.SmallBicategory C] where
  [i : Bicategory.IsLocallyGroupoid C]
  D : Type
  [d : Leanify.Types.SmallBicategory D]
  F : Pseudofunctor C D
  X : C
abbrev JFPiPsInvVlQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFPiPsInvVlQData C
open Classical in
noncomputable abbrev JFPiPsInvVlQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFPiPsInvVlQInputOf C) : Prop := letI := S.i; letI := S.d; (Bicategory.Pith.pseudofunctorToPithCompInclusionStrongIsoInv S.F).app S.X = 𝟙 (S.F.obj S.X)
end PithPseudofunctorInvValues
section BicategoricalUniversalLeftExtensionFactorizations
open CategoryTheory CategoryTheory.Limits Opposite CategoryTheory.Bicategory
structure JFBiUnLeftExtensionFcQData (C : Type) [Leanify.Types.SmallBicategory C] where
  A : C
  B : C
  Z : C
  f : A ⟶ B
  g : A ⟶ Z
  t : Bicategory.LeftExtension f g
  δ : ∀ s, t ⟶ s
  w : ∀ s τ, τ = δ s
  s : Bicategory.LeftExtension f g
abbrev JFBiUnLeftExtensionFcQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFBiUnLeftExtensionFcQData C
open Classical in
noncomputable abbrev JFBiUnLeftExtensionFcQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFBiUnLeftExtensionFcQInputOf C) : Prop := S.t.unit ≫ S.f ◁ Bicategory.LeftExtension.IsKan.desc (Bicategory.LeftExtension.IsKan.mk (t := S.t) S.δ S.w) S.s = S.s.unit
end BicategoricalUniversalLeftExtensionFactorizations
section BicategoricalUniversalLeftLiftFactorizations
open CategoryTheory CategoryTheory.Limits Opposite CategoryTheory.Bicategory
structure JFBiUnLeftLiftFcQData (C : Type) [Leanify.Types.SmallBicategory C] where
  A : C
  B : C
  Z : C
  f : B ⟶ A
  g : Z ⟶ A
  t : Bicategory.LeftLift f g
  δ : ∀ s, t ⟶ s
  w : ∀ s τ, τ = δ s
  s : Bicategory.LeftLift f g
abbrev JFBiUnLeftLiftFcQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFBiUnLeftLiftFcQData C
open Classical in
noncomputable abbrev JFBiUnLeftLiftFcQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFBiUnLeftLiftFcQInputOf C) : Prop := S.t.unit ≫ Bicategory.LeftLift.IsKan.desc (Bicategory.LeftLift.IsKan.mk (t := S.t) S.δ S.w) S.s ▷ S.f = S.s.unit
end BicategoricalUniversalLeftLiftFactorizations
section BicategoricalUniversalRightLiftFactorizations
open CategoryTheory CategoryTheory.Limits Opposite CategoryTheory.Bicategory
structure JFBiUnRightLiftFcQData (C : Type) [Leanify.Types.SmallBicategory C] where
  A : C
  B : C
  Z : C
  f : B ⟶ A
  g : Z ⟶ A
  t : Bicategory.RightLift f g
  δ : ∀ s, s ⟶ t
  w : ∀ s τ, τ = δ s
  s : Bicategory.RightLift f g
abbrev JFBiUnRightLiftFcQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFBiUnRightLiftFcQData C
open Classical in
noncomputable abbrev JFBiUnRightLiftFcQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFBiUnRightLiftFcQInputOf C) : Prop := Bicategory.RightLift.IsKan.desc (Bicategory.RightLift.IsKan.mk (t := S.t) S.δ S.w) S.s ▷ S.f ≫ S.t.counit = S.s.counit
end BicategoricalUniversalRightLiftFactorizations
section BicategoricalCommutingLeftExtensionFactorizations
open CategoryTheory CategoryTheory.Limits Opposite CategoryTheory.Bicategory
structure JFBiCoLeftExtensionFcQData (C : Type) [Leanify.Types.SmallBicategory C] where
  A : C
  B : C
  Z : C
  f : A ⟶ B
  g : A ⟶ Z
  t : Bicategory.LeftExtension f g
  H : Bicategory.LeftExtension.IsKan t
  X : C
  h : Z ⟶ X
  s : Bicategory.LeftExtension f (g ≫ h)
  [i : Bicategory.HasLeftKanExtension f g]
  [j : Bicategory.Lan.CommuteWith f g h]
abbrev JFBiCoLeftExtensionFcQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFBiCoLeftExtensionFcQData C
open Classical in
noncomputable abbrev JFBiCoLeftExtensionFcQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFBiCoLeftExtensionFcQInputOf C) : Prop := letI := S.i; letI := S.j; (S.t.whisker S.h).unit ≫ S.f ◁ Bicategory.LeftExtension.IsKan.desc (Bicategory.Lan.CommuteWith.isKanWhisker S.f S.g S.t S.H S.h) S.s = S.s.unit
end BicategoricalCommutingLeftExtensionFactorizations
section BicategoricalCommutingLeftLiftFactorizations
open CategoryTheory CategoryTheory.Limits Opposite CategoryTheory.Bicategory
structure JFBiCoLeftLiftFcQData (C : Type) [Leanify.Types.SmallBicategory C] where
  A : C
  B : C
  Z : C
  f : B ⟶ A
  g : Z ⟶ A
  t : Bicategory.LeftLift f g
  H : Bicategory.LeftLift.IsKan t
  X : C
  h : X ⟶ Z
  s : Bicategory.LeftLift f (h ≫ g)
  [i : Bicategory.HasLeftKanLift f g]
  [j : Bicategory.LanLift.CommuteWith f g h]
abbrev JFBiCoLeftLiftFcQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFBiCoLeftLiftFcQData C
open Classical in
noncomputable abbrev JFBiCoLeftLiftFcQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFBiCoLeftLiftFcQInputOf C) : Prop := letI := S.i; letI := S.j; (S.t.whisker S.h).unit ≫ Bicategory.LeftLift.IsKan.desc (Bicategory.LanLift.CommuteWith.isKanWhisker S.f S.g S.t S.H S.h) S.s ▷ S.f = S.s.unit
end BicategoricalCommutingLeftLiftFactorizations
section BicategoricalAdjointLeftExtensionFactorizations
open CategoryTheory CategoryTheory.Limits Opposite CategoryTheory.Bicategory
structure JFBiAdLeftExtensionFcQData (C : Type) [Leanify.Types.SmallBicategory C] where
  A : C
  B : C
  Z : C
  f : A ⟶ B
  g : A ⟶ Z
  t : Bicategory.LeftExtension f g
  H : Bicategory.LeftExtension.IsKan t
  X : C
  h : Z ⟶ X
  s : Bicategory.LeftExtension f (g ≫ h)
  u : X ⟶ Z
  adj : Bicategory.Adjunction h u
abbrev JFBiAdLeftExtensionFcQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFBiAdLeftExtensionFcQData C
open Classical in
noncomputable abbrev JFBiAdLeftExtensionFcQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFBiAdLeftExtensionFcQInputOf C) : Prop := (S.t.whisker S.h).unit ≫ S.f ◁ Bicategory.LeftExtension.IsKan.desc (Bicategory.LeftExtension.isKanOfWhiskerLeftAdjoint S.H S.adj) S.s = S.s.unit
end BicategoricalAdjointLeftExtensionFactorizations
section SpanArrowApexValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSpArApVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  L : MorphismProperty C
  R : MorphismProperty C
  [a : L.ContainsIdentities]
  [b : R.ContainsIdentities]
  [c : L.HasPullbacksAgainst R]
  [d : L.IsStableUnderBaseChangeAgainst R]
  [e : R.IsStableUnderBaseChangeAgainst L]
  [f : L.IsStableUnderComposition]
  [g : R.IsStableUnderComposition]
  X : Span.SpanBicat C L R
  Y : Span.SpanBicat C L R
  Z : C
  l : Z ⟶ X.of
  r : Z ⟶ Y.of
  hl : L l
  hr : R r
abbrev JFSpArApVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSpArApVlQData C
open Classical in
noncomputable abbrev JFSpArApVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSpArApVlQInputOf C) : Prop := letI := S.a; letI := S.b; letI := S.c; letI := S.d; letI := S.e; letI := S.f; letI := S.g; (Span.SpanBicat.mkHom (X := S.X) (Y := S.Y) S.l S.r S.hl S.hr).apex = S.Z
end SpanArrowApexValues
section SpanApexIsomorphismValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSpApIsVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  L : MorphismProperty C
  R : MorphismProperty C
  [a : L.ContainsIdentities]
  [b : R.ContainsIdentities]
  [c : L.HasPullbacksAgainst R]
  [d : L.IsStableUnderBaseChangeAgainst R]
  [e : R.IsStableUnderBaseChangeAgainst L]
  [f : L.IsStableUnderComposition]
  [g : R.IsStableUnderComposition]
  X : Span.SpanBicat C L R
  Y : Span.SpanBicat C L R
  A : X ⟶ Y
  B : X ⟶ Y
  i : A.apex ≅ B.apex
  hl : i.hom ≫ B.l = A.l
  hr : i.hom ≫ B.r = A.r
abbrev JFSpApIsVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSpApIsVlQData C
open Classical in
noncomputable abbrev JFSpApIsVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSpApIsVlQInputOf C) : Prop := letI := S.a; letI := S.b; letI := S.c; letI := S.d; letI := S.e; letI := S.f; letI := S.g; (Span.SpanBicat.mkIso₂ (X := S.X) (Y := S.Y) (S := S.A) (S' := S.B) S.i S.hl S.hr).hom.hom = S.i.hom
end SpanApexIsomorphismValues
section QuotientArrowaddValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFQuAraddVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  [p : Preadditive C]
  r : HomRel C
  [c : Congruence r]
  hr : ∀ ⦃X Y : C⦄ (f g h k : X ⟶ Y), r f g → r h k → r (f + h) (g + k)
  X : C
  Y : C
  f : X ⟶ Y
  g : X ⟶ Y
abbrev JFQuAraddVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFQuAraddVlQData C
open Classical in
noncomputable abbrev JFQuAraddVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFQuAraddVlQInputOf C) : Prop := letI := S.p; letI := S.c; CategoryTheory.Quotient.Preadditive.add S.r S.hr ((CategoryTheory.Quotient.functor S.r).map S.f) ((CategoryTheory.Quotient.functor S.r).map S.g) = (CategoryTheory.Quotient.functor S.r).map (S.f + S.g)
end QuotientArrowaddValues
section QuotientArrownegValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFQuArnegVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  [p : Preadditive C]
  r : HomRel C
  [c : Congruence r]
  hr : ∀ ⦃X Y : C⦄ (f g h k : X ⟶ Y), r f g → r h k → r (f + h) (g + k)
  X : C
  Y : C
  f : X ⟶ Y
abbrev JFQuArnegVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFQuArnegVlQData C
open Classical in
noncomputable abbrev JFQuArnegVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFQuArnegVlQInputOf C) : Prop := letI := S.p; letI := S.c; CategoryTheory.Quotient.Preadditive.neg S.r S.hr ((CategoryTheory.Quotient.functor S.r).map S.f) = (CategoryTheory.Quotient.functor S.r).map (-S.f)
end QuotientArrownegValues
section LocalizedMonoidalassociatorValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFLoMoassociatorVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  [m : MonoidalCategory C]
  L : C ⥤ D
  W : MorphismProperty C
  [w : W.IsMonoidal]
  [l : L.IsLocalization W]
  U : D
  ε : L.obj (MonoidalCategoryStruct.tensorUnit C) ≅ U
abbrev JFLoMoassociatorVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFLoMoassociatorVlQData C
open Classical in
noncomputable abbrev JFLoMoassociatorVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLoMoassociatorVlQInputOf C) : Prop := letI := S.d; letI := S.m; letI := S.w; letI := S.l; let i := Localization.Monoidal.associator S.L S.W S.ε; i.hom ≫ i.inv = 𝟙 _
end LocalizedMonoidalassociatorValues
section LocalizedMonoidaltensorBifunctorIsoValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFLoMotensorBifunctorIsoVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  [m : MonoidalCategory C]
  L : C ⥤ D
  W : MorphismProperty C
  [w : W.IsMonoidal]
  [l : L.IsLocalization W]
  U : D
  ε : L.obj (MonoidalCategoryStruct.tensorUnit C) ≅ U
abbrev JFLoMotensorBifunctorIsoVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFLoMotensorBifunctorIsoVlQData C
open Classical in
noncomputable abbrev JFLoMotensorBifunctorIsoVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLoMotensorBifunctorIsoVlQInputOf C) : Prop := letI := S.d; letI := S.m; letI := S.w; letI := S.l; let i := Localization.Monoidal.tensorBifunctorIso S.L S.W S.ε; i.hom ≫ i.inv = 𝟙 _
end LocalizedMonoidaltensorBifunctorIsoValues
section FiniteActionStabilizerValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFFiAcStVlQInputOf where
  G : Type
  [g : Group G]
  X : Action FintypeCat.{0} G
  [h : PreGaloisCategory.IsConnected X]
  x : X.V
  [t : Fintype (G ⧸ (MulAction.stabilizer G x))]
open Classical in
noncomputable abbrev JFFiAcStVlQLawOf (S : JFFiAcStVlQInputOf) : Prop := letI := S.g; letI := S.h; letI := S.t; let i := FintypeCat.isoQuotientStabilizerOfIsConnected S.X S.x; i.hom ≫ i.inv = 𝟙 _
end FiniteActionStabilizerValues
section FiberGaloisStabilizerValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFFiGaStVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  [g : GaloisCategory C]
  F : C ⥤ FintypeCat.{0}
  [q : PreGaloisCategory.FiberFunctor F]
  X : C
  [h : PreGaloisCategory.IsConnected X]
  x : F.obj X
abbrev JFFiGaStVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFFiGaStVlQData C
open Classical in
noncomputable abbrev JFFiGaStVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFiGaStVlQInputOf C) : Prop := letI := S.g; letI := S.q; letI := S.h; let i := PreGaloisCategory.fiberIsoQuotientStabilizer (F := S.F) S.X S.x; i.hom ≫ i.inv = 𝟙 _
end FiberGaloisStabilizerValues
section GaloisQuotientTerminalityValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFGaQuTeVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  [g : GaloisCategory C]
  F : C ⥤ FintypeCat.{0}
  [q : PreGaloisCategory.FiberFunctor F]
  X : C
  [h : PreGaloisCategory.IsConnected X]
abbrev JFGaQuTeVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFGaQuTeVlQData C
open Classical in
noncomputable abbrev JFGaQuTeVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFGaQuTeVlQInputOf C) : Prop := letI := S.g; letI := S.q; letI := S.h; let e := PreGaloisCategory.quotientByAutTerminalEquivUniqueQuotient S.F S.X; ∀ x, e.symm (e x) = x
end GaloisQuotientTerminalityValues

section
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
structure JBSkyColimitCoconesOf where
  X : TopCat.{0}
  p : X
  q : X
  r : X
  h : Specializes p q
  k : ¬ Specializes p r
  A : Type
  v : (A ⟶ A) → ℝ
noncomputable abbrev JBSkyColimitCoconesPointOf (z : JBSkyColimitCoconesOf) : ℝ :=
  z.v ((skyscraperPresheafCoconeIsColimitOfSpecializes z.p z.A z.h).desc (skyscraperPresheafCoconeOfSpecializes z.p z.A z.h))
noncomputable abbrev JBSkyColimitCoconesBaseOf (z : JBSkyColimitCoconesOf) : ℝ :=
  z.v (𝟙 _)
noncomputable abbrev JBSkyColimitCoconesMapOf (z : JBSkyColimitCoconesOf) : Prop :=
  (skyscraperPresheafCoconeOfSpecializes z.p z.A z.h).pt = z.A
noncomputable abbrev JBSkyColimitCoconesPreOf (z : JBSkyColimitCoconesOf) : Prop :=
  (skyscraperPresheafCocone z.p z.A z.r).pt = terminal (Type 0)
noncomputable abbrev JBSkyColimitCoconesPostOf (z : JBSkyColimitCoconesOf) : Prop :=
  (skyscraperPresheafCoconeIsColimitOfNotSpecializes z.p z.A z.k).desc (skyscraperPresheafCocone z.p z.A z.r) = 𝟙 _

end
section
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
structure JBSectionsOverEmptyOf where
  X : TopCat.{0}
  F : TopCat.Sheaf (Type 0) X
  U : Opens X
  h : U = ⊥
  v : (F.obj.obj (op ⊥) ⟶ F.obj.obj (op ⊥)) → ℝ
noncomputable abbrev JBSectionsOverEmptyPointOf (z : JBSectionsOverEmptyOf) : ℝ :=
  z.v ((TopCat.Sheaf.isTerminalOfEmpty z.F).from (z.F.obj.obj (op ⊥)))
noncomputable abbrev JBSectionsOverEmptyBaseOf (z : JBSectionsOverEmptyOf) : ℝ :=
  z.v (𝟙 _)
noncomputable abbrev JBSectionsOverEmptyMapOf (z : JBSectionsOverEmptyOf) : Prop :=
  (TopCat.Sheaf.isTerminalOfEqEmpty z.F z.h).from (z.F.obj.obj (op z.U)) = 𝟙 _
noncomputable abbrev JBSectionsOverEmptyPreOf (z : JBSectionsOverEmptyOf) : Prop :=
  (TopCat.Sheaf.isTerminalOfEqEmpty z.F z.h).from (z.F.obj.obj (op ⊥)) ≫ (TopCat.Sheaf.isTerminalOfEmpty z.F).from (z.F.obj.obj (op z.U)) = 𝟙 _
noncomputable abbrev JBSectionsOverEmptyPostOf (z : JBSectionsOverEmptyOf) : Prop :=
  (TopCat.Sheaf.isTerminalOfEmpty z.F).from (z.F.obj.obj (op z.U)) ≫ (TopCat.Sheaf.isTerminalOfEqEmpty z.F z.h).from (z.F.obj.obj (op ⊥)) = 𝟙 _

end
section
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
structure JBPairwiseConeUnitOf where
  X : TopCat.{0}
  F : TopCat.Presheaf (Type 0) X
  I : Type
  U : I → Opens X
  c : Cone ((Pairwise.diagram U).op ⋙ F)
  v : (c ⟶ c) → ℝ
noncomputable abbrev JBPairwiseConeUnitPointOf (z : JBPairwiseConeUnitOf) : ℝ :=
  z.v (((TopCat.Presheaf.SheafConditionPairwiseIntersections.coneEquivUnitIso z.F z.U).app z.c).hom ≫ ((TopCat.Presheaf.SheafConditionPairwiseIntersections.coneEquivUnitIso z.F z.U).app z.c).inv)
noncomputable abbrev JBPairwiseConeUnitBaseOf (z : JBPairwiseConeUnitOf) : ℝ :=
  z.v (𝟙 _)
noncomputable abbrev JBPairwiseConeUnitMapOf (z : JBPairwiseConeUnitOf) : Prop :=
  ((TopCat.Presheaf.SheafConditionPairwiseIntersections.coneEquivUnitIso z.F z.U).app z.c).hom ≫ ((TopCat.Presheaf.SheafConditionPairwiseIntersections.coneEquivUnitIso z.F z.U).app z.c).inv = 𝟙 _
noncomputable abbrev JBPairwiseConeUnitInvOf (z : JBPairwiseConeUnitOf) : Prop :=
  ((TopCat.Presheaf.SheafConditionPairwiseIntersections.coneEquivUnitIso z.F z.U).app z.c).inv ≫ ((TopCat.Presheaf.SheafConditionPairwiseIntersections.coneEquivUnitIso z.F z.U).app z.c).hom = 𝟙 _
noncomputable abbrev JBPairwiseConeUnitTipOf (z : JBPairwiseConeUnitOf) : Prop :=
  ((TopCat.Presheaf.SheafConditionPairwiseIntersections.coneEquivUnitIso z.F z.U).app z.c).hom.hom = 𝟙 _

end
section
open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace Alexandrov
open TopCat.Presheaf.SheafCondition
structure JBAlexandrovComparisonOf where
  X : TopCat.{0}
  [r : Preorder X]
  [h : _root_.Topology.IsUpperSet X]
  F : X ⥤ Type
  I : Type
  U : I → Opens X
  j : (OpensLeCover (X := X) U)ᵒᵖ
  v : ((principalsKanExtension F).obj (op (iSup U)) ⟶ (principalsKanExtension F).obj (op (iSup U))) → ℝ
noncomputable abbrev JBAlexandrovComparisonPointOf (z : JBAlexandrovComparisonOf) : ℝ :=
  let _ := z.r
  let _ := z.h
  z.v ((Alexandrov.isLimit z.F z.I z.U).lift ((principalsKanExtension z.F).mapCone (opensLeCoverCocone (X := z.X) z.U).op))
noncomputable abbrev JBAlexandrovComparisonBaseOf (z : JBAlexandrovComparisonOf) : ℝ :=
  let _ := z.r
  let _ := z.h
  z.v (𝟙 _)
noncomputable abbrev JBAlexandrovComparisonMapOf (z : JBAlexandrovComparisonOf) : Prop :=
  let _ := z.r
  let _ := z.h
  (Alexandrov.isLimit z.F z.I z.U).lift ((principalsKanExtension z.F).mapCone (opensLeCoverCocone (X := z.X) z.U).op) = 𝟙 _
noncomputable abbrev JBAlexandrovComparisonLegOf (z : JBAlexandrovComparisonOf) : Prop :=
  let _ := z.r
  let _ := z.h
  (Alexandrov.isLimit z.F z.I z.U).lift ((principalsKanExtension z.F).mapCone (opensLeCoverCocone (X := z.X) z.U).op) ≫ ((principalsKanExtension z.F).mapCone (opensLeCoverCocone (X := z.X) z.U).op).π.app z.j = ((principalsKanExtension z.F).mapCone (opensLeCoverCocone (X := z.X) z.U).op).π.app z.j
noncomputable abbrev JBAlexandrovComparisonInvOf (z : JBAlexandrovComparisonOf) : Prop :=
  let _ := z.r
  let _ := z.h
  ∀ f g : ((principalsKanExtension z.F).mapCone (opensLeCoverCocone (X := z.X) z.U).op).pt ⟶ ((principalsKanExtension z.F).mapCone (opensLeCoverCocone (X := z.X) z.U).op).pt, (∀ j, f ≫ ((principalsKanExtension z.F).mapCone (opensLeCoverCocone (X := z.X) z.U).op).π.app j = g ≫ ((principalsKanExtension z.F).mapCone (opensLeCoverCocone (X := z.X) z.U).op).π.app j) → f = g

end
section
open CategoryTheory CategoryTheory.Limits
structure JBGluedPullbackUnitOf where
  D : AlgebraicGeometry.LocallyRingedSpace.GlueData.{0}
  i : D.J
  j : D.J
  v : ((D.toGlueData.vPullbackCone i j).pt ⟶ (D.toGlueData.vPullbackCone i j).pt) → ℝ
noncomputable abbrev JBGluedPullbackUnitPointOf (z : JBGluedPullbackUnitOf) : ℝ :=
  z.v ((z.D.vPullbackConeIsLimit z.i z.j).lift (z.D.toGlueData.vPullbackCone z.i z.j))
noncomputable abbrev JBGluedPullbackUnitBaseOf (z : JBGluedPullbackUnitOf) : ℝ :=
  z.v (𝟙 _)
noncomputable abbrev JBGluedPullbackUnitLocalOf (z : JBGluedPullbackUnitOf) : Prop :=
  (z.D.vPullbackConeIsLimit z.i z.j).lift (z.D.toGlueData.vPullbackCone z.i z.j) = 𝟙 _
noncomputable abbrev JBGluedPullbackUnitSheafOf (z : JBGluedPullbackUnitOf) : Prop :=
  (z.D.toSheafedSpaceGlueData.vPullbackConeIsLimit z.i z.j).lift (z.D.toSheafedSpaceGlueData.toGlueData.vPullbackCone z.i z.j) = 𝟙 _
noncomputable abbrev JBGluedPullbackUnitPreOf (z : JBGluedPullbackUnitOf) : Prop :=
  (z.D.toSheafedSpaceGlueData.toPresheafedSpaceGlueData.vPullbackConeIsLimit z.i z.j).lift (z.D.toSheafedSpaceGlueData.toPresheafedSpaceGlueData.toGlueData.vPullbackCone z.i z.j) = 𝟙 _

end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
structure JBOpenImmersionConeUnitOf where
  X : LocallyRingedSpace.{0}
  Y : LocallyRingedSpace.{0}
  Z : LocallyRingedSpace.{0}
  f : X ⟶ Z
  g : Y ⟶ Z
  [h : LocallyRingedSpace.IsOpenImmersion f]
  v : ((LocallyRingedSpace.IsOpenImmersion.pullbackConeOfLeft f g).pt ⟶ (LocallyRingedSpace.IsOpenImmersion.pullbackConeOfLeft f g).pt) → ℝ
noncomputable abbrev JBOpenImmersionConeUnitPointOf (z : JBOpenImmersionConeUnitOf) : ℝ :=
  let _ := z.h
  z.v ((LocallyRingedSpace.IsOpenImmersion.pullbackConeOfLeftIsLimit z.f z.g).lift (LocallyRingedSpace.IsOpenImmersion.pullbackConeOfLeft z.f z.g))
noncomputable abbrev JBOpenImmersionConeUnitBaseOf (z : JBOpenImmersionConeUnitOf) : ℝ :=
  let _ := z.h
  z.v (𝟙 _)
noncomputable abbrev JBOpenImmersionConeUnitMapOf (z : JBOpenImmersionConeUnitOf) : Prop :=
  let _ := z.h
  (LocallyRingedSpace.IsOpenImmersion.pullbackConeOfLeftIsLimit z.f z.g).lift (LocallyRingedSpace.IsOpenImmersion.pullbackConeOfLeft z.f z.g) = 𝟙 _
noncomputable abbrev JBOpenImmersionConeUnitLegOf (z : JBOpenImmersionConeUnitOf) : Prop :=
  let _ := z.h
  (LocallyRingedSpace.IsOpenImmersion.pullbackConeOfLeftIsLimit z.f z.g).lift (LocallyRingedSpace.IsOpenImmersion.pullbackConeOfLeft z.f z.g) ≫ (LocallyRingedSpace.IsOpenImmersion.pullbackConeOfLeft z.f z.g).fst = (LocallyRingedSpace.IsOpenImmersion.pullbackConeOfLeft z.f z.g).fst
noncomputable abbrev JBOpenImmersionConeUnitPreOf (z : JBOpenImmersionConeUnitOf) : Prop :=
  let _ := z.h
  (PresheafedSpace.IsOpenImmersion.pullbackConeOfLeftIsLimit z.f.1 z.g.1).lift (PresheafedSpace.IsOpenImmersion.pullbackConeOfLeft z.f.1 z.g.1) = 𝟙 _

end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
structure JBLocalCoforkUnitOf where
  X : LocallyRingedSpace.{0}
  Y : LocallyRingedSpace.{0}
  f : X ⟶ Y
  g : X ⟶ Y
  v : ((LocallyRingedSpace.coequalizerCofork f g).pt ⟶ (LocallyRingedSpace.coequalizerCofork f g).pt) → ℝ
noncomputable abbrev JBLocalCoforkUnitPointOf (z : JBLocalCoforkUnitOf) : ℝ :=
  z.v ((LocallyRingedSpace.coequalizerCoforkIsColimit z.f z.g).desc (LocallyRingedSpace.coequalizerCofork z.f z.g))
noncomputable abbrev JBLocalCoforkUnitBaseOf (z : JBLocalCoforkUnitOf) : ℝ :=
  z.v (𝟙 _)
noncomputable abbrev JBLocalCoforkUnitMapOf (z : JBLocalCoforkUnitOf) : Prop :=
  (LocallyRingedSpace.coequalizerCoforkIsColimit z.f z.g).desc (LocallyRingedSpace.coequalizerCofork z.f z.g) = 𝟙 _
noncomputable abbrev JBLocalCoforkUnitLegOf (z : JBLocalCoforkUnitOf) : Prop :=
  (LocallyRingedSpace.coequalizerCofork z.f z.g).π ≫ (LocallyRingedSpace.coequalizerCoforkIsColimit z.f z.g).desc (LocallyRingedSpace.coequalizerCofork z.f z.g) = (LocallyRingedSpace.coequalizerCofork z.f z.g).π
noncomputable abbrev JBLocalCoforkUnitUniquenessOf (z : JBLocalCoforkUnitOf) : Prop :=
  ∀ f g : (LocallyRingedSpace.coequalizerCofork z.f z.g).pt ⟶ (LocallyRingedSpace.coequalizerCofork z.f z.g).pt, (∀ j, (LocallyRingedSpace.coequalizerCofork z.f z.g).ι.app j ≫ f = (LocallyRingedSpace.coequalizerCofork z.f z.g).ι.app j ≫ g) → f = g

end
section
structure JBHullFixedChoiceOf (E : Type) [TopologicalSpace E] where
  [c : CompleteLattice E]
  T : Set E
  gen : PrimitiveSpectrum.OrderGenerates T
  S : Set T
  fixed : PrimitiveSpectrum.hull T (PrimitiveSpectrum.kernel S) ⊆ S
variable {E : Type} [TopologicalSpace E]
noncomputable abbrev JBHullFixedChoicePointOf (z : JBHullFixedChoiceOf E) : E :=
  let _ := z.c
  (OrderDual.ofDual ((PrimitiveSpectrum.gi z.gen).choice z.S z.fixed))
noncomputable abbrev JBHullFixedChoiceBaseOf (z : JBHullFixedChoiceOf E) : E :=
  let _ := z.c
  PrimitiveSpectrum.kernel z.S
noncomputable abbrev JBHullFixedChoiceDualOf (z : JBHullFixedChoiceOf E) : Prop :=
  let _ := z.c
  (PrimitiveSpectrum.gi z.gen).choice z.S z.fixed = OrderDual.toDual (PrimitiveSpectrum.kernel z.S)
noncomputable abbrev JBHullFixedChoiceRecoverOf (z : JBHullFixedChoiceOf E) : Prop :=
  let _ := z.c
  PrimitiveSpectrum.hull z.T (OrderDual.ofDual ((PrimitiveSpectrum.gi z.gen).choice z.S z.fixed)) = z.S
noncomputable abbrev JBHullFixedChoiceKernelOf (z : JBHullFixedChoiceOf E) : Prop :=
  let _ := z.c
  PrimitiveSpectrum.kernel (PrimitiveSpectrum.hull z.T (OrderDual.ofDual ((PrimitiveSpectrum.gi z.gen).choice z.S z.fixed))) = (OrderDual.ofDual ((PrimitiveSpectrum.gi z.gen).choice z.S z.fixed))

end
section GaloisQuotientArrowValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFGaQuArVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  [g : GaloisCategory C]
  X : C
  [h : PreGaloisCategory.IsGalois X]
  Y : C
abbrev JFGaQuArVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFGaQuArVlQData C
open Classical in
noncomputable abbrev JFGaQuArVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFGaQuArVlQInputOf C) : Prop := letI := S.g; letI := S.h; let i := PreGaloisCategory.isTerminalQuotientOfIsGalois S.X; ∀ f, f = i.from S.Y
end GaloisQuotientArrowValues
section PathQuotientCounitValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPaQuCoVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
abbrev JFPaQuCoVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFPaQuCoVlQData C
open Classical in
noncomputable abbrev JFPaQuCoVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPaQuCoVlQInputOf C) : Prop := let i := (quotientPathsEquiv C).counitIso.app S.X; i.hom ≫ i.inv = 𝟙 _
end PathQuotientCounitValues
section FiberProjectionArrowValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFFiPrArVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  p : C ⥤ D
  [h : HasFibers.{0,0,0,0,0,0} p]
  X : D
  Y : D
  a : HasFibers.Fib p X
  b : HasFibers.Fib p Y
  φ : (HasFibers.ι X).obj a ⟶ (HasFibers.ι Y).obj b
abbrev JFFiPrArVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFFiPrArVlQData C
open Classical in
noncomputable abbrev JFFiPrArVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFiPrArVlQInputOf C) : Prop := letI := S.d; letI := S.h; HasFibers.projMap (a := S.a) (b := S.b) S.φ = eqToHom (HasFibers.proj_eq S.a).symm ≫ S.p.map S.φ ≫ eqToHom (HasFibers.proj_eq S.b)
end FiberProjectionArrowValues
section BundledEnrichedObjectTypes
open CategoryTheory CategoryTheory.Limits Opposite
structure JFBuEnObTyQData (C : Type) [Leanify.Types.SmallCategory C] where
  [m : MonoidalCategory C]
  A : Type
  [h : EnrichedCategory C A]
abbrev JFBuEnObTyQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFBuEnObTyQData C
open Classical in
noncomputable abbrev JFBuEnObTyQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFBuEnObTyQInputOf C) : Prop := letI := S.m; letI := S.h; (EnrichedCat.of C S.A : Type) = S.A
end BundledEnrichedObjectTypes
section TypeEnrichedYonedaRepresentations
open CategoryTheory CategoryTheory.Limits Opposite
structure JFTyEnYoReQInputOf where
  A : Type
  B : Type
  [a : EnrichedCategory (Type 0) A]
  [b : EnrichedCategory (Type 0) B]
  F : EnrichedFunctor (Type 0) A B
  G : EnrichedFunctor (Type 0) A B
open Classical in
noncomputable abbrev JFTyEnYoReQLawOf (S : JFTyEnYoReQInputOf) : Prop := letI := S.a; letI := S.b; let i := enrichedNatTransYonedaTypeIsoYonedaNatTrans S.F S.G; i.hom ≫ i.inv = 𝟙 _
end TypeEnrichedYonedaRepresentations
section EnrichmentTransportCounitValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFEnTrCoVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  E : Type
  [e : Leanify.Types.SmallCategory E]
  [m : MonoidalCategory D]
  [n : MonoidalCategory E]
  F : D ⥤ E
  [l : F.LaxMonoidal]
  X : C
abbrev JFEnTrCoVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFEnTrCoVlQData C
open Classical in
noncomputable abbrev JFEnTrCoVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFEnTrCoVlQInputOf C) : Prop := letI := S.d; letI := S.e; letI := S.m; letI := S.n; letI := S.l; let i := (TransportEnrichment.ofOrdinaryEnrichedCategoryEquiv C S.F).counitIso.app S.X; i.hom ≫ i.inv = 𝟙 _
end EnrichmentTransportCounitValues
section CommaMapEquivalenceUnits
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCoMaEqUnQData (C : Type) [Leanify.Types.SmallCategory C] where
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
  L : C ⥤ E
  R : D ⥤ E
  A : H ⥤ J
  B : I ⥤ J
  U : C ⥤ H
  V : D ⥤ I
  F : E ⥤ J
  α : U ⋙ A ⟶ L ⋙ F
  β : R ⋙ F ⟶ V ⋙ B
  [b : IsIso β]
  X : Comma A B
abbrev JFCoMaEqUnQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCoMaEqUnQData C
open Classical in
noncomputable abbrev JFCoMaEqUnQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCoMaEqUnQInputOf C) : Prop := letI := S.d; letI := S.e; letI := S.h; letI := S.i; letI := S.j; letI := S.b; let i := (StructuredArrow.commaMapEquivalence S.α S.β S.X).unitIso; i.hom ≫ i.inv = 𝟙 _
end CommaMapEquivalenceUnits
section ParametrizedAdjunctionLiftingValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPaAdLiVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  E : Type
  [e : Leanify.Types.SmallCategory E]
  F : C ⥤ D ⥤ E
  G : Cᵒᵖ ⥤ E ⥤ D
  a : ParametrizedAdjunction F G
  X : C
  Y : C
  f : X ⟶ Y
  U : D
  V : D
  g : U ⟶ V
  A : E
  B : E
  h : A ⟶ B
  P : F.PushoutObjObj f g
  Q : G.PullbackObjObj f h
  α : Arrow.mk P.ι ⟶ Arrow.mk h
abbrev JFPaAdLiVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFPaAdLiVlQData C
open Classical in
noncomputable abbrev JFPaAdLiVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPaAdLiVlQInputOf C) : Prop := letI := S.d; letI := S.e; let e := ParametrizedAdjunction.liftStructEquiv S.a S.P S.Q S.α; ∀ x, e.symm (e x) = x
end ParametrizedAdjunctionLiftingValues
section HorizontalArrowPastingValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFHorizontalArPaVlQData (C : Type) [Leanify.Types.SmallCategory C] where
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
  A : C ⥤ D
  B : D ⥤ E
  U : H ⥤ I
  V : I ⥤ J
  L : C ⥤ H
  M : D ⥤ I
  R : E ⥤ J
  X : H
  w : TwoSquare A L M U
  v : TwoSquare B M R V
abbrev JFHorizontalArPaVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFHorizontalArPaVlQData C
open Classical in
noncomputable abbrev JFHorizontalArPaVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFHorizontalArPaVlQInputOf C) : Prop := letI := S.d; letI := S.e; letI := S.h; letI := S.i; letI := S.j; let i := TwoSquare.GuitartExact.costructuredArrowRightwardsComp S.w S.v S.X; i.hom ≫ i.inv = 𝟙 _
end HorizontalArrowPastingValues
section VerticalArrowPastingValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFVerticalArPaVlQData (C : Type) [Leanify.Types.SmallCategory C] where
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
  A : C ⥤ D
  B : D ⥤ E
  U : H ⥤ I
  V : I ⥤ J
  L : C ⥤ H
  M : D ⥤ I
  R : E ⥤ J
  X : H
  w : TwoSquare L A U M
  v : TwoSquare M B V R
abbrev JFVerticalArPaVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFVerticalArPaVlQData C
open Classical in
noncomputable abbrev JFVerticalArPaVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFVerticalArPaVlQInputOf C) : Prop := letI := S.d; letI := S.e; letI := S.h; letI := S.i; letI := S.j; let i := TwoSquare.structuredArrowDownwardsComp S.w S.v S.X; i.hom ≫ i.inv = 𝟙 _
end VerticalArrowPastingValues
section GluingTransitionExtensions
open CategoryTheory CategoryTheory.Limits Opposite
structure JFGlTrExzQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : GlueData' C
  i : D.J
  j : D.J
  k : D.J
abbrev JFGlTrExzQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFGlTrExzQData C
open Classical in
noncomputable abbrev JFGlTrExzQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFGlTrExzQInputOf C) : Prop := (GlueData.ofGlueData' S.D).t' S.i S.j S.k = GlueData'.t'' S.D S.i S.j S.k
end GluingTransitionExtensions
section ReflectedGluingOverlapValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFReGlOvVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  T : GlueData C
  F : C ⥤ D
  [h : HasMulticoequalizer T.diagram]
  [p : PreservesColimit T.diagram.multispan F]
  [q : ∀ i j k, PreservesLimit (cospan (T.f i j) (T.f i k)) F]
  i : T.J
  j : T.J
  [r : ReflectsLimit (cospan (T.ι i) (T.ι j)) F]
  hc : letI := GlueData.hasColimit_mapGlueData_diagram T F; IsLimit ((T.mapGlueData F).vPullbackCone i j)
abbrev JFReGlOvVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFReGlOvVlQData C
open Classical in
noncomputable abbrev JFReGlOvVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFReGlOvVlQInputOf C) : Prop := letI := S.d; letI := S.h; letI := S.p; letI := S.q; letI := S.r; let t := GlueData.vPullbackConeIsLimitOfMap S.T S.F S.i S.j S.hc; t.lift (S.T.vPullbackCone S.i S.j) = 𝟙 _
end ReflectedGluingOverlapValues
section PreservedCounitForkValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPrCoFoVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  F : C ⥤ D
  G : D ⥤ C
  a : F ⊣ G
  X : a.toComonad.Coalgebra
  [h : HasEqualizer (G.map X.a) (a.unit.app (G.obj X.A))]
  [p : PreservesLimit (parallelPair (G.map X.a) (a.unit.app (G.obj X.A))) F]
abbrev JFPrCoFoVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFPrCoFoVlQData C
open Classical in
noncomputable abbrev JFPrCoFoVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPrCoFoVlQInputOf C) : Prop := letI := S.d; letI := S.h; letI := S.p; let t := Comonad.ComonadicityInternal.counitLimitOfPreservesEqualizer (adj := S.a) S.X; t.lift (Comonad.ComonadicityInternal.counitFork (adj := S.a) S.X) = 𝟙 _
end PreservedCounitForkValues
section DirectedPosetCoverDescents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFDiPoCoDeQInputOf where
  κ : Cardinal.{0}
  [r : Fact κ.IsRegular]
  J : CardinalDirectedPoset κ
  P : Set J.obj → Prop
  [d : IsDirectedOrder (Subtype P)]
  [n : Nonempty (Subtype P)]
  [i : ∀ S : Subtype P, IsCardinalFiltered S.val κ]
  h : ∀ a : J.obj, ∃ U : Set J.obj, P U ∧ a ∈ U
open Classical in
noncomputable abbrev JFDiPoCoDeQLawOf (S : JFDiPoCoDeQInputOf) : Prop := letI := S.r; letI := S.d; letI := S.n; letI := S.i; let t := CardinalDirectedPoset.isColimitCoconeOfPredicateSet (J := S.J) S.P S.h; t.desc (CardinalDirectedPoset.coconeOfPredicateSet (J := S.J) S.P) = 𝟙 _
end DirectedPosetCoverDescents
section AdjoinedInitialDefaultValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFAdInitialDeVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : WithInitial C
abbrev JFAdInitialDeVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFAdInitialDeVlQData C
open Classical in
noncomputable abbrev JFAdInitialDeVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFAdInitialDeVlQInputOf C) : Prop := ∀ f g : (@instInhabitedWithInitial.default C) ⟶ S.X, f = g
end AdjoinedInitialDefaultValues
section AdjoinedTerminalDefaultValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFAdTerminalDeVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : WithTerminal C
abbrev JFAdTerminalDeVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFAdTerminalDeVlQData C
open Classical in
noncomputable abbrev JFAdTerminalDeVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFAdTerminalDeVlQInputOf C) : Prop := ∀ f g : S.X ⟶ (@instInhabitedWithTerminal.default C), f = g
end AdjoinedTerminalDefaultValues
section TypeArrowRangeFactorizations
open CategoryTheory CategoryTheory.Limits Opposite
structure JFTyArRaFcQInputOf where
  f : Arrow (Type 0)
open Classical in
noncomputable abbrev JFTyArRaFcQLawOf (S : JFTyArRaFcQInputOf) : Prop := let t := functorialSurjectiveInjectiveFactorizationData.{0}; t.i.app S.f ≫ t.p.app S.f = S.f.hom
end TypeArrowRangeFactorizations
section ConcreteArrowRangeFactorizations
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCoArRaFcQData (C : Type) [Leanify.Types.SmallCategory C] where
  FC : C → C → Type
  CC : C → Type
  [h : ∀ X Y, FunLike (FC X Y) (CC X) (CC Y)]
  [c : ConcreteCategory C FC]
  [a : HasStrongEpiMonoFactorisations C]
  [b : (forget C).PreservesMonomorphisms]
  [p : (forget C).PreservesEpimorphisms]
  f : Arrow C
abbrev JFCoArRaFcQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCoArRaFcQData C
open Classical in
noncomputable abbrev JFCoArRaFcQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCoArRaFcQInputOf C) : Prop := letI := S.h; letI := S.c; letI := S.a; letI := S.b; letI := S.p; let t := ConcreteCategory.functorialSurjectiveInjectiveFactorizationData C; t.i.app S.f ≫ t.p.app S.f = S.f.hom
end ConcreteArrowRangeFactorizations
section FreeReflexiveObjectEvaluations
open CategoryTheory CategoryTheory.Limits Opposite
structure JFFrReObEvQInputOf where
  V : Type
  [h : ReflQuiver.{0} V]
  A : Type
  f : V → A
  x : V
open Classical in
noncomputable abbrev JFFrReObEvQLawOf (S : JFFrReObEvQInputOf) : Prop := letI := S.h; Cat.FreeRefl.induction (motive := fun _ : Cat.FreeRefl S.V => S.A) S.f (Cat.FreeRefl.mk S.x) = S.f S.x
end FreeReflexiveObjectEvaluations
section ActionArrowPairEvaluations
open CategoryTheory CategoryTheory.Limits Opposite
structure JFAcArPaEvQInputOf where
  G : Type
  [h : Group G]
  X : Type
  [a : MulAction G X]
  U : ActionCategory G X
  V : ActionCategory G X
  f : U ⟶ V
open Classical in
noncomputable abbrev JFAcArPaEvQLawOf (S : JFAcArPaEvQInputOf) : Prop := letI := S.h; letI := S.a; ActionCategory.cases (P := fun ⦃_ _ : ActionCategory S.G S.X⦄ _ => S.G) (fun _ g => g) S.f = S.f.hom
end ActionArrowPairEvaluations
section SmallObjectMkOfSuccValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSmObmkOfSuccVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  J : Type
  [l : LinearOrder J]
  [b : OrderBot J]
  [s : SuccOrder J]
  [w : WellFoundedLT J]
  [h : HasIterationOfShape J C]
  Φ : SmallObject.SuccStruct C
  j : J
  hj : ¬IsMax j
  T : Φ.Iteration j
abbrev JFSmObmkOfSuccVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSmObmkOfSuccVlQData C
open Classical in
noncomputable abbrev JFSmObmkOfSuccVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSmObmkOfSuccVlQInputOf C) : Prop := letI := S.l; letI := S.b; letI := S.s; letI := S.w; letI := S.h; let t := SmallObject.SuccStruct.Iteration.mkOfSucc S.hj S.T; t.F.obj ⟨⊥, bot_le⟩ = S.Φ.X₀
end SmallObjectMkOfSuccValues
section SmallObjectMkOfLimitValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSmObmkOfLimitVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  J : Type
  [l : LinearOrder J]
  [b : OrderBot J]
  [s : SuccOrder J]
  [w : WellFoundedLT J]
  [h : HasIterationOfShape J C]
  Φ : SmallObject.SuccStruct C
  j : J
  hj : Order.IsSuccLimit j
  T : ∀ i : J, i < j → Φ.Iteration i
abbrev JFSmObmkOfLimitVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSmObmkOfLimitVlQData C
open Classical in
noncomputable abbrev JFSmObmkOfLimitVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSmObmkOfLimitVlQInputOf C) : Prop := letI := S.l; letI := S.b; letI := S.s; letI := S.w; letI := S.h; let t := SmallObject.SuccStruct.Iteration.mkOfLimit (Φ := S.Φ) S.hj S.T; t.F.obj ⟨⊥, bot_le⟩ = S.Φ.X₀
end SmallObjectMkOfLimitValues
section SmallObjectIsColimitValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSmObisColimitVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  J : Type
  [l : LinearOrder J]
  [b : OrderBot J]
  [s : SuccOrder J]
  [w : WellFoundedLT J]
  [h : HasIterationOfShape J C]
  Φ : SmallObject.SuccStruct C
  j : J
  T : Φ.Iteration j
  i : J
  hi : Order.IsSuccLimit i
  hij : i ≤ j
abbrev JFSmObisColimitVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSmObisColimitVlQData C
open Classical in
noncomputable abbrev JFSmObisColimitVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSmObisColimitVlQInputOf C) : Prop := letI := S.l; letI := S.b; letI := S.s; letI := S.w; letI := S.h; let t := SmallObject.SuccStruct.Iteration.isColimit S.T S.i S.hi S.hij; t.desc (SmallObject.coconeOfLE S.T.F S.hij) = 𝟙 _
end SmallObjectIsColimitValues
section SmallCellAttachmentSquares
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSmCeAtSqQData (C : Type) [Leanify.Types.SmallCategory C] where
  I : Type
  A : I → C
  B : I → C
  f : ∀ i, A i ⟶ B i
  X : C
  Y : C
  p : X ⟶ Y
  [h : HasColimitsOfShape (Discrete (SmallObject.FunctorObjIndex f p)) C]
  [q : HasPushout (SmallObject.functorObjTop f p) (SmallObject.functorObjLeft f p)]
abbrev JFSmCeAtSqQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSmCeAtSqQData C
open Classical in
noncomputable abbrev JFSmCeAtSqQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSmCeAtSqQInputOf C) : Prop := letI := S.h; letI := S.q; let t := SmallObject.attachCellsιFunctorObjOfSmall.{0} S.f S.p; t.g₁ ≫ SmallObject.ιFunctorObj S.f S.p = t.m ≫ t.g₂
end SmallCellAttachmentSquares
section ChosenSuccessorSectionValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFChSuSeVlQInputOf where
  J : Type
  [l : LinearOrder J]
  [s : SuccOrder J]
  F : Jᵒᵖ ⥤ Type 0
  h : ∀ (j : J) (_ : ¬IsMax j), Function.Surjective (F.map (homOfLE (Order.le_succ j)).op)
  q : ∀ (j : J) (_ : Order.IsSuccLimit j) (x : ((OrderHom.Subtype.val (· ∈ Set.Iio j)).monotone.functor.op ⋙ F).sections), ∃ (y : F.obj (op j)), ∀ (i : J) (hi : i < j), F.map (homOfLE hi.le).op y = x.val (op ⟨i, hi⟩)
  j : J
  hj : ¬IsMax j
  x : F.obj (op j)
open Classical in
noncomputable abbrev JFChSuSeVlQLawOf (S : JFChSuSeVlQInputOf) : Prop := letI := S.l; letI := S.s; let d := Functor.WellOrderInductionData.ofExists (F := S.F) S.h S.q; S.F.map (homOfLE (Order.le_succ S.j)).op (d.succ S.j S.hj S.x) = S.x
end ChosenSuccessorSectionValues
section TransfiniteSuccessorSquareValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFTrSuSqVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  J : Type
  [l : LinearOrder J]
  [b : OrderBot J]
  [s : SuccOrder J]
  F : J ⥤ C
  [w : F.IsWellOrderContinuous]
  c : Cocone F
  X : C
  Y : C
  p : X ⟶ Y
  f : F.obj ⊥ ⟶ X
  g : c.pt ⟶ Y
  h : ∀ (j : J) (_ : ¬IsMax j), HasLiftingPropertyFixedBot (F.map (homOfLE (Order.le_succ j))) p (c.ι.app _ ≫ g)
  j : J
  hj : ¬IsMax j
  x : (HasLiftingProperty.transfiniteComposition.sqFunctor c p f g).obj (op j)
abbrev JFTrSuSqVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFTrSuSqVlQData C
open Classical in
noncomputable abbrev JFTrSuSqVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFTrSuSqVlQInputOf C) : Prop := letI := S.l; letI := S.b; letI := S.s; letI := S.w; let d := HasLiftingProperty.transfiniteComposition.wellOrderInductionData S.c (p := S.p) S.f S.g S.h; (HasLiftingProperty.transfiniteComposition.sqFunctor S.c S.p S.f S.g).map (homOfLE (Order.le_succ S.j)).op (d.succ S.j S.hj S.x) = S.x
end TransfiniteSuccessorSquareValues
section TotalPresentationReassemblies
open CategoryTheory CategoryTheory.Limits Opposite
open Classical in
noncomputable abbrev JFToPrReAsQReassembledOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCRnTotalOf C) : JFCRnTotalOf C := ⟨S.1, ColimitPresentation.Total.mk (D := S.1.D) (I := fun j => S.1.I j) S.1.P S.2.1 S.2.2⟩
end TotalPresentationReassemblies
section TotalPresentationCompositionValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFToPrCoVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : JFCRnDiagram C
  X : ColimitPresentation.Total (D := A.D) (I := fun j => A.I j) A.P
  Y : ColimitPresentation.Total (D := A.D) (I := fun j => A.I j) A.P
  Z : ColimitPresentation.Total (D := A.D) (I := fun j => A.I j) A.P
  f : ColimitPresentation.Total.Hom X Y
  g : ColimitPresentation.Total.Hom Y Z
abbrev JFToPrCoVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFToPrCoVlQData C
open Classical in
noncomputable abbrev JFToPrCoVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFToPrCoVlQInputOf C) : Prop := let h := ColimitPresentation.Total.Hom.comp S.f S.g; h.base = S.f.base ≫ S.g.base ∧ h.hom = S.f.hom ≫ S.g.hom
end TotalPresentationCompositionValues

section
open CategoryTheory
structure JBRelativeDifferentialOf where
  A : CommRingCat.{0}
  B : CommRingCat.{0}
  f : A ⟶ B
  M : ModuleCat.{0} B
  d : B → M
  add : ∀ x y, d (x + y) = d x + d y
  mul : ∀ x y, d (x * y) = x • d y + y • d x
  zero : ∀ a : A, d (f a) = 0
  b : B
  c : B
  a : A
  v : M → ℝ
noncomputable abbrev JBRelativeDifferentialPointOf (z : JBRelativeDifferentialOf) : ℝ :=
  z.v ((ModuleCat.Derivation.mk (f := z.f) (M := z.M) z.d z.add z.mul z.zero).d (z.b * z.c))
noncomputable abbrev JBRelativeDifferentialBaseOf (z : JBRelativeDifferentialOf) : ℝ :=
  z.v (z.b • z.d z.c + z.c • z.d z.b)
noncomputable abbrev JBRelativeDifferentialAddOf (z : JBRelativeDifferentialOf) : Prop :=
  (ModuleCat.Derivation.mk (f := z.f) (M := z.M) z.d z.add z.mul z.zero).d (z.b + z.c) = z.d z.b + z.d z.c
noncomputable abbrev JBRelativeDifferentialSourceOf (z : JBRelativeDifferentialOf) : Prop :=
  (ModuleCat.Derivation.mk (f := z.f) (M := z.M) z.d z.add z.mul z.zero).d (z.f z.a) = 0
noncomputable abbrev JBRelativeDifferentialUnitOf (z : JBRelativeDifferentialOf) : Prop :=
  (ModuleCat.Derivation.mk (f := z.f) (M := z.M) z.d z.add z.mul z.zero).d 1 = 0

end
section
open CategoryTheory
structure JBSectionDifferentialOf where
  C : Type
  [c : Category.{0} C]
  R : Cᵒᵖ ⥤ CommRingCat.{0}
  S : Cᵒᵖ ⥤ CommRingCat.{0}
  φ : S ⟶ R
  M : PresheafOfModulesOfCommRing.{0} R
  d : ∀ X, (M.obj X).Derivation (φ.app X)
  compat : ∀ ⦃X Y : Cᵒᵖ⦄ (f : X ⟶ Y) (x : R.obj X), (d Y).d (R.map f x) = M.map f ((d X).d x)
  X : Cᵒᵖ
  Y : Cᵒᵖ
  f : X ⟶ Y
  b : R.obj X
  e : R.obj X
  a : S.obj X
  v : M.obj Y → ℝ
noncomputable abbrev JBSectionDifferentialPointOf (z : JBSectionDifferentialOf) : ℝ :=
  let _ := z.c
  z.v ((PresheafOfModulesOfCommRing.Derivation'.mk (M := z.M) (φ' := z.φ) z.d z.compat).d (z.R.map z.f z.b))
noncomputable abbrev JBSectionDifferentialBaseOf (z : JBSectionDifferentialOf) : ℝ :=
  let _ := z.c
  z.v (z.M.map z.f ((z.d z.X).d z.b))
noncomputable abbrev JBSectionDifferentialRecoverOf (z : JBSectionDifferentialOf) : Prop :=
  let _ := z.c
  (PresheafOfModulesOfCommRing.Derivation'.mk (M := z.M) (φ' := z.φ) z.d z.compat).app z.X = z.d z.X
noncomputable abbrev JBSectionDifferentialSourceOf (z : JBSectionDifferentialOf) : Prop :=
  let _ := z.c
  (PresheafOfModulesOfCommRing.Derivation'.mk (M := z.M) (φ' := z.φ) z.d z.compat).d (z.φ.app z.X z.a) = 0
noncomputable abbrev JBSectionDifferentialProductOf (z : JBSectionDifferentialOf) : Prop :=
  let _ := z.c
  (PresheafOfModulesOfCommRing.Derivation'.mk (M := z.M) (φ' := z.φ) z.d z.compat).d (z.b * z.e) = z.b • (PresheafOfModulesOfCommRing.Derivation'.mk (M := z.M) (φ' := z.φ) z.d z.compat).d z.e + z.e • (PresheafOfModulesOfCommRing.Derivation'.mk (M := z.M) (φ' := z.φ) z.d z.compat).d z.b

end
section
open CategoryTheory
structure JBDifferentialDescentOf where
  C : Type
  [c : Category.{0} C]
  R : Cᵒᵖ ⥤ CommRingCat.{0}
  S : Cᵒᵖ ⥤ CommRingCat.{0}
  φ : S ⟶ R
  M : PresheafOfModulesOfCommRing.{0} R
  d : M.Derivation' φ
  desc : ∀ {P : PresheafOfModulesOfCommRing.{0} R}, P.Derivation' φ → (M ⟶ P)
  fac : ∀ {P : PresheafOfModulesOfCommRing.{0} R} (e : P.Derivation' φ), d.postcomp (desc e) = e
  unique : ∀ {P : PresheafOfModulesOfCommRing.{0} R} (f g : M ⟶ P), d.postcomp f = d.postcomp g → f = g
  N : PresheafOfModulesOfCommRing.{0} R
  e : N.Derivation' φ
  f : M ⟶ N
  v : (M ⟶ N) → ℝ
noncomputable abbrev JBDifferentialDescentPointOf (z : JBDifferentialDescentOf) : ℝ :=
  let _ := z.c
  z.v ((PresheafOfModulesOfCommRing.Derivation'.Universal.mk (d := z.d) z.desc z.fac z.unique).desc (z.d.postcomp z.f))
noncomputable abbrev JBDifferentialDescentBaseOf (z : JBDifferentialDescentOf) : ℝ :=
  let _ := z.c
  z.v z.f
noncomputable abbrev JBDifferentialDescentRecoverOf (z : JBDifferentialDescentOf) : Prop :=
  let _ := z.c
  (PresheafOfModulesOfCommRing.Derivation'.Universal.mk (d := z.d) z.desc z.fac z.unique).desc (z.d.postcomp z.f) = z.f
noncomputable abbrev JBDifferentialDescentFactorOf (z : JBDifferentialDescentOf) : Prop :=
  let _ := z.c
  z.d.postcomp ((PresheafOfModulesOfCommRing.Derivation'.Universal.mk (d := z.d) z.desc z.fac z.unique).desc z.e) = z.e
noncomputable abbrev JBDifferentialDescentOnlyOf (z : JBDifferentialDescentOf) : Prop :=
  let _ := z.c
  z.d.postcomp z.f = z.e → z.f = (PresheafOfModulesOfCommRing.Derivation'.Universal.mk (d := z.d) z.desc z.fac z.unique).desc z.e

end
section
open CategoryTheory
structure JBSectionRestrictionOf where
  C : Type
  [c : Category.{0} C]
  R : Cᵒᵖ ⥤ CommRingCat.{0}
  F : ∀ X, ModuleCat.{0} (R.obj X)
  res : ∀ {X Y : Cᵒᵖ} (f : X ⟶ Y), F X ⟶ (ModuleCat.restrictScalars (R.map f).hom).obj (F Y)
  identity : ∀ X, res (𝟙 X) = (ModuleCat.restrictScalarsId' (R.map (𝟙 X)).hom (congrArg CommRingCat.Hom.hom (R.map_id X))).inv.app _
  comp : ∀ {X Y Z : Cᵒᵖ} (f : X ⟶ Y) (g : Y ⟶ Z), res (f ≫ g) = res f ≫ (ModuleCat.restrictScalars _).map (res g) ≫ (ModuleCat.restrictScalarsComp' (R.map f).hom (R.map g).hom (R.map (f ≫ g)).hom (congrArg CommRingCat.Hom.hom (R.map_comp f g))).inv.app _
  X : Cᵒᵖ
  Y : Cᵒᵖ
  Z : Cᵒᵖ
  f : X ⟶ Y
  g : Y ⟶ Z
  x : F X
  y : F X
  a : R.obj X
  v : F Z → ℝ
noncomputable abbrev JBSectionRestrictionPointOf (z : JBSectionRestrictionOf) : ℝ :=
  let _ := z.c
  z.v ((PresheafOfModulesOfCommRing.mk (R := z.R) z.F z.res z.identity z.comp).map (z.f ≫ z.g) z.x)
noncomputable abbrev JBSectionRestrictionBaseOf (z : JBSectionRestrictionOf) : ℝ :=
  let _ := z.c
  z.v (z.res z.g (z.res z.f z.x))
noncomputable abbrev JBSectionRestrictionRecoverOf (z : JBSectionRestrictionOf) : Prop :=
  let _ := z.c
  (PresheafOfModulesOfCommRing.mk (R := z.R) z.F z.res z.identity z.comp).map (z.f ≫ z.g) z.x = z.res z.g (z.res z.f z.x)
noncomputable abbrev JBSectionRestrictionAddOf (z : JBSectionRestrictionOf) : Prop :=
  let _ := z.c
  (PresheafOfModulesOfCommRing.mk (R := z.R) z.F z.res z.identity z.comp).map z.f (z.x + z.y) = z.res z.f z.x + z.res z.f z.y
noncomputable abbrev JBSectionRestrictionScalarOf (z : JBSectionRestrictionOf) : Prop :=
  let _ := z.c
  (PresheafOfModulesOfCommRing.mk (R := z.R) z.F z.res z.identity z.comp).map z.f (z.a • z.x) = z.R.map z.f z.a • (z.res z.f z.x : z.F z.Y)

end
section
open CategoryTheory CategoryTheory.Functor
structure JBScalarGluingOf where
  C : Type
  [c : Category.{0} C]
  J : GrothendieckTopology C
  R₀ : Cᵒᵖ ⥤ RingCat.{0}
  R : Sheaf J RingCat.{0}
  α : R₀ ⟶ R.obj
  M : PresheafOfModules.{0} R₀
  A : Sheaf J AddCommGrpCat.{0}
  φ : M.presheaf ⟶ A.obj
  [i : Presheaf.IsLocallyInjective J α]
  [j : Presheaf.IsLocallySurjective J α]
  [k : Presheaf.IsLocallyInjective J φ]
  [l : Presheaf.IsLocallySurjective J φ]
  X : Cᵒᵖ
  r : R.obj.obj X
  m : A.obj.obj X
  S : Sieve X.unop
  cover : S ∈ J X.unop
  u : Presieve.FamilyOfElements (R₀ ⋙ forget _) S.arrows
  w : Presieve.FamilyOfElements (M.presheaf ⋙ forget _) S.arrows
  hr : (u.map (whiskerRight α (forget _))).IsAmalgamation r
  hm : (w.map (whiskerRight φ (forget _))).IsAmalgamation m
  a : A.obj.obj X
  ha : ((u.smul w).map (whiskerRight φ (forget _))).IsAmalgamation a
  v : A.obj.obj X → ℝ
noncomputable abbrev JBScalarGluingPointOf (z : JBScalarGluingOf) : ℝ :=
  let _ := z.c
  let _ := z.i
  let _ := z.j
  let _ := z.k
  let _ := z.l
  z.v (PresheafOfModules.Sheafify.SMulCandidate.mk' (M₀ := z.M) (A := z.A) (R := z.R) z.α z.φ z.r z.m z.S z.cover z.u z.w z.hr z.hm z.a z.ha).x
noncomputable abbrev JBScalarGluingBaseOf (z : JBScalarGluingOf) : ℝ :=
  let _ := z.c
  let _ := z.i
  let _ := z.j
  let _ := z.k
  let _ := z.l
  z.v (PresheafOfModules.Sheafify.smulCandidate (M₀ := z.M) (A := z.A) (R := z.R) z.α z.φ z.r z.m).x
noncomputable abbrev JBScalarGluingRecoverOf (z : JBScalarGluingOf) : Prop :=
  let _ := z.c
  let _ := z.i
  let _ := z.j
  let _ := z.k
  let _ := z.l
  (PresheafOfModules.Sheafify.SMulCandidate.mk' (M₀ := z.M) (A := z.A) (R := z.R) z.α z.φ z.r z.m z.S z.cover z.u z.w z.hr z.hm z.a z.ha).x = z.a
noncomputable abbrev JBScalarGluingUniqueOf (z : JBScalarGluingOf) : Prop :=
  let _ := z.c
  let _ := z.i
  let _ := z.j
  let _ := z.k
  let _ := z.l
  (PresheafOfModules.Sheafify.SMulCandidate.mk' (M₀ := z.M) (A := z.A) (R := z.R) z.α z.φ z.r z.m z.S z.cover z.u z.w z.hr z.hm z.a z.ha) = (PresheafOfModules.Sheafify.smulCandidate (M₀ := z.M) (A := z.A) (R := z.R) z.α z.φ z.r z.m)
noncomputable abbrev JBScalarGluingLocalOf (z : JBScalarGluingOf) : Prop :=
  let _ := z.c
  let _ := z.i
  let _ := z.j
  let _ := z.k
  let _ := z.l
  ∀ {Y : z.Cᵒᵖ} (f : z.X ⟶ Y) (u : z.R₀.obj Y), z.α.app Y u = z.R.obj.map f z.r → ∀ w : z.M.obj Y, z.φ.app Y w = z.A.obj.map f z.m → z.A.obj.map f (PresheafOfModules.Sheafify.SMulCandidate.mk' (M₀ := z.M) (A := z.A) (R := z.R) z.α z.φ z.r z.m z.S z.cover z.u z.w z.hr z.hm z.a z.ha).x = z.φ.app Y (u • w)

end
section OrbitStabilizerBijections
open Classical
structure JFOrStBiJQData (C : Type) [Group C] where
  X : Type
  [a : MulAction C X]
  x : X
abbrev JFOrStBiJQInputOf (C : Type) [Group C] := JFOrStBiJQData C
abbrev JFOrStBiJQIsoOf (C : Type) [Group C] := Σ S : JFOrStBiJQData C, letI := S.a; MulAction.orbit C S.x ≃ C ⧸ MulAction.stabilizer C S.x
open Classical in
noncomputable abbrev JFOrStBiJQCanonicalOf {C : Type} [Group C] (S : JFOrStBiJQInputOf C) : JFOrStBiJQIsoOf C := letI := S.a; ⟨S, MulAction.orbitEquivQuotientStabilizer C S.x⟩
open Classical in
noncomputable abbrev JFOrStBiJQLawOf {C : Type} [Group C] (S : JFOrStBiJQIsoOf C) : Prop := letI := S.1.a; ∀ g : C, (S.2.symm (g : C ⧸ MulAction.stabilizer C S.1.x) : S.1.X) = g • S.1.x
end OrbitStabilizerBijections
section GroupKernelRangeIsomorphisms
open Classical
structure JFGrKeRaIsQData (C : Type) [Group C] where
  B : Type
  [b : Group B]
  f : C →* B
abbrev JFGrKeRaIsQInputOf (C : Type) [Group C] := JFGrKeRaIsQData C
abbrev JFGrKeRaIsQIsoOf (C : Type) [Group C] := Σ S : JFGrKeRaIsQData C, letI := S.b; C ⧸ S.f.ker ≃* S.f.range
open Classical in
noncomputable abbrev JFGrKeRaIsQCanonicalOf {C : Type} [Group C] (S : JFGrKeRaIsQInputOf C) : JFGrKeRaIsQIsoOf C := letI := S.b; ⟨S, QuotientGroup.quotientKerEquivRange S.f⟩
open Classical in
noncomputable abbrev JFGrKeRaIsQLawOf {C : Type} [Group C] (S : JFGrKeRaIsQIsoOf C) : Prop := letI := S.1.b; ∀ x : C, (S.2 (x : C ⧸ S.1.f.ker) : S.1.B) = S.1.f x
end GroupKernelRangeIsomorphisms
section SurjectiveRingKernelIsomorphisms
open Classical
structure JFSuRiKeIsQData (C : Type) [Ring C] where
  B : Type
  [b : Semiring B]
  f : C →+* B
  h : Function.Surjective f
abbrev JFSuRiKeIsQInputOf (C : Type) [Ring C] := JFSuRiKeIsQData C
abbrev JFSuRiKeIsQIsoOf (C : Type) [Ring C] := Σ S : JFSuRiKeIsQData C, letI := S.b; C ⧸ RingHom.ker S.f ≃+* S.B
open Classical in
noncomputable abbrev JFSuRiKeIsQCanonicalOf {C : Type} [Ring C] (S : JFSuRiKeIsQInputOf C) : JFSuRiKeIsQIsoOf C := letI := S.b; ⟨S, RingHom.quotientKerEquivOfSurjective S.h⟩
open Classical in
noncomputable abbrev JFSuRiKeIsQLawOf {C : Type} [Ring C] (S : JFSuRiKeIsQIsoOf C) : Prop := letI := S.1.b; ∀ x : C, (S.2 (Ideal.Quotient.mk _ x) : S.1.B) = S.1.f x
end SurjectiveRingKernelIsomorphisms
section ChineseRemainderIsomorphisms
open Classical
structure JFChReIsQData (C : Type) [CommRing C] where
  J : Type
  [j : Finite J]
  I : J → Ideal C
  h : Pairwise (fun i k => IsCoprime (I i) (I k))
abbrev JFChReIsQInputOf (C : Type) [CommRing C] := JFChReIsQData C
abbrev JFChReIsQIsoOf (C : Type) [CommRing C] := Σ S : JFChReIsQData C, letI := S.j; (C ⧸ ⨅ i, S.I i) ≃+* ∀ i, C ⧸ S.I i
open Classical in
noncomputable abbrev JFChReIsQCanonicalOf {C : Type} [CommRing C] (S : JFChReIsQInputOf C) : JFChReIsQIsoOf C := letI := S.j; ⟨S, Ideal.quotientInfRingEquivPiQuotient S.I S.h⟩
open Classical in
noncomputable abbrev JFChReIsQLawOf {C : Type} [CommRing C] (S : JFChReIsQIsoOf C) : Prop := letI := S.1.j; ∀ (x : C) (i : S.1.J), S.2 (Ideal.Quotient.mk _ x) i = Ideal.Quotient.mk (S.1.I i) x
end ChineseRemainderIsomorphisms
section SurjectiveGroupKernelIsomorphisms
open Classical
structure JFSuGrKeIsQData (C : Type) [Group C] where
  B : Type
  [b : Group B]
  f : C →* B
  h : Function.Surjective f
abbrev JFSuGrKeIsQInputOf (C : Type) [Group C] := JFSuGrKeIsQData C
abbrev JFSuGrKeIsQIsoOf (C : Type) [Group C] := Σ S : JFSuGrKeIsQData C, letI := S.b; C ⧸ S.f.ker ≃* S.B
open Classical in
noncomputable abbrev JFSuGrKeIsQCanonicalOf {C : Type} [Group C] (S : JFSuGrKeIsQInputOf C) : JFSuGrKeIsQIsoOf C := letI := S.b; ⟨S, QuotientGroup.quotientKerEquivOfSurjective S.f S.h⟩
open Classical in
noncomputable abbrev JFSuGrKeIsQLawOf {C : Type} [Group C] (S : JFSuGrKeIsQIsoOf C) : Prop := letI := S.1.b; ∀ x : C, (S.2 (x : C ⧸ S.1.f.ker) : S.1.B) = S.1.f x
end SurjectiveGroupKernelIsomorphisms
section RingKernelRangeIsomorphisms
open Classical
structure JFRiKeRaIsQData (C : Type) [Ring C] where
  B : Type
  [b : Ring B]
  f : C →+* B
abbrev JFRiKeRaIsQInputOf (C : Type) [Ring C] := JFRiKeRaIsQData C
abbrev JFRiKeRaIsQIsoOf (C : Type) [Ring C] := Σ S : JFRiKeRaIsQData C, letI := S.b; C ⧸ RingHom.ker S.f ≃+* S.f.range
open Classical in
noncomputable abbrev JFRiKeRaIsQCanonicalOf {C : Type} [Ring C] (S : JFRiKeRaIsQInputOf C) : JFRiKeRaIsQIsoOf C := letI := S.b; ⟨S, RingHom.quotientKerEquivRange S.f⟩
open Classical in
noncomputable abbrev JFRiKeRaIsQLawOf {C : Type} [Ring C] (S : JFRiKeRaIsQIsoOf C) : Prop := letI := S.1.b; ∀ x : C, (S.2 (Ideal.Quotient.mk _ x) : S.1.B) = S.1.f x
end RingKernelRangeIsomorphisms
section RingKernelSemiringIsomorphisms
open Classical
structure JFRiKeSeIsQData (C : Type) [Ring C] where
  B : Type
  [b : Semiring B]
  f : C →+* B
abbrev JFRiKeSeIsQInputOf (C : Type) [Ring C] := JFRiKeSeIsQData C
abbrev JFRiKeSeIsQIsoOf (C : Type) [Ring C] := Σ S : JFRiKeSeIsQData C, letI := S.b; C ⧸ RingHom.ker S.f ≃+* S.f.rangeS
open Classical in
noncomputable abbrev JFRiKeSeIsQCanonicalOf {C : Type} [Ring C] (S : JFRiKeSeIsQInputOf C) : JFRiKeSeIsQIsoOf C := letI := S.b; ⟨S, RingHom.quotientKerEquivRangeS S.f⟩
open Classical in
noncomputable abbrev JFRiKeSeIsQLawOf {C : Type} [Ring C] (S : JFRiKeSeIsQIsoOf C) : Prop := letI := S.1.b; ∀ x : C, (S.2 (Ideal.Quotient.mk _ x) : S.1.B) = S.1.f x
end RingKernelSemiringIsomorphisms
section BinaryChineseRemainderIsomorphisms
open Classical
structure JFBiChReIsQData (C : Type) [CommRing C] where
  I : Ideal C
  J : Ideal C
  h : IsCoprime I J
abbrev JFBiChReIsQInputOf (C : Type) [CommRing C] := JFBiChReIsQData C
abbrev JFBiChReIsQIsoOf (C : Type) [CommRing C] := Σ S : JFBiChReIsQData C, (C ⧸ S.I ⊓ S.J) ≃+* (C ⧸ S.I) × (C ⧸ S.J)
open Classical in
noncomputable abbrev JFBiChReIsQCanonicalOf {C : Type} [CommRing C] (S : JFBiChReIsQInputOf C) : JFBiChReIsQIsoOf C := ⟨S, Ideal.quotientInfEquivQuotientProd S.I S.J S.h⟩
open Classical in
noncomputable abbrev JFBiChReIsQLawOf {C : Type} [CommRing C] (S : JFBiChReIsQIsoOf C) : Prop := ∀ x, (S.2 x).1 = Ideal.Quotient.factor inf_le_left x ∧ (S.2 x).2 = Ideal.Quotient.factor inf_le_right x
end BinaryChineseRemainderIsomorphisms

section
open ProbabilityTheory MeasureTheory
abbrev JBStateKernelOf (X : Type) [MeasurableSpace X] := Kernel X X
variable {X : Type} [MeasurableSpace X]
noncomputable abbrev JBStateKernelIdentityOf : JBStateKernelOf X := Kernel.id
abbrev JBStateKernelConstantOf (μ : Measure X) : JBStateKernelOf X := Kernel.const X μ
abbrev JBStateKernelValueOf (k : JBStateKernelOf X) (x : X) : Measure X := k x
abbrev JBStateKernelMarkovOf (k : JBStateKernelOf X) : Prop := IsMarkovKernel k

end
section
open ProbabilityTheory MeasureTheory
structure JBMeasuredTransitionOf where
  X : MeasCat.{0}
  Y : MeasCat.{0}
  f : X → Y
  hf : Measurable f
  x : X
  S : Set Y
  hs : MeasurableSet S
noncomputable abbrev JBMeasuredTransitionPointOf (z : JBMeasuredTransitionOf) : JBKernelArrowOf :=
  ⟨z.X, z.Y, (Kernel.deterministic z.f z.hf)⟩
noncomputable abbrev JBMeasuredTransitionMassOf (z : JBMeasuredTransitionOf) : ENNReal :=
  (Kernel.deterministic z.f z.hf) z.x z.S
noncomputable abbrev JBMeasuredTransitionIndicatorOf (z : JBMeasuredTransitionOf) : ENNReal :=
  z.S.indicator (fun _ => 1) (z.f z.x)
noncomputable abbrev JBMeasuredTransitionPullOf (z : JBMeasuredTransitionOf) : JBKernelArrowOf :=
  ⟨z.X, z.Y, (Kernel.comap (Kernel.id : Kernel z.Y z.Y) z.f z.hf)⟩
noncomputable abbrev JBMeasuredTransitionDiracOf (z : JBMeasuredTransitionOf) : Prop :=
  (Kernel.deterministic z.f z.hf) z.x = Measure.dirac (z.f z.x)

end
section
open ProbabilityTheory MeasureTheory
structure JBTransportedKernelOf where
  W : MeasCat.{0}
  X : MeasCat.{0}
  Y : MeasCat.{0}
  Z : MeasCat.{0}
  k : Kernel X Y
  hk : IsMarkovKernel k
  f : W → X
  hf : Measurable f
  g : Y → Z
  hg : Measurable g
  w : W
  S : Set Z
  hs : MeasurableSet S
noncomputable abbrev JBTransportedKernelPointOf (z : JBTransportedKernelOf) : JBKernelArrowOf :=
  ⟨z.X, z.Z, (Kernel.mapOfMeasurable z.k z.g z.hg)⟩
noncomputable abbrev JBTransportedKernelSourceOf (z : JBTransportedKernelOf) : JBKernelArrowOf :=
  ⟨z.W, z.Y, (Kernel.comap z.k z.f z.hf)⟩
noncomputable abbrev JBTransportedKernelMassOf (z : JBTransportedKernelOf) : ENNReal :=
  (Kernel.mapOfMeasurable z.k z.g z.hg) (z.f z.w) z.S
noncomputable abbrev JBTransportedKernelPreOf (z : JBTransportedKernelOf) : ENNReal :=
  (Kernel.comap z.k z.f z.hf) z.w (z.g ⁻¹' z.S)
noncomputable abbrev JBTransportedKernelCommutesOf (z : JBTransportedKernelOf) : Prop :=
  Kernel.comap (Kernel.mapOfMeasurable z.k z.g z.hg) z.f z.hf = Kernel.mapOfMeasurable (Kernel.comap z.k z.f z.hf) z.g z.hg

end
section
open ProbabilityTheory MeasureTheory
open scoped Classical
structure JBBranchTransitionOf where
  X : MeasCat.{0}
  Y : MeasCat.{0}
  μ : Measure Y
  ν : Measure Y
  hμ : IsProbabilityMeasure μ
  hν : IsProbabilityMeasure ν
  s : Set X
  hs : MeasurableSet s
  x : X
  y : X
  hx : x ∈ s
  hy : y ∉ s
  t : Set Y
  ht : MeasurableSet t
noncomputable abbrev JBBranchTransitionPointOf (z : JBBranchTransitionOf) : JBKernelArrowOf :=
  ⟨z.X, z.Y, (Kernel.piecewise z.hs (Kernel.const z.X z.μ) (Kernel.const z.X z.ν))⟩
noncomputable abbrev JBBranchTransitionInsideOf (z : JBBranchTransitionOf) : ENNReal :=
  (Kernel.piecewise z.hs (Kernel.const z.X z.μ) (Kernel.const z.X z.ν)) z.x z.t
noncomputable abbrev JBBranchTransitionFirstOf (z : JBBranchTransitionOf) : ENNReal :=
  z.μ z.t
noncomputable abbrev JBBranchTransitionOutsideOf (z : JBBranchTransitionOf) : ENNReal :=
  (Kernel.piecewise z.hs (Kernel.const z.X z.μ) (Kernel.const z.X z.ν)) z.y z.t
noncomputable abbrev JBBranchTransitionSecondOf (z : JBBranchTransitionOf) : ENNReal :=
  z.ν z.t
noncomputable abbrev JBBranchTransitionIdenticalOf (z : JBBranchTransitionOf) : Prop :=
  z.μ = z.ν → (Kernel.piecewise z.hs (Kernel.const z.X z.μ) (Kernel.const z.X z.ν)) = Kernel.const z.X z.μ

end
section
open ProbabilityTheory MeasureTheory
structure JBFiniteKernelSeriesOf where
  X : MeasCat.{0}
  Y : MeasCat.{0}
  k : Kernel X Y
  hk : IsSFiniteKernel k
  x : X
  S : Set Y
  hs : MeasurableSet S
  n : ℕ
noncomputable abbrev JBFiniteKernelSeriesPointOf (z : JBFiniteKernelSeriesOf) : JBKernelArrowOf :=
  let _ := z.hk
  ⟨z.X, z.Y, Kernel.sum (Kernel.seq z.k)⟩
noncomputable abbrev JBFiniteKernelSeriesBaseOf (z : JBFiniteKernelSeriesOf) : JBKernelArrowOf :=
  ⟨z.X, z.Y, z.k⟩
noncomputable abbrev JBFiniteKernelSeriesRecoverOf (z : JBFiniteKernelSeriesOf) : Prop :=
  let _ := z.hk
  Measure.sum (fun i => Kernel.seq z.k i z.x) = z.k z.x
noncomputable abbrev JBFiniteKernelSeriesSummandOf (z : JBFiniteKernelSeriesOf) : JBKernelArrowOf :=
  let _ := z.hk
  ⟨z.X, z.Y, (Kernel.seq z.k z.n)⟩
noncomputable abbrev JBFiniteKernelSeriesBoundOf (z : JBFiniteKernelSeriesOf) : ENNReal :=
  let _ := z.hk
  (Kernel.seq z.k z.n).bound
noncomputable abbrev JBFiniteKernelSeriesBoundedOf (z : JBFiniteKernelSeriesOf) : Prop :=
  let _ := z.hk
  (Kernel.seq z.k z.n).bound < ⊤
noncomputable abbrev JBFiniteKernelSeriesEventOf (z : JBFiniteKernelSeriesOf) : Prop :=
  let _ := z.hk
  (Kernel.seq z.k z.n) z.x z.S ≤ (Kernel.seq z.k z.n).bound

end
section
open ProbabilityTheory MeasureTheory
structure JBCountableTransitionOf where
  X : MeasCat.{0}
  Y : MeasCat.{0}
  c : Countable X
  h : MeasurableSingletonClass X
  μ : X → Measure Y
  prob : ∀ x, IsProbabilityMeasure (μ x)
  x : X
  S : Set Y
  hs : MeasurableSet S
noncomputable abbrev JBCountableTransitionPointOf (z : JBCountableTransitionOf) : JBKernelArrowOf :=
  let _ := z.c
  let _ := z.h
  ⟨z.X, z.Y, (Kernel.ofFunOfCountable z.μ)⟩
noncomputable abbrev JBCountableTransitionMeasurableOf (z : JBCountableTransitionOf) : Prop :=
  Measurable z.μ
noncomputable abbrev JBCountableTransitionMassOf (z : JBCountableTransitionOf) : ENNReal :=
  let _ := z.c
  let _ := z.h
  (Kernel.ofFunOfCountable z.μ) z.x z.S
noncomputable abbrev JBCountableTransitionRowOf (z : JBCountableTransitionOf) : ENNReal :=
  z.μ z.x z.S
noncomputable abbrev JBCountableTransitionUnitOf (z : JBCountableTransitionOf) : Prop :=
  let _ := z.c
  let _ := z.h
  ∀ x, (Kernel.ofFunOfCountable z.μ) x Set.univ = 1

end
section
open ProbabilityTheory MeasureTheory
open MeasureTheory Filter
structure JBUnitRealConditionalOf where
  X : MeasCat.{0}
  k : Kernel Unit (X × ℝ)
  hk : IsFiniteKernel k
noncomputable abbrev JBUnitRealConditionalPointOf (z : JBUnitRealConditionalOf) : JBKernelArrowOf :=
  let _ := z.hk
  ⟨MeasCat.of (Unit × z.X), MeasCat.of ℝ, z.k.condKernelUnitReal⟩
noncomputable abbrev JBUnitRealConditionalBorelOf (z : JBUnitRealConditionalOf) : JBKernelArrowOf :=
  let _ := z.hk
  ⟨MeasCat.of (Unit × z.X), MeasCat.of ℝ, z.k.condKernelUnitBorel⟩
noncomputable abbrev JBUnitRealConditionalAgreesOf (z : JBUnitRealConditionalOf) : Prop :=
  let _ := z.hk
  (fun x => z.k.condKernelUnitReal ((), x)) =ᵐ[z.k.fst ()] (fun x => z.k.condKernelUnitBorel ((), x))
noncomputable abbrev JBUnitRealConditionalRecoverOf (z : JBUnitRealConditionalOf) : Prop :=
  let _ := z.hk
  Kernel.compProd z.k.fst z.k.condKernelUnitReal = z.k
noncomputable abbrev JBUnitRealConditionalRecoverBorelOf (z : JBUnitRealConditionalOf) : Prop :=
  let _ := z.hk
  Kernel.compProd z.k.fst z.k.condKernelUnitBorel = z.k

end
section
open ProbabilityTheory MeasureTheory MeasurableSpace Finset Preorder
structure JBCylinderContentOf where
  X : ℕ → MeasCat.{0}
  k : ∀ n : ℕ, Kernel (∀ i : Iic n, X i) (X (n+1))
  hm : ∀ n, IsMarkovKernel (k n)
  a : ℕ
  b : ℕ
  x : ∀ i : Iic a, X i
  S : Set (∀ i : Iic b, X i)
  h : MeasurableSet S
noncomputable abbrev JBCylinderContentPointOf (z : JBCylinderContentOf) : ENNReal :=
  let _ := z.hm
  (Kernel.trajContent (X := fun i => z.X i) z.k z.x) (cylinder (Iic z.b) z.S)
noncomputable abbrev JBCylinderContentBaseOf (z : JBCylinderContentOf) : ENNReal :=
  let _ := z.hm
  (Kernel.partialTraj (X := fun i => z.X i) z.k z.a z.b z.x) z.S
noncomputable abbrev JBCylinderContentBoundOf (z : JBCylinderContentOf) : Prop :=
  let _ := z.hm
  (Kernel.trajContent (X := fun i => z.X i) z.k z.x) (cylinder (Iic z.b) z.S) ≠ ⊤
noncomputable abbrev JBCylinderContentCountableOf (z : JBCylinderContentOf) : Prop :=
  let _ := z.hm
  (Kernel.trajContent (X := fun i => z.X i) z.k z.x).IsSigmaSubadditive
noncomputable abbrev JBCylinderContentProjectOf (z : JBCylinderContentOf) : Prop :=
  let _ := z.hm
  (Kernel.traj (X := fun i => z.X i) z.k z.a z.x).map (frestrictLe z.b) = (Kernel.partialTraj (X := fun i => z.X i) z.k z.a z.b z.x)

end
section
open CategoryTheory
/-- a group homomorphism and an element of its domain. -/
structure GroupImageComparisonData where
  G : Type
  H : Type
  [g : Group G]
  [h : Group H]
  f : G →* H
  a : G
/-- Group homomorphism marked at a source element. -/
noncomputable abbrev GroupImageComparisonInput : Type 1 :=
  GroupImageComparisonData
/-- Kernel to image isomorphism over marked data. -/
noncomputable abbrev GroupImageComparisonResult : Type 1 :=
  Σ x : GroupImageComparisonData, letI := x.g; letI := x.h; (x.G ⧸ x.f.ker) ≃* x.f.range
noncomputable abbrev GroupImageComparisonIso (x : GroupImageComparisonInput) : GroupImageComparisonResult := letI := x.g; letI := x.h; ⟨x,QuotientGroup.quotientKerEquivRange x.f⟩
/-- Target element for the kernel to image isomorphism. -/
noncomputable abbrev GroupImageComparisonValue : Type 1 :=
  Σ x : GroupImageComparisonData, letI := x.g; letI := x.h; x.H
noncomputable abbrev GroupImageComparisonEval (x : GroupImageComparisonResult) : GroupImageComparisonValue := let e := x.2; let x := x.1; letI := x.g; letI := x.h; ⟨x,(e (QuotientGroup.mk x.a)).val⟩
noncomputable abbrev GroupImageComparisonDirect (x : GroupImageComparisonInput) : GroupImageComparisonValue := letI := x.g; letI := x.h; ⟨x,x.f x.a⟩
/-- a subgroup and a normal subgroup of the same group. -/
structure GroupSubquotientComparisonData where
  G : Type
  [g : Group G]
  H : Subgroup G
  N : Subgroup G
  [n : N.Normal]
/-- Partially normal subgroup pair. -/
noncomputable abbrev GroupSubquotientComparisonInput : Type 1 :=
  GroupSubquotientComparisonData
/-- Second group isomorphism over marked data. -/
noncomputable abbrev GroupSubquotientComparisonResult : Type 1 :=
  Σ x : GroupSubquotientComparisonData, letI := x.g; letI := x.n; (x.H ⧸ x.N.subgroupOf x.H) ≃* ((x.H ⊔ x.N : Subgroup x.G) ⧸ x.N.subgroupOf (x.H ⊔ x.N))
noncomputable abbrev GroupSubquotientComparisonIso (x : GroupSubquotientComparisonInput) : GroupSubquotientComparisonResult := letI := x.g; letI := x.n; ⟨x,QuotientGroup.quotientInfEquivProdNormalQuotient x.H x.N⟩
noncomputable abbrev GroupSubquotientComparisonSource (x : GroupSubquotientComparisonResult) : GroupSubquotientComparisonInput := x.1
/-- nested normal subgroups and an element of the ambient group. -/
structure GroupTowerComparisonData where
  G : Type
  [g : Group G]
  N : Subgroup G
  M : Subgroup G
  [n : N.Normal]
  [m : M.Normal]
  le : N ≤ M
  a : G
/-- Marked chain of two normal subgroups. -/
noncomputable abbrev GroupTowerComparisonInput : Type 1 :=
  GroupTowerComparisonData
/-- Third group isomorphism over marked data. -/
noncomputable abbrev GroupTowerComparisonResult : Type 1 :=
  Σ x : GroupTowerComparisonData, letI := x.g; letI := x.n; letI := x.m; ((x.G ⧸ x.N) ⧸ x.M.map (QuotientGroup.mk' x.N)) ≃* (x.G ⧸ x.M)
noncomputable abbrev GroupTowerComparisonIso (x : GroupTowerComparisonInput) : GroupTowerComparisonResult := letI := x.g; letI := x.n; letI := x.m; ⟨x,QuotientGroup.quotientQuotientEquivQuotient x.N x.M x.le⟩
/-- Target element for the third group isomorphism. -/
noncomputable abbrev GroupTowerComparisonValue : Type 1 :=
  Σ x : GroupTowerComparisonData, letI := x.g; letI := x.n; letI := x.m; x.G ⧸ x.M
noncomputable abbrev GroupTowerComparisonEval (x : GroupTowerComparisonResult) : GroupTowerComparisonValue := let e := x.2; let x := x.1; letI := x.g; letI := x.n; letI := x.m; ⟨x,e (QuotientGroup.mk (QuotientGroup.mk x.a : x.G ⧸ x.N))⟩
noncomputable abbrev GroupTowerComparisonDirect (x : GroupTowerComparisonInput) : GroupTowerComparisonValue := letI := x.g; letI := x.n; letI := x.m; ⟨x,QuotientGroup.mk x.a⟩
end
section
open CategoryTheory
/-- Dihedral exponent. -/
noncomputable abbrev DihedralExponent : Type :=
  Σ n : ℕ, ZMod n
/-- Indexed dihedral element. -/
noncomputable abbrev DihedralTaggedElement : Type :=
  Σ n : ℕ, DihedralGroup n
noncomputable abbrev DihedralPower (x : DihedralExponent) : DihedralTaggedElement := ⟨x.1,DihedralGroup.r x.2⟩
noncomputable abbrev DihedralTwist (x : DihedralExponent) : DihedralTaggedElement := ⟨x.1,DihedralGroup.sr x.2⟩
noncomputable abbrev DihedralTransform (x : DihedralTaggedElement) : DihedralTaggedElement := ⟨x.1,DihedralGroup.sr 0 * x.2⟩
/-- Dicyclic exponent. -/
noncomputable abbrev QuaternionExponent : Type :=
  Σ n : ℕ, ZMod (2 * n)
/-- Indexed dicyclic element. -/
noncomputable abbrev QuaternionTaggedElement : Type :=
  Σ n : ℕ, QuaternionGroup n
noncomputable abbrev QuaternionPower (x : QuaternionExponent) : QuaternionTaggedElement := ⟨x.1,QuaternionGroup.a x.2⟩
noncomputable abbrev QuaternionTwist (x : QuaternionExponent) : QuaternionTaggedElement := ⟨x.1,QuaternionGroup.xa x.2⟩
noncomputable abbrev QuaternionTransform (x : QuaternionTaggedElement) : QuaternionTaggedElement := ⟨x.1,QuaternionGroup.xa 0 * x.2⟩
end
section
open CategoryTheory CategoryTheory.Limits
/-- Finitely supported coefficient table. -/
noncomputable abbrev MonoidCoefficientTable (X : Type) [CommSemiring X] : Type 1 :=
  Σ I : Type, I →₀ X
/-- Ordinary monoid algebra sum. -/
noncomputable abbrev MonoidAlgebraAssembly (X : Type) [CommSemiring X] : Type 1 :=
  Σ I : Type, MonoidAlgebra X I
noncomputable abbrev MonoidAlgebraAssemblyBuild {X : Type} [CommSemiring X] (x : MonoidCoefficientTable X) : MonoidAlgebraAssembly X := ⟨x.1,MonoidAlgebra.ofCoeff x.2⟩
noncomputable abbrev MonoidAlgebraAssemblyRecover {X : Type} [CommSemiring X] (x : MonoidAlgebraAssembly X) : MonoidCoefficientTable X := ⟨x.1,x.2.coeff⟩
/-- Additive monoid algebra sum. -/
noncomputable abbrev AddMonoidAlgebraAssembly (X : Type) [CommSemiring X] : Type 1 :=
  Σ I : Type, AddMonoidAlgebra X I
noncomputable abbrev AddMonoidAlgebraAssemblyBuild {X : Type} [CommSemiring X] (x : MonoidCoefficientTable X) : AddMonoidAlgebraAssembly X := ⟨x.1,AddMonoidAlgebra.ofCoeff x.2⟩
noncomputable abbrev AddMonoidAlgebraAssemblyRecover {X : Type} [CommSemiring X] (x : AddMonoidAlgebraAssembly X) : MonoidCoefficientTable X := ⟨x.1,x.2.coeff⟩
/-- Skew monoid algebra sum. -/
noncomputable abbrev SkewMonoidAlgebraAssembly (X : Type) [CommSemiring X] : Type 1 :=
  Σ I : Type, SkewMonoidAlgebra X I
noncomputable abbrev SkewMonoidAlgebraAssemblyBuild {X : Type} [CommSemiring X] (x : MonoidCoefficientTable X) : SkewMonoidAlgebraAssembly X := ⟨x.1,SkewMonoidAlgebra.ofCoeff x.2⟩
noncomputable abbrev SkewMonoidAlgebraAssemblyRecover {X : Type} [CommSemiring X] (x : SkewMonoidAlgebraAssembly X) : MonoidCoefficientTable X := ⟨x.1,x.2.coeff⟩
end
/-- Linear coordinate isomorphism. -/
noncomputable abbrev ModuleCoordinateSystem (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] : Type 1 :=
  Σ I : Type, M ≃ₗ[R] (I →₀ R)
/-- Reconstructed module basis. -/
noncomputable abbrev ReconstructedModuleFrame (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] : Type 1 :=
  Σ I : Type, Module.Basis I R M
noncomputable abbrev ModuleFrameFromCoordinates {M R : Type} [CommRing R] [AddCommGroup M] [Module R M] (x : ModuleCoordinateSystem R M) : ReconstructedModuleFrame R M := ⟨x.1,Module.Basis.ofRepr x.2⟩
noncomputable abbrev ModuleFrameToCoordinates {M R : Type} [CommRing R] [AddCommGroup M] [Module R M] (x : ReconstructedModuleFrame R M) : ModuleCoordinateSystem R M := ⟨x.1,x.2.repr⟩
/-- Finite polynomial coefficient sequence. -/
noncomputable abbrev PolynomialCoefficientList (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] : Type :=
  ℕ →₀ M
noncomputable abbrev ModuleValuedPolyFromSequence {M R : Type} [CommRing R] [AddCommGroup M] [Module R M] (x : PolynomialCoefficientList R M) : PolynomialModule R M := PolynomialModule.ofCoeff R x
noncomputable abbrev ModuleValuedPolyToSequence {M R : Type} [CommRing R] [AddCommGroup M] [Module R M] (x : PolynomialModule R M) : PolynomialCoefficientList R M := x.coeff
section
open CategoryTheory
/-- Free multiplicative group coordinate presentation. -/
noncomputable abbrev FreeGroupCoordinates : Type 1 :=
  Σ G I : Type, Σ g : Group G, letI := g; G ≃* FreeGroup I
/-- Indexed free multiplicative group basis. -/
noncomputable abbrev FreeGroupCoordinatesFrame : Type 1 :=
  Σ G I : Type, Σ g : Group G, letI := g; FreeGroupBasis I G
noncomputable abbrev FreeGroupCoordinatesBuild (x : FreeGroupCoordinates) : FreeGroupCoordinatesFrame := letI := x.2.2.1; ⟨x.1,x.2.1,x.2.2.1,FreeGroupBasis.ofRepr x.2.2.2⟩
noncomputable abbrev FreeGroupCoordinatesRead (x : FreeGroupCoordinatesFrame) : FreeGroupCoordinates := letI := x.2.2.1; ⟨x.1,x.2.1,x.2.2.1,x.2.2.2.repr⟩
/-- Free additive group coordinate presentation. -/
noncomputable abbrev FreeAddGroupCoordinates : Type 1 :=
  Σ G I : Type, Σ g : AddGroup G, letI := g; G ≃+ FreeAddGroup I
/-- Indexed free additive group basis. -/
noncomputable abbrev FreeAddGroupCoordinatesFrame : Type 1 :=
  Σ G I : Type, Σ g : AddGroup G, letI := g; FreeAddGroupBasis I G
noncomputable abbrev FreeAddGroupCoordinatesBuild (x : FreeAddGroupCoordinates) : FreeAddGroupCoordinatesFrame := letI := x.2.2.1; ⟨x.1,x.2.1,x.2.2.1,FreeAddGroupBasis.ofRepr x.2.2.2⟩
noncomputable abbrev FreeAddGroupCoordinatesRead (x : FreeAddGroupCoordinatesFrame) : FreeAddGroupCoordinates := letI := x.2.2.1; ⟨x.1,x.2.1,x.2.2.1,x.2.2.2.repr⟩
end
noncomputable abbrev JBRegexzero {X : Type} (r : RegularExpression X) : Prop := r = RegularExpression.zero
noncomputable abbrev JBRegexepsilon {X : Type} (r : RegularExpression X) : Prop := r = RegularExpression.epsilon
noncomputable abbrev JBRegexchar {X : Type} (a : X) : RegularExpression X := RegularExpression.char a
noncomputable abbrev JBRegexstar {X : Type} (a : RegularExpression X) : RegularExpression X := RegularExpression.star a
noncomputable abbrev JBRegexplus {X : Type} (a b : RegularExpression X) : RegularExpression X := RegularExpression.plus a b
noncomputable abbrev JBRegexcomp {X : Type} (a b : RegularExpression X) : RegularExpression X := RegularExpression.comp a b
/-- an element of A ⊕ B with the displayed parameters -/
abbrev JBDisjointSwap : Type _ := Σ A : Type, Σ B : Type, A ⊕ B
noncomputable abbrev JBDisjointSwapProperty (x : JBDisjointSwap) : Prop := by
  rcases x with ⟨A,B,x⟩
  exact let e := Equiv.sumComm A B; e.symm (e x) = x
/-- an element of (A ⊕ B) ⊕ C with the displayed parameters -/
abbrev JBDisjointAssoc : Type _ := Σ A : Type, Σ B : Type, Σ C : Type, (A ⊕ B) ⊕ C
noncomputable abbrev JBDisjointAssocProperty (x : JBDisjointAssoc) : Prop := by
  rcases x with ⟨A,B,C,x⟩
  exact let e := Equiv.sumAssoc A B C; e.symm (e x) = x
/-- an element of (A ⊕ B) ⊕ (C ⊕ D) with the displayed parameters -/
abbrev JBDisjointFour : Type _ := Σ A : Type, Σ B : Type, Σ C : Type, Σ D : Type, (A ⊕ B) ⊕ (C ⊕ D)
noncomputable abbrev JBDisjointFourProperty (x : JBDisjointFour) : Prop := by
  rcases x with ⟨A,B,C,D,x⟩
  exact let e := Equiv.sumSumSumComm A B C D; e.symm (e x) = x
/-- an element of A ⊕ Empty with the displayed parameters -/
abbrev JBDisjointRight : Type _ := Σ A : Type, A ⊕ Empty
noncomputable abbrev JBDisjointRightProperty (x : JBDisjointRight) : Prop := by
  rcases x with ⟨A,x⟩
  exact let e := Equiv.sumEmpty A Empty; e.symm (e x) = x
/-- an element of Empty ⊕ A with the displayed parameters -/
abbrev JBDisjointLeft : Type _ := Σ A : Type, Empty ⊕ A
noncomputable abbrev JBDisjointLeftProperty (x : JBDisjointLeft) : Prop := by
  rcases x with ⟨A,x⟩
  exact let e := Equiv.emptySum Empty A; e.symm (e x) = x
/-- an element of (A ⊕ B) × C with the displayed parameters -/
abbrev JBDisjointProduct : Type _ := Σ A : Type, Σ B : Type, Σ C : Type, (A ⊕ B) × C
noncomputable abbrev JBDisjointProductProperty (x : JBDisjointProduct) : Prop := by
  rcases x with ⟨A,B,C,x⟩
  exact let e := Equiv.sumProdDistrib A B C; e.symm (e x) = x
/-- an element of A × (B ⊕ C) with the displayed parameters -/
abbrev JBDisjointProductRight : Type _ := Σ A : Type, Σ B : Type, Σ C : Type, A × (B ⊕ C)
noncomputable abbrev JBDisjointProductRightProperty (x : JBDisjointProductRight) : Prop := by
  rcases x with ⟨A,B,C,x⟩
  exact let e := Equiv.prodSumDistrib A B C; e.symm (e x) = x
/-- an element of (A ⊕ B → C) with the displayed parameters -/
abbrev JBDisjointArrow : Type _ := Σ A : Type, Σ B : Type, Σ C : Type, (A ⊕ B → C)
noncomputable abbrev JBDisjointArrowProperty (x : JBDisjointArrow) : Prop := by
  rcases x with ⟨A,B,C,x⟩
  exact let e := Equiv.sumArrowEquivProdArrow A B C; e.symm (e x) = x
/-- an element of ((i : A ⊕ B) → F i) with the displayed parameters -/
abbrev JBDisjointFamily : Type _ := Σ A : Type, Σ B : Type, Σ F : A ⊕ B → Type, ((i : A ⊕ B) → F i)
noncomputable abbrev JBDisjointFamilyProperty (x : JBDisjointFamily) : Prop := by
  rcases x with ⟨A,B,F,x⟩
  exact let e := Equiv.sumPiEquivProdPi F; e.symm (e x) = x
/-- an element of (Σ i : A ⊕ B, F i) with the displayed parameters -/
abbrev JBDisjointFamilySigma : Type _ := Σ A : Type, Σ B : Type, Σ F : A ⊕ B → Type, (Σ i : A ⊕ B, F i)
noncomputable abbrev JBDisjointFamilySigmaProperty (x : JBDisjointFamilySigma) : Prop := by
  rcases x with ⟨A,B,F,x⟩
  exact let e := Equiv.sumSigmaDistrib F; e.symm (e x) = x
/-- an element of (Σ i : A, F i ⊕ G i) with the displayed parameters -/
abbrev JBDisjointSigmaFamily : Type _ := Σ A : Type, Σ F : A → Type, Σ G : A → Type, (Σ i : A, F i ⊕ G i)
noncomputable abbrev JBDisjointSigmaFamilyProperty (x : JBDisjointSigmaFamily) : Prop := by
  rcases x with ⟨A,F,G,x⟩
  exact let e := Equiv.sigmaSumDistrib F G; e.symm (e x) = x
/-- an element of (Σ i : ℕ, F i) with the displayed parameters -/
abbrev JBDisjointTail : Type _ := Σ F : ℕ → Type, (Σ i : ℕ, F i)
noncomputable abbrev JBDisjointTailProperty (x : JBDisjointTail) : Prop := by
  rcases x with ⟨F,x⟩
  exact let e := Equiv.sigmaNatSucc F; e.symm (e x) = x
/-- an element of Fin n ⊕ ℕ with the displayed parameters -/
abbrev JBDisjointPrefix : Type _ := Σ n : ℕ, Fin n ⊕ ℕ
noncomputable abbrev JBDisjointPrefixProperty (x : JBDisjointPrefix) : Prop := by
  rcases x with ⟨n,x⟩
  exact let e := finSumNatEquiv n; e.symm (e x) = x
/-- an element of Fin m ⊕ Fin n with the displayed parameters -/
abbrev JBDisjointIntervals : Type _ := Σ m : ℕ, Σ n : ℕ, Fin m ⊕ Fin n
noncomputable abbrev JBDisjointIntervalsProperty (x : JBDisjointIntervals) : Prop := by
  rcases x with ⟨m,n,x⟩
  exact let e := (finSumFinEquiv : Fin m ⊕ Fin n ≃ Fin (m+n)); e.symm (e x) = x
/-- an association list over a family of value types and a key with decidable equality -/
abbrev JBKeyedListLookup : Type _ := Σ A : Type, Σ B : A → Type, Σ _d : DecidableEq A, (AList B × A)
noncomputable abbrev JBKeyedListLookupProperty (x : JBKeyedListLookup) : Prop := by
  rcases x with ⟨A,B,d,l,a⟩
  exact letI := d; ((AList.mk l.entries l.nodupKeys).lookup a).isSome ↔ a ∈ l
/-- a finite map over a family of value types and a key with decidable equality -/
abbrev JBKeyedMultisetLookup : Type _ := Σ A : Type, Σ B : A → Type, Σ _d : DecidableEq A, (Finmap B × A)
noncomputable abbrev JBKeyedMultisetLookupProperty (x : JBKeyedMultisetLookup) : Prop := by
  rcases x with ⟨A,B,d,l,a⟩
  exact letI := d; ((Finmap.mk l.entries l.nodupKeys).lookup a).isSome ↔ a ∈ l
/-- an association list and a key with decidable equality -/
abbrev JBKeyedQuotientLookup : Type _ := Σ A : Type, Σ B : A → Type, Σ _d : DecidableEq A, (AList B × A)
noncomputable abbrev JBKeyedQuotientLookupProperty (x : JBKeyedQuotientLookup) : Prop := by
  rcases x with ⟨A,B,d,l,a⟩
  exact letI := d; l.toFinmap.lookup a = l.lookup a
/-- an ordered pair of real numbers -/
abbrev JBRealDifferencepos : Type _ := ℝ × ℝ
noncomputable abbrev JBRealDifferenceposProperty (x : JBRealDifferencepos) : Prop := by
  rcases x with ⟨a,b⟩
  exact SignType.sign (b - a) = SignType.pos ↔ a < b
noncomputable abbrev JBRealDifferencenegProperty (x : JBRealDifferencepos) : Prop := by
  rcases x with ⟨a,b⟩
  exact SignType.sign (b - a) = SignType.neg ↔ b < a
noncomputable abbrev JBRealDifferencezeroProperty (x : JBRealDifferencepos) : Prop := by
  rcases x with ⟨a,b⟩
  exact SignType.sign (b - a) = SignType.zero ↔ b = a
/-- a modulus and a natural number coprime to it -/
abbrev JBCoprimeRepresentative : Type _ := Σ n : ℕ, {x : ℕ // Nat.Coprime x n}
noncomputable abbrev JBCoprimeRepresentativeProperty (x : JBCoprimeRepresentative) : Prop := by
  rcases x with ⟨n,x,h⟩
  exact (ZMod.unitOfCoprime x h : ZMod n) = (x : ZMod n)
/-- a graph, a directed edge and a walk starting at its endpoint -/
abbrev JBDartPrepend : Type _ := Σ V : Type, Σ G : SimpleGraph V, Σ u : V, Σ v : V, Σ w : V, PLift (G.Adj u v) × G.Walk v w
noncomputable abbrev JBDartPrependProperty (x : JBDartPrepend) : Prop := by
  rcases x with ⟨V,G,u,v,w,h,p⟩
  exact (SimpleGraph.Walk.cons h.down p).darts = SimpleGraph.Dart.mk (u,v) h.down :: p.darts ∧ (SimpleGraph.Walk.cons h.down p).length = p.length + 1
/-- a translating element and two finite sets in a commutative group with decidable equality -/
abbrev JBDysonadd : Type _ := Σ A : Type, Σ _a : AddCommGroup A, Σ _d : DecidableEq A, A × (Finset A × Finset A)
noncomputable abbrev JBDysonaddProperty (x : JBDysonadd) : Prop := by
  rcases x with ⟨A,a,d,e,x⟩
  exact letI := a; letI := d; let y := Finset.addDysonETransform e x; y.1.card + y.2.card = x.1.card + x.2.card
/-- a translating element and two finite sets in a commutative group with decidable equality -/
abbrev JBDysonmul : Type _ := Σ A : Type, Σ _a : CommGroup A, Σ _d : DecidableEq A, A × (Finset A × Finset A)
noncomputable abbrev JBDysonmulProperty (x : JBDysonmul) : Prop := by
  rcases x with ⟨A,a,d,e,x⟩
  exact letI := a; letI := d; let y := Finset.mulDysonETransform e x; y.1.card + y.2.card = x.1.card + x.2.card
/-- four real numbers giving the real and imaginary parts of two complex numbers -/
abbrev JBComplexProductCoordinates : Type _ := ℝ × ℝ × ℝ × ℝ
noncomputable abbrev JBComplexProductCoordinatesProperty (x : JBComplexProductCoordinates) : Prop := by
  rcases x with ⟨a,b,c,d⟩
  exact Complex.mk a b * Complex.mk c d = Complex.mk (a*c-b*d) (a*d+b*c)
/-- a multiset in which no element occurs twice -/
abbrev JBDistinctMultiset : Type _ := Σ A : Type, {s : Multiset A // s.Nodup}
noncomputable abbrev JBDistinctMultisetProperty (x : JBDistinctMultiset) : Prop := by
  rcases x with ⟨A,s,h⟩
  exact (Finset.mk s h).card = s.card
/-- a field interpreted in the first order language of rings -/
abbrev JBInterpretedField : Type _ := Σ K : Type, Field K
noncomputable abbrev JBInterpretedFieldProperty (x : JBInterpretedField) : Prop := by
  rcases x with ⟨K,k⟩
  exact letI := k; letI := FirstOrder.Ring.compatibleRingOfRing K; FirstOrder.Field.FieldAxiom.addAssoc.toProp K ∧ FirstOrder.Field.FieldAxiom.zeroAdd.toProp K ∧ FirstOrder.Field.FieldAxiom.negAddCancel.toProp K ∧ FirstOrder.Field.FieldAxiom.mulAssoc.toProp K ∧ FirstOrder.Field.FieldAxiom.mulComm.toProp K ∧ FirstOrder.Field.FieldAxiom.oneMul.toProp K ∧ FirstOrder.Field.FieldAxiom.existsInv.toProp K ∧ FirstOrder.Field.FieldAxiom.leftDistrib.toProp K ∧ FirstOrder.Field.FieldAxiom.existsPairNE.toProp K
/-- a ring with the standard interpretation of the ring language -/
abbrev JBInterpretedRing : Type _ := Σ R : Type, Ring R
noncomputable abbrev JBInterpretedRingProperty (x : JBInterpretedRing) : Prop := by
  rcases x with ⟨R,k⟩
  exact letI := k; letI := FirstOrder.Ring.compatibleRingOfRing R; ∀ (x : Fin 2 → R) (y : Fin 1 → R) (z : Fin 0 → R), (FirstOrder.Language.Structure.funMap (L := FirstOrder.Language.ring) (FirstOrder.ringFunc.add) x) = x 0 + x 1 ∧ (FirstOrder.Language.Structure.funMap (L := FirstOrder.Language.ring) (FirstOrder.ringFunc.mul) x) = x 0 * x 1 ∧ (FirstOrder.Language.Structure.funMap (L := FirstOrder.Language.ring) (FirstOrder.ringFunc.neg) y) = -y 0 ∧ (FirstOrder.Language.Structure.funMap (L := FirstOrder.Language.ring) (FirstOrder.ringFunc.zero) z) = 0 ∧ (FirstOrder.Language.Structure.funMap (L := FirstOrder.Language.ring) (FirstOrder.ringFunc.one) z) = 1
/-- two states connected by a transition on one letter in a nondeterministic finite automaton with decidable equality of states -/
abbrev JBMachineTransition : Type _ := Σ A : Type, Σ S : Type, Σ _d : DecidableEq S, Σ M : NFA A S, Σ s : S, Σ t : S, Σ a : A, PLift (t ∈ M.step s a)
noncomputable abbrev JBMachineTransitionProperty (x : JBMachineTransition) : Prop := by
  rcases x with ⟨A,S,d,M,s,t,a,h⟩
  exact letI := d; (NFA.Path.cons t s t a [] h.down (NFA.Path.nil t) : M.Path s t [a]).supp = {s,t}
/-- two codes for partial recursive functions, an input and a proposed output -/
abbrev JBPartialComputation : Type _ := Nat.Partrec.Code × Nat.Partrec.Code × ℕ × ℕ
noncomputable abbrev JBPartialComputationProperty (x : JBPartialComputation) : Prop := by
  rcases x with ⟨p,q,n,x⟩
  exact let certified := fun c : Nat.Partrec.Code => x ∈ c.eval n ↔ ∃ k, x ∈ Nat.Partrec.Code.evaln k c n; certified .zero ∧ certified .succ ∧ certified .left ∧ certified .right ∧ certified (.pair p q) ∧ certified (.comp p q) ∧ certified (.prec p q) ∧ certified (.rfind' p)
/-- a simple graph and its standard relational structure -/
abbrev JBGraphSignatures : Type _ := Σ V : Type, SimpleGraph V
noncomputable abbrev JBGraphSignaturesProperty (x : JBGraphSignatures) : Prop := by
  rcases x with ⟨V,G⟩
  exact letI := G.structure; ∀ x : Fin 2 → V, FirstOrder.Language.Structure.RelMap (L := FirstOrder.Language.graph) FirstOrder.Language.graphRel.adj x ↔ G.Adj (x 0) (x 1)
/-- a partially ordered set in the language of orders -/
abbrev JBOrderSignatures : Type _ := Σ V : Type, PartialOrder V
noncomputable abbrev JBOrderSignaturesProperty (x : JBOrderSignatures) : Prop := by
  rcases x with ⟨V,o⟩
  exact letI := o; letI := FirstOrder.Language.orderStructure V; ∀ x : Fin 2 → V, FirstOrder.Language.Structure.RelMap (L := FirstOrder.Language.order) FirstOrder.Language.orderRel.le x ↔ x 0 ≤ x 1
/-- an additive monoid with one in the language of Presburger arithmetic -/
abbrev JBPresburgerSignatures : Type _ := Σ V : Type, AddMonoidWithOne V
noncomputable abbrev JBPresburgerSignaturesProperty (x : JBPresburgerSignatures) : Prop := by
  rcases x with ⟨V,a⟩
  exact letI := a; ∀ (x : Fin 2 → V) (z : Fin 0 → V), FirstOrder.Language.Structure.funMap (L := FirstOrder.Language.presburger) FirstOrder.presburgerFunc.add x = x 0 + x 1 ∧ FirstOrder.Language.Structure.funMap (L := FirstOrder.Language.presburger) FirstOrder.presburgerFunc.zero z = 0 ∧ FirstOrder.Language.Structure.funMap (L := FirstOrder.Language.presburger) FirstOrder.presburgerFunc.one z = 1
/-- an element of Set.range (Sum.inl : A → A ⊕ B) with its parameters -/
abbrev JBDisjointRangeInl : Type _ := Σ A : Type, Σ B : Type, Set.range (Sum.inl : A → A ⊕ B)
noncomputable abbrev JBDisjointRangeInlProperty (x : JBDisjointRangeInl) : Prop := by
  rcases x with ⟨A,B,x⟩
  exact let e := Equiv.Set.rangeInl A B; e.symm (e x) = x
/-- an element of Set.range (Sum.inr : B → A ⊕ B) with its parameters -/
abbrev JBDisjointRangeInr : Type _ := Σ A : Type, Σ B : Type, Set.range (Sum.inr : B → A ⊕ B)
noncomputable abbrev JBDisjointRangeInrProperty (x : JBDisjointRangeInr) : Prop := by
  rcases x with ⟨A,B,x⟩
  exact let e := Equiv.Set.rangeInr A B; e.symm (e x) = x
/-- an element of {z : A ⊕ B // z.isLeft} with its parameters -/
abbrev JBDisjointIsLeft : Type _ := Σ A : Type, Σ B : Type, {z : A ⊕ B // z.isLeft}
noncomputable abbrev JBDisjointIsLeftProperty (x : JBDisjointIsLeft) : Prop := by
  rcases x with ⟨A,B,x⟩
  exact let e := (Equiv.sumIsLeft (α := A) (β := B)); e.symm (e x) = x
/-- an element of {z : A ⊕ B // z.isRight} with its parameters -/
abbrev JBDisjointIsRight : Type _ := Σ A : Type, Σ B : Type, {z : A ⊕ B // z.isRight}
noncomputable abbrev JBDisjointIsRightProperty (x : JBDisjointIsRight) : Prop := by
  rcases x with ⟨A,B,x⟩
  exact let e := (Equiv.sumIsRight (α := A) (β := B)); e.symm (e x) = x
/-- an element of {z : A ⊕ B // p z} with its parameters -/
abbrev JBDisjointSubtype : Type _ := Σ A : Type, Σ B : Type, Σ p : A ⊕ B → Prop, {z : A ⊕ B // p z}
noncomputable abbrev JBDisjointSubtypeProperty (x : JBDisjointSubtype) : Prop := by
  rcases x with ⟨A,B,p,x⟩
  exact let e := (Equiv.subtypeSum (p := p)); e.symm (e x) = x
/-- an element of (A ⊕ B ↪ C) with its parameters -/
abbrev JBDisjointEmbedding : Type _ := Σ A : Type, Σ B : Type, Σ C : Type, (A ⊕ B ↪ C)
noncomputable abbrev JBDisjointEmbeddingProperty (x : JBDisjointEmbedding) : Prop := by
  rcases x with ⟨A,B,C,x⟩
  exact let e := (Equiv.sumEmbeddingEquivProdEmbeddingDisjoint (α := A) (β := B) (γ := C)); e.symm (e x) = x
/-- an element of (A ⊕ B ↪ C) with its parameters -/
abbrev JBDisjointEmbeddingRestricted : Type _ := Σ A : Type, Σ B : Type, Σ C : Type, (A ⊕ B ↪ C)
noncomputable abbrev JBDisjointEmbeddingRestrictedProperty (x : JBDisjointEmbeddingRestricted) : Prop := by
  rcases x with ⟨A,B,C,x⟩
  exact let e := (Equiv.sumEmbeddingEquivSigmaEmbeddingRestricted (α := A) (β := B) (γ := C)); e.symm (e x) = x
/-- an element of A with its parameters -/
abbrev JBDisjointSetComplement : Type _ := Σ A : Type, Σ _s : Set A, A
noncomputable abbrev JBDisjointSetComplementProperty (x : JBDisjointSetComplement) : Prop := by
  classical
  rcases x with ⟨A,s,x⟩
  exact let e := Equiv.Set.sumCompl s; e (e.symm x) = x
/-- an element of A with its parameters -/
abbrev JBDisjointSetPredicate : Type _ := Σ A : Type, Σ _p : A → Prop, A
noncomputable abbrev JBDisjointSetPredicateProperty (x : JBDisjointSetPredicate) : Prop := by
  classical
  rcases x with ⟨A,p,x⟩
  exact let e := Equiv.sumCompl p; e (e.symm x) = x
/-- an element of (↥(s ∪ t) ⊕ ↥(s ∩ t)) with its parameters -/
abbrev JBDisjointSetPairs : Type _ := Σ A : Type, Σ s : Set A, Σ t : Set A, (↥(s ∪ t) ⊕ ↥(s ∩ t))
noncomputable abbrev JBDisjointSetPairsProperty (x : JBDisjointSetPairs) : Prop := by
  classical
  rcases x with ⟨A,s,t,x⟩
  exact let e := Equiv.Set.unionSumInter s t; e.symm (e x) = x
/-- an element of ↥(s ∪ t) with its parameters -/
abbrev JBDisjointSetUnion : Type _ := Σ A : Type, Σ s : Set A, Σ t : Set A, Σ _h : PLift (Disjoint s t), ↥(s ∪ t)
noncomputable abbrev JBDisjointSetUnionProperty (x : JBDisjointSetUnion) : Prop := by
  classical
  rcases x with ⟨A,s,t,h,x⟩
  exact let e := Equiv.Set.union h.down; e.symm (e x) = x
/-- an element of ↥t with its parameters -/
abbrev JBDisjointSetDiff : Type _ := Σ A : Type, Σ s : Set A, Σ t : Set A, Σ _h : PLift (s ⊆ t), ↥t
noncomputable abbrev JBDisjointSetDiffProperty (x : JBDisjointSetDiff) : Prop := by
  classical
  rcases x with ⟨A,s,t,h,x⟩
  exact let e := Equiv.Set.sumDiffSubset h.down; e (e.symm x) = x
/-- an element of (↥s ⊕ ↥t) with its parameters -/
abbrev JBDisjointFiniteunion : Type _ := Σ A : Type, Σ s : Finset A, Σ t : Finset A, Σ _h : PLift (Disjoint s t), (↥s ⊕ ↥t)
noncomputable abbrev JBDisjointFiniteunionProperty (x : JBDisjointFiniteunion) : Prop := by
  classical
  rcases x with ⟨A,s,t,h,x⟩
  exact let e := Equiv.Finset.union s t h.down; e.symm (e x) = x
/-- an element of (↥s ⊕ ↥t) with its parameters -/
abbrev JBDisjointFinitedisjUnionEquiv : Type _ := Σ A : Type, Σ s : Finset A, Σ t : Finset A, Σ _h : PLift (Disjoint s t), (↥s ⊕ ↥t)
noncomputable abbrev JBDisjointFinitedisjUnionEquivProperty (x : JBDisjointFinitedisjUnionEquiv) : Prop := by
  classical
  rcases x with ⟨A,s,t,h,x⟩
  exact let e := Equiv.Finset.disjUnionEquiv s t h.down; e.symm (e x) = x
/-- two elements of A ⊕ B over preorders -/
abbrev JBOrderedSumSwap : Type _ := Σ A : Type, Σ _a : Preorder A, Σ B : Type, Σ _b : Preorder B, (A ⊕ B) × (A ⊕ B)
noncomputable abbrev JBOrderedSumSwapProperty (x : JBOrderedSumSwap) : Prop := by
  rcases x with ⟨A,a,B,b,x,y⟩
  exact letI := a; letI := b; let f := OrderIso.sumComm A B; f x ≤ f y ↔ x ≤ y
/-- two elements of (A ⊕ B) ⊕ C over preorders -/
abbrev JBOrderedSumAssoc : Type _ := Σ A : Type, Σ _a : Preorder A, Σ B : Type, Σ _b : Preorder B, Σ C : Type, Σ _c : Preorder C, ((A ⊕ B) ⊕ C) × ((A ⊕ B) ⊕ C)
noncomputable abbrev JBOrderedSumAssocProperty (x : JBOrderedSumAssoc) : Prop := by
  rcases x with ⟨A,a,B,b,C,c,x,y⟩
  exact letI := a; letI := b; letI := c; let f := OrderIso.sumAssoc A B C; f x ≤ f y ↔ x ≤ y
/-- two elements of OrderDual (A ⊕ B) over preorders -/
abbrev JBOrderedSumDual : Type _ := Σ A : Type, Σ _a : Preorder A, Σ B : Type, Σ _b : Preorder B, (OrderDual (A ⊕ B)) × (OrderDual (A ⊕ B))
noncomputable abbrev JBOrderedSumDualProperty (x : JBOrderedSumDual) : Prop := by
  rcases x with ⟨A,a,B,b,x,y⟩
  exact letI := a; letI := b; let f := OrderIso.sumDualDistrib A B; f x ≤ f y ↔ x ≤ y
/-- two elements of Lex (Lex (A ⊕ B) ⊕ C) over preorders -/
abbrev JBOrderedLexAssoc : Type _ := Σ A : Type, Σ _a : Preorder A, Σ B : Type, Σ _b : Preorder B, Σ C : Type, Σ _c : Preorder C, (Lex (Lex (A ⊕ B) ⊕ C)) × (Lex (Lex (A ⊕ B) ⊕ C))
noncomputable abbrev JBOrderedLexAssocProperty (x : JBOrderedLexAssoc) : Prop := by
  rcases x with ⟨A,a,B,b,C,c,x,y⟩
  exact letI := a; letI := b; letI := c; let f := OrderIso.sumLexAssoc A B C; f x ≤ f y ↔ x ≤ y
/-- two elements of OrderDual (Lex (A ⊕ B)) over preorders -/
abbrev JBOrderedLexDual : Type _ := Σ A : Type, Σ _a : Preorder A, Σ B : Type, Σ _b : Preorder B, (OrderDual (Lex (A ⊕ B))) × (OrderDual (Lex (A ⊕ B)))
noncomputable abbrev JBOrderedLexDualProperty (x : JBOrderedLexDual) : Prop := by
  rcases x with ⟨A,a,B,b,x,y⟩
  exact letI := a; letI := b; let f := OrderIso.sumLexDualAntidistrib A B; f x ≤ f y ↔ x ≤ y
/-- two elements of Lex (Empty ⊕ A) over preorders -/
abbrev JBOrderedLexLeft : Type _ := Σ A : Type, Σ _a : Preorder A, (Lex (Empty ⊕ A)) × (Lex (Empty ⊕ A))
noncomputable abbrev JBOrderedLexLeftProperty (x : JBOrderedLexLeft) : Prop := by
  rcases x with ⟨A,a,x,y⟩
  exact letI := a; let f := (OrderIso.emptySumLex (α := A) (β := Empty)); f x ≤ f y ↔ x ≤ y
/-- two elements of Lex (A ⊕ Empty) over preorders -/
abbrev JBOrderedLexRight : Type _ := Σ A : Type, Σ _a : Preorder A, (Lex (A ⊕ Empty)) × (Lex (A ⊕ Empty))
noncomputable abbrev JBOrderedLexRightProperty (x : JBOrderedLexRight) : Prop := by
  rcases x with ⟨A,a,x,y⟩
  exact letI := a; let f := (OrderIso.sumLexEmpty (α := A) (β := Empty)); f x ≤ f y ↔ x ≤ y
/-- an unordered pair allowing repetition -/
abbrev JBPairMultiset : Type _ := Σ A : Type, Sym2 A
noncomputable abbrev JBPairMultisetProperty (x : JBPairMultiset) : Prop := by
  rcases x with ⟨A,x⟩
  exact let e := Sym2.equivMultiset A; e.symm (e x) = x
/-- an unordered pair in a linearly ordered type -/
abbrev JBPairSorted : Type _ := Σ A : Type, Σ _o : LinearOrder A, Sym2 A
noncomputable abbrev JBPairSortedProperty (x : JBPairSorted) : Prop := by
  rcases x with ⟨A,o,x⟩
  exact letI := o; let e := (Sym2.sortEquiv (α := A)); e.symm (e x) = x
/-- an unordered pair whose entries agree -/
abbrev JBPairDiagonal : Type _ := Σ A : Type, {p : Sym2 A // p.IsDiag}
noncomputable abbrev JBPairDiagonalProperty (x : JBPairDiagonal) : Prop := by
  rcases x with ⟨A,x⟩
  exact let e := (Sym2.diagElemEquiv (α := A)); e.symm (e x) = x
/-- an anchor and two possible second entries -/
abbrev JBPairEmbedding : Type _ := Σ A : Type, A × A × A
noncomputable abbrev JBPairEmbeddingProperty (x : JBPairEmbedding) : Prop := by
  rcases x with ⟨A,a,b,c⟩
  exact Sym2.mkEmbedding a b = Sym2.mkEmbedding a c ↔ b = c
/-- an edge incident to a specified vertex in a graph with decidable equality of vertices -/
abbrev JBGraphIncidence : Type _ := Σ V : Type, Σ _d : DecidableEq V, Σ G : SimpleGraph V, Σ v : V, ↥(G.incidenceSet v)
noncomputable abbrev JBGraphIncidenceProperty (x : JBGraphIncidence) : Prop := by
  rcases x with ⟨V,d,G,v,x⟩
  exact letI := d; let e := G.incidenceSetEquivNeighborSet v; e.symm (e x) = x
/-- an edge of a disjoint sum of graphs -/
abbrev JBGraphSumEdge : Type _ := Σ V : Type, Σ W : Type, Σ G : SimpleGraph V, Σ H : SimpleGraph W, ↥(G.sum H).edgeSet
noncomputable abbrev JBGraphSumEdgeProperty (x : JBGraphSumEdge) : Prop := by
  rcases x with ⟨V,W,G,H,x⟩
  exact let e := (SimpleGraph.edgeSetSumEquiv (G := G) (H := H)); e.symm (e x) = x
/-- two graphs on a common vertex set -/
abbrev JBEdgeInclusion : Type _ := Σ V : Type, SimpleGraph V × SimpleGraph V
noncomputable abbrev JBEdgeInclusionProperty (x : JBEdgeInclusion) : Prop := by
  rcases x with ⟨V,G,H⟩
  exact SimpleGraph.edgeSetEmbedding V G ≤ SimpleGraph.edgeSetEmbedding V H ↔ G ≤ H
section NaturalIsomorphismAssemblyComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNaIsAsCoQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  F : C ⥤ D
  G : C ⥤ D
  i : ∀ X, F.obj X ≅ G.obj X
  w : ∀ {X Y} (f : X ⟶ Y), F.map f ≫ (i Y).hom = (i X).hom ≫ G.map f
abbrev JFNaIsAsCoQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNaIsAsCoQData C
open Classical in
noncomputable abbrev JFNaIsAsCoQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNaIsAsCoQInputOf C) : Prop := letI := S.d; ∀ X, (NatIso.ofComponents (F := S.F) (G := S.G) S.i S.w).hom.app X = (S.i X).hom
end NaturalIsomorphismAssemblyComponents
section CommaLeftComparisonArrows
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCoLeftCpArQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  E : Type
  [e : Leanify.Types.SmallCategory E]
  L : D ⥤ C
  M : D ⥤ C
  R : E ⥤ C
  α : L ⟶ M
  X : Comma M R
abbrev JFCoLeftCpArQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCoLeftCpArQData C
open Classical in
noncomputable abbrev JFCoLeftCpArQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCoLeftCpArQInputOf C) : Prop := letI := S.d; letI := S.e; ((Comma.mapLeft S.R S.α).obj S.X).hom = S.α.app S.X.left ≫ S.X.hom
end CommaLeftComparisonArrows
section CommaRightComparisonArrows
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCoRightCpArQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  E : Type
  [e : Leanify.Types.SmallCategory E]
  L : D ⥤ C
  R : E ⥤ C
  M : E ⥤ C
  α : R ⟶ M
  X : Comma L R
abbrev JFCoRightCpArQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCoRightCpArQData C
open Classical in
noncomputable abbrev JFCoRightCpArQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCoRightCpArQInputOf C) : Prop := letI := S.d; letI := S.e; ((Comma.mapRight S.L S.α).obj S.X).hom = S.X.hom ≫ S.α.app S.X.right
end CommaRightComparisonArrows
section DiscreteTransformationAssemblyValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFDiTrAsVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  J : Type
  F : Discrete J ⥤ C
  G : Discrete J ⥤ C
  f : ∀ j, F.obj j ⟶ G.obj j
  i : Discrete J
abbrev JFDiTrAsVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFDiTrAsVlQData C
open Classical in
noncomputable abbrev JFDiTrAsVlQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFDiTrAsVlQInputOf C) : S.F.obj S.i ⟶ S.G.obj S.i := (Discrete.natTrans (F := S.F) (G := S.G) S.f).app S.i
open Classical in
noncomputable abbrev JFDiTrAsVlQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFDiTrAsVlQInputOf C) : S.F.obj S.i ⟶ S.G.obj S.i := S.f S.i
end DiscreteTransformationAssemblyValues
section NaturalLimitComparisonRecoveries
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNaLimitCpReQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  F : D ⥤ C
  G : D ⥤ C
  [h : HasLimit F]
  [j : HasLimit G]
  α : F ≅ G
abbrev JFNaLimitCpReQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNaLimitCpReQData C
open Classical in
noncomputable abbrev JFNaLimitCpReQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNaLimitCpReQInputOf C) : Prop := letI := S.d; letI := S.h; letI := S.j; let e := Limits.HasLimit.isoOfNatIso S.α; e.hom ≫ e.inv = 𝟙 _
end NaturalLimitComparisonRecoveries
section NaturalColimitComparisonRecoveries
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNaColimitCpReQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  F : D ⥤ C
  G : D ⥤ C
  [h : HasColimit F]
  [j : HasColimit G]
  α : F ≅ G
abbrev JFNaColimitCpReQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNaColimitCpReQData C
open Classical in
noncomputable abbrev JFNaColimitCpReQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNaColimitCpReQInputOf C) : Prop := letI := S.d; letI := S.h; letI := S.j; let e := Limits.HasColimit.isoOfNatIso S.α; e.hom ≫ e.inv = 𝟙 _
end NaturalColimitComparisonRecoveries
section ExtendedConeLegValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFExConeLgVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  F : D ⥤ C
  T : Cone F
  X : C
  f : X ⟶ T.pt
abbrev JFExConeLgVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFExConeLgVlQData C
open Classical in
noncomputable abbrev JFExConeLgVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFExConeLgVlQInputOf C) : Prop := letI := S.d; ∀ j, (Limits.Cone.extend S.T S.f).π.app j = S.f ≫ S.T.π.app j
end ExtendedConeLegValues
section ExtendedCoconeLegValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFExCoconeLgVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  F : D ⥤ C
  T : Cocone F
  X : C
  f : T.pt ⟶ X
abbrev JFExCoconeLgVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFExCoconeLgVlQData C
open Classical in
noncomputable abbrev JFExCoconeLgVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFExCoconeLgVlQInputOf C) : Prop := letI := S.d; ∀ j, (Limits.Cocone.extend S.T S.f).ι.app j = S.T.ι.app j ≫ S.f
end ExtendedCoconeLegValues
section CosliceTriangleAssemblyValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCoTrAsVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  U : Under X
  V : Under X
  f : U.right ⟶ V.right
  w : U.hom ≫ f = V.hom
abbrev JFCoTrAsVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCoTrAsVlQData C
open Classical in
noncomputable abbrev JFCoTrAsVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCoTrAsVlQInputOf C) : Prop := (Under.homMk (U := S.U) (V := S.V) S.f S.w).right = S.f
end CosliceTriangleAssemblyValues
section ParallelPairDiagramGeneratorValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPaPaDiGeVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  Y : C
  f : X ⟶ Y
  g : X ⟶ Y
abbrev JFPaPaDiGeVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFPaPaDiGeVlQData C
open Classical in
noncomputable abbrev JFPaPaDiGeVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPaPaDiGeVlQInputOf C) : Prop := let F := parallelPair S.f S.g; F.map WalkingParallelPairHom.left = S.f ∧ F.map WalkingParallelPairHom.right = S.g ∧ ∀ X, F.map (WalkingParallelPairHom.id X) = 𝟙 _
end ParallelPairDiagramGeneratorValues
section ParallelFamilyDiagramGeneratorValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPaFaDiGeVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  J : Type
  X : C
  Y : C
  f : J → (X ⟶ Y)
abbrev JFPaFaDiGeVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFPaFaDiGeVlQData C
open Classical in
noncomputable abbrev JFPaFaDiGeVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPaFaDiGeVlQInputOf C) : Prop := let F := parallelFamily S.f; (∀ j, F.map (WalkingParallelFamily.Hom.line j) = S.f j) ∧ ∀ X, F.map (WalkingParallelFamily.Hom.id X) = 𝟙 _
end ParallelFamilyDiagramGeneratorValues
section ReflexivePairDiagramGeneratorValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFRePaDiGeVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  Y : C
  f : X ⟶ Y
  g : X ⟶ Y
  s : Y ⟶ X
  h : s ≫ f = 𝟙 Y
  k : s ≫ g = 𝟙 Y
abbrev JFRePaDiGeVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFRePaDiGeVlQData C
open Classical in
noncomputable abbrev JFRePaDiGeVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFRePaDiGeVlQInputOf C) : Prop := let F := reflexivePair S.f S.g S.s S.h S.k; F.map WalkingReflexivePair.Hom.reflexion = S.s ∧ F.map WalkingReflexivePair.Hom.leftCompReflexion = S.f ≫ S.s ∧ F.map WalkingReflexivePair.Hom.rightCompReflexion = S.g ≫ S.s ∧ ∀ X, F.map (WalkingReflexivePair.Hom.id X) = 𝟙 _
end ReflexivePairDiagramGeneratorValues
section MultispanDiagramGeneratorValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFMultispanDiGeVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  J : MultispanShape.{0,0}
  I : MultispanIndex J C
abbrev JFMultispanDiGeVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFMultispanDiGeVlQData C
open Classical in
noncomputable abbrev JFMultispanDiGeVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFMultispanDiGeVlQInputOf C) : Prop := let F := S.I.multispan; (∀ a : S.J.L, F.obj (WalkingMultispan.left a) = S.I.left a ∧ F.map (WalkingMultispan.Hom.fst a) = S.I.fst a ∧ F.map (WalkingMultispan.Hom.snd a) = S.I.snd a) ∧ ∀ X, F.map (WalkingMultispan.Hom.id X) = 𝟙 _
end MultispanDiagramGeneratorValues
section MulticospanDiagramGeneratorValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFMulticospanDiGeVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  J : MulticospanShape.{0,0}
  I : MulticospanIndex J C
abbrev JFMulticospanDiGeVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFMulticospanDiGeVlQData C
open Classical in
noncomputable abbrev JFMulticospanDiGeVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFMulticospanDiGeVlQInputOf C) : Prop := let F := S.I.multicospan; (∀ a : S.J.R, F.obj (WalkingMulticospan.right a) = S.I.right a ∧ F.map (WalkingMulticospan.Hom.fst a) = S.I.fst a ∧ F.map (WalkingMulticospan.Hom.snd a) = S.I.snd a) ∧ ∀ X, F.map (WalkingMulticospan.Hom.id X) = 𝟙 _
end MulticospanDiagramGeneratorValues
section JacobianDblOrdinateFormulas
open Classical
structure JFJacobianDblOrdFoQData (C : Type) [CommRing C] where
  W : WeierstrassCurve.Jacobian C
  P : Fin 3 → C
abbrev JFJacobianDblOrdFoQInputOf (C : Type) [CommRing C] := JFJacobianDblOrdFoQData C
open Classical in
noncomputable abbrev JFJacobianDblOrdFoQFirstOf {C : Type} [CommRing C] (S : JFJacobianDblOrdFoQInputOf C) : C := S.W.dblY S.P
open Classical in
noncomputable abbrev JFJacobianDblOrdFoQSecondOf {C : Type} [CommRing C] (S : JFJacobianDblOrdFoQInputOf C) : C := S.W.negY ![S.W.dblX S.P, S.W.negDblY S.P, S.W.dblZ S.P]
end JacobianDblOrdinateFormulas
section JacobianAddOrdinateFormulas
open Classical
structure JFJacobianAddOrdFoQData (C : Type) [CommRing C] where
  W : WeierstrassCurve.Jacobian C
  P : Fin 3 → C
  Q : Fin 3 → C
abbrev JFJacobianAddOrdFoQInputOf (C : Type) [CommRing C] := JFJacobianAddOrdFoQData C
open Classical in
noncomputable abbrev JFJacobianAddOrdFoQFirstOf {C : Type} [CommRing C] (S : JFJacobianAddOrdFoQInputOf C) : C := S.W.addY S.P S.Q
open Classical in
noncomputable abbrev JFJacobianAddOrdFoQSecondOf {C : Type} [CommRing C] (S : JFJacobianAddOrdFoQInputOf C) : C := S.W.negY ![S.W.addX S.P S.Q, S.W.negAddY S.P S.Q, WeierstrassCurve.Jacobian.addZ S.P S.Q]
end JacobianAddOrdinateFormulas
section ProjectiveDblOrdinateFormulas
open Classical
structure JFProjectiveDblOrdFoQData (C : Type) [CommRing C] where
  W : WeierstrassCurve.Projective C
  P : Fin 3 → C
abbrev JFProjectiveDblOrdFoQInputOf (C : Type) [CommRing C] := JFProjectiveDblOrdFoQData C
open Classical in
noncomputable abbrev JFProjectiveDblOrdFoQFirstOf {C : Type} [CommRing C] (S : JFProjectiveDblOrdFoQInputOf C) : C := S.W.dblY S.P
open Classical in
noncomputable abbrev JFProjectiveDblOrdFoQSecondOf {C : Type} [CommRing C] (S : JFProjectiveDblOrdFoQInputOf C) : C := S.W.negY ![S.W.dblX S.P, S.W.negDblY S.P, S.W.dblZ S.P]
end ProjectiveDblOrdinateFormulas
section ProjectiveAddOrdinateFormulas
open Classical
structure JFProjectiveAddOrdFoQData (C : Type) [CommRing C] where
  W : WeierstrassCurve.Projective C
  P : Fin 3 → C
  Q : Fin 3 → C
abbrev JFProjectiveAddOrdFoQInputOf (C : Type) [CommRing C] := JFProjectiveAddOrdFoQData C
open Classical in
noncomputable abbrev JFProjectiveAddOrdFoQFirstOf {C : Type} [CommRing C] (S : JFProjectiveAddOrdFoQInputOf C) : C := S.W.addY S.P S.Q
open Classical in
noncomputable abbrev JFProjectiveAddOrdFoQSecondOf {C : Type} [CommRing C] (S : JFProjectiveAddOrdFoQInputOf C) : C := S.W.negY ![S.W.addX S.P S.Q, S.W.negAddY S.P S.Q, S.W.addZ S.P S.Q]
end ProjectiveAddOrdinateFormulas
section AffineChordOrdinateFormulas
open Classical
structure JFAfChOrFoQData (C : Type) [CommRing C] where
  W : WeierstrassCurve.Affine C
  X : C
  U : C
  Y : C
  m : C
abbrev JFAfChOrFoQInputOf (C : Type) [CommRing C] := JFAfChOrFoQData C
open Classical in
noncomputable abbrev JFAfChOrFoQFirstOf {C : Type} [CommRing C] (S : JFAfChOrFoQInputOf C) : C := S.W.addY S.X S.U S.Y S.m
open Classical in
noncomputable abbrev JFAfChOrFoQSecondOf {C : Type} [CommRing C] (S : JFAfChOrFoQInputOf C) : C := S.W.negY (S.W.addX S.X S.U S.m) (S.W.negAddY S.X S.U S.Y S.m)
end AffineChordOrdinateFormulas
section JacobianDoublingScaleValues
open Classical
structure JFJacobianDoScVlQData (C : Type) [CommRing C] where
  W : WeierstrassCurve.Jacobian C
  P : Fin 3 → C
abbrev JFJacobianDoScVlQInputOf (C : Type) [CommRing C] := JFJacobianDoScVlQData C
open Classical in
noncomputable abbrev JFJacobianDoScVlQFirstOf {C : Type} [CommRing C] (S : JFJacobianDoScVlQInputOf C) : C := S.W.dblU S.P
open Classical in
noncomputable abbrev JFJacobianDoScVlQSecondOf {C : Type} [CommRing C] (S : JFJacobianDoScVlQInputOf C) : C := S.W.a₁ * S.P 1 * S.P 2 - (3 * S.P 0 ^ 2 + 2 * S.W.a₂ * S.P 0 * S.P 2 ^ 2 + S.W.a₄ * S.P 2 ^ 4)
end JacobianDoublingScaleValues
section ProjectiveDoublingScaleValues
open Classical
structure JFProjectiveDoScVlQData (C : Type) [Field C] where
  W : WeierstrassCurve.Projective C
  P : Fin 3 → C
  h : P 2 ≠ 0
abbrev JFProjectiveDoScVlQInputOf (C : Type) [Field C] := JFProjectiveDoScVlQData C
open Classical in
noncomputable abbrev JFProjectiveDoScVlQFirstOf {C : Type} [Field C] (S : JFProjectiveDoScVlQInputOf C) : C := S.W.dblU S.P
open Classical in
noncomputable abbrev JFProjectiveDoScVlQSecondOf {C : Type} [Field C] (S : JFProjectiveDoScVlQInputOf C) : C := (S.W.a₁ * S.P 1 * S.P 2 - (3 * S.P 0 ^ 2 + 2 * S.W.a₂ * S.P 0 * S.P 2 + S.W.a₄ * S.P 2 ^ 2)) ^ 3 / S.P 2 ^ 2
end ProjectiveDoublingScaleValues
section JacobianAdditionScaleValues
open Classical
structure JFJacobianAdScVlQData (C : Type) [Field C] where
  P : Fin 3 → C
  Q : Fin 3 → C
  h : P 2 ≠ 0
  k : Q 2 ≠ 0
abbrev JFJacobianAdScVlQInputOf (C : Type) [Field C] := JFJacobianAdScVlQData C
open Classical in
noncomputable abbrev JFJacobianAdScVlQFirstOf {C : Type} [Field C] (S : JFJacobianAdScVlQInputOf C) : C := WeierstrassCurve.Jacobian.addU S.P S.Q * (S.P 2 * S.Q 2)
open Classical in
noncomputable abbrev JFJacobianAdScVlQSecondOf {C : Type} [Field C] (S : JFJacobianAdScVlQInputOf C) : C := -(S.P 1 * S.Q 2 ^ 3 - S.Q 1 * S.P 2 ^ 3)
end JacobianAdditionScaleValues
section ProjectiveAdditionScaleValues
open Classical
structure JFProjectiveAdScVlQData (C : Type) [Field C] where
  P : Fin 3 → C
  Q : Fin 3 → C
  h : P 2 ≠ 0
  k : Q 2 ≠ 0
abbrev JFProjectiveAdScVlQInputOf (C : Type) [Field C] := JFProjectiveAdScVlQData C
open Classical in
noncomputable abbrev JFProjectiveAdScVlQFirstOf {C : Type} [Field C] (S : JFProjectiveAdScVlQInputOf C) : C := WeierstrassCurve.Projective.addU S.P S.Q * (S.P 2 * S.Q 2)
open Classical in
noncomputable abbrev JFProjectiveAdScVlQSecondOf {C : Type} [Field C] (S : JFProjectiveAdScVlQInputOf C) : C := -(S.P 1 * S.Q 2 - S.Q 1 * S.P 2) ^ 3
end ProjectiveAdditionScaleValues
section OpenImmersionSectionRecoveries
open CategoryTheory CategoryTheory.Limits Opposite
structure JFOpImSectionReQInputOf where
  X : AlgebraicGeometry.Scheme.{0}
  Y : AlgebraicGeometry.Scheme.{0}
  f : X ⟶ Y
  [h : AlgebraicGeometry.IsOpenImmersion f]
  U : X.Opens
open Classical in
noncomputable abbrev JFOpImSectionReQLawOf (S : JFOpImSectionReQInputOf) : Prop := letI := S.h; let i := AlgebraicGeometry.Scheme.Hom.appIso S.f S.U; i.hom ≫ i.inv = 𝟙 _
end OpenImmersionSectionRecoveries
section OpenImmersionImageRecoveries
open CategoryTheory CategoryTheory.Limits Opposite
structure JFOpImImageReQInputOf where
  X : AlgebraicGeometry.Scheme.{0}
  Y : AlgebraicGeometry.Scheme.{0}
  f : X ⟶ Y
  [h : AlgebraicGeometry.IsOpenImmersion f]
  U : X.Opens
open Classical in
noncomputable abbrev JFOpImImageReQLawOf (S : JFOpImImageReQInputOf) : Prop := letI := S.h; let i := AlgebraicGeometry.Scheme.Hom.isoImage S.f S.U; i.hom ≫ i.inv = 𝟙 _
end OpenImmersionImageRecoveries
section OpenImmersionGlobalSectionRecoveries
open CategoryTheory CategoryTheory.Limits Opposite
structure JFOpImGlobalSectionReQInputOf where
  X : AlgebraicGeometry.Scheme.{0}
  Y : AlgebraicGeometry.Scheme.{0}
  f : X ⟶ Y
  [h : AlgebraicGeometry.IsOpenImmersion f]
  U : Y.Opens
open Classical in
noncomputable abbrev JFOpImGlobalSectionReQLawOf (S : JFOpImGlobalSectionReQInputOf) : Prop := letI := S.h; let i := AlgebraicGeometry.IsOpenImmersion.ΓIso S.f S.U; i.hom ≫ i.inv = 𝟙 _
end OpenImmersionGlobalSectionRecoveries
section OpenImmersionModuleSectionRecoveries
open CategoryTheory CategoryTheory.Limits Opposite
structure JFOpImModuleSectionReQInputOf where
  X : AlgebraicGeometry.Scheme.{0}
  Y : AlgebraicGeometry.Scheme.{0}
  f : X ⟶ Y
  [h : AlgebraicGeometry.IsOpenImmersion f]
  M : Y.Modules
  U : X.Opens
open Classical in
noncomputable abbrev JFOpImModuleSectionReQLawOf (S : JFOpImModuleSectionReQInputOf) : Prop := letI := S.h; let i := AlgebraicGeometry.Scheme.Modules.restrictAppIso S.f S.M S.U; i.hom ≫ i.inv = 𝟙 _
end OpenImmersionModuleSectionRecoveries
section ModuleComplexCycleFactorizations
open CategoryTheory CategoryTheory.Limits Opposite
structure JFMoCoCyFcQInputOf where
  R : Type
  [r : Ring R]
  T : ShortComplex (ModuleCat.{0} R)
open Classical in
noncomputable abbrev JFMoCoCyFcQLawOf (S : JFMoCoCyFcQInputOf) : Prop := letI := S.r; (ShortComplex.moduleCatLeftHomologyData S.T).f'.hom = S.T.moduleCatToCycles
end ModuleComplexCycleFactorizations

section
structure JBObliqueComparisonOf (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  K : Submodule ℝ E
  L : Submodule ℝ E
  h : Submodule.IsTopCompl K L
  hp : K.HasOrthogonalProjection
  x : E
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
noncomputable abbrev JBObliqueComparisonPointOf (z : JBObliqueComparisonOf E) : E :=
  (z.K.projectionOntoL z.L z.h z.x : E)
noncomputable abbrev JBObliqueComparisonAmbientOf (z : JBObliqueComparisonOf E) : E :=
  z.K.projectionL z.L z.h z.x
noncomputable abbrev JBObliqueComparisonSplitOf (z : JBObliqueComparisonOf E) : Prop :=
  z.K.projectionL z.L z.h z.x + z.L.projectionL z.K z.h.symm z.x = z.x
noncomputable abbrev JBObliqueComparisonOrthogonalOf (z : JBObliqueComparisonOf E) : E :=
  let _ := z.hp
  (z.K.orthogonalProjectionOnto z.x : E)
noncomputable abbrev JBObliqueComparisonAlongOf (z : JBObliqueComparisonOf E) : E :=
  let _ := z.hp
  z.K.projectionL z.K.orthogonal z.K.isTopCompl_orthogonal z.x
noncomputable abbrev JBObliqueComparisonNormOf (z : JBObliqueComparisonOf E) : Prop :=
  let _ := z.hp
  ‖z.K.orthogonalProjectionOnto‖ ≤ 1
noncomputable abbrev JBObliqueComparisonKernelOf (z : JBObliqueComparisonOf E) : Prop :=
  let _ := z.hp
  z.K.orthogonalProjectionOnto.ker = z.K.orthogonal

end
section
abbrev JBBoundedOperatorOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] := E →L[ℝ] E
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBBoundedOperatorFirstOf (f g : JBBoundedOperatorOf E) : JBBoundedOperatorOf E :=
  (ContinuousLinearMap.fst ℝ E E).comp (f.prod g)
noncomputable abbrev JBBoundedOperatorSecondOf (f g : JBBoundedOperatorOf E) : JBBoundedOperatorOf E :=
  (ContinuousLinearMap.snd ℝ E E).comp (f.prod g)
noncomputable abbrev JBBoundedOperatorLeftOf (f g : JBBoundedOperatorOf E) : JBBoundedOperatorOf E :=
  (f.coprod g).comp (ContinuousLinearMap.inl ℝ E E)
noncomputable abbrev JBBoundedOperatorRightOf (f g : JBBoundedOperatorOf E) : JBBoundedOperatorOf E :=
  (f.coprod g).comp (ContinuousLinearMap.inr ℝ E E)
noncomputable abbrev JBBoundedOperatorDiagonalOf (f g : JBBoundedOperatorOf E) : JBBoundedOperatorOf E :=
  (ContinuousLinearMap.fst ℝ E E).comp ((f.prodMap g).comp ((ContinuousLinearMap.id ℝ E).prod (ContinuousLinearMap.id ℝ E)))
noncomputable abbrev JBBoundedOperatorIdempotentOf (f : JBBoundedOperatorOf E) : Prop :=
  f.comp f = f

end
section
open scoped Classical
structure JBOperatorFamilyOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  I : Type
  T : I → E →L[ℝ] E
  i : I
  x : E
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBOperatorFamilyPointOf (z : JBOperatorFamilyOf E) : E :=
  (ContinuousLinearMap.proj z.i : (z.I → E) →L[ℝ] E) ((ContinuousLinearMap.pi z.T) z.x)
noncomputable abbrev JBOperatorFamilyBaseOf (z : JBOperatorFamilyOf E) : E :=
  z.T z.i z.x
noncomputable abbrev JBOperatorFamilyRecoverOf (z : JBOperatorFamilyOf E) : Prop :=
  (ContinuousLinearMap.proj z.i : (z.I → E) →L[ℝ] E).comp (ContinuousLinearMap.pi z.T) = z.T z.i
noncomputable abbrev JBOperatorFamilySingleOf (z : JBOperatorFamilyOf E) : E :=
  (ContinuousLinearMap.proj z.i : (z.I → E) →L[ℝ] E) ((ContinuousLinearMap.single ℝ (fun _ : z.I => E) z.i) z.x)
noncomputable abbrev JBOperatorFamilyVectorOf (z : JBOperatorFamilyOf E) : E :=
  z.x
noncomputable abbrev JBOperatorFamilyLeftOf (z : JBOperatorFamilyOf E) : Prop :=
  Function.LeftInverse (ContinuousLinearMap.proj z.i : (z.I → E) →L[ℝ] E) (ContinuousLinearMap.single ℝ (fun _ : z.I => E) z.i)

end
section
structure JBOuterOperatorOf (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  x : E
  y : E
  t : E
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
noncomputable abbrev JBOuterOperatorPointOf (z : JBOuterOperatorOf E) : E :=
  (InnerProductSpace.rankOne ℝ z.x z.y) z.t
noncomputable abbrev JBOuterOperatorScaledOf (z : JBOuterOperatorOf E) : E :=
  innerₛₗ ℝ z.y z.t • z.x
noncomputable abbrev JBOuterOperatorFactorOf (z : JBOuterOperatorOf E) : Prop :=
  (InnerProductSpace.rankOne ℝ z.x z.y) = ((innerSL ℝ z.y).smulRight z.x)
noncomputable abbrev JBOuterOperatorSpanOf (z : JBOuterOperatorOf E) : E :=
  ContinuousLinearMap.toSpanSingleton ℝ z.x (innerₛₗ ℝ z.y z.t)
noncomputable abbrev JBOuterOperatorBilinearOf (z : JBOuterOperatorOf E) : Prop :=
  (innerSL ℝ (E := E)).toLinearMap₁₂ z.y z.t = innerₛₗ ℝ z.y z.t

end
section
structure JBPositiveExtensionOf (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  T : E →ₗ[ℝ] E
  C : ℝ
  h : ∀ x, ‖T x‖ ≤ C * ‖x‖
  p : T.IsPositive
  x : E
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
noncomputable abbrev JBPositiveExtensionPointOf (z : JBPositiveExtensionOf E) : ℝ :=
  (z.T.mkContinuous z.C z.h).reApplyInnerSelf z.x
noncomputable abbrev JBPositiveExtensionBaseOf (z : JBPositiveExtensionOf E) : ℝ :=
  innerₛₗ ℝ (z.T z.x) z.x
noncomputable abbrev JBPositiveExtensionSignOf (z : JBPositiveExtensionOf E) : Prop :=
  0 ≤ (z.T.mkContinuous z.C z.h).reApplyInnerSelf z.x
noncomputable abbrev JBPositiveExtensionPositiveOf (z : JBPositiveExtensionOf E) : Prop :=
  (ContinuousLinearMap.mk z.T (z.T.mkContinuous z.C z.h).continuous).IsPositive
noncomputable abbrev JBPositiveExtensionSameOf (z : JBPositiveExtensionOf E) : Prop :=
  (ContinuousLinearMap.mk z.T (z.T.mkContinuous z.C z.h).continuous) = (z.T.mkContinuous z.C z.h)

end
section
structure JBMonotoneIterationOf (E : Type) [CompleteLattice E] where
  f : E → E
  h : Monotone f
variable {E : Type} [CompleteLattice E]
noncomputable abbrev JBMonotoneIterationPointOf (z : JBMonotoneIterationOf E) : E :=
  z.f (OrderHom.mk z.f z.h).lfp
noncomputable abbrev JBMonotoneIterationLeastOf (z : JBMonotoneIterationOf E) : E :=
  (OrderHom.mk z.f z.h).lfp
noncomputable abbrev JBMonotoneIterationMinimumOf (z : JBMonotoneIterationOf E) : Prop :=
  ∀ x, z.f x ≤ x → (OrderHom.mk z.f z.h).lfp ≤ x
noncomputable abbrev JBMonotoneIterationGreatOf (z : JBMonotoneIterationOf E) : E :=
  z.f (OrderHom.mk z.f z.h).gfp
noncomputable abbrev JBMonotoneIterationGreatestOf (z : JBMonotoneIterationOf E) : E :=
  (OrderHom.mk z.f z.h).gfp
noncomputable abbrev JBMonotoneIterationBoundOf (z : JBMonotoneIterationOf E) : Prop :=
  (OrderHom.mk z.f z.h).lfp ≤ (OrderHom.mk z.f z.h).gfp
noncomputable abbrev JBMonotoneIterationIdentityOf (z : JBMonotoneIterationOf E) : Prop :=
  (OrderHom.id : E →o E).comp (OrderHom.ofClass (OrderHom.mk z.f z.h)) = (OrderHom.mk z.f z.h)

end
section
structure JBBoundedMorphismOf (E : Type) [CompleteLattice E] where
  f : E → E
  sup : ∀ a b, f (a ⊔ b) = f a ⊔ f b
  inf : ∀ a b, f (a ⊓ b) = f a ⊓ f b
  top : f ⊤ = ⊤
  bot : f ⊥ = ⊥
  x : E
  y : E
variable {E : Type} [CompleteLattice E]
noncomputable abbrev JBBoundedMorphismPointOf (z : JBBoundedMorphismOf E) : E :=
  (SupHom.mk z.f z.sup) (z.x ⊔ z.y)
noncomputable abbrev JBBoundedMorphismJoinOf (z : JBBoundedMorphismOf E) : E :=
  (LatticeHom.mk (SupHom.mk z.f z.sup) z.inf) z.x ⊔ (LatticeHom.mk (SupHom.mk z.f z.sup) z.inf) z.y
noncomputable abbrev JBBoundedMorphismMeetOf (z : JBBoundedMorphismOf E) : E :=
  (InfHom.mk z.f z.inf) (z.x ⊓ z.y)
noncomputable abbrev JBBoundedMorphismInfOf (z : JBBoundedMorphismOf E) : E :=
  (LatticeHom.mk (SupHom.mk z.f z.sup) z.inf) z.x ⊓ (LatticeHom.mk (SupHom.mk z.f z.sup) z.inf) z.y
noncomputable abbrev JBBoundedMorphismMonotoneOf (z : JBBoundedMorphismOf E) : Prop :=
  Monotone (OrderHom.ofClass (BoundedLatticeHom.mk (LatticeHom.mk (SupHom.mk z.f z.sup) z.inf) z.top z.bot))
noncomputable abbrev JBBoundedMorphismBottomOf (z : JBBoundedMorphismOf E) : Prop :=
  (SupBotHom.mk (SupHom.mk z.f z.sup) z.bot) ⊥ = (BotHom.mk z.f z.bot) ⊥
noncomputable abbrev JBBoundedMorphismTopOf (z : JBBoundedMorphismOf E) : Prop :=
  (InfTopHom.mk (InfHom.mk z.f z.inf) z.top) ⊤ = (TopHom.mk z.f z.top) ⊤
noncomputable abbrev JBBoundedMorphismBothOf (z : JBBoundedMorphismOf E) : Prop :=
  (BoundedLatticeHom.mk (LatticeHom.mk (SupHom.mk z.f z.sup) z.inf) z.top z.bot) ⊥ = ⊥ ∧ (BoundedLatticeHom.mk (LatticeHom.mk (SupHom.mk z.f z.sup) z.inf) z.top z.bot) ⊤ = ⊤

end
section
structure JBCompleteMorphismOf (E : Type) [CompleteLattice E] where
  f : E → E
  sup : ∀ s : Set E, f (sSup s) = sSup (f '' s)
  inf : ∀ s : Set E, f (sInf s) = sInf (f '' s)
  meet : ∀ a b, f (a ⊓ b) = f a ⊓ f b
  top : f ⊤ = ⊤
  S : Set E
variable {E : Type} [CompleteLattice E]
noncomputable abbrev JBCompleteMorphismPointOf (z : JBCompleteMorphismOf E) : E :=
  (sSupHom.mk z.f z.sup) (sSup z.S)
noncomputable abbrev JBCompleteMorphismFrameOf (z : JBCompleteMorphismOf E) : E :=
  sSup ((FrameHom.mk (InfTopHom.mk (InfHom.mk z.f z.meet) z.top) z.sup) '' z.S)
noncomputable abbrev JBCompleteMorphismMeetOf (z : JBCompleteMorphismOf E) : E :=
  (sInfHom.mk z.f z.inf) (sInf z.S)
noncomputable abbrev JBCompleteMorphismInfOf (z : JBCompleteMorphismOf E) : E :=
  sInf ((CompleteLatticeHom.mk (sInfHom.mk z.f z.inf) z.sup) '' z.S)
noncomputable abbrev JBCompleteMorphismFrameTopOf (z : JBCompleteMorphismOf E) : Prop :=
  (FrameHom.mk (InfTopHom.mk (InfHom.mk z.f z.meet) z.top) z.sup) ⊤ = ⊤
noncomputable abbrev JBCompleteMorphismEmptyOf (z : JBCompleteMorphismOf E) : Prop :=
  (CompleteLatticeHom.mk (sInfHom.mk z.f z.inf) z.sup) ⊥ = ⊥

end
section
open CategoryTheory CategoryTheory.Limits
noncomputable abbrev RingCongruenceZeroIdeal {X : Type} [Ring X] (x : ChosenRingCongruence X) : ChosenTwoSidedIdeal X := TwoSidedIdeal.ofRingCon x
noncomputable abbrev CongruenceOfTwoSidedIdeal {X : Type} [Ring X] (x : ChosenTwoSidedIdeal X) : ChosenRingCongruence X := x.ringCon
end
noncomputable abbrev BinaryFreeAddMagmaLetter {X : Type} (x : X) : FreeAddMagma X := FreeAddMagma.of x
noncomputable abbrev BinaryFreeAddMagmaNode {X : Type} (x y : X) : FreeAddMagma X := FreeAddMagma.add (FreeAddMagma.of x) (FreeAddMagma.of y)
noncomputable abbrev BinaryFreeAddMagmaEval {X : Type} [Ring X] (x : FreeAddMagma X) : X := FreeAddMagma.lift id x
noncomputable abbrev BinaryFreeMagmaLetter {X : Type} (x : X) : FreeMagma X := FreeMagma.of x
noncomputable abbrev BinaryFreeMagmaNode {X : Type} (x y : X) : FreeMagma X := FreeMagma.mul (FreeMagma.of x) (FreeMagma.of y)
noncomputable abbrev BinaryFreeMagmaEval {X : Type} [Ring X] (x : FreeMagma X) : X := FreeMagma.lift id x
section
open CategoryTheory
/-- Two monoid homomorphisms with arbitrary sources and targets. -/
structure CartesianPairMonoidHomData where
  A : Type
  B : Type
  U : Type
  V : Type
  [a0 : Monoid A]
  [b0 : Monoid B]
  [u0 : Monoid U]
  [v0 : Monoid V]
  f : A →* U
  g : B →* V
/-- Pair of monoid homomorphisms. -/
noncomputable abbrev CartesianPairMonoidHomInput : Type 1 :=
  CartesianPairMonoidHomData
/-- Product arrow for monoid homomorphisms. -/
noncomputable abbrev CartesianPairMonoidHomOutput : Type 1 :=
  Σ x : CartesianPairMonoidHomData, letI := x.a0; letI := x.b0; letI := x.u0; letI := x.v0; (x.A × x.B) →* (x.U × x.V)
noncomputable abbrev CartesianPairMonoidHomCross (x : CartesianPairMonoidHomInput) : CartesianPairMonoidHomOutput := letI := x.a0; letI := x.b0; letI := x.u0; letI := x.v0; ⟨x,MonoidHom.prodMap x.f x.g⟩
noncomputable abbrev CartesianPairMonoidHomPair (x : CartesianPairMonoidHomInput) : CartesianPairMonoidHomOutput := letI := x.a0; letI := x.b0; letI := x.u0; letI := x.v0; ⟨x,MonoidHom.prod (MonoidHom.comp x.f (MonoidHom.fst x.A x.B)) (MonoidHom.comp x.g (MonoidHom.snd x.A x.B))⟩
/-- Endomorphism of the first monoid homomorphism domain. -/
noncomputable abbrev CartesianPairMonoidHominl : Type 1 :=
  Σ x : CartesianPairMonoidHomData, letI := x.a0; letI := x.b0; letI := x.u0; letI := x.v0; x.A →* x.A
noncomputable abbrev CartesianPairMonoidHominlRetract (x : CartesianPairMonoidHomInput) : CartesianPairMonoidHominl := letI := x.a0; letI := x.b0; letI := x.u0; letI := x.v0; ⟨x,MonoidHom.comp (MonoidHom.fst x.A x.B) (MonoidHom.inl x.A x.B)⟩
noncomputable abbrev CartesianPairMonoidHominlId (x : CartesianPairMonoidHomInput) : CartesianPairMonoidHominl := letI := x.a0; letI := x.b0; letI := x.u0; letI := x.v0; ⟨x,MonoidHom.id x.A⟩
/-- Endomorphism of the second monoid homomorphism domain. -/
noncomputable abbrev CartesianPairMonoidHominr : Type 1 :=
  Σ x : CartesianPairMonoidHomData, letI := x.a0; letI := x.b0; letI := x.u0; letI := x.v0; x.B →* x.B
noncomputable abbrev CartesianPairMonoidHominrRetract (x : CartesianPairMonoidHomInput) : CartesianPairMonoidHominr := letI := x.a0; letI := x.b0; letI := x.u0; letI := x.v0; ⟨x,MonoidHom.comp (MonoidHom.snd x.A x.B) (MonoidHom.inr x.A x.B)⟩
noncomputable abbrev CartesianPairMonoidHominrId (x : CartesianPairMonoidHomInput) : CartesianPairMonoidHominr := letI := x.a0; letI := x.b0; letI := x.u0; letI := x.v0; ⟨x,MonoidHom.id x.B⟩
/-- Two additive monoid homomorphisms with arbitrary sources and targets. -/
structure CartesianPairAddMonoidHomData where
  A : Type
  B : Type
  U : Type
  V : Type
  [a0 : AddMonoid A]
  [b0 : AddMonoid B]
  [u0 : AddMonoid U]
  [v0 : AddMonoid V]
  f : A →+ U
  g : B →+ V
/-- Pair of additive monoid homomorphisms. -/
noncomputable abbrev CartesianPairAddMonoidHomInput : Type 1 :=
  CartesianPairAddMonoidHomData
/-- Product arrow for additive monoid homomorphisms. -/
noncomputable abbrev CartesianPairAddMonoidHomOutput : Type 1 :=
  Σ x : CartesianPairAddMonoidHomData, letI := x.a0; letI := x.b0; letI := x.u0; letI := x.v0; (x.A × x.B) →+ (x.U × x.V)
noncomputable abbrev CartesianPairAddMonoidHomCross (x : CartesianPairAddMonoidHomInput) : CartesianPairAddMonoidHomOutput := letI := x.a0; letI := x.b0; letI := x.u0; letI := x.v0; ⟨x,AddMonoidHom.prodMap x.f x.g⟩
noncomputable abbrev CartesianPairAddMonoidHomPair (x : CartesianPairAddMonoidHomInput) : CartesianPairAddMonoidHomOutput := letI := x.a0; letI := x.b0; letI := x.u0; letI := x.v0; ⟨x,AddMonoidHom.prod (AddMonoidHom.comp x.f (AddMonoidHom.fst x.A x.B)) (AddMonoidHom.comp x.g (AddMonoidHom.snd x.A x.B))⟩
/-- Endomorphism of the first additive monoid homomorphism domain. -/
noncomputable abbrev CartesianPairAddMonoidHominl : Type 1 :=
  Σ x : CartesianPairAddMonoidHomData, letI := x.a0; letI := x.b0; letI := x.u0; letI := x.v0; x.A →+ x.A
noncomputable abbrev CartesianPairAddMonoidHominlRetract (x : CartesianPairAddMonoidHomInput) : CartesianPairAddMonoidHominl := letI := x.a0; letI := x.b0; letI := x.u0; letI := x.v0; ⟨x,AddMonoidHom.comp (AddMonoidHom.fst x.A x.B) (AddMonoidHom.inl x.A x.B)⟩
noncomputable abbrev CartesianPairAddMonoidHominlId (x : CartesianPairAddMonoidHomInput) : CartesianPairAddMonoidHominl := letI := x.a0; letI := x.b0; letI := x.u0; letI := x.v0; ⟨x,AddMonoidHom.id x.A⟩
/-- Endomorphism of the second additive monoid homomorphism domain. -/
noncomputable abbrev CartesianPairAddMonoidHominr : Type 1 :=
  Σ x : CartesianPairAddMonoidHomData, letI := x.a0; letI := x.b0; letI := x.u0; letI := x.v0; x.B →+ x.B
noncomputable abbrev CartesianPairAddMonoidHominrRetract (x : CartesianPairAddMonoidHomInput) : CartesianPairAddMonoidHominr := letI := x.a0; letI := x.b0; letI := x.u0; letI := x.v0; ⟨x,AddMonoidHom.comp (AddMonoidHom.snd x.A x.B) (AddMonoidHom.inr x.A x.B)⟩
noncomputable abbrev CartesianPairAddMonoidHominrId (x : CartesianPairAddMonoidHomInput) : CartesianPairAddMonoidHominr := letI := x.a0; letI := x.b0; letI := x.u0; letI := x.v0; ⟨x,AddMonoidHom.id x.B⟩
end
section
open CategoryTheory
/-- Two magma homomorphisms with arbitrary sources and targets. -/
structure CartesianPairMulHomData where
  A : Type
  B : Type
  U : Type
  V : Type
  [a0 : Mul A]
  [b0 : Mul B]
  [u0 : Mul U]
  [v0 : Mul V]
  f : A →ₙ* U
  g : B →ₙ* V
/-- Pair of magma homomorphisms. -/
noncomputable abbrev CartesianPairMulHomInput : Type 1 :=
  CartesianPairMulHomData
/-- Product arrow for magma homomorphisms. -/
noncomputable abbrev CartesianPairMulHomOutput : Type 1 :=
  Σ x : CartesianPairMulHomData, letI := x.a0; letI := x.b0; letI := x.u0; letI := x.v0; (x.A × x.B) →ₙ* (x.U × x.V)
noncomputable abbrev CartesianPairMulHomCross (x : CartesianPairMulHomInput) : CartesianPairMulHomOutput := letI := x.a0; letI := x.b0; letI := x.u0; letI := x.v0; ⟨x,MulHom.prodMap x.f x.g⟩
noncomputable abbrev CartesianPairMulHomPair (x : CartesianPairMulHomInput) : CartesianPairMulHomOutput := letI := x.a0; letI := x.b0; letI := x.u0; letI := x.v0; ⟨x,MulHom.prod (MulHom.comp x.f (MulHom.fst x.A x.B)) (MulHom.comp x.g (MulHom.snd x.A x.B))⟩
/-- Two additive magma homomorphisms with arbitrary sources and targets. -/
structure CartesianPairAddHomData where
  A : Type
  B : Type
  U : Type
  V : Type
  [a0 : Add A]
  [b0 : Add B]
  [u0 : Add U]
  [v0 : Add V]
  f : A →ₙ+ U
  g : B →ₙ+ V
/-- Pair of additive magma homomorphisms. -/
noncomputable abbrev CartesianPairAddHomInput : Type 1 :=
  CartesianPairAddHomData
/-- Product arrow for additive magma homomorphisms. -/
noncomputable abbrev CartesianPairAddHomOutput : Type 1 :=
  Σ x : CartesianPairAddHomData, letI := x.a0; letI := x.b0; letI := x.u0; letI := x.v0; (x.A × x.B) →ₙ+ (x.U × x.V)
noncomputable abbrev CartesianPairAddHomCross (x : CartesianPairAddHomInput) : CartesianPairAddHomOutput := letI := x.a0; letI := x.b0; letI := x.u0; letI := x.v0; ⟨x,AddHom.prodMap x.f x.g⟩
noncomputable abbrev CartesianPairAddHomPair (x : CartesianPairAddHomInput) : CartesianPairAddHomOutput := letI := x.a0; letI := x.b0; letI := x.u0; letI := x.v0; ⟨x,AddHom.prod (AddHom.comp x.f (AddHom.fst x.A x.B)) (AddHom.comp x.g (AddHom.snd x.A x.B))⟩
end
section
open CategoryTheory
/-- Two ring homomorphisms with arbitrary sources and targets. -/
structure CartesianPairRingHomData where
  A : Type
  B : Type
  U : Type
  V : Type
  [a0 : Ring A]
  [b0 : Ring B]
  [u0 : Ring U]
  [v0 : Ring V]
  f : A →+* U
  g : B →+* V
/-- Pair of ring homomorphisms. -/
noncomputable abbrev CartesianPairRingHomInput : Type 1 :=
  CartesianPairRingHomData
/-- Product arrow for ring homomorphisms. -/
noncomputable abbrev CartesianPairRingHomOutput : Type 1 :=
  Σ x : CartesianPairRingHomData, letI := x.a0; letI := x.b0; letI := x.u0; letI := x.v0; (x.A × x.B) →+* (x.U × x.V)
noncomputable abbrev CartesianPairRingHomCross (x : CartesianPairRingHomInput) : CartesianPairRingHomOutput := letI := x.a0; letI := x.b0; letI := x.u0; letI := x.v0; ⟨x,RingHom.prodMap x.f x.g⟩
noncomputable abbrev CartesianPairRingHomPair (x : CartesianPairRingHomInput) : CartesianPairRingHomOutput := letI := x.a0; letI := x.b0; letI := x.u0; letI := x.v0; ⟨x,RingHom.prod (RingHom.comp x.f (RingHom.fst x.A x.B)) (RingHom.comp x.g (RingHom.snd x.A x.B))⟩
/-- Two nonunital ring homomorphisms with arbitrary sources and targets. -/
structure CartesianPairNonUnitalRingHomData where
  A : Type
  B : Type
  U : Type
  V : Type
  [a0 : NonUnitalRing A]
  [b0 : NonUnitalRing B]
  [u0 : NonUnitalRing U]
  [v0 : NonUnitalRing V]
  f : A →ₙ+* U
  g : B →ₙ+* V
/-- Pair of nonunital ring homomorphisms. -/
noncomputable abbrev CartesianPairNonUnitalRingHomInput : Type 1 :=
  CartesianPairNonUnitalRingHomData
/-- Product arrow for nonunital ring homomorphisms. -/
noncomputable abbrev CartesianPairNonUnitalRingHomOutput : Type 1 :=
  Σ x : CartesianPairNonUnitalRingHomData, letI := x.a0; letI := x.b0; letI := x.u0; letI := x.v0; (x.A × x.B) →ₙ+* (x.U × x.V)
noncomputable abbrev CartesianPairNonUnitalRingHomCross (x : CartesianPairNonUnitalRingHomInput) : CartesianPairNonUnitalRingHomOutput := letI := x.a0; letI := x.b0; letI := x.u0; letI := x.v0; ⟨x,NonUnitalRingHom.prodMap x.f x.g⟩
noncomputable abbrev CartesianPairNonUnitalRingHomPair (x : CartesianPairNonUnitalRingHomInput) : CartesianPairNonUnitalRingHomOutput := letI := x.a0; letI := x.b0; letI := x.u0; letI := x.v0; ⟨x,NonUnitalRingHom.prod (NonUnitalRingHom.comp x.f (NonUnitalRingHom.fst x.A x.B)) (NonUnitalRingHom.comp x.g (NonUnitalRingHom.snd x.A x.B))⟩
end
section
open CategoryTheory
/-- Two linear maps with arbitrary sources and targets. -/
structure CartesianPairLinearMapData where
  R : Type
  [r : Ring R]
  A : Type
  B : Type
  U : Type
  V : Type
  [a0 : AddCommGroup A]
  [b0 : AddCommGroup B]
  [u0 : AddCommGroup U]
  [v0 : AddCommGroup V]
  [a1 : Module R A]
  [b1 : Module R B]
  [u1 : Module R U]
  [v1 : Module R V]
  f : A →ₗ[R] U
  g : B →ₗ[R] V
/-- Pair of linear maps. -/
noncomputable abbrev CartesianPairLinearMapInput : Type 1 :=
  CartesianPairLinearMapData
/-- Product arrow for linear maps. -/
noncomputable abbrev CartesianPairLinearMapOutput : Type 1 :=
  Σ x : CartesianPairLinearMapData, letI := x.r; letI := x.a0; letI := x.b0; letI := x.u0; letI := x.v0; letI := x.a1; letI := x.b1; letI := x.u1; letI := x.v1; (x.A × x.B) →ₗ[x.R] (x.U × x.V)
noncomputable abbrev CartesianPairLinearMapCross (x : CartesianPairLinearMapInput) : CartesianPairLinearMapOutput := letI := x.r; letI := x.a0; letI := x.b0; letI := x.u0; letI := x.v0; letI := x.a1; letI := x.b1; letI := x.u1; letI := x.v1; ⟨x,LinearMap.prodMap x.f x.g⟩
noncomputable abbrev CartesianPairLinearMapPair (x : CartesianPairLinearMapInput) : CartesianPairLinearMapOutput := letI := x.r; letI := x.a0; letI := x.b0; letI := x.u0; letI := x.v0; letI := x.a1; letI := x.b1; letI := x.u1; letI := x.v1; ⟨x,LinearMap.prod (LinearMap.comp x.f (LinearMap.fst x.R x.A x.B)) (LinearMap.comp x.g (LinearMap.snd x.R x.A x.B))⟩
/-- Two algebra homomorphisms with arbitrary sources and targets. -/
structure CartesianPairAlgHomData where
  R : Type
  [r : CommRing R]
  A : Type
  B : Type
  U : Type
  V : Type
  [a0 : Ring A]
  [b0 : Ring B]
  [u0 : Ring U]
  [v0 : Ring V]
  [a1 : Algebra R A]
  [b1 : Algebra R B]
  [u1 : Algebra R U]
  [v1 : Algebra R V]
  f : A →ₐ[R] U
  g : B →ₐ[R] V
/-- Pair of algebra homomorphisms. -/
noncomputable abbrev CartesianPairAlgHomInput : Type 1 :=
  CartesianPairAlgHomData
/-- Product arrow for algebra homomorphisms. -/
noncomputable abbrev CartesianPairAlgHomOutput : Type 1 :=
  Σ x : CartesianPairAlgHomData, letI := x.r; letI := x.a0; letI := x.b0; letI := x.u0; letI := x.v0; letI := x.a1; letI := x.b1; letI := x.u1; letI := x.v1; (x.A × x.B) →ₐ[x.R] (x.U × x.V)
noncomputable abbrev CartesianPairAlgHomCross (x : CartesianPairAlgHomInput) : CartesianPairAlgHomOutput := letI := x.r; letI := x.a0; letI := x.b0; letI := x.u0; letI := x.v0; letI := x.a1; letI := x.b1; letI := x.u1; letI := x.v1; ⟨x,AlgHom.prodMap x.f x.g⟩
noncomputable abbrev CartesianPairAlgHomPair (x : CartesianPairAlgHomInput) : CartesianPairAlgHomOutput := letI := x.r; letI := x.a0; letI := x.b0; letI := x.u0; letI := x.v0; letI := x.a1; letI := x.b1; letI := x.u1; letI := x.v1; ⟨x,AlgHom.prod (AlgHom.comp x.f (AlgHom.fst x.R x.A x.B)) (AlgHom.comp x.g (AlgHom.snd x.R x.A x.B))⟩
end
section
open CategoryTheory
/-- Two Lie algebra homomorphisms with arbitrary sources and targets. -/
structure CartesianPairLieHomData where
  R : Type
  [r : CommRing R]
  A : Type
  B : Type
  U : Type
  V : Type
  [a0 : LieRing A]
  [b0 : LieRing B]
  [u0 : LieRing U]
  [v0 : LieRing V]
  [a1 : LieAlgebra R A]
  [b1 : LieAlgebra R B]
  [u1 : LieAlgebra R U]
  [v1 : LieAlgebra R V]
  f : A →ₗ⁅R⁆ U
  g : B →ₗ⁅R⁆ V
/-- Pair of Lie algebra homomorphisms. -/
noncomputable abbrev CartesianPairLieHomInput : Type 1 :=
  CartesianPairLieHomData
/-- Product arrow for Lie algebra homomorphisms. -/
noncomputable abbrev CartesianPairLieHomOutput : Type 1 :=
  Σ x : CartesianPairLieHomData, letI := x.r; letI := x.a0; letI := x.b0; letI := x.u0; letI := x.v0; letI := x.a1; letI := x.b1; letI := x.u1; letI := x.v1; (x.A × x.B) →ₗ⁅x.R⁆ (x.U × x.V)
noncomputable abbrev CartesianPairLieHomCross (x : CartesianPairLieHomInput) : CartesianPairLieHomOutput := letI := x.r; letI := x.a0; letI := x.b0; letI := x.u0; letI := x.v0; letI := x.a1; letI := x.b1; letI := x.u1; letI := x.v1; ⟨x,LieHom.prodMap x.f x.g⟩
noncomputable abbrev CartesianPairLieHomPair (x : CartesianPairLieHomInput) : CartesianPairLieHomOutput := letI := x.r; letI := x.a0; letI := x.b0; letI := x.u0; letI := x.v0; letI := x.a1; letI := x.b1; letI := x.u1; letI := x.v1; ⟨x,LieHom.prod (LieHom.comp x.f (LieHom.fst x.R x.A x.B)) (LieHom.comp x.g (LieHom.snd x.R x.A x.B))⟩
/-- Endomorphism of the first Lie algebra homomorphism domain. -/
noncomputable abbrev CartesianPairLieHominl : Type 1 :=
  Σ x : CartesianPairLieHomData, letI := x.r; letI := x.a0; letI := x.b0; letI := x.u0; letI := x.v0; letI := x.a1; letI := x.b1; letI := x.u1; letI := x.v1; x.A →ₗ⁅x.R⁆ x.A
noncomputable abbrev CartesianPairLieHominlRetract (x : CartesianPairLieHomInput) : CartesianPairLieHominl := letI := x.r; letI := x.a0; letI := x.b0; letI := x.u0; letI := x.v0; letI := x.a1; letI := x.b1; letI := x.u1; letI := x.v1; ⟨x,LieHom.comp (LieHom.fst x.R x.A x.B) (LieHom.inl x.R x.A x.B)⟩
noncomputable abbrev CartesianPairLieHominlId (x : CartesianPairLieHomInput) : CartesianPairLieHominl := letI := x.r; letI := x.a0; letI := x.b0; letI := x.u0; letI := x.v0; letI := x.a1; letI := x.b1; letI := x.u1; letI := x.v1; ⟨x,LieHom.id⟩
/-- Endomorphism of the second Lie algebra homomorphism domain. -/
noncomputable abbrev CartesianPairLieHominr : Type 1 :=
  Σ x : CartesianPairLieHomData, letI := x.r; letI := x.a0; letI := x.b0; letI := x.u0; letI := x.v0; letI := x.a1; letI := x.b1; letI := x.u1; letI := x.v1; x.B →ₗ⁅x.R⁆ x.B
noncomputable abbrev CartesianPairLieHominrRetract (x : CartesianPairLieHomInput) : CartesianPairLieHominr := letI := x.r; letI := x.a0; letI := x.b0; letI := x.u0; letI := x.v0; letI := x.a1; letI := x.b1; letI := x.u1; letI := x.v1; ⟨x,LieHom.comp (LieHom.snd x.R x.A x.B) (LieHom.inr x.R x.A x.B)⟩
noncomputable abbrev CartesianPairLieHominrId (x : CartesianPairLieHomInput) : CartesianPairLieHominr := letI := x.r; letI := x.a0; letI := x.b0; letI := x.u0; letI := x.v0; letI := x.a1; letI := x.b1; letI := x.u1; letI := x.v1; ⟨x,LieHom.id⟩
end
section
open CategoryTheory
/-- Two reduced words whose adjoining letters come from different factors. -/
structure JoinableReducedPair where
  I : Type
  M : I → Type
  [m : ∀ i, Monoid (M i)]
  i : I
  j : I
  k : I
  l : I
  u : Monoid.CoprodI.NeWord M i j
  v : Monoid.CoprodI.NeWord M k l
  ne : j ≠ k
/-- Reduced word pair from distinct boundary factors. -/
noncomputable abbrev JoinableReducedInput : Type 1 :=
  JoinableReducedPair
/-- Joined coproduct word. -/
noncomputable abbrev JoinedReducedOutput : Type 1 :=
  Σ x : JoinableReducedPair, letI := x.m; Monoid.CoprodI.NeWord x.M x.i x.l
/-- Joined coproduct letter list. -/
noncomputable abbrev JoinedLettersOutput : Type 1 :=
  Σ x : JoinableReducedPair, List (Σ i, x.M i)
noncomputable abbrev JoinReducedWords (x : JoinableReducedInput) : JoinedReducedOutput := letI := x.m; ⟨x,Monoid.CoprodI.NeWord.append x.u x.ne x.v⟩
noncomputable abbrev JoinedReducedLetters (x : JoinedReducedOutput) : JoinedLettersOutput := letI := x.1.m; ⟨x.1,x.2.toList⟩
noncomputable abbrev ConcatReducedLetters (x : JoinableReducedInput) : JoinedLettersOutput := letI := x.m; ⟨x,x.u.toList ++ x.v.toList⟩
end
/-- a function of an unordered pair -/
abbrev JBSymmetricLift : Type _ := Σ A : Type, Σ B : Type, (Sym2 A → B)
noncomputable abbrev JBSymmetricLiftProperty (x : JBSymmetricLift) : Prop := by
  rcases x with ⟨A,B,x⟩
  exact let e := (Sym2.lift (α := A) (β := B)); e (e.symm x) = x
/-- a function of two unordered pairs -/
abbrev JBSymmetricDoubleLift : Type _ := Σ A : Type, Σ B : Type, Σ C : Type, (Sym2 A → Sym2 B → C)
noncomputable abbrev JBSymmetricDoubleLiftProperty (x : JBSymmetricDoubleLift) : Prop := by
  rcases x with ⟨A,B,C,x⟩
  exact let e := (Sym2.lift₂ (α := A) (β := B) (γ := C)); e (e.symm x) = x
/-- an embedding and two unordered pairs in its domain -/
abbrev JBUnorderedEmbed : Type _ := Σ A : Type, Σ B : Type, (A ↪ B) × Sym2 A × Sym2 A
noncomputable abbrev JBUnorderedEmbedProperty (x : JBUnorderedEmbed) : Prop := by
  rcases x with ⟨A,B,f,x,y⟩
  exact f.sym2Map x = f.sym2Map y ↔ x = y
/-- two elements in the domain of the indicated embedding -/
abbrev JBTaggedLeft : Type _ := Σ A : Type, Σ _B : Type, A × A
noncomputable abbrev JBTaggedLeftProperty (x : JBTaggedLeft) : Prop := by
  rcases x with ⟨A,B,x,y⟩
  exact (Function.Embedding.inl (α := A) (β := B)) x = (Function.Embedding.inl (α := A) (β := B)) y ↔ x = y
/-- two elements in the domain of the indicated embedding -/
abbrev JBTaggedRight : Type _ := Σ _A : Type, Σ B : Type, B × B
noncomputable abbrev JBTaggedRightProperty (x : JBTaggedRight) : Prop := by
  rcases x with ⟨A,B,x,y⟩
  exact (Function.Embedding.inr (α := A) (β := B)) x = (Function.Embedding.inr (α := A) (β := B)) y ↔ x = y
/-- two elements in the domain of the indicated embedding -/
abbrev JBTaggedDouble : Type _ := Σ A : Type, Σ B : Type, Σ C : Type, Σ D : Type, (A ↪ C) × (B ↪ D) × (A ⊕ B) × (A ⊕ B)
noncomputable abbrev JBTaggedDoubleProperty (x : JBTaggedDouble) : Prop := by
  rcases x with ⟨A,B,C,D,f,g,x,y⟩
  exact (Function.Embedding.sumMap f g) x = (Function.Embedding.sumMap f g) y ↔ x = y
/-- disjoint subsets and two tagged members -/
abbrev JBDisjointEmbedPair : Type _ := Σ A : Type, Σ s : Set A, Σ t : Set A, PLift (Disjoint s t) × (↥s ⊕ ↥t) × (↥s ⊕ ↥t)
noncomputable abbrev JBDisjointEmbedPairProperty (x : JBDisjointEmbedPair) : Prop := by
  rcases x with ⟨A,s,t,h,x,y⟩
  exact Function.Embedding.sumSet h.down x = Function.Embedding.sumSet h.down y ↔ x = y
/-- an exponent notation, a positive natural coefficient and a remainder notation -/
abbrev JBOrdinalLeadingTerm : Type _ := ONote × ℕ+ × ONote
noncomputable abbrev JBOrdinalLeadingTermProperty (x : JBOrdinalLeadingTerm) : Prop := by
  rcases x with ⟨e,n,a⟩
  exact ONote.zero.repr = 0 ∧ Ordinal.omega0 ^ e.repr ≤ (ONote.oadd e n a).repr
/-- an index of an inductively defined finite type -/
abbrev JBRecursiveFiniteIndex : Type _ := Σ n : ℕ, Fin2 n
noncomputable abbrev JBRecursiveFiniteIndexProperty (x : JBRecursiveFiniteIndex) : Prop := by
  rcases x with ⟨n,i⟩
  exact (Fin2.fz : Fin2 (n+1)).toFin = 0 ∧ (Fin2.fs i).toFin = i.toFin.succ
/-- a letter of the terminal alphabet and a nonterminal letter -/
abbrev JBGrammarSeparation : Type _ := Σ T : Type, Σ N : Type, T × N
noncomputable abbrev JBGrammarSeparationProperty (x : JBGrammarSeparation) : Prop := by
  rcases x with ⟨T,N,t,n⟩
  exact (_root_.Symbol.terminal t : _root_.Symbol T N) ≠ _root_.Symbol.nonterminal n
/-- an atom and a proper prelist -/
abbrev JBPrelistAtom : Type _ := Σ A : Type, A × Lists' A true
noncomputable abbrev JBPrelistAtomProperty (x : JBPrelistAtom) : Prop := by
  rcases x with ⟨A,a,l⟩
  exact (Lists'.cons' (Lists'.atom a) l).toList = ⟨false, Lists'.atom a⟩ :: l.toList ∧ (Lists'.nil : Lists' A true).toList = []
/-- a first order structure with assignments of the free and bound variables -/
abbrev JBAtomicEvaluation : Type _ := Σ L : FirstOrder.Language.{0,0}, Σ M : Type, Σ _s : L.Structure M, Σ A : Type, Σ n : ℕ, (A → M) × (Fin n → M)
noncomputable abbrev JBAtomicEvaluationProperty (x : JBAtomicEvaluation) : Prop := by
  rcases x with ⟨L,M,s,A,n,v,x⟩
  exact letI := s; ∀ a b : A, (FirstOrder.Language.BoundedFormula.equal (FirstOrder.Language.Term.var (Sum.inl a)) (FirstOrder.Language.Term.var (Sum.inl b)) : L.BoundedFormula A n).Realize v x ↔ v a = v b
/-- a first order structure with assignments of the free and bound variables -/
abbrev JBUniversalEvaluation : Type _ := Σ L : FirstOrder.Language.{0,0}, Σ M : Type, Σ _s : L.Structure M, Σ A : Type, Σ n : ℕ, (A → M) × (Fin n → M)
noncomputable abbrev JBUniversalEvaluationProperty (x : JBUniversalEvaluation) : Prop := by
  rcases x with ⟨L,M,s,A,n,v,x⟩
  exact letI := s; ∀ t : L.BoundedFormula A (n+1), (FirstOrder.Language.BoundedFormula.all t).Realize v x ↔ ∀ m : M, t.Realize v (Fin.snoc x m)
/-- a first order structure with assignments of the free and bound variables -/
abbrev JBAbsurdEvaluation : Type _ := Σ L : FirstOrder.Language.{0,0}, Σ M : Type, Σ _s : L.Structure M, Σ A : Type, Σ n : ℕ, (A → M) × (Fin n → M)
noncomputable abbrev JBAbsurdEvaluationProperty (x : JBAbsurdEvaluation) : Prop := by
  rcases x with ⟨L,M,s,A,n,v,x⟩
  exact letI := s; ¬(FirstOrder.Language.BoundedFormula.falsum : L.BoundedFormula A n).Realize v x
/-- a first order structure with assignments of the free and bound variables -/
abbrev JBRelationalEvaluation : Type _ := Σ L : FirstOrder.Language.{0,0}, Σ M : Type, Σ _s : L.Structure M, Σ A : Type, Σ n : ℕ, (A → M) × (Fin n → M)
noncomputable abbrev JBRelationalEvaluationProperty (x : JBRelationalEvaluation) : Prop := by
  rcases x with ⟨L,M,s,A,n,v,x⟩
  exact letI := s; ∀ (k : ℕ) (R : L.Relations k) (t : Fin k → L.Term (A ⊕ Fin n)), (FirstOrder.Language.BoundedFormula.rel R t : L.BoundedFormula A n).Realize v x ↔ FirstOrder.Language.Structure.RelMap R (fun i => (t i).realize (Sum.elim v x))
/-- the radicand followed by the coordinate pairs of two quadratic integers -/
abbrev JBQuadraticProduct : Type _ := ℤ × ℤ × ℤ × ℤ × ℤ
noncomputable abbrev JBQuadraticProductProperty (x : JBQuadraticProduct) : Prop := by
  rcases x with ⟨d,a,b,c,e⟩
  exact (Zsqrtd.mk a b : Zsqrtd d) * Zsqrtd.mk c e = Zsqrtd.mk (a*c + d*b*e) (a*e+b*c)
/-- two partial functions whose graphs are transposes -/
abbrev JBOptionInverse : Type _ := Σ A : Type, Σ B : Type, Σ f : A → Option B, Σ g : B → Option A, PLift (∀ a b, g b = some a ↔ f a = some b)
noncomputable abbrev JBOptionInverseProperty (x : JBOptionInverse) : Prop := by
  rcases x with ⟨A,B,f,g,h⟩
  exact let e := PEquiv.mk f g h.down; ∀ a b, e a = some b → e.symm b = some a
/-- a bijection and a subset of its domain -/
abbrev JBTotalInverse : Type _ := Σ A : Type, Σ B : Type, (A ≃ B) × Set A
noncomputable abbrev JBTotalInverseProperty (x : JBTotalInverse) : Prop := by
  rcases x with ⟨A,B,e,s⟩
  exact let p := PartialEquiv.mk e e.symm s (e '' s) (fun a h => ⟨a,h,rfl⟩) (by rintro _ ⟨a,h,rfl⟩; simpa using h) (fun a _ => e.symm_apply_apply a) (fun b _ => e.apply_symm_apply b); Set.BijOn p p.source p.target
/-- a finite set and a function whose nonzero locus is that set -/
abbrev JBFinsuppPresentation : Type _ := Σ A : Type, Σ B : Type, Σ z : Zero B, letI := z; Σ s : Finset A, Σ f : A → B, PLift (∀ a, a ∈ s ↔ f a ≠ 0)
noncomputable abbrev JBFinsuppPresentationProperty (x : JBFinsuppPresentation) : Prop := by
  rcases x with ⟨A,B,z,s,f,h⟩
  exact letI := z; let g := Finsupp.mk s f h.down; ∀ a, a ∉ g.support ↔ g a = 0
section
open CategoryTheory
structure QuadCoordinateData where
  R : Type
  [r : CommRing R]
  a : R
  b : R
  c : R
  d : R
  e : R
  f : R
/-- Quadratic algebra coordinate pair. -/
noncomputable abbrev QuadCoordinatesInput : Type 1 :=
  QuadCoordinateData
/-- Quadratic product value. -/
noncomputable abbrev QuadCoordinatesResult : Type 1 :=
  Σ x : QuadCoordinateData, QuadraticAlgebra x.R x.a x.b
noncomputable abbrev QuadCoordinatesBuild (x : QuadCoordinatesInput) : QuadCoordinatesResult := letI := x.r; ⟨x, (QuadraticAlgebra.mk x.c x.d : QuadraticAlgebra x.R x.a x.b) * QuadraticAlgebra.mk x.e x.f⟩
noncomputable abbrev QuadCoordinatesFormula (x : QuadCoordinatesInput) : QuadCoordinatesResult := letI := x.r; ⟨x, QuadraticAlgebra.mk (x.c * x.e + x.a * x.d * x.f) (x.c * x.f + x.d * x.e + x.b * x.d * x.f)⟩
end
section
open CategoryTheory
structure UnitInversePairData where
  M : Type
  [m : Monoid M]
  u : M
  v : M
  left : letI := m; u * v = 1
  right : letI := m; v * u = 1
/-- Two sided inverse pair. -/
noncomputable abbrev UnitInversePairInput : Type 1 :=
  UnitInversePairData
/-- Assembled monoid unit. -/
noncomputable abbrev AssembledUnitResult : Type 1 :=
  Σ x : UnitInversePairData, letI := x.m; x.Mˣ
noncomputable abbrev AssembledUnitLeft (x : UnitInversePairInput) : AssembledUnitResult := letI := x.m; ⟨x, (Units.mk x.u x.v x.left x.right)⁻¹⟩
noncomputable abbrev AssembledUnitRight (x : UnitInversePairInput) : AssembledUnitResult := letI := x.m; ⟨x, Units.mk x.v x.u x.right x.left⟩
end
section
open CategoryTheory
structure AdditiveUnitInversePairData where
  M : Type
  [m : AddMonoid M]
  u : M
  v : M
  left : letI := m; u + v = 0
  right : letI := m; v + u = 0
/-- Two sided additive inverse pair. -/
noncomputable abbrev AdditiveUnitInversePairInput : Type 1 :=
  AdditiveUnitInversePairData
/-- Assembled additive monoid unit. -/
noncomputable abbrev AssembledAdditiveUnitResult : Type 1 :=
  Σ x : AdditiveUnitInversePairData, letI := x.m; AddUnits x.M
noncomputable abbrev AssembledAdditiveUnitLeft (x : AdditiveUnitInversePairInput) : AssembledAdditiveUnitResult := letI := x.m; ⟨x, -(AddUnits.mk x.u x.v x.left x.right)⟩
noncomputable abbrev AssembledAdditiveUnitRight (x : AdditiveUnitInversePairInput) : AssembledAdditiveUnitResult := letI := x.m; ⟨x, AddUnits.mk x.v x.u x.right x.left⟩
end
section
open CategoryTheory
structure AdjointSubgroupData where
  A : Type
  B : Type
  [a : Group A]
  [b : Group B]
  f : A →* B
  s : Subgroup A
  t : Subgroup B
/-- Subgroup image comparison. -/
noncomputable abbrev AdjointSubgroupInput : Type 1 :=
  AdjointSubgroupData
noncomputable abbrev AdjointSubgroupLaw (x : AdjointSubgroupInput) : Prop := letI := x.a; letI := x.b; Subgroup.map x.f x.s ≤ x.t ↔ x.s ≤ Subgroup.comap x.f x.t
end
section
open CategoryTheory
structure AdjointAddSubgroupData where
  A : Type
  B : Type
  [a : AddGroup A]
  [b : AddGroup B]
  f : A →+ B
  s : AddSubgroup A
  t : AddSubgroup B
/-- Additive subgroup image comparison. -/
noncomputable abbrev AdjointAddSubgroupInput : Type 1 :=
  AdjointAddSubgroupData
noncomputable abbrev AdjointAddSubgroupLaw (x : AdjointAddSubgroupInput) : Prop := letI := x.a; letI := x.b; AddSubgroup.map x.f x.s ≤ x.t ↔ x.s ≤ AddSubgroup.comap x.f x.t
end
section
open CategoryTheory
structure AdjointSubringData where
  A : Type
  B : Type
  [a : Ring A]
  [b : Ring B]
  f : A →+* B
  s : Subring A
  t : Subring B
/-- Subring image comparison. -/
noncomputable abbrev AdjointSubringInput : Type 1 :=
  AdjointSubringData
noncomputable abbrev AdjointSubringLaw (x : AdjointSubringInput) : Prop := letI := x.a; letI := x.b; Subring.map x.f x.s ≤ x.t ↔ x.s ≤ Subring.comap x.f x.t
end
section
open CategoryTheory
structure AdjointSubsemiringData where
  A : Type
  B : Type
  [a : Semiring A]
  [b : Semiring B]
  f : A →+* B
  s : Subsemiring A
  t : Subsemiring B
/-- Subsemiring image comparison. -/
noncomputable abbrev AdjointSubsemiringInput : Type 1 :=
  AdjointSubsemiringData
noncomputable abbrev AdjointSubsemiringLaw (x : AdjointSubsemiringInput) : Prop := letI := x.a; letI := x.b; Subsemiring.map x.f x.s ≤ x.t ↔ x.s ≤ Subsemiring.comap x.f x.t
end
section
open scoped Classical
structure JBFiniteEndpointOf (E : Type) [CompleteLattice E] where
  x : WithTop E
  hx : x ≠ ⊤
  y : WithBot E
  hy : y ≠ ⊥
variable {E : Type} [CompleteLattice E]
noncomputable abbrev JBFiniteEndpointTopOf (z : JBFiniteEndpointOf E) : E :=
  WithTop.untopA z.x
noncomputable abbrev JBFiniteEndpointTopSubtypeOf (z : JBFiniteEndpointOf E) : E :=
  Equiv.withTopSubtypeNe (⟨z.x,z.hx⟩ : {v : WithTop E // v ≠ ⊤})
noncomputable abbrev JBFiniteEndpointTopRestoreOf (z : JBFiniteEndpointOf E) : Prop :=
  WithTop.subtypeOrderIso (WithTop.subtypeOrderIso.symm z.x) = z.x
noncomputable abbrev JBFiniteEndpointTopCaseOf (z : JBFiniteEndpointOf E) : Prop :=
  WithTop.recTopCoe (C := fun _ : WithTop E => E) ⊤ id z.x = Equiv.withTopSubtypeNe (⟨z.x,z.hx⟩ : {v : WithTop E // v ≠ ⊤})
noncomputable abbrev JBFiniteEndpointBotOf (z : JBFiniteEndpointOf E) : E :=
  WithBot.unbotA z.y
noncomputable abbrev JBFiniteEndpointBotSubtypeOf (z : JBFiniteEndpointOf E) : E :=
  Equiv.withBotSubtypeNe (⟨z.y,z.hy⟩ : {v : WithBot E // v ≠ ⊥})
noncomputable abbrev JBFiniteEndpointBotRestoreOf (z : JBFiniteEndpointOf E) : Prop :=
  WithBot.subtypeOrderIso (WithBot.subtypeOrderIso.symm z.y) = z.y
noncomputable abbrev JBFiniteEndpointBotCaseOf (z : JBFiniteEndpointOf E) : Prop :=
  WithBot.recBotCoe (C := fun _ : WithBot E => E) ⊥ id z.y = Equiv.withBotSubtypeNe (⟨z.y,z.hy⟩ : {v : WithBot E // v ≠ ⊥})

end
section
structure JBExtensionDualityOf (E : Type) [PartialOrder E] where
  a : E
  x : WithTop E
  y : WithBot E
variable {E : Type} [PartialOrder E]
noncomputable abbrev JBExtensionDualityTopOf (z : JBExtensionDualityOf E) : E :=
  WithTop.untop (WithBot.ofDual (WithTop.toDual (WithTop.coeOrderHom z.a))) WithTop.coe_ne_top
noncomputable abbrev JBExtensionDualityTopEmbedOf (z : JBExtensionDualityOf E) : E :=
  WithTop.untop (Function.Embedding.coeWithTop z.a) WithTop.coe_ne_top
noncomputable abbrev JBExtensionDualityTopRestoreOf (z : JBExtensionDualityOf E) : Prop :=
  WithBot.ofDual (WithTop.toDual z.x) = z.x
noncomputable abbrev JBExtensionDualityTopCaseOf (z : JBExtensionDualityOf E) : Prop :=
  WithBot.toDualTopEquiv (WithTop.toDual z.x) = OrderDual.toDual z.x
noncomputable abbrev JBExtensionDualityBotOf (z : JBExtensionDualityOf E) : E :=
  WithBot.unbot (WithTop.ofDual (WithBot.toDual (WithBot.coeOrderHom z.a))) WithBot.coe_ne_bot
noncomputable abbrev JBExtensionDualityBotEmbedOf (z : JBExtensionDualityOf E) : E :=
  WithBot.unbot (Function.Embedding.coeWithBot z.a) WithBot.coe_ne_bot
noncomputable abbrev JBExtensionDualityBotRestoreOf (z : JBExtensionDualityOf E) : Prop :=
  WithTop.ofDual (WithBot.toDual z.y) = z.y
noncomputable abbrev JBExtensionDualityBotCaseOf (z : JBExtensionDualityOf E) : Prop :=
  WithTop.toDualBotEquiv (WithBot.toDual z.y) = OrderDual.toDual z.y

end
section
structure JBEndpointAutomorphismOf (E : Type) [PartialOrder E] where
  e : E ≃o E
  a : E
  x : WithTop E
  y : WithBot E
variable {E : Type} [PartialOrder E]
noncomputable abbrev JBEndpointAutomorphismTopOf (z : JBEndpointAutomorphismOf E) : E :=
  WithTop.untop ((OrderIso.withTopCongr z.e) z.a) (WithTop.coe_ne_top (a := z.e z.a))
noncomputable abbrev JBEndpointAutomorphismTopEmbedOf (z : JBEndpointAutomorphismOf E) : E :=
  WithTop.untop ((OrderEmbedding.withTopMap z.e.toOrderEmbedding) z.a) (WithTop.coe_ne_top (a := z.e z.a))
noncomputable abbrev JBEndpointAutomorphismTopRestoreOf (z : JBEndpointAutomorphismOf E) : Prop :=
  (Equiv.withTopCongr z.e.toEquiv).symm ((OrderIso.withTopCongr z.e) z.x) = z.x
noncomputable abbrev JBEndpointAutomorphismTopCaseOf (z : JBEndpointAutomorphismOf E) : Prop :=
  (OrderEmbedding.withTopMap z.e.toOrderEmbedding) z.x = (OrderHom.withTopMap (OrderHom.ofClass z.e)) z.x ∧ (OrderHom.withTopMap (OrderHom.ofClass z.e)) z.x = (OrderIso.withTopCongr z.e) z.x
noncomputable abbrev JBEndpointAutomorphismBotOf (z : JBEndpointAutomorphismOf E) : E :=
  WithBot.unbot ((OrderIso.withBotCongr z.e) z.a) (WithBot.coe_ne_bot (a := z.e z.a))
noncomputable abbrev JBEndpointAutomorphismBotEmbedOf (z : JBEndpointAutomorphismOf E) : E :=
  WithBot.unbot ((OrderEmbedding.withBotMap z.e.toOrderEmbedding) z.a) (WithBot.coe_ne_bot (a := z.e z.a))
noncomputable abbrev JBEndpointAutomorphismBotRestoreOf (z : JBEndpointAutomorphismOf E) : Prop :=
  (Equiv.withBotCongr z.e.toEquiv).symm ((OrderIso.withBotCongr z.e) z.y) = z.y
noncomputable abbrev JBEndpointAutomorphismBotCaseOf (z : JBEndpointAutomorphismOf E) : Prop :=
  (OrderEmbedding.withBotMap z.e.toOrderEmbedding) z.y = (OrderHom.withBotMap (OrderHom.ofClass z.e)) z.y ∧ (OrderHom.withBotMap (OrderHom.ofClass z.e)) z.y = (OrderIso.withBotCongr z.e) z.y

end
section
structure JBFiniteExtensionSetOf (E : Type) [PartialOrder E] where
  S : Finset E
  a : E
variable {E : Type} [PartialOrder E]
noncomputable abbrev JBFiniteExtensionSetTopOf (z : JBFiniteExtensionSetOf E) : ℝ :=
  ((WithTop.insertTop z.S).card : ℝ)
noncomputable abbrev JBFiniteExtensionSetBaseOf (z : JBFiniteExtensionSetOf E) : ℝ :=
  (z.S.card : ℝ) + 1
noncomputable abbrev JBFiniteExtensionSetTopRestoreOf (z : JBFiniteExtensionSetOf E) : Prop :=
  ⊤ ∈ (WithTop.insertTop z.S)
noncomputable abbrev JBFiniteExtensionSetTopCaseOf (z : JBFiniteExtensionSetOf E) : Prop :=
  (z.a : WithTop E) ∈ (WithTop.insertTop z.S) ↔ z.a ∈ z.S
noncomputable abbrev JBFiniteExtensionSetBotOf (z : JBFiniteExtensionSetOf E) : ℝ :=
  ((WithBot.insertBot z.S).card : ℝ)
noncomputable abbrev JBFiniteExtensionSetBotRestoreOf (z : JBFiniteExtensionSetOf E) : Prop :=
  ⊥ ∈ (WithBot.insertBot z.S)
noncomputable abbrev JBFiniteExtensionSetBotCaseOf (z : JBFiniteExtensionSetOf E) : Prop :=
  (z.a : WithBot E) ∈ (WithBot.insertBot z.S) ↔ z.a ∈ z.S

end
section
structure JBLexicalCutOf (E : Type) [LinearOrder E] where
  c : E
  a : E
variable {E : Type} [LinearOrder E]
noncomputable abbrev JBLexicalCutLeftOf (z : JBLexicalCutOf E) : E :=
  (OrderIso.sumLexIioIci z.c) ((OrderIso.sumLexIioIci z.c).symm z.a)
noncomputable abbrev JBLexicalCutLeftRelOf (z : JBLexicalCutOf E) : E :=
  (RelIso.sumLexComplLeft (· < ·) z.c) ((RelIso.sumLexComplLeft (· < ·) z.c).symm z.a)
noncomputable abbrev JBLexicalCutLeftRecoverOf (z : JBLexicalCutOf E) : Prop :=
  (RelIso.sumLexComplLeft (· < ·) z.c) ((RelIso.sumLexComplLeft (· < ·) z.c).symm z.a) = z.a
noncomputable abbrev JBLexicalCutLeftOrderOf (z : JBLexicalCutOf E) : Prop :=
  (OrderIso.sumLexIioIci z.c).symm z.a ≤ (OrderIso.sumLexIioIci z.c).symm z.c ↔ z.a ≤ z.c
noncomputable abbrev JBLexicalCutRightOf (z : JBLexicalCutOf E) : E :=
  (OrderIso.sumLexIicIoi z.c) ((OrderIso.sumLexIicIoi z.c).symm z.a)
noncomputable abbrev JBLexicalCutRightRelOf (z : JBLexicalCutOf E) : E :=
  (RelIso.sumLexComplRight (· < ·) z.c) ((RelIso.sumLexComplRight (· < ·) z.c).symm z.a)
noncomputable abbrev JBLexicalCutRightRecoverOf (z : JBLexicalCutOf E) : Prop :=
  (RelIso.sumLexComplRight (· < ·) z.c) ((RelIso.sumLexComplRight (· < ·) z.c).symm z.a) = z.a
noncomputable abbrev JBLexicalCutRightOrderOf (z : JBLexicalCutOf E) : Prop :=
  (OrderIso.sumLexIicIoi z.c).symm z.a ≤ (OrderIso.sumLexIicIoi z.c).symm z.c ↔ z.a ≤ z.c

end
section
structure JBSumRelationEmbeddingOf where
  A : Type
  B : Type
  C : Type
  D : Type
  r : A → A → Prop
  s : B → B → Prop
  t : C → C → Prop
  u : D → D → Prop
  f : r ↪r t
  g : s ↪r u
  x : A
  y : B
  v : (C ⊕ D) → ℝ
noncomputable abbrev JBSumRelationEmbeddingLexOf (z : JBSumRelationEmbeddingOf) : ℝ :=
  z.v ((RelEmbedding.sumLexMap z.f z.g) ((RelEmbedding.sumLexInl z.r z.s) z.x))
noncomputable abbrev JBSumRelationEmbeddingLexRelOf (z : JBSumRelationEmbeddingOf) : ℝ :=
  z.v (RelEmbedding.sumLexInl z.t z.u (z.f z.x))
noncomputable abbrev JBSumRelationEmbeddingLexRightOf (z : JBSumRelationEmbeddingOf) : Prop :=
  (RelEmbedding.sumLexMap z.f z.g) ((RelEmbedding.sumLexInr z.r z.s) z.y) = RelEmbedding.sumLexInr z.t z.u (z.g z.y)
noncomputable abbrev JBSumRelationEmbeddingLexOrderOf (z : JBSumRelationEmbeddingOf) : Prop :=
  ∀ a b, Sum.Lex z.t z.u ((RelEmbedding.sumLexMap z.f z.g) a) ((RelEmbedding.sumLexMap z.f z.g) b) ↔ Sum.Lex z.r z.s a b
noncomputable abbrev JBSumRelationEmbeddingLiftRelOf (z : JBSumRelationEmbeddingOf) : ℝ :=
  z.v ((RelEmbedding.sumLiftRelMap z.f z.g) ((RelEmbedding.sumLiftRelInl z.r z.s) z.x))
noncomputable abbrev JBSumRelationEmbeddingLiftRelRelOf (z : JBSumRelationEmbeddingOf) : ℝ :=
  z.v (RelEmbedding.sumLiftRelInl z.t z.u (z.f z.x))
noncomputable abbrev JBSumRelationEmbeddingLiftRelRightOf (z : JBSumRelationEmbeddingOf) : Prop :=
  (RelEmbedding.sumLiftRelMap z.f z.g) ((RelEmbedding.sumLiftRelInr z.r z.s) z.y) = RelEmbedding.sumLiftRelInr z.t z.u (z.g z.y)
noncomputable abbrev JBSumRelationEmbeddingLiftRelOrderOf (z : JBSumRelationEmbeddingOf) : Prop :=
  ∀ a b, Sum.LiftRel z.t z.u ((RelEmbedding.sumLiftRelMap z.f z.g) a) ((RelEmbedding.sumLiftRelMap z.f z.g) b) ↔ Sum.LiftRel z.r z.s a b

end
section
structure JBEmptyRelSumOf where
  A : Type
  B : Type
  r : A → A → Prop
  s : B → B → Prop
  e : A ≃ B
  h : ∀ {a b}, s (e a) (e b) ↔ r a b
  x : A
  v : B → ℝ
noncomputable abbrev JBEmptyRelSumPointOf (z : JBEmptyRelSumOf) : ℝ :=
  z.v ((RelIso.mk (r := z.r) (s := z.s) z.e z.h) ((RelIso.emptySumLex (fun _ _ : Empty => False) z.r) (Sum.inr z.x)))
noncomputable abbrev JBEmptyRelSumEmbedOf (z : JBEmptyRelSumOf) : ℝ :=
  z.v ((RelEmbedding.mk (r := z.r) (s := z.s) z.e.toEmbedding z.h) z.x)
noncomputable abbrev JBEmptyRelSumRightOf (z : JBEmptyRelSumOf) : ℝ :=
  z.v ((RelIso.mk (r := z.r) (s := z.s) z.e z.h) ((RelIso.sumLexEmpty z.r (fun _ _ : Empty => False)) (Sum.inl z.x)))
noncomputable abbrev JBEmptyRelSumInverseOf (z : JBEmptyRelSumOf) : Prop :=
  ∀ a, (RelIso.sumLexCongr (RelIso.mk (r := z.r) (s := z.s) z.e z.h) (RelIso.mk (r := z.r) (s := z.s) z.e z.h)).symm ((RelIso.sumLexCongr (RelIso.mk (r := z.r) (s := z.s) z.e z.h) (RelIso.mk (r := z.r) (s := z.s) z.e z.h)) a) = a
noncomputable abbrev JBEmptyRelSumRelaOf (z : JBEmptyRelSumOf) : Prop :=
  ∀ a b, Sum.Lex z.s z.s ((RelIso.sumLexCongr (RelIso.mk (r := z.r) (s := z.s) z.e z.h) (RelIso.mk (r := z.r) (s := z.s) z.e z.h)) a) ((RelIso.sumLexCongr (RelIso.mk (r := z.r) (s := z.s) z.e z.h) (RelIso.mk (r := z.r) (s := z.s) z.e z.h)) b) ↔ Sum.Lex z.r z.r a b

end
section
structure JBSumSubsetOf (E : Type) [PartialOrder E] where
  S : Set (E ⊕ E)
  a : (E ⊕ₗ E) ×ₗ E
variable {E : Type} [PartialOrder E]
noncomputable abbrev JBSumSubsetPointOf (z : JBSumSubsetOf E) : Set E :=
  (Set.sumEquiv z.S).1
noncomputable abbrev JBSumSubsetBaseOf (z : JBSumSubsetOf E) : Set E :=
  Sum.inl ⁻¹' z.S
noncomputable abbrev JBSumSubsetRightOf (z : JBSumSubsetOf E) : Set E :=
  (Set.sumEquiv z.S).2
noncomputable abbrev JBSumSubsetInclusionOf (z : JBSumSubsetOf E) : Set E :=
  Sum.inr ⁻¹' z.S
noncomputable abbrev JBSumSubsetRecoverOf (z : JBSumSubsetOf E) : Prop :=
  Set.sumEquiv.symm (Set.sumEquiv z.S) = z.S
noncomputable abbrev JBSumSubsetInverseOf (z : JBSumSubsetOf E) : Prop :=
  (Prod.Lex.sumLexProdLexDistrib E E E).symm ((Prod.Lex.sumLexProdLexDistrib E E E) z.a) = z.a
noncomputable abbrev JBSumSubsetRelaOf (z : JBSumSubsetOf E) : Prop :=
  ∀ b, (Prod.Lex.sumLexProdLexDistrib E E E) z.a ≤ (Prod.Lex.sumLexProdLexDistrib E E E) b ↔ z.a ≤ b

end
section ConeMorphismAssemblyValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFConeMoAsVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  F : D ⥤ C
  X : Cone F
  Y : Cone F
  f : X.pt ⟶ Y.pt
  h : ∀ j, f ≫ Y.π.app j = X.π.app j
abbrev JFConeMoAsVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFConeMoAsVlQData C
open Classical in
noncomputable abbrev JFConeMoAsVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFConeMoAsVlQInputOf C) : Prop := letI := S.d; (Limits.ConeMorphism.mk (A := S.X) (B := S.Y) S.f S.h).hom = S.f
end ConeMorphismAssemblyValues
section CoconeMorphismAssemblyValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCoconeMoAsVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  F : D ⥤ C
  X : Cocone F
  Y : Cocone F
  f : X.pt ⟶ Y.pt
  h : ∀ j, X.ι.app j ≫ f = Y.ι.app j
abbrev JFCoconeMoAsVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCoconeMoAsVlQData C
open Classical in
noncomputable abbrev JFCoconeMoAsVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCoconeMoAsVlQInputOf C) : Prop := letI := S.d; (Limits.CoconeMorphism.mk (A := S.X) (B := S.Y) S.f S.h).hom = S.f
end CoconeMorphismAssemblyValues
section LimitConeAssemblyValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFLimitConeAsVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  F : D ⥤ C
  X : Cone F
  h : IsLimit X
abbrev JFLimitConeAsVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFLimitConeAsVlQData C
open Classical in
noncomputable abbrev JFLimitConeAsVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLimitConeAsVlQInputOf C) : Prop := letI := S.d; let t := Limits.LimitCone.mk S.X S.h; t.isLimit.lift t.cone = 𝟙 _
end LimitConeAssemblyValues
section ColimitCoconeAssemblyValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFColimitCoconeAsVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  F : D ⥤ C
  X : Cocone F
  h : IsColimit X
abbrev JFColimitCoconeAsVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFColimitCoconeAsVlQData C
open Classical in
noncomputable abbrev JFColimitCoconeAsVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFColimitCoconeAsVlQInputOf C) : Prop := letI := S.d; let t := Limits.ColimitCocone.mk S.X S.h; t.isColimit.desc t.cocone = 𝟙 _
end ColimitCoconeAssemblyValues
section InversePairAssemblyValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFInPaAsVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  Y : C
  f : X ⟶ Y
  g : Y ⟶ X
  h : f ≫ g = 𝟙 X
  k : g ≫ f = 𝟙 Y
abbrev JFInPaAsVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFInPaAsVlQData C
open Classical in
noncomputable abbrev JFInPaAsVlQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFInPaAsVlQInputOf C) : S.Y ⟶ S.X := (Iso.mk S.f S.g S.h S.k).symm.hom
open Classical in
noncomputable abbrev JFInPaAsVlQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFInPaAsVlQInputOf C) : S.Y ⟶ S.X := S.g
end InversePairAssemblyValues
section AlgebraStructureArrowAssembly
open CategoryTheory CategoryTheory.Limits Opposite
structure JFAlgebraStArAsQData (C : Type) [Leanify.Types.SmallCategory C] where
  T : Monad C
  A : C
  a : T.obj A ⟶ A
  h : T.η.app A ≫ a = 𝟙 A
  k : T.μ.app A ≫ a = T.map a ≫ a
abbrev JFAlgebraStArAsQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFAlgebraStArAsQData C
open Classical in
noncomputable abbrev JFAlgebraStArAsQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFAlgebraStArAsQInputOf C) : S.T.obj S.A ⟶ S.A := (Monad.Algebra.mk (T := S.T) S.A S.a S.h S.k).a
open Classical in
noncomputable abbrev JFAlgebraStArAsQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFAlgebraStArAsQInputOf C) : S.T.obj S.A ⟶ S.A := S.a
end AlgebraStructureArrowAssembly
section CoalgebraStructureArrowAssembly
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCoalgebraStArAsQData (C : Type) [Leanify.Types.SmallCategory C] where
  T : Comonad C
  A : C
  a : A ⟶ T.obj A
  h : a ≫ T.ε.app A = 𝟙 A
  k : a ≫ T.δ.app A = a ≫ T.map a
abbrev JFCoalgebraStArAsQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCoalgebraStArAsQData C
open Classical in
noncomputable abbrev JFCoalgebraStArAsQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCoalgebraStArAsQInputOf C) : S.A ⟶ S.T.obj S.A := (Comonad.Coalgebra.mk (G := S.T) S.A S.a S.h S.k).a
open Classical in
noncomputable abbrev JFCoalgebraStArAsQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCoalgebraStArAsQInputOf C) : S.A ⟶ S.T.obj S.A := S.a
end CoalgebraStructureArrowAssembly
section AlgebraHomAssemblyValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFAlgebraHoAsVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  T : Monad C
  A : Monad.Algebra T
  B : Monad.Algebra T
  f : A.A ⟶ B.A
  h : T.map f ≫ B.a = A.a ≫ f
abbrev JFAlgebraHoAsVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFAlgebraHoAsVlQData C
open Classical in
noncomputable abbrev JFAlgebraHoAsVlQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFAlgebraHoAsVlQInputOf C) : S.A.A ⟶ S.B.A := (Monad.Algebra.Hom.mk (A := S.A) (B := S.B) S.f S.h).f
open Classical in
noncomputable abbrev JFAlgebraHoAsVlQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFAlgebraHoAsVlQInputOf C) : S.A.A ⟶ S.B.A := S.f
end AlgebraHomAssemblyValues
section CoalgebraHomAssemblyValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCoalgebraHoAsVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  T : Comonad C
  A : Comonad.Coalgebra T
  B : Comonad.Coalgebra T
  f : A.A ⟶ B.A
  h : A.a ≫ T.map f = f ≫ B.a
abbrev JFCoalgebraHoAsVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCoalgebraHoAsVlQData C
open Classical in
noncomputable abbrev JFCoalgebraHoAsVlQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCoalgebraHoAsVlQInputOf C) : S.A.A ⟶ S.B.A := (Comonad.Coalgebra.Hom.mk (A := S.A) (B := S.B) S.f S.h).f
open Classical in
noncomputable abbrev JFCoalgebraHoAsVlQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCoalgebraHoAsVlQInputOf C) : S.A.A ⟶ S.B.A := S.f
end CoalgebraHomAssemblyValues
section BicategoricalAdjunctionArrowValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFBiAdArAsVlQData (C : Type) [Leanify.Types.SmallBicategory C] where
  X : C
  Y : C
  l : X ⟶ Y
  r : Y ⟶ X
  a : Bicategory.Adjunction l r
abbrev JFBiAdArAsVlQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFBiAdArAsVlQData C
open Classical in
noncomputable abbrev JFBiAdArAsVlQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFBiAdArAsVlQInputOf C) : Prop := let f : Bicategory.Adj.mk S.X ⟶ Bicategory.Adj.mk S.Y := Bicategory.Adj.Hom.mk S.a; f.l = S.l ∧ f.r = S.r
end BicategoricalAdjunctionArrowValues
section BicategoricalMatePairValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFBiMaPaVlQData (C : Type) [Leanify.Types.SmallBicategory C] where
  X : Bicategory.Adj C
  Y : Bicategory.Adj C
  a : X ⟶ Y
  b : X ⟶ Y
  τ : a.l ⟶ b.l
abbrev JFBiMaPaVlQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFBiMaPaVlQData C
open Classical in
noncomputable abbrev JFBiMaPaVlQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFBiMaPaVlQInputOf C) : Prop := let q := Bicategory.Adj.Hom₂.mk (α := S.a) (β := S.b) S.τ (Bicategory.conjugateEquiv S.b.adj S.a.adj S.τ) rfl; (Bicategory.conjugateEquiv S.b.adj S.a.adj).symm q.τr = S.τ
end BicategoricalMatePairValues
section PrelaxFunctorAssemblyValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPrLaFnAsVlQData (C : Type) [Leanify.Types.SmallBicategory C] where
  D : Type
  [d : Leanify.Types.SmallBicategory D]
  F : C → D
  H : ∀ a b : C, (a ⟶ b) ⥤ (F a ⟶ F b)
  X : C
  Y : C
  f : X ⟶ Y
  g : X ⟶ Y
  η : f ⟶ g
abbrev JFPrLaFnAsVlQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFPrLaFnAsVlQData C
open Classical in
noncomputable abbrev JFPrLaFnAsVlQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFPrLaFnAsVlQInputOf C) : Prop := letI := S.d; let A : PrelaxFunctorStruct C S.D := PrelaxFunctorStruct.mk (Prefunctor.mk S.F (fun {a b} => (S.H a b).obj)) (fun {a b _ _} => (S.H a b).map); let F : PrelaxFunctor C S.D := PrelaxFunctor.mk A (fun {a b} => (S.H a b).map_id) (fun {a b _ _ _} => (S.H a b).map_comp); F.map₂ S.η = (S.H S.X S.Y).map S.η
end PrelaxFunctorAssemblyValues
section CommutingSquareDiagonalValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCoSqDiVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : C
  B : C
  D : C
  E : C
  f : A ⟶ B
  g : A ⟶ D
  h : B ⟶ E
  k : D ⟶ E
  w : f ≫ h = g ≫ k
abbrev JFCoSqDiVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCoSqDiVlQData C
open Classical in
noncomputable abbrev JFCoSqDiVlQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCoSqDiVlQInputOf C) : S.A ⟶ S.E := let Q := Square.mk S.f S.g S.h S.k S.w; Q.f₁₂ ≫ Q.f₂₄
open Classical in
noncomputable abbrev JFCoSqDiVlQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCoSqDiVlQInputOf C) : S.A ⟶ S.E := let Q := Square.mk S.f S.g S.h S.k S.w; Q.f₁₃ ≫ Q.f₃₄
end CommutingSquareDiagonalValues
section StrongImageCompositeValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFStImCoVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  Y : C
  A : C
  f : X ⟶ Y
  m : A ⟶ Y
  e : X ⟶ A
  [h : Mono m]
  [k : StrongEpi e]
  w : e ≫ m = f
abbrev JFStImCoVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFStImCoVlQData C
open Classical in
noncomputable abbrev JFStImCoVlQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFStImCoVlQInputOf C) : S.X ⟶ S.Y := letI := S.h; letI := S.k; let t : StrongEpiMonoFactorisation S.f := StrongEpiMonoFactorisation.mk (MonoFactorisation.mk S.A S.m S.e S.w); t.e ≫ t.m
open Classical in
noncomputable abbrev JFStImCoVlQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFStImCoVlQInputOf C) : S.X ⟶ S.Y := S.f
end StrongImageCompositeValues
section SpectralPageIndexChains
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSpPaInChQInputOf where
  I : Type
  [p : Preorder I]
  K : Type
  c : ℤ → ComplexShape K
  r₀ : ℤ
  d : Abelian.SpectralObject.SpectralSequenceDataCore I c r₀
  r : ℤ
  h : r₀ ≤ r
  x : K
open Classical in
noncomputable abbrev JFSpPaInChQLawOf (S : JFSpPaInChQInputOf) : Prop := letI := S.p; let D : Abelian.SpectralObject.SpectralSequenceDataCore S.I S.c S.r₀ := S.d; Abelian.SpectralObject.SpectralSequenceDataCore.i₀ D S.r S.x S.h ≤ Abelian.SpectralObject.SpectralSequenceDataCore.i₁ D S.x ∧ Abelian.SpectralObject.SpectralSequenceDataCore.i₁ D S.x ≤ Abelian.SpectralObject.SpectralSequenceDataCore.i₂ D S.x ∧ Abelian.SpectralObject.SpectralSequenceDataCore.i₂ D S.x ≤ Abelian.SpectralObject.SpectralSequenceDataCore.i₃ D S.r S.x S.h
end SpectralPageIndexChains
section SpectralPageDegreeIncrements
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSpPaDeInQInputOf where
  I : Type
  [p : Preorder I]
  K : Type
  c : ℤ → ComplexShape K
  r₀ : ℤ
  d : Abelian.SpectralObject.SpectralSequenceDataCore I c r₀
  r : ℤ
  h : r₀ ≤ r
  x : K
  y : K
  w : (c r).Rel x y
open Classical in
noncomputable abbrev JFSpPaDeInQLawOf (S : JFSpPaDeInQInputOf) : Prop := letI := S.p; let D : Abelian.SpectralObject.SpectralSequenceDataCore S.I S.c S.r₀ := S.d; Abelian.SpectralObject.SpectralSequenceDataCore.deg D S.x + 1 = Abelian.SpectralObject.SpectralSequenceDataCore.deg D S.y
end SpectralPageDegreeIncrements
section SpectralPageComponentValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSpPaCpVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  I : Type
  [p : Preorder I]
  K : Type
  c : ℤ → ComplexShape K
  r₀ : ℤ
  d : Abelian.SpectralObject.SpectralSequenceDataCore I c r₀
  r : ℤ
  h : r₀ ≤ r
  x : K
  [a : Abelian C]
  X : Abelian.SpectralObject C I
abbrev JFSpPaCpVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSpPaCpVlQData C
open Classical in
noncomputable abbrev JFSpPaCpVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSpPaCpVlQInputOf C) : Prop := letI := S.p; letI := S.a; (Abelian.SpectralObject.SpectralSequence.page S.X S.d S.r S.h).X S.x = Abelian.SpectralObject.SpectralSequence.pageX S.X S.d S.r S.x S.h
end SpectralPageComponentValues
section SpectralPageDifferentialValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSpPaDiVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  I : Type
  [p : Preorder I]
  K : Type
  c : ℤ → ComplexShape K
  r₀ : ℤ
  d : Abelian.SpectralObject.SpectralSequenceDataCore I c r₀
  r : ℤ
  h : r₀ ≤ r
  x : K
  [a : Abelian C]
  X : Abelian.SpectralObject C I
  y : K
abbrev JFSpPaDiVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSpPaDiVlQData C
open Classical in
noncomputable abbrev JFSpPaDiVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSpPaDiVlQInputOf C) : Prop := letI := S.p; letI := S.a; (Abelian.SpectralObject.SpectralSequence.page S.X S.d S.r S.h).d S.x S.y = Abelian.SpectralObject.SpectralSequence.pageD S.X S.d S.r S.x S.y S.h
end SpectralPageDifferentialValues
section SpectralPageCanonicalIndexValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSpPaCaInVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  I : Type
  [p : Preorder I]
  K : Type
  c : ℤ → ComplexShape K
  r₀ : ℤ
  d : Abelian.SpectralObject.SpectralSequenceDataCore I c r₀
  r : ℤ
  h : r₀ ≤ r
  x : K
  [a : Abelian C]
  X : Abelian.SpectralObject C I
abbrev JFSpPaCaInVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSpPaCaInVlQData C
open Classical in
noncomputable abbrev JFSpPaCaInVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSpPaCaInVlQInputOf C) : Prop := letI := S.p; letI := S.a; let e := Abelian.SpectralObject.SpectralSequence.pageXIso S.X S.d S.r S.h S.x (S.d.i₀ S.r S.x S.h) (S.d.i₁ S.x) (S.d.i₂ S.x) (S.d.i₃ S.r S.x S.h) rfl rfl rfl rfl (S.d.deg S.x - 1) (S.d.deg S.x) (S.d.deg S.x + 1) rfl (by lia) rfl; e.hom ≫ e.inv = 𝟙 _
end SpectralPageCanonicalIndexValues
section SpectralSequencePageRecoveryValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSpSePaReVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  I : Type
  [p : Preorder I]
  K : Type
  c : ℤ → ComplexShape K
  r₀ : ℤ
  d : Abelian.SpectralObject.SpectralSequenceDataCore I c r₀
  r : ℤ
  h : r₀ ≤ r
  x : K
  [a : Abelian C]
  X : Abelian.SpectralObject C I
  [u : X.HasSpectralSequence d]
abbrev JFSpSePaReVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSpSePaReVlQData C
open Classical in
noncomputable abbrev JFSpSePaReVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSpSePaReVlQInputOf C) : Prop := letI := S.p; letI := S.a; letI : Abelian.SpectralObject.HasSpectralSequence S.X S.d := S.u; ((Abelian.SpectralObject.spectralSequence S.X S.d).page S.r S.h).X S.x = Abelian.SpectralObject.SpectralSequence.pageX S.X S.d S.r S.x S.h
end SpectralSequencePageRecoveryValues
section CommaIsomorphismAssemblyValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCoIsAsVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  E : Type
  [e : Leanify.Types.SmallCategory E]
  L : D ⥤ C
  R : E ⥤ C
  X : Comma L R
  Y : Comma L R
  l : X.left ≅ Y.left
  r : X.right ≅ Y.right
  w : L.map l.hom ≫ Y.hom = X.hom ≫ R.map r.hom
abbrev JFCoIsAsVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCoIsAsVlQData C
open Classical in
noncomputable abbrev JFCoIsAsVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCoIsAsVlQInputOf C) : Prop := letI := S.d; letI := S.e; let i := Comma.isoMk (X := S.X) (Y := S.Y) S.l S.r S.w; (Comma.leftIso i).hom = S.l.hom ∧ (Comma.rightIso i).hom = S.r.hom
end CommaIsomorphismAssemblyValues
section PairedCommaIdentityComparisons
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPaCoIdentityCpQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  E : Type
  [e : Leanify.Types.SmallCategory E]
  L : D ⥤ C
  R : E ⥤ C
abbrev JFPaCoIdentityCpQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFPaCoIdentityCpQData C
open Classical in
noncomputable abbrev JFPaCoIdentityCpQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPaCoIdentityCpQInputOf C) : Prop := letI := S.d; letI := S.e; let i := Comma.mapLeftId S.L S.R; let j := Comma.mapRightId S.R S.L; i.hom ≫ i.inv = 𝟙 _ ∧ j.hom ≫ j.inv = 𝟙 _
end PairedCommaIdentityComparisons
section PairedCommaCompositionComparisons
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPaCoCompositionCpQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  E : Type
  [e : Leanify.Types.SmallCategory E]
  L : D ⥤ C
  R : E ⥤ C
  A : D ⥤ C
  B : D ⥤ C
  U : E ⥤ C
  V : E ⥤ C
  a : L ⟶ A
  b : A ⟶ B
  f : R ⟶ U
  g : U ⟶ V
abbrev JFPaCoCompositionCpQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFPaCoCompositionCpQData C
open Classical in
noncomputable abbrev JFPaCoCompositionCpQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPaCoCompositionCpQInputOf C) : Prop := letI := S.d; letI := S.e; let i := Comma.mapLeftComp S.R S.a S.b; let j := Comma.mapRightComp S.L S.g S.f; i.hom ≫ i.inv = 𝟙 _ ∧ j.hom ≫ j.inv = 𝟙 _
end PairedCommaCompositionComparisons
section PairedCommaEqualityComparisons
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPaCoEqualityCpQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  E : Type
  [e : Leanify.Types.SmallCategory E]
  L : D ⥤ C
  R : E ⥤ C
  A : D ⥤ C
  B : E ⥤ C
  a : L ⟶ A
  b : L ⟶ A
  f : R ⟶ B
  g : R ⟶ B
  h : a = b
  k : f = g
abbrev JFPaCoEqualityCpQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFPaCoEqualityCpQData C
open Classical in
noncomputable abbrev JFPaCoEqualityCpQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPaCoEqualityCpQInputOf C) : Prop := letI := S.d; letI := S.e; let i := Comma.mapLeftEq S.R S.a S.b S.h; let j := Comma.mapRightEq S.L S.f S.g S.k; i.hom ≫ i.inv = 𝟙 _ ∧ j.hom ≫ j.inv = 𝟙 _
end PairedCommaEqualityComparisons
section PairedCommaOppositeComparisons
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPaCoOppositeCpQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  E : Type
  [e : Leanify.Types.SmallCategory E]
  L : D ⥤ C
  R : E ⥤ C
abbrev JFPaCoOppositeCpQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFPaCoOppositeCpQData C
open Classical in
noncomputable abbrev JFPaCoOppositeCpQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPaCoOppositeCpQInputOf C) : Prop := letI := S.d; letI := S.e; let i := Comma.opFunctorCompFst S.L S.R; let j := Comma.opFunctorCompSnd S.L S.R; i.hom ≫ i.inv = 𝟙 _ ∧ j.hom ≫ j.inv = 𝟙 _
end PairedCommaOppositeComparisons
section PairedCommaProjectionComparisons
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPaCoProjectionCpQData (C : Type) [Leanify.Types.SmallCategory C] where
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
  L : D ⥤ C
  R : E ⥤ C
  A : H ⥤ J
  B : I ⥤ J
  U : D ⥤ H
  V : E ⥤ I
  F : C ⥤ J
  α : U ⋙ A ⟶ L ⋙ F
  β : R ⋙ F ⟶ V ⋙ B
abbrev JFPaCoProjectionCpQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFPaCoProjectionCpQData C
open Classical in
noncomputable abbrev JFPaCoProjectionCpQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPaCoProjectionCpQInputOf C) : Prop := letI := S.d; letI := S.e; letI := S.h; letI := S.i; letI := S.j; let i := Comma.mapFst S.α S.β; let j := Comma.mapSnd S.α S.β; i.hom ≫ i.inv = 𝟙 _ ∧ j.hom ≫ j.inv = 𝟙 _
end PairedCommaProjectionComparisons
section CommaLeftChangeEquivalenceUnits
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCoLeftChangeEqUnQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  E : Type
  [e : Leanify.Types.SmallCategory E]
  L : D ⥤ C
  R : E ⥤ C
  M : D ⥤ C
  i : L ≅ M
abbrev JFCoLeftChangeEqUnQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCoLeftChangeEqUnQData C
open Classical in
noncomputable abbrev JFCoLeftChangeEqUnQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCoLeftChangeEqUnQInputOf C) : Prop := letI := S.d; letI := S.e; let i := (Comma.mapLeftIso S.R S.i).unitIso; i.hom ≫ i.inv = 𝟙 _
end CommaLeftChangeEquivalenceUnits
section CommaOppositeEquivalenceUnits
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCoOppositeEqUnQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  E : Type
  [e : Leanify.Types.SmallCategory E]
  L : D ⥤ C
  R : E ⥤ C
abbrev JFCoOppositeEqUnQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCoOppositeEqUnQData C
open Classical in
noncomputable abbrev JFCoOppositeEqUnQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCoOppositeEqUnQInputOf C) : Prop := letI := S.d; letI := S.e; let i := (Comma.opEquiv S.L S.R).unitIso; i.hom ≫ i.inv = 𝟙 _
end CommaOppositeEquivalenceUnits
section CenterMultiplicationComponentValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCeMuCpVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  x : CatCenter C
  y : CatCenter C
  X : C
abbrev JFCeMuCpVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCeMuCpVlQData C
open Classical in
noncomputable abbrev JFCeMuCpVlQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCeMuCpVlQInputOf C) : S.X ⟶ S.X := CatCenter.app (S.x * S.y) S.X
open Classical in
noncomputable abbrev JFCeMuCpVlQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCeMuCpVlQInputOf C) : S.X ⟶ S.X := CatCenter.app S.x S.X ≫ CatCenter.app S.y S.X
end CenterMultiplicationComponentValues
section FreeBicategoryLeftRepresentatives
open CategoryTheory CategoryTheory.Limits Opposite CategoryTheory.Bicategory
structure JFFrBiLeftRpQData (C : Type) [Leanify.Types.SmallQuiver C] where
  X : FreeBicategory C
  Y : FreeBicategory C
  f : X ⟶ Y
abbrev JFFrBiLeftRpQInputOf (C : Type) [Leanify.Types.SmallQuiver C] := JFFrBiLeftRpQData C
open Classical in
noncomputable abbrev JFFrBiLeftRpQLawOf {C : Type} [Leanify.Types.SmallQuiver C] (S : JFFrBiLeftRpQInputOf C) : Prop := (λ_ S.f).hom = Quot.mk FreeBicategory.Rel (FreeBicategory.Hom₂.left_unitor S.f) ∧ (λ_ S.f).inv = Quot.mk FreeBicategory.Rel (FreeBicategory.Hom₂.left_unitor_inv S.f)
end FreeBicategoryLeftRepresentatives
section FreeBicategoryRightRepresentatives
open CategoryTheory CategoryTheory.Limits Opposite CategoryTheory.Bicategory
structure JFFrBiRightRpQData (C : Type) [Leanify.Types.SmallQuiver C] where
  X : FreeBicategory C
  Y : FreeBicategory C
  f : X ⟶ Y
abbrev JFFrBiRightRpQInputOf (C : Type) [Leanify.Types.SmallQuiver C] := JFFrBiRightRpQData C
open Classical in
noncomputable abbrev JFFrBiRightRpQLawOf {C : Type} [Leanify.Types.SmallQuiver C] (S : JFFrBiRightRpQInputOf C) : Prop := (ρ_ S.f).hom = Quot.mk FreeBicategory.Rel (FreeBicategory.Hom₂.right_unitor S.f) ∧ (ρ_ S.f).inv = Quot.mk FreeBicategory.Rel (FreeBicategory.Hom₂.right_unitor_inv S.f)
end FreeBicategoryRightRepresentatives
section FreeBicategoryAssociatorRepresentatives
open CategoryTheory CategoryTheory.Limits Opposite CategoryTheory.Bicategory
structure JFFrBiAssociatorRpQData (C : Type) [Leanify.Types.SmallQuiver C] where
  X : FreeBicategory C
  Y : FreeBicategory C
  f : X ⟶ Y
  Z : FreeBicategory C
  g : Y ⟶ Z
  W : FreeBicategory C
  h : Z ⟶ W
abbrev JFFrBiAssociatorRpQInputOf (C : Type) [Leanify.Types.SmallQuiver C] := JFFrBiAssociatorRpQData C
open Classical in
noncomputable abbrev JFFrBiAssociatorRpQLawOf {C : Type} [Leanify.Types.SmallQuiver C] (S : JFFrBiAssociatorRpQInputOf C) : Prop := (α_ S.f S.g S.h).hom = Quot.mk FreeBicategory.Rel (FreeBicategory.Hom₂.associator S.f S.g S.h) ∧ (α_ S.f S.g S.h).inv = Quot.mk FreeBicategory.Rel (FreeBicategory.Hom₂.associator_inv S.f S.g S.h)
end FreeBicategoryAssociatorRepresentatives
section FreeBicategoryWhiskerRepresentatives
open CategoryTheory CategoryTheory.Limits Opposite CategoryTheory.Bicategory
structure JFFrBiWsRpQData (C : Type) [Leanify.Types.SmallQuiver C] where
  X : FreeBicategory C
  Y : FreeBicategory C
  f : X ⟶ Y
  Z : FreeBicategory C
  g : Y ⟶ Z
  W : FreeBicategory C
  h : Z ⟶ W
  j : Y ⟶ Z
  k : Y ⟶ Z
  e : FreeBicategory.Hom₂ g j
  t : FreeBicategory.Hom₂ j k
abbrev JFFrBiWsRpQInputOf (C : Type) [Leanify.Types.SmallQuiver C] := JFFrBiWsRpQData C
open Classical in
noncomputable abbrev JFFrBiWsRpQLawOf {C : Type} [Leanify.Types.SmallQuiver C] (S : JFFrBiWsRpQInputOf C) : Prop := let e := FreeBicategory.Hom₂.vcomp S.e S.t; S.f ◁ (Quot.mk FreeBicategory.Rel e : S.g ⟶ S.k) = Quot.mk FreeBicategory.Rel (FreeBicategory.Hom₂.whisker_left S.f e) ∧ (Quot.mk FreeBicategory.Rel e : S.g ⟶ S.k) ▷ S.h = Quot.mk FreeBicategory.Rel (FreeBicategory.Hom₂.whisker_right S.h e)
end FreeBicategoryWhiskerRepresentatives
section FreeBicategoryIdentityRepresentatives
open CategoryTheory CategoryTheory.Limits Opposite CategoryTheory.Bicategory
structure JFFrBiIdRpQData (C : Type) [Leanify.Types.SmallQuiver C] where
  X : FreeBicategory C
  Y : FreeBicategory C
  f : X ⟶ Y
abbrev JFFrBiIdRpQInputOf (C : Type) [Leanify.Types.SmallQuiver C] := JFFrBiIdRpQData C
open Classical in
noncomputable abbrev JFFrBiIdRpQLawOf {C : Type} [Leanify.Types.SmallQuiver C] (S : JFFrBiIdRpQInputOf C) : Prop := 𝟙 S.f = Quot.mk FreeBicategory.Rel (FreeBicategory.Hom₂.id S.f)
end FreeBicategoryIdentityRepresentatives
section FreeMonoidalLeftRepresentatives
open CategoryTheory CategoryTheory.Limits Opposite CategoryTheory.MonoidalCategory
structure JFFrMoLeftRpQData (C : Type) where
  X : FreeMonoidalCategory C
abbrev JFFrMoLeftRpQInputOf (C : Type) := JFFrMoLeftRpQData C
open Classical in
noncomputable abbrev JFFrMoLeftRpQLawOf {C : Type} (S : JFFrMoLeftRpQInputOf C) : Prop := (λ_ S.X).hom = Quotient.mk _ (FreeMonoidalCategory.Hom.l_hom S.X) ∧ (λ_ S.X).inv = Quotient.mk _ (FreeMonoidalCategory.Hom.l_inv S.X)
end FreeMonoidalLeftRepresentatives
section FreeMonoidalRightRepresentatives
open CategoryTheory CategoryTheory.Limits Opposite CategoryTheory.MonoidalCategory
structure JFFrMoRightRpQData (C : Type) where
  X : FreeMonoidalCategory C
abbrev JFFrMoRightRpQInputOf (C : Type) := JFFrMoRightRpQData C
open Classical in
noncomputable abbrev JFFrMoRightRpQLawOf {C : Type} (S : JFFrMoRightRpQInputOf C) : Prop := (ρ_ S.X).hom = Quotient.mk _ (FreeMonoidalCategory.Hom.ρ_hom S.X) ∧ (ρ_ S.X).inv = Quotient.mk _ (FreeMonoidalCategory.Hom.ρ_inv S.X)
end FreeMonoidalRightRepresentatives
section FreeMonoidalAssociatorRepresentatives
open CategoryTheory CategoryTheory.Limits Opposite CategoryTheory.MonoidalCategory
structure JFFrMoAssociatorRpQData (C : Type) where
  X : FreeMonoidalCategory C
  Y : FreeMonoidalCategory C
  Z : FreeMonoidalCategory C
abbrev JFFrMoAssociatorRpQInputOf (C : Type) := JFFrMoAssociatorRpQData C
open Classical in
noncomputable abbrev JFFrMoAssociatorRpQLawOf {C : Type} (S : JFFrMoAssociatorRpQInputOf C) : Prop := (α_ S.X S.Y S.Z).hom = Quotient.mk _ (FreeMonoidalCategory.Hom.α_hom S.X S.Y S.Z) ∧ (α_ S.X S.Y S.Z).inv = Quotient.mk _ (FreeMonoidalCategory.Hom.α_inv S.X S.Y S.Z)
end FreeMonoidalAssociatorRepresentatives
section FreeMonoidalWhiskerRepresentatives
open CategoryTheory CategoryTheory.Limits Opposite CategoryTheory.MonoidalCategory
structure JFFrMoWsRpQData (C : Type) where
  X : FreeMonoidalCategory C
  Y : FreeMonoidalCategory C
  Z : FreeMonoidalCategory C
  f : FreeMonoidalCategory.Hom X Y
abbrev JFFrMoWsRpQInputOf (C : Type) := JFFrMoWsRpQData C
open Classical in
noncomputable abbrev JFFrMoWsRpQLawOf {C : Type} (S : JFFrMoWsRpQInputOf C) : Prop := S.Z ◁ (Quotient.mk _ S.f : S.X ⟶ S.Y) = Quotient.mk _ (FreeMonoidalCategory.Hom.whiskerLeft S.Z S.f) ∧ (Quotient.mk _ S.f : S.X ⟶ S.Y) ▷ S.Z = Quotient.mk _ (FreeMonoidalCategory.Hom.whiskerRight S.f S.Z)
end FreeMonoidalWhiskerRepresentatives
section FreeMonoidalTensorRepresentatives
open CategoryTheory CategoryTheory.Limits Opposite CategoryTheory.MonoidalCategory
structure JFFrMoTeRpQData (C : Type) where
  X : FreeMonoidalCategory C
  Y : FreeMonoidalCategory C
  Z : FreeMonoidalCategory C
  W : FreeMonoidalCategory C
  f : FreeMonoidalCategory.Hom X Y
  g : FreeMonoidalCategory.Hom Z W
abbrev JFFrMoTeRpQInputOf (C : Type) := JFFrMoTeRpQData C
open Classical in
noncomputable abbrev JFFrMoTeRpQLawOf {C : Type} (S : JFFrMoTeRpQInputOf C) : Prop := let f : S.X ⟶ S.Y := Quotient.mk _ S.f; let g : S.Z ⟶ S.W := Quotient.mk _ S.g; f ⊗ₘ g = (Quotient.mk _ (FreeMonoidalCategory.Hom.tensor S.f S.g) : (S.X ⊗ S.Z) ⟶ (S.Y ⊗ S.W))
end FreeMonoidalTensorRepresentatives
section FreeMonoidalCompositionRepresentatives
open CategoryTheory CategoryTheory.Limits Opposite CategoryTheory.MonoidalCategory
structure JFFrMoCoRpQData (C : Type) where
  X : FreeMonoidalCategory C
  Y : FreeMonoidalCategory C
  Z : FreeMonoidalCategory C
  f : FreeMonoidalCategory.Hom X Y
  g : FreeMonoidalCategory.Hom Y Z
abbrev JFFrMoCoRpQInputOf (C : Type) := JFFrMoCoRpQData C
open Classical in
noncomputable abbrev JFFrMoCoRpQLawOf {C : Type} (S : JFFrMoCoRpQInputOf C) : Prop := let f : S.X ⟶ S.Y := Quotient.mk _ S.f; let g : S.Y ⟶ S.Z := Quotient.mk _ S.g; f ≫ g = (Quotient.mk _ (FreeMonoidalCategory.Hom.comp S.f S.g) : S.X ⟶ S.Z) ∧ 𝟙 S.X = (Quotient.mk _ (FreeMonoidalCategory.Hom.id S.X) : S.X ⟶ S.X)
end FreeMonoidalCompositionRepresentatives

section
structure JBIsometricRestrictionOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  f : E →ₗ[ℝ] E
  h : ∀ x, ‖f x‖ = ‖x‖
  S : Submodule ℝ E
  x : S
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBIsometricRestrictionPointOf (z : JBIsometricRestrictionOf E) : E :=
  (LinearIsometry.submoduleMap z.S (LinearIsometry.mk z.f z.h) z.x : E)
noncomputable abbrev JBIsometricRestrictionImageOf (z : JBIsometricRestrictionOf E) : E :=
  (((LinearIsometry.mk z.f z.h).toContinuousLinearMap.restrict (p := z.S) (q := (z.S.map (LinearIsometry.mk z.f z.h).toLinearMap)) (fun _ hx => Submodule.mem_map_of_mem hx)) z.x : E)
noncomputable abbrev JBIsometricRestrictionRestrictOf (z : JBIsometricRestrictionOf E) : Prop :=
  ((LinearIsometry.mk z.f z.h).toContinuousLinearMap.restrict (p := z.S) (q := (z.S.map (LinearIsometry.mk z.f z.h).toLinearMap)) (fun _ hx => Submodule.mem_map_of_mem hx)) = (((LinearIsometry.mk z.f z.h).toContinuousLinearMap.domRestrict z.S).codRestrict (z.S.map (LinearIsometry.mk z.f z.h).toLinearMap) (fun x => Submodule.mem_map_of_mem x.2))
noncomputable abbrev JBIsometricRestrictionNormOf (z : JBIsometricRestrictionOf E) : Prop :=
  ‖LinearIsometry.submoduleMap z.S (LinearIsometry.mk z.f z.h) z.x‖ = ‖z.x‖
noncomputable abbrev JBIsometricRestrictionConformalOf (z : JBIsometricRestrictionOf E) : Prop :=
  IsConformalMap (LinearIsometry.mk z.f z.h).toContinuousLinearMap
noncomputable abbrev JBIsometricRestrictionIdentityOf (z : JBIsometricRestrictionOf E) : Prop :=
  (LinearIsometry.id : E →ₗᵢ[ℝ] E).comp (LinearIsometry.mk z.f z.h) = (LinearIsometry.mk z.f z.h)

end
section
structure JBAssembledHomeoOf (E : Type) [TopologicalSpace E] where
  f : E ≃ E
  h : Continuous f
  i : Continuous f.symm
  x : E
variable {E : Type} [TopologicalSpace E]
noncomputable abbrev JBAssembledHomeoValueOf (z : JBAssembledHomeoOf E) : E :=
  (Homeomorph.mk z.f z.h z.i) z.x
noncomputable abbrev JBAssembledHomeoUnderlyingOf (z : JBAssembledHomeoOf E) : E :=
  z.f z.x
noncomputable abbrev JBAssembledHomeoLeftOf (z : JBAssembledHomeoOf E) : Prop :=
  let e := (Homeomorph.mk z.f z.h z.i); e.symm (e z.x) = z.x
noncomputable abbrev JBAssembledHomeoRightOf (z : JBAssembledHomeoOf E) : Prop :=
  let e := (Homeomorph.mk z.f z.h z.i); e (e.symm z.x) = z.x
end
section
structure JBAssembledUniformOf (E : Type) [UniformSpace E] where
  f : E ≃ E
  h : UniformContinuous f
  i : UniformContinuous f.symm
  x : E
variable {E : Type} [UniformSpace E]
noncomputable abbrev JBAssembledUniformValueOf (z : JBAssembledUniformOf E) : E :=
  (UniformEquiv.mk z.f z.h z.i) z.x
noncomputable abbrev JBAssembledUniformUnderlyingOf (z : JBAssembledUniformOf E) : E :=
  z.f z.x
noncomputable abbrev JBAssembledUniformLeftOf (z : JBAssembledUniformOf E) : Prop :=
  let e := (UniformEquiv.mk z.f z.h z.i); e.symm (e z.x) = z.x
noncomputable abbrev JBAssembledUniformRightOf (z : JBAssembledUniformOf E) : Prop :=
  let e := (UniformEquiv.mk z.f z.h z.i); e (e.symm z.x) = z.x
end
section
structure JBAssembledMeasOf (E : Type) [MeasurableSpace E] where
  f : E ≃ E
  h : Measurable f
  i : Measurable f.symm
  x : E
variable {E : Type} [MeasurableSpace E]
noncomputable abbrev JBAssembledMeasValueOf (z : JBAssembledMeasOf E) : E :=
  (MeasurableEquiv.mk z.f z.h z.i) z.x
noncomputable abbrev JBAssembledMeasUnderlyingOf (z : JBAssembledMeasOf E) : E :=
  z.f z.x
noncomputable abbrev JBAssembledMeasLeftOf (z : JBAssembledMeasOf E) : Prop :=
  let e := (MeasurableEquiv.mk z.f z.h z.i); e.symm (e z.x) = z.x
noncomputable abbrev JBAssembledMeasRightOf (z : JBAssembledMeasOf E) : Prop :=
  let e := (MeasurableEquiv.mk z.f z.h z.i); e (e.symm z.x) = z.x
end
section
structure JBAssembledMetricOf (E : Type) [MetricSpace E] where
  f : E ≃ E
  h : Isometry f
  x : E
variable {E : Type} [MetricSpace E]
noncomputable abbrev JBAssembledMetricValueOf (z : JBAssembledMetricOf E) : E :=
  (IsometryEquiv.mk z.f z.h) z.x
noncomputable abbrev JBAssembledMetricUnderlyingOf (z : JBAssembledMetricOf E) : E :=
  z.f z.x
noncomputable abbrev JBAssembledMetricLeftOf (z : JBAssembledMetricOf E) : Prop :=
  let e := (IsometryEquiv.mk z.f z.h); e.symm (e z.x) = z.x
noncomputable abbrev JBAssembledMetricRightOf (z : JBAssembledMetricOf E) : Prop :=
  let e := (IsometryEquiv.mk z.f z.h); e (e.symm z.x) = z.x
end
section
structure JBAssembledLinearIsoOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  f : E ≃ₗ[ℝ] E
  h : ∀ x, ‖f x‖ = ‖x‖
  x : E
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBAssembledLinearIsoValueOf (z : JBAssembledLinearIsoOf E) : E :=
  (LinearIsometryEquiv.mk z.f z.h) z.x
noncomputable abbrev JBAssembledLinearIsoUnderlyingOf (z : JBAssembledLinearIsoOf E) : E :=
  z.f z.x
noncomputable abbrev JBAssembledLinearIsoLeftOf (z : JBAssembledLinearIsoOf E) : Prop :=
  let e := (LinearIsometryEquiv.mk z.f z.h); e.symm (e z.x) = z.x
noncomputable abbrev JBAssembledLinearIsoRightOf (z : JBAssembledLinearIsoOf E) : Prop :=
  let e := (LinearIsometryEquiv.mk z.f z.h); e (e.symm z.x) = z.x
end
section
structure JBChartConstructionOf (E : Type) [TopologicalSpace E] where
  e : PartialEquiv E E
  h : ContinuousOn e e.source
  i : ContinuousOn e.symm e.target
  s : IsOpen e.source
  t : IsOpen e.target
  x : e.source
variable {E : Type} [TopologicalSpace E]
noncomputable abbrev JBChartConstructionForwardOf (z : JBChartConstructionOf E) : E :=
  (OpenPartialHomeomorph.mk (PartialHomeomorph.mk z.e z.h z.i) z.s z.t) z.x
noncomputable abbrev JBChartConstructionUnderlyingOf (z : JBChartConstructionOf E) : E :=
  z.e z.x
noncomputable abbrev JBChartConstructionTargetOf (z : JBChartConstructionOf E) : Prop :=
  (OpenPartialHomeomorph.mk (PartialHomeomorph.mk z.e z.h z.i) z.s z.t) z.x ∈ z.e.target
noncomputable abbrev JBChartConstructionInverseOf (z : JBChartConstructionOf E) : Prop :=
  let c := (OpenPartialHomeomorph.mk (PartialHomeomorph.mk z.e z.h z.i) z.s z.t); c.symm (c z.x) = z.x
end
section
structure JBClopenConstructionOf (E : Type) [TopologicalSpace E] where
  s : Set E
  h : IsClopen s
  x : s
  f : E → E
  g : IsLocallyConstant f
variable {E : Type} [TopologicalSpace E]
noncomputable abbrev JBClopenConstructionValueOf (z : JBClopenConstructionOf E) : E :=
  LocallyConstant.mk z.f z.g z.x
noncomputable abbrev JBClopenConstructionOriginalOf (z : JBClopenConstructionOf E) : E :=
  z.f z.x
noncomputable abbrev JBClopenConstructionClosedOf (z : JBClopenConstructionOf E) : Prop :=
  (z.x : E) ∈ TopologicalSpace.Closeds.mk z.s z.h.isClosed
noncomputable abbrev JBClopenConstructionClopenOf (z : JBClopenConstructionOf E) : Prop :=
  (z.x : E) ∈ TopologicalSpace.Clopens.mk z.s z.h
end
end Leanify.Types
