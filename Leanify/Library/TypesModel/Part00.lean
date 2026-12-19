import Leanify.Library.TypesModel.Base

namespace Leanify.Types
variable {α β : Type}

/-- Skew adjoint endomorphism for the pulled back form. -/
noncomputable abbrev BilinearSkewTransport (R : Type) [CommRing R] : Type 1 :=
  Σ N M : ModuleCat.{0} R, Σ B : LinearMap.BilinForm R M, Σ e : N ≃ₗ[R] M, ↥(skewAdjointLieSubalgebra (B.compl₁₂ e.toLinearMap e.toLinearMap))
/-- Skew adjoint endomorphism for the original form. -/
noncomputable abbrev BilinearSkewTransportTarget (R : Type) [CommRing R] : Type 1 :=
  Σ N M : ModuleCat.{0} R, Σ B : LinearMap.BilinForm R M, Σ _e : N ≃ₗ[R] M, ↥(skewAdjointLieSubalgebra B)
noncomputable def BilinearToOriginal {R : Type} [CommRing R] (x : BilinearSkewTransport R) : BilinearSkewTransportTarget R := ⟨x.1,x.2.1,x.2.2.1,x.2.2.2.1,(skewAdjointLieSubalgebraEquiv x.2.2.1 x.2.2.2.1) x.2.2.2.2⟩
noncomputable def BilinearToSource {R : Type} [CommRing R] (x : BilinearSkewTransportTarget R) : BilinearSkewTransport R := ⟨x.1,x.2.1,x.2.2.1,x.2.2.2.1,(skewAdjointLieSubalgebraEquiv x.2.2.1 x.2.2.2.1).symm x.2.2.2.2⟩
/-- Skew adjoint matrix for the original form. -/
noncomputable abbrev MatrixSkewTransport (R : Type) [CommRing R] : Type :=
  Σ k l : ℕ, Σ J : Matrix (Fin k) (Fin k) R, Σ _e : {σ : Matrix (Fin k) (Fin k) R ≃ₐ[R] Matrix (Fin l) (Fin l) R // ∀ A, Matrix.transpose (σ A) = σ (Matrix.transpose A)}, ↥(skewAdjointMatricesLieSubalgebra J)
/-- Skew adjoint matrix for the transported form. -/
noncomputable abbrev MatrixSkewTransportTarget (R : Type) [CommRing R] : Type :=
  Σ k l : ℕ, Σ J : Matrix (Fin k) (Fin k) R, Σ e : {σ : Matrix (Fin k) (Fin k) R ≃ₐ[R] Matrix (Fin l) (Fin l) R // ∀ A, Matrix.transpose (σ A) = σ (Matrix.transpose A)}, ↥(skewAdjointMatricesLieSubalgebra (e.val J))
noncomputable def MatrixToOriginal {R : Type} [CommRing R] (x : MatrixSkewTransport R) : MatrixSkewTransportTarget R := ⟨x.1,x.2.1,x.2.2.1,x.2.2.2.1,(skewAdjointMatricesLieSubalgebraEquivTranspose x.2.2.1 x.2.2.2.1.val x.2.2.2.1.property) x.2.2.2.2⟩
noncomputable def MatrixToSource {R : Type} [CommRing R] (x : MatrixSkewTransportTarget R) : MatrixSkewTransport R := ⟨x.1,x.2.1,x.2.2.1,x.2.2.2.1,(skewAdjointMatricesLieSubalgebraEquivTranspose x.2.2.1 x.2.2.2.1.val x.2.2.2.1.property).symm x.2.2.2.2⟩
/-- A finite dimensional nilpotent Lie algebra with a candidate weight. -/
structure NilpotentWeightData (K : Type) [Field K] where
  L : Type
  [ring : LieRing L]
  [algebra : LieAlgebra K L]
  [finite : Module.Finite K L]
  [nilp : LieRing.IsNilpotent L]
  χ : L → K
/-- Adjoint weight chain. -/
noncomputable abbrev AdjointWeightChain (K : Type) [Field K] [CharZero K] : Type 1 :=
  Σ d : NilpotentWeightData K, (d.L → K) × ℤ × ℤ
/-- Marked adjoint subspace. -/
noncomputable abbrev AdjointWeightSubspace (K : Type) [Field K] [CharZero K] : Type 1 :=
  Σ d : NilpotentWeightData K, letI := d.ring; letI := d.algebra; letI := d.finite; letI := d.nilp; LieSubmodule K d.L d.L
noncomputable abbrev ChainWeightSpace {K : Type} [Field K] [CharZero K] (x : AdjointWeightChain K) : AdjointWeightSubspace K := let d := x.1; letI := d.ring; letI := d.algebra; letI := d.finite; letI := d.nilp; ⟨d,LieModule.genWeightSpaceChain d.L x.2.1 d.χ x.2.2.1 x.2.2.2⟩
noncomputable abbrev ReverseChainWeightSpace {K : Type} [Field K] [CharZero K] (x : AdjointWeightChain K) : AdjointWeightSubspace K := let d := x.1; letI := d.ring; letI := d.algebra; letI := d.finite; letI := d.nilp; ⟨d,LieModule.genWeightSpaceChain d.L (-x.2.1) d.χ (-x.2.2.2) (-x.2.2.1)⟩
/-- Shifted adjoint action datum. -/
noncomputable abbrev ShiftedAdjointOperand (K : Type) [Field K] [CharZero K] : Type 1 :=
  Σ d : NilpotentWeightData K, letI := d.ring; letI := d.algebra; letI := d.finite; letI := d.nilp; d.L × ↥(LieModule.shiftedGenWeightSpace K d.L d.L d.χ)
/-- Element of a marked lie algebra. -/
noncomputable abbrev AdjointWeightElement (K : Type) [Field K] [CharZero K] : Type 1 :=
  Σ d : NilpotentWeightData K, d.L
noncomputable abbrev ShiftedAdjointResult {K : Type} [Field K] [CharZero K] (x : ShiftedAdjointOperand K) : AdjointWeightElement K := let d := x.1; letI := d.ring; letI := d.algebra; letI := d.finite; letI := d.nilp; ⟨d,(⁅x.2.1,x.2.2⁆ : LieModule.shiftedGenWeightSpace K d.L d.L d.χ).val⟩
noncomputable abbrev SubtractWeightAction {K : Type} [Field K] [CharZero K] (x : ShiftedAdjointOperand K) : AdjointWeightElement K := let d := x.1; letI := d.ring; letI := d.algebra; letI := d.finite; letI := d.nilp; ⟨d,⁅x.2.1,x.2.2.val⁆ - d.χ x.2.1 • x.2.2.val⟩
/-- Pair of arguments giving nonzero values. -/
noncomputable abbrev NonzeroFieldRatio (K : Type) [Field K] : Type 1 :=
  Σ R : CommRingCat.{0}, Σ f : R →*₀ K, {r : R // f r ≠ 0} × {s : R // f s ≠ 0}
/-- Value group element of a multiplicative map taking values. -/
noncomputable abbrev NonzeroRatioGroup (K : Type) [Field K] : Type 1 :=
  Σ R : CommRingCat.{0}, Σ f : R →*₀ K, ↥(MonoidWithZeroHom.valueGroup f)
noncomputable abbrev FieldRatioUnit {K : Type} [Field K] (x : NonzeroFieldRatio K) : NonzeroRatioGroup K := ⟨x.1,x.2.1,MonoidWithZeroHom.valueGroup.mk x.2.1 x.2.2.1.val x.2.2.2.val x.2.2.1.property x.2.2.2.property⟩
noncomputable abbrev FieldRatioImage {K : Type} [Field K] (x : NonzeroRatioGroup K) : K := x.2.2.val.val
noncomputable abbrev FieldRatioReverse {K : Type} [Field K] (x : NonzeroFieldRatio K) : NonzeroFieldRatio K := ⟨x.1,x.2.1,x.2.2.swap⟩
noncomputable abbrev FieldRatioInverse {K : Type} [Field K] (x : NonzeroRatioGroup K) : NonzeroRatioGroup K := ⟨x.1,x.2.1,x.2.2⁻¹⟩
noncomputable abbrev FieldRatioNonzero {K : Type} [Field K] (x : NonzeroRatioGroup K) : Prop := x.2.2.val.val ≠ 0
/-- Compatible algebra maps from subalgebras, with an element at one stage. -/
structure DirectedSubalgebraMaps (R : Type) [CommRing R] where
  I : Type
  A : AlgCat.{0} R
  B : AlgCat.{0} R
  K : I → Subalgebra R A
  dir : Directed (· ≤ ·) K
  f : ∀ i, K i →ₐ[R] B
  agree : ∀ i j (h : K i ≤ K j), f i = (f j).comp (Subalgebra.inclusion h)
  i : I
  x : K i
/-- Pointed directed system of subalgebra maps. -/
noncomputable abbrev CoherentAlgebraFamily (R : Type) [CommRing R] : Type 1 :=
  DirectedSubalgebraMaps R
/-- Element of a target algebra. -/
noncomputable abbrev DirectedTargetValue (R : Type) [CommRing R] : Type 1 :=
  Σ B : AlgCat.{0} R, ↥B
noncomputable abbrev DirectedUnionValue {R : Type} [CommRing R] (x : CoherentAlgebraFamily R) : DirectedTargetValue R  := letI : Nonempty x.I := ⟨x.i⟩; ⟨x.B,(Subalgebra.iSupLift x.K x.dir x.f x.agree (iSup x.K) le_rfl) (Subalgebra.inclusion (le_iSup x.K x.i) x.x)⟩
noncomputable abbrev DirectedStageValue {R : Type} [CommRing R] (x : CoherentAlgebraFamily R) : DirectedTargetValue R  := ⟨x.B,x.f x.i x.x⟩
/-- Pointed product of subalgebras. -/
noncomputable abbrev SubalgebraProductTest (R : Type) [CommRing R] : Type 1 :=
  Σ I : Type, Σ A : I → AlgCat.{0} R, (∀ i, Subalgebra R (A i)) × (∀ i, ↥(A i))
noncomputable abbrev ProductSubalgebraMember {R : Type} [CommRing R] (x : SubalgebraProductTest R) : Prop := x.2.2.2 ∈ Subalgebra.pi Set.univ x.2.2.1
noncomputable abbrev ProductPointwiseMember {R : Type} [CommRing R] (x : SubalgebraProductTest R) : Prop := ∀ i, x.2.2.2 i ∈ x.2.2.1 i
/-- Primary component map datum. -/
noncomputable abbrev PrimaryMapDatum (R : Type) [CommRing R] : Type 1 :=
  Σ I : Ideal R, Σ M N : ModuleCat.{0} R, (M →ₗ[R] N) × ↥(Ideal.primaryComponent M I)
/-- Module vector marked by an ideal. -/
noncomputable abbrev IdealMarkedVector (R : Type) [CommRing R] : Type 1 :=
  Ideal R × (Σ M : ModuleCat.{0} R, ↥M)
noncomputable abbrev PrimaryMapImage {R : Type} [CommRing R] (x : PrimaryMapDatum R) : IdealMarkedVector R := (x.1,⟨x.2.2.1,(Ideal.primaryComponent.map x.1 x.2.2.2.1 x.2.2.2.2).val⟩)
noncomputable abbrev PrimaryAmbientImage {R : Type} [CommRing R] (x : PrimaryMapDatum R) : IdealMarkedVector R := (x.1,⟨x.2.2.1,x.2.2.2.1 x.2.2.2.2.val⟩)
noncomputable abbrev IdealMarkedPrimary {R : Type} [CommRing R] (x : IdealMarkedVector R) : Prop := x.2.2 ∈ Ideal.primaryComponent x.2.1 x.1
/-- Factor pair in an epimorphic extension. -/
noncomputable abbrev EpiTensorDatum (R : Type) [CommRing R] : Type 1 :=
  Σ A : {A : CommAlgCat.{0} R // Algebra.IsEpi R A}, ↥A.val × ↥A.val
/-- Element of an epimorphic extension. -/
noncomputable abbrev EpiTensorImage (R : Type) [CommRing R] : Type 1 :=
  Σ A : {A : CommAlgCat.{0} R // Algebra.IsEpi R A}, ↥A.val
noncomputable abbrev EpiTensorContraction {R : Type} [CommRing R] (x : EpiTensorDatum R) : EpiTensorImage R := ⟨x.1,letI := x.1.property; TensorProduct.lid' R x.1.val x.1.val (TensorProduct.tmul R x.2.1 x.2.2)⟩
noncomputable abbrev EpiProduct {R : Type} [CommRing R] (x : EpiTensorDatum R) : EpiTensorImage R := ⟨x.1,x.2.1 * x.2.2⟩
/-- Regular monoid algebra action datum. -/
noncomputable abbrev MonoidRegularTranslation (R : Type) [CommRing R] : Type 1 :=
  Σ M : MonCat.{0}, ↥M × MonoidAlgebra R M
/-- Monoid algebra vector. -/
noncomputable abbrev VariableMonoidPolynomial (R : Type) [CommRing R] : Type 1 :=
  Σ M : MonCat.{0}, MonoidAlgebra R M
noncomputable abbrev MonoidAlgebraActionImage {R : Type} [CommRing R] (x : MonoidRegularTranslation R) : VariableMonoidPolynomial R := ⟨x.1,MonoidAlgebra.GroupSMul.linearMap R (MonoidAlgebra R x.1) x.2.1 x.2.2⟩
noncomputable abbrev MonoidAlgebraProductImage {R : Type} [CommRing R] (x : MonoidRegularTranslation R) : VariableMonoidPolynomial R := ⟨x.1,MonoidAlgebra.single x.2.1 (1 : R) * x.2.2⟩
/-- A commutative diagram of exact rows with a given section and retraction,
a kernel on the right, a cokernel on the left and a point of the kernel. -/
structure SnakeDiagramPoint (R : Type) [CommRing R] where
  M₁ : ModuleCat.{0} R
  M₂ : ModuleCat.{0} R
  M₃ : ModuleCat.{0} R
  N₁ : ModuleCat.{0} R
  N₂ : ModuleCat.{0} R
  N₃ : ModuleCat.{0} R
  K : ModuleCat.{0} R
  C : ModuleCat.{0} R
  i₁ : M₁ →ₗ[R] N₁
  i₂ : M₂ →ₗ[R] N₂
  i₃ : M₃ →ₗ[R] N₃
  f₁ : M₁ →ₗ[R] M₂
  f₂ : M₂ →ₗ[R] M₃
  hf : Function.Exact f₁ f₂
  g₁ : N₁ →ₗ[R] N₂
  g₂ : N₂ →ₗ[R] N₃
  hg : Function.Exact g₁ g₂
  h₁ : g₁.comp i₁ = i₂.comp f₁
  h₂ : g₂.comp i₂ = i₃.comp f₂
  σ : M₃ → M₂
  hσ : f₂ ∘ σ = id
  ρ : N₂ → N₁
  hρ : ρ ∘ g₁ = id
  inc : K →ₗ[R] M₃
  inj : Function.Injective inc
  hi : Function.Exact inc i₃
  proj : N₁ →ₗ[R] C
  surj : Function.Surjective proj
  hp : Function.Exact i₁ proj
  x : K
/-- Pointed snake lemma diagram. -/
noncomputable abbrev MarkedSnakeDiagram (R : Type) [CommRing R] : Type 1 :=
  SnakeDiagramPoint R
/-- Marked cokernel element. -/
noncomputable abbrev SnakeBoundaryValue (R : Type) [CommRing R] : Type 1 :=
  Σ d : MarkedSnakeDiagram R, ↥d.C
noncomputable abbrev ExplicitSnakeBoundary {R : Type} [CommRing R] (x : MarkedSnakeDiagram R) : SnakeBoundaryValue R := ⟨x,SnakeLemma.δ x.i₁ x.i₂ x.i₃ x.f₁ x.f₂ x.hf x.g₁ x.g₂ x.hg x.h₁ x.h₂ x.σ x.hσ x.ρ x.hρ x.inc x.hi x.proj x.hp x.x⟩
noncomputable abbrev CanonicalSnakeBoundary {R : Type} [CommRing R] (x : MarkedSnakeDiagram R) : SnakeBoundaryValue R := ⟨x,SnakeLemma.δ' x.i₁ x.i₂ x.i₃ x.f₁ x.f₂ x.hf x.g₁ x.g₂ x.hg x.h₁ x.h₂ x.inc x.hi x.proj x.hp (Function.RightInverse.surjective (congrFun x.hσ)) (Function.LeftInverse.injective (congrFun x.hρ)) x.x⟩
/-- Adjoint one cochain. -/
noncomputable abbrev AdjointOneForm (R L : Type) [CommRing R] [LieRing L] [LieAlgebra R L] : Type :=
  LieModule.Cohomology.oneCochain R L L
/-- Adjoint two cochain. -/
noncomputable abbrev AdjointTwoForm (R L : Type) [CommRing R] [LieRing L] [LieAlgebra R L] : Type :=
  LieModule.Cohomology.twoCochain R L L
/-- Adjoint trilinear map. -/
noncomputable abbrev AdjointTrilinearForm (R L : Type) [CommRing R] [LieRing L] [LieAlgebra R L] : Type :=
  L →ₗ[R] L →ₗ[R] L →ₗ[R] L
noncomputable abbrev AdjointFirstDifferential {L R : Type} [CommRing R] [LieRing L] [LieAlgebra R L] (x : AdjointOneForm R L) : AdjointTwoForm R L := LieModule.Cohomology.d₁₂ R L L x
noncomputable abbrev AdjointSecondDifferential {L R : Type} [CommRing R] [LieRing L] [LieAlgebra R L] (x : AdjointTwoForm R L) : AdjointTrilinearForm R L := LieModule.Cohomology.d₂₃ R L L x
noncomputable abbrev AdjointTrilinearZero {L R : Type} [CommRing R] [LieRing L] [LieAlgebra R L] (x : AdjointTrilinearForm R L) : Prop := x = 0
/-- A homogeneous pair for the action on the graded adjoint module. -/
structure GradedAdjointPair (R L : Type) [CommRing R] [LieRing L] [LieAlgebra R L] where
  A : ℤ → Submodule R L
  B : ℤ → Submodule R L
  [grade : GradedLieAlgebra A]
  [decomp : DirectSum.Decomposition B]
  [compat : GradedLieModule A B]
  i : ℤ
  j : ℤ
  u : A i
  v : B j
/-- Graded adjoint action datum. -/
noncomputable abbrev GradedBracketDatum (R L : Type) [CommRing R] [LieRing L] [LieAlgebra R L] : Type :=
  GradedAdjointPair R L
noncomputable abbrev GradedPairValid {L R : Type} [CommRing R] [LieRing L] [LieAlgebra R L] (x : GradedBracketDatum R L) : Prop := ⁅x.u.val,x.v.val⁆ ∈ x.B (x.i +ᵥ x.j)
/-- Two modules presented by the same generators and relations and a chosen generator. -/
structure PresentedPairPoint (R : Type) [CommRing R] where
  rel : Module.Relations.{0,0} R
  M : ModuleCat.{0} R
  N : ModuleCat.{0} R
  s : rel.Solution M
  t : rel.Solution N
  hs : s.IsPresentation
  ht : t.IsPresentation
  g : rel.G
/-- Marked comparison of module presentations. -/
noncomputable abbrev PresentationComparison (R : Type) [CommRing R] : Type 1 :=
  PresentedPairPoint R
/-- Module presentation comparison value. -/
noncomputable abbrev ComparisonValue (R : Type) [CommRing R] : Type 1 :=
  Σ x : PresentationComparison R, ↥x.N
noncomputable abbrev PresentedGeneratorImage {R : Type} [CommRing R] (x : PresentationComparison R) : ComparisonValue R := ⟨x,Module.Relations.Solution.IsPresentation.uniq x.hs x.ht (x.s.var x.g)⟩
noncomputable abbrev PresentedGeneratorTarget {R : Type} [CommRing R] (x : PresentationComparison R) : ComparisonValue R := ⟨x,x.t.var x.g⟩
/-- A member of a class of semilinear equivalences together with a source element. -/
structure SemilinearEvaluationPoint (R : Type) [CommRing R] where
  M : ModuleCat.{0} R
  N : ModuleCat.{0} R
  σ : R →+* R
  τ : R →+* R
  [h : RingHomInvPair σ τ]
  [h' : RingHomInvPair τ σ]
  F : Type
  [e : EquivLike F M N]
  [s : SemilinearEquivClass F σ M N]
  f : F
  x : M
/-- Pointed semilinear equivalence. -/
noncomputable abbrev SemilinearEvaluation (R : Type) [CommRing R] : Type 1 :=
  SemilinearEvaluationPoint R
/-- Semilinear evaluation result. -/
noncomputable abbrev SemilinearValue (R : Type) [CommRing R] : Type 1 :=
  Σ x : SemilinearEvaluation R, ↥x.N
noncomputable abbrev SemilinearBundledValue {R : Type} [CommRing R] (x : SemilinearEvaluation R) : SemilinearValue R := letI := x.e; letI := x.s; letI := x.h; letI := x.h'; ⟨x,(SemilinearEquivClass.semilinearEquiv (σ := x.σ) (σ' := x.τ) (M := x.M) (M₂ := x.N) x.f) x.x⟩
noncomputable abbrev SemilinearDirectValue {R : Type} [CommRing R] (x : SemilinearEvaluation R) : SemilinearValue R := letI := x.e; letI := x.s; letI := x.h; letI := x.h'; ⟨x,x.f x.x⟩
section
open CategoryTheory
/-- Sections over a fixed object after sheafification of the scalar and additive presheaves. -/
structure SheafifiedProductData where
  C : Type
  [cat : Category.{0} C]
  J : GrothendieckTopology C
  R₀ : Cᵒᵖ ⥤ RingCat.{0}
  R : Sheaf J RingCat.{0}
  M : PresheafOfModules.{0} R₀
  A : Sheaf J AddCommGrpCat.{0}
  α : R₀ ⟶ R.obj
  φ : M.presheaf ⟶ A.obj
  [ai : Presheaf.IsLocallyInjective J α]
  [asur : Presheaf.IsLocallySurjective J α]
  [pi : Presheaf.IsLocallyInjective J φ]
  [ps : Presheaf.IsLocallySurjective J φ]
  U : Cᵒᵖ
  r : R.obj.obj U
  m : A.obj.obj U
/-- Scalar action datum after sheafification. -/
noncomputable abbrev SheafifiedProduct : Type 1 :=
  SheafifiedProductData
/-- Marked section after sheafification. -/
noncomputable abbrev SheafifiedValue : Type 1 :=
  Σ d : SheafifiedProductData, letI := d.cat; ↥(d.A.obj.obj d.U)
noncomputable abbrev ActAfterSheafification (d : SheafifiedProduct) : SheafifiedValue := letI := d.cat; letI := d.ai; letI := d.asur; letI := d.pi; letI := d.ps; ⟨d,PresheafOfModules.Sheafify.smul (M₀ := d.M) (R := d.R) (A := d.A) d.α d.φ (X := d.U) d.r d.m⟩
noncomputable abbrev ActByUnitAfterSheafification (d : SheafifiedProduct) : SheafifiedValue := letI := d.cat; letI := d.ai; letI := d.asur; letI := d.pi; letI := d.ps; ⟨d,PresheafOfModules.Sheafify.smul (M₀ := d.M) (R := d.R) (A := d.A) d.α d.φ (X := d.U) 1 d.m⟩
noncomputable abbrev MarkedSectionArgument (d : SheafifiedProduct) : SheafifiedValue := letI := d.cat; ⟨d,d.m⟩
noncomputable abbrev AmalgamateScalarProducts (d : SheafifiedProduct) : SheafifiedValue := letI := d.cat; letI := d.ai; letI := d.asur; letI := d.pi; letI := d.ps; ⟨d,(PresheafOfModules.Sheafify.smulCandidate (M₀ := d.M) (R := d.R) (A := d.A) d.α d.φ (X := d.U) d.r d.m).x⟩
end
section
attribute [local instance] TensorProduct.Algebra.module
/-- Relative regular subbimodule. -/
noncomputable abbrev RelativeRegularBimodule (R : Type) [CommRing R] : Type 1 :=
  Σ A : AlgCat.{0} R, Submodule (TensorProduct R A (MulOpposite A)) A
/-- Absolute regular subbimodule. -/
noncomputable abbrev IntegerRegularBimodule (R : Type) [CommRing R] : Type 1 :=
  Σ A : AlgCat.{0} R, Submodule (TensorProduct ℤ A (MulOpposite A)) A
noncomputable abbrev BimoduleToIntegers {R : Type} [CommRing R] (x : RelativeRegularBimodule R) : IntegerRegularBimodule R := ⟨x.1,Subbimodule.baseChange ℤ x.2⟩
noncomputable abbrev BimoduleToBaseRing {R : Type} [CommRing R] (x : IntegerRegularBimodule R) : RelativeRegularBimodule R := ⟨x.1,Subbimodule.baseChange R x.2⟩
end
/-- A finite dimensional adjoint module and a linear form on a Lie ideal. -/
structure IdealWeightData (K : Type) [Field K] where
  L : Type
  [ring : LieRing L]
  [algebra : LieAlgebra K L]
  [finite : Module.Finite K L]
  A : LieIdeal K L
  χ : Module.Dual K A
/-- Weight functional on a Lie ideal. -/
noncomputable abbrev IdealWeightChoice (K : Type) [Field K] [CharZero K] : Type 1 :=
  IdealWeightData K
/-- Subspace marked by an ideal functional. -/
noncomputable abbrev IdealWeightCarrier (K : Type) [Field K] [CharZero K] : Type 1 :=
  Σ d : IdealWeightData K, letI := d.ring; letI := d.algebra; letI := d.finite; Submodule K d.L
noncomputable abbrev LiftedIdealWeightSpace {K : Type} [Field K] [CharZero K] (d : IdealWeightChoice K) : IdealWeightCarrier K := letI := d.ring; letI := d.algebra; letI := d.finite; ⟨d,(LieModule.weightSpaceOfIsLieTower (L := d.L) K d.L d.χ).toSubmodule⟩
noncomputable abbrev OriginalIdealWeightSpace {K : Type} [Field K] [CharZero K] (d : IdealWeightChoice K) : IdealWeightCarrier K := letI := d.ring; letI := d.algebra; letI := d.finite; ⟨d,LieModule.weightSpace d.L d.χ⟩
/-- a minuend and a subtrahend -/
abbrev JBNatPartialDiff : Type _ := ℕ × ℕ
noncomputable abbrev JBNatPartialDiffProperty (x : JBNatPartialDiff) : Prop := by
  rcases x with ⟨m,n⟩
  exact (Nat.psub m n = none ↔ m < n) ∧ (Nat.ppred m = none ↔ m = 0)
/-- a natural number -/
abbrev JBWNatEncoding : Type _ := ℕ
noncomputable abbrev JBWNatEncodingProperty (x : JBWNatEncoding) : Prop := by
  let n := x
  exact WType.equivNat (WType.ofNat n) = n
/-- a prime and an exponent offset -/
abbrev JBPrimePowerCode : Type _ := Nat.Primes × ℕ
noncomputable abbrev JBPrimePowerCodeProperty (x : JBPrimePowerCode) : Prop := by
  rcases x with ⟨p,n⟩
  exact Nat.Primes.prodNatEquiv.symm (Nat.Primes.prodNatEquiv (p,n)) = (p,n) ∧ (p.toPNat : ℕ) = p.val
/-- a fixed length list and a cut position -/
abbrev JBVectorSplit : Type _ := Σ n : ℕ, List.Vector ℕ n × ℕ
noncomputable abbrev JBVectorSplitProperty (x : JBVectorSplit) : Prop := by
  rcases x with ⟨n,v,k⟩
  exact (v.take k).toList ++ (v.drop k).toList = v.toList
/-- a vector of natural numbers -/
abbrev JBVectorScan : Type _ := Σ n : ℕ, List.Vector ℕ n
noncomputable abbrev JBVectorScanProperty (x : JBVectorScan) : Prop := by
  rcases x with ⟨n,v⟩
  exact (List.Vector.scanl (· + ·) 0 v).toArray.toList = v.toList.scanl (· + ·) 0
/-- two vectors of the same length -/
abbrev JBVectorZip : Type _ := Σ n : ℕ, List.Vector ℕ n × List.Vector ℕ n
noncomputable abbrev JBVectorZipProperty (x : JBVectorZip) : Prop := by
  rcases x with ⟨n,u,v⟩
  exact (List.Vector.zipWith (· + ·) u v).toList = List.zipWith (· + ·) u.toList v.toList
/-- a vector, displacement and padding value -/
abbrev JBVectorShift : Type _ := Σ n : ℕ, List.Vector ℕ n × ℕ × ℕ
noncomputable abbrev JBVectorShiftProperty (x : JBVectorShift) : Prop := by
  rcases x with ⟨n,v,k,b⟩
  exact (v.shiftLeftFill k b).toList = (v.drop k ++ List.Vector.replicate (min n k) b).toList ∧ (v.shiftRightFill k b).toList = (List.Vector.replicate (min n k) b ++ v.take (n-k)).toList
/-- a vector and initial accumulator -/
abbrev JBVectorAccum : Type _ := Σ n : ℕ, List.Vector ℕ n × ℕ
noncomputable abbrev JBVectorAccumProperty (x : JBVectorAccum) : Prop := by
  rcases x with ⟨n,v,s⟩
  exact (List.Vector.mapAccumr (fun a b => (a+b,b)) v s).1 = (List.mapAccumr (fun a b => (a+b,b)) v.toList s).1
/-- two vectors and initial accumulator -/
abbrev JBVectorAccumTwo : Type _ := Σ n : ℕ, List.Vector ℕ n × List.Vector ℕ n × ℕ
noncomputable abbrev JBVectorAccumTwoProperty (x : JBVectorAccumTwo) : Prop := by
  rcases x with ⟨n,u,v,s⟩
  exact (List.Vector.mapAccumr₂ (fun a b c => (a*b+c,c)) u v s).2.toList = (List.mapAccumr₂ (fun a b c => (a*b+c,c)) u.toList v.toList s).2
/-- a vector and an equal target length -/
abbrev JBVectorTransport : Type _ := Σ n : ℕ, Σ m : ℕ, {_v : List.Vector ℕ n // n = m}
noncomputable abbrev JBVectorTransportProperty (x : JBVectorTransport) : Prop := by
  rcases x with ⟨n,m,v,h⟩
  exact (List.Vector.congr h v).toList = v.toList
/-- one natural number -/
abbrev JBVectorHeads1 : Type _ := ℕ
noncomputable abbrev JBVectorHeads1Property (x : JBVectorHeads1) : Prop := by
  let a := x
  exact List.Vector.casesOn (motive := fun {_} _ => ℕ) (List.Vector.cons a List.Vector.nil) 0 (fun a _ => a) = a
/-- a pair of natural numbers -/
abbrev JBVectorHeads2 : Type _ := ℕ × ℕ
noncomputable abbrev JBVectorHeads2Property (x : JBVectorHeads2) : Prop := by
  rcases x with ⟨a,b⟩
  exact List.Vector.casesOn₂ (motive := fun {_} _ _ => ℕ) (List.Vector.cons a List.Vector.nil) (List.Vector.cons b List.Vector.nil) 0 (fun a b _ _ => a + b) = a + b ∧ List.Vector.inductionOn₂ (C := fun {_} _ _ => ℕ) (List.Vector.cons a List.Vector.nil) (List.Vector.cons b List.Vector.nil) 0 (fun {_ a b _ _} r => a + b + r) = a + b
/-- three natural numbers -/
abbrev JBVectorHeads3 : Type _ := ℕ × ℕ × ℕ
noncomputable abbrev JBVectorHeads3Property (x : JBVectorHeads3) : Prop := by
  rcases x with ⟨a,b,c⟩
  exact List.Vector.casesOn₃ (motive := fun {_} _ _ _ => ℕ) (List.Vector.cons a List.Vector.nil) (List.Vector.cons b List.Vector.nil) (List.Vector.cons c List.Vector.nil) 0 (fun a b c _ _ _ => a + b + c) = a + b + c ∧ List.Vector.inductionOn₃ (C := fun {_} _ _ _ => ℕ) (List.Vector.cons a List.Vector.nil) (List.Vector.cons b List.Vector.nil) (List.Vector.cons c List.Vector.nil) 0 (fun {_ a b c _ _ _} r => a + b + c + r) = a + b + c
/-- the unique entry of a singleton vector -/
abbrev JBVectorEnd : Type _ := ℕ
noncomputable abbrev JBVectorEndProperty (x : JBVectorEnd) : Prop := by
  let a := x
  exact let v := List.Vector.snoc List.Vector.nil a; List.Vector.revCasesOn (C := fun {_} _ => ℕ) v 0 (fun _ x => x) = a ∧ List.Vector.revInductionOn (C := fun {_} _ => ℕ) v 0 (fun _ x r => x + r) = a
/-- the entries of two singleton vectors -/
abbrev JBVectorEndPair : Type _ := ℕ × ℕ
noncomputable abbrev JBVectorEndPairProperty (x : JBVectorEndPair) : Prop := by
  rcases x with ⟨a,b⟩
  exact List.Vector.revInductionOn₂ (C := fun {_} _ _ => ℕ) (List.Vector.snoc List.Vector.nil a) (List.Vector.snoc List.Vector.nil b) 0 (fun _ _ x y r => x + y + r) = a+b
/-- a vector of natural numbers -/
abbrev JBVectorElim : Type _ := Σ n : ℕ, List.Vector ℕ n
noncomputable abbrev JBVectorElimProperty (x : JBVectorElim) : Prop := by
  rcases x with ⟨n,v⟩
  exact List.Vector.elim (C := fun {_} _ => List ℕ) id v = v.toList
section JBDayConvolutionComparisonsModels
open CategoryTheory CategoryTheory.MonoidalCategory
open scoped MonoidalCategory
/-- an induced Day structure, two diagrams and two arguments -/
abbrev JBInducedDayComparison : Type _ := Σ C : Type, Σ _c : Category.{0} C, Σ _m : MonoidalCategory C, Σ V : Type, Σ _v : Category.{0} V, Σ _w : MonoidalCategory V, Σ D : Type, Σ _d : Category.{0} D, Σ _h : InducedLawfulDayConvolutionMonoidalCategoryStructCore C V D, D × D × C × C
noncomputable abbrev JBInducedDayComparisonProperty (x : JBInducedDayComparison) : Prop := by
  rcases x with ⟨C,c,m,V,v,w,D,d,h,a,b,x,y⟩
  exact InducedLawfulDayConvolutionMonoidalCategoryStructCore.convolutionUnitApp V a b x y = (InducedLawfulDayConvolutionMonoidalCategoryStructCore.convolutions' (C := C) (V := V) a b).unit.app (x,y) ≫ (InducedLawfulDayConvolutionMonoidalCategoryStructCore.tensorObjIsoConvolution C V a b).inv.app (x ⊗ y)
/-- two morphisms in an induced Day structure -/
abbrev JBInducedDayMap : Type _ := Σ C : Type, Σ _c : Category.{0} C, Σ _m : MonoidalCategory C, Σ V : Type, Σ _v : Category.{0} V, Σ _w : MonoidalCategory V, Σ D : Type, Σ _d : Category.{0} D, Σ _h : InducedLawfulDayConvolutionMonoidalCategoryStructCore C V D, Σ a b a' b' : D, (a ⟶ b) × (a' ⟶ b')
noncomputable abbrev JBInducedDayMapProperty (x : JBInducedDayMap) : Prop := by
  rcases x with ⟨C,c,m,V,v,w,D,d,h,a,b,a',b',f,g⟩
  exact letI := InducedLawfulDayConvolutionMonoidalCategoryStructCore.convolutions' (C := C) (V := V) a a'; letI := InducedLawfulDayConvolutionMonoidalCategoryStructCore.convolutions' (C := C) (V := V) b b'; let i := InducedLawfulDayConvolutionMonoidalCategoryStructCore.ι C V D; i.map (InducedLawfulDayConvolutionMonoidalCategoryStructCore.tensorHom (C := C) (V := V) f g) = (InducedLawfulDayConvolutionMonoidalCategoryStructCore.tensorObjIsoConvolution C V a a').hom ≫ (DayConvolution.map (i.map f) (i.map g)) ≫ (InducedLawfulDayConvolutionMonoidalCategoryStructCore.tensorObjIsoConvolution C V b b').inv
end JBDayConvolutionComparisonsModels
section JBDayExtensionUnitsModels
open CategoryTheory CategoryTheory.MonoidalCategory
open scoped MonoidalCategory
/-- a lawful Day structure and two diagrams -/
abbrev JBLawfulDayExtension : Type _ := Σ C : Type, Σ _c : Category.{0} C, Σ _m : MonoidalCategory C, Σ V : Type, Σ _v : Category.{0} V, Σ _w : MonoidalCategory V, Σ D : Type, Σ _d : Category.{0} D, Σ _s : MonoidalCategoryStruct D, Σ _h : LawfulDayConvolutionMonoidalCategoryStruct C V D, D × D
noncomputable abbrev JBLawfulDayExtensionProperty (x : JBLawfulDayExtension) : Prop := by
  rcases x with ⟨C,c,m,V,v,w,D,d,s,h,a,b⟩
  exact Nonempty (Functor.LeftExtension.mk _ (LawfulDayConvolutionMonoidalCategoryStruct.convolutionExtensionUnit C V a b)).IsPointwiseLeftKanExtension
/-- small categories with a lawful convolution structure -/
abbrev JBLawfulDayUnit : Type _ := Σ C : Type, Σ _c : Category.{0} C, Σ _m : MonoidalCategory C, Σ V : Type, Σ _v : Category.{0} V, Σ _w : MonoidalCategory V, Σ D : Type, Σ _d : Category.{0} D, Σ _s : MonoidalCategoryStruct D, LawfulDayConvolutionMonoidalCategoryStruct C V D
noncomputable abbrev JBLawfulDayUnitProperty (x : JBLawfulDayUnit) : Prop := by
  rcases x with ⟨C,c,m,V,v,w,D,d,s,h⟩
  exact Nonempty (Functor.LeftExtension.mk _ ({ app _ := LawfulDayConvolutionMonoidalCategoryStruct.unitUnit C V D } : Functor.fromPUnit.{0} (𝟙_ V) ⟶ Functor.fromPUnit.{0} (𝟙_ C) ⋙ ((LawfulDayConvolutionMonoidalCategoryStruct.ι C V D).obj (𝟙_ D)))).IsPointwiseLeftKanExtension
end JBDayExtensionUnitsModels
section JBDayCorepresentingIsomorphismsModels
open CategoryTheory CategoryTheory.MonoidalCategory
open scoped MonoidalCategory
/-- three functors between small monoidal categories -/
abbrev JBDayAssociatorPresentation : Type _ := Σ C : Type, Σ _c : Category.{0} C, Σ _m : MonoidalCategory C, Σ V : Type, Σ _v : Category.{0} V, Σ _w : MonoidalCategory V, (C ⥤ V) × (C ⥤ V) × (C ⥤ V)
noncomputable abbrev JBDayAssociatorPresentationProperty (x : JBDayAssociatorPresentation) : Prop := by
  rcases x with ⟨C,c,m,V,v,w,F,G,H⟩
  exact let e := DayConvolution.associatorCorepresentingIso F G H; e.hom ≫ e.inv = 𝟙 _
/-- a functor between small monoidal categories -/
abbrev JBDayUnitorPresentation : Type _ := Σ C : Type, Σ _c : Category.{0} C, Σ _m : MonoidalCategory C, Σ V : Type, Σ _v : Category.{0} V, Σ _w : MonoidalCategory V, (C ⥤ V)
noncomputable abbrev JBDayUnitorPresentationProperty (x : JBDayUnitorPresentation) : Prop := by
  rcases x with ⟨C,c,m,V,v,w,F⟩
  exact let l := DayConvolutionUnit.leftUnitorCorepresentingIso F; let r := DayConvolutionUnit.rightUnitorCorepresentingIso F; l.inv ≫ l.hom = 𝟙 _ ∧ r.inv ≫ r.hom = 𝟙 _
end JBDayCorepresentingIsomorphismsModels
section JBDayBraidingUnitsModels
open CategoryTheory CategoryTheory.MonoidalCategory
open scoped MonoidalCategory
/-- two convolutions in opposite orders and two source objects -/
abbrev JBDayBraiding : Type _ := Σ C : Type, Σ _c : Category.{0} C, Σ _m : MonoidalCategory C, Σ V : Type, Σ _v : Category.{0} V, Σ _w : MonoidalCategory V, Σ _b : BraidedCategory C, Σ _e : BraidedCategory V, Σ F G : C ⥤ V, Σ _h : DayConvolution F G, Σ _k : DayConvolution G F, C × C
noncomputable abbrev JBDayBraidingProperty (x : JBDayBraiding) : Prop := by
  rcases x with ⟨C,c,m,V,v,w,b,e,F,G,h,k,x,y⟩
  exact (DayConvolution.unit F G).app (x,y) ≫ (DayConvolution.braiding F G).hom.app (x ⊗ y) = (DayConvolution.braidingHomCorepresenting F G).app (x,y) ∧ (DayConvolution.unit G F).app (x,y) ≫ (DayConvolution.braiding F G).inv.app (x ⊗ y) = (DayConvolution.braidingInvCorepresenting F G).app (x,y)
end JBDayBraidingUnitsModels
section JBDayUnitDescentModels
open CategoryTheory CategoryTheory.MonoidalCategory
open scoped MonoidalCategory
/-- a unit arrow for a Day functor into a cocomplete category whose tensor preserves colimits separately -/
abbrev JBDayUnitDescent : Type _ := Σ C : Type, Σ _c : Category.{0} C, Σ _m : MonoidalCategory C, Σ V : Type, Σ _v : Category.{0} V, Σ _w : MonoidalCategory V, Σ _l : PLift (Limits.HasColimitsOfSize.{0,0} V), Σ _p : PLift (∀ a : V, Limits.PreservesColimitsOfSize.{0,0} (tensorLeft a)), Σ _q : PLift (∀ a : V, Limits.PreservesColimitsOfSize.{0,0} (tensorRight a)), Σ F : DayFunctor C V, (𝟙_ V ⟶ F.functor.obj (𝟙_ C))
noncomputable abbrev JBDayUnitDescentProperty (x : JBDayUnitDescent) : Prop := by
  rcases x with ⟨C,c,m,V,v,w,⟨l⟩,⟨p⟩,⟨q⟩,F,f⟩
  exact DayFunctor.ν C V ≫ (DayFunctor.unitDesc (F := F) f).natTrans.app (𝟙_ C) = f
end JBDayUnitDescentModels
/-- an optional entry for a singleton vector -/
abbrev JBSingleLookup : Type _ := Option ℕ
noncomputable abbrev JBSingleLookupProperty (x : JBSingleLookup) : Prop := by
  let o := x
  exact List.Vector.mOfFn (fun _ : Fin 1 => o) = o.map (fun x => List.Vector.cons x List.Vector.nil)
/-- a vector and positivity of all its entries -/
abbrev JBVectorPositiveMap : Type _ := Σ n : ℕ, {v : List.Vector ℕ n // ∀ x ∈ v.toList, 0 < x}
noncomputable abbrev JBVectorPositiveMapProperty (x : JBVectorPositiveMap) : Prop := by
  rcases x with ⟨n,v,h⟩
  exact (v.pmap (fun a ha => (⟨a,ha⟩ : PNat)) h).toList = List.pmap (fun a ha => (⟨a,ha⟩ : PNat)) v.toList h
/-- two lists of natural numbers -/
abbrev JBLeftPairing : Type _ := List ℕ × List ℕ
noncomputable abbrev JBLeftPairingProperty (x : JBLeftPairing) : Prop := by
  rcases x with ⟨a,b⟩
  exact let f := fun (x : ℕ) (y : Option ℕ) => x + y.getD 0; List.map₂Left f a b = (List.map₂Left' f a b).1
/-- two lists of natural numbers -/
abbrev JBRightPairing : Type _ := List ℕ × List ℕ
noncomputable abbrev JBRightPairingProperty (x : JBRightPairing) : Prop := by
  rcases x with ⟨a,b⟩
  exact let f := fun (x : Option ℕ) (y : ℕ) => x.getD 0 + y; List.map₂Right f a b = (List.map₂Right' f a b).1
/-- a natural key and a list of indices bounded by their keys -/
abbrev JBListLookup : Type _ := ℕ × List (Σ n : ℕ, Fin n)
noncomputable abbrev JBListLookupProperty (x : JBListLookup) : Prop := by
  rcases x with ⟨k,l⟩
  exact (List.dlookup k l).isSome ↔ k ∈ l.keys
/-- System of additive characters taking values. -/
noncomputable abbrev AdditiveCharacterSystem (M : Type) [CommMonoid M] : Type 1 :=
  Σ I : Type, Σ G : I → AddCommGrpCat.{0}, ∀ i, AddChar (G i) M
/-- Direct sum character taking values. -/
noncomputable abbrev CharacterOfDirectSum (M : Type) [CommMonoid M] : Type 1 :=
  Σ I : Type, Σ G : I → AddCommGrpCat.{0}, AddChar (DirectSum I (fun i => ↥(G i))) M
noncomputable abbrev CharacterOnDirectSum {M : Type} [CommMonoid M] (x : AdditiveCharacterSystem M) : CharacterOfDirectSum M := letI := Classical.decEq x.1; ⟨x.1,x.2.1,AddChar.directSum (G := fun i => ↥(x.2.1 i)) x.2.2⟩
noncomputable abbrev RestrictToSummands {M : Type} [CommMonoid M] (x : CharacterOfDirectSum M) : AdditiveCharacterSystem M := letI := Classical.decEq x.1; ⟨x.1,x.2.1,fun i => AddChar.toAddMonoidHomEquiv.symm ((AddChar.toAddMonoidHomEquiv x.2.2).comp (DirectSum.of (fun j => ↥(x.2.1 j)) i))⟩
noncomputable abbrev DirectSumCharTrivial {M : Type} [CommMonoid M] (x : CharacterOfDirectSum M) : Prop := ∀ y, x.2.2 y = 1
/-- Pointed additive character taking values. -/
noncomputable abbrev EvaluatedAdditiveCharacter (M : Type) [CommMonoid M] : Type 1 :=
  Σ G : AddCommGrpCat.{0}, AddChar G M × ↥G
noncomputable abbrev DirectCharacterValue {M : Type} [CommMonoid M] (x : EvaluatedAdditiveCharacter M) : M := x.2.1 x.2.2
noncomputable abbrev DoubleDualCharacterValue {M : Type} [CommMonoid M] (x : EvaluatedAdditiveCharacter M) : M := AddChar.doubleDualEmb x.2.2 x.2.1
/-- Additive map carrying unit representatives. -/
noncomputable abbrev AdditiveUnitLiftData (M : Type) [AddMonoid M] : Type 1 :=
  Σ A : AddMonCat.{0}, Σ f : A →+ M, {g : A → AddUnits M // ∀ a, (g a).val = f a}
/-- Additive map into the units. -/
noncomputable abbrev AdditiveUnitMap (M : Type) [AddMonoid M] : Type 1 :=
  Σ A : AddMonCat.{0}, A →+ AddUnits M
noncomputable abbrev LiftAdditiveValues {M : Type} [AddMonoid M] (x : AdditiveUnitLiftData M) : AdditiveUnitMap M := ⟨x.1,AddUnits.liftRight x.2.1 x.2.2.val x.2.2.property⟩
noncomputable abbrev ForgetAdditiveLift {M : Type} [AddMonoid M] (x : AdditiveUnitMap M) : AdditiveUnitLiftData M := ⟨x.1,(AddUnits.coeHom M).comp x.2,x.2,fun _ => rfl⟩
noncomputable abbrev AdditiveUnitMapInjective {M : Type} [AddMonoid M] (x : AdditiveUnitMap M) : Prop := Function.Injective x.2
noncomputable abbrev RightUnitQuotient {M : Type} [Monoid M] (u : MultiplicativeUnitChoice M) (x : M) : M := divp x u
noncomputable abbrev ForwardTorsorTranslation {X G : Type} [Group G] [Torsor G X] (x : X) (g : G) : X := (Equiv.constSMulHom X g) x
noncomputable abbrev BackwardTorsorTranslation {X G : Type} [Group G] [Torsor G X] (x : X) (g : G) : X := (Equiv.constSMulHom X g).symm x
/-- A real algebra with a compatible involution. -/
structure RealStarAlgebraData where
  A : Type
  [ring : Ring A]
  [starRing : StarRing A]
  [algebra : Algebra ℝ A]
  [compat : StarModule ℝ A]
/-- Element of a real star algebra. -/
noncomputable abbrev RealStarAlgebraVector : Type 1 :=
  Σ d : RealStarAlgebraData, d.A
/-- Unitary conjugation pair. -/
noncomputable abbrev RealStarUnitaryAction : Type 1 :=
  Σ d : RealStarAlgebraData, letI := d.ring; letI := d.starRing; letI := d.algebra; letI := d.compat; (unitary d.A) × d.A
noncomputable abbrev RealSkewAdjointPart (x : RealStarAlgebraVector) : RealStarAlgebraVector := let d := x.1; letI := d.ring; letI := d.starRing; letI := d.algebra; letI := d.compat; ⟨d,(skewAdjointPart ℝ x.2).val⟩
noncomputable abbrev RealStarAdjoint (x : RealStarAlgebraVector) : RealStarAlgebraVector := let d := x.1; letI := d.ring; letI := d.starRing; letI := d.algebra; letI := d.compat; ⟨d,star x.2⟩
noncomputable abbrev RealStarNegation (x : RealStarAlgebraVector) : RealStarAlgebraVector := let d := x.1; letI := d.ring; letI := d.starRing; letI := d.algebra; letI := d.compat; ⟨d,-x.2⟩
noncomputable abbrev UnitaryConjugationValue (x : RealStarUnitaryAction) : RealStarAlgebraVector := let d := x.1; letI := d.ring; letI := d.starRing; letI := d.algebra; letI := d.compat; ⟨d,Unitary.conjStarAlgAut ℝ d.A x.2.1 x.2.2⟩
noncomputable abbrev UnitaryConjugationStar (x : RealStarUnitaryAction) : RealStarUnitaryAction := let d := x.1; letI := d.ring; letI := d.starRing; letI := d.algebra; letI := d.compat; ⟨d,(x.2.1,star x.2.2)⟩
/-- Pointed linear pencil. -/
noncomputable abbrev PointedLinearPencil (K : Type) [Field K] : Type :=
  Σ k l : ℕ, Module.Basis (Fin k) K (Fin k → K) × ((Fin k → K) →ₗ[K] Module.End K (Fin l → K)) × (Fin k → K)
noncomputable abbrev PencilGenericPolynomial {K : Type} [Field K] (x : PointedLinearPencil K) : Polynomial K := (LinearMap.polyCharpoly x.2.2.2.1 x.2.2.1).map (MvPolynomial.eval (x.2.2.1.repr x.2.2.2.2))
noncomputable abbrev PencilPointPolynomial {K : Type} [Field K] (x : PointedLinearPencil K) : Polynomial K := (x.2.2.2.1 x.2.2.2.2).charpoly
noncomputable abbrev PencilNilRank {K : Type} [Field K] (x : PointedLinearPencil K) : ℝ := ↑(LinearMap.nilRank x.2.2.2.1)
noncomputable abbrev PencilZeroMultiplicity {K : Type} [Field K] (x : PointedLinearPencil K) : ℝ := ↑(x.2.2.2.1 x.2.2.2.2).charpoly.natTrailingDegree
noncomputable abbrev PencilNilRegular {K : Type} [Field K] (x : PointedLinearPencil K) : Prop := LinearMap.IsNilRegular x.2.2.2.1 x.2.2.2.2
/-- Nontrivial cyclic subgroup. -/
noncomputable abbrev CyclicSubgroupWithOrder (G : Type) [CommGroup G] [LinearOrder G] [IsOrderedMonoid G] : Type :=
  {H : Subgroup G // Nontrivial H ∧ IsCyclic H}
noncomputable abbrev SmallCyclicGenerator {G : Type} [CommGroup G] [LinearOrder G] [IsOrderedMonoid G] (x : CyclicSubgroupWithOrder G) : G := letI := x.property.1; letI := x.property.2; LinearOrderedCommGroup.Subgroup.genLTOne x.val
/-- Nontrivial cyclic additive subgroup. -/
noncomputable abbrev AdditiveCyclicSubgroupWithOrder (G : Type) [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G] : Type :=
  {H : AddSubgroup G // Nontrivial H ∧ IsAddCyclic H}
noncomputable abbrev NegativeCyclicGenerator {G : Type} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G] (x : AdditiveCyclicSubgroupWithOrder G) : G := letI := x.property.1; letI := x.property.2; LinearOrderedAddCommGroup.Subgroup.negGen x.val
/-- Multiplicative height system indexed. -/
noncomputable abbrev MonoidHeightSystem (I : Type) : Type 1 :=
  Σ M S : MonCat.{0}, LinearOrder S × (I → M) × (M →* S)
noncomputable abbrev MonoidHeightBase {I : Type} (x : MonoidHeightSystem I) : Set I := letI := x.2.2.1; IsMulIndecomposable.baseOf x.2.2.2.1 x.2.2.2.2
noncomputable abbrev MonoidHeightIndices {I : Type} (x : MonoidHeightSystem I) : Set I := letI := x.2.2.1; {i | 1 < x.2.2.2.2 (x.2.2.2.1 i)}
/-- Additive height system indexed. -/
noncomputable abbrev AddMonoidHeightSystem (I : Type) : Type 1 :=
  Σ M S : AddMonCat.{0}, LinearOrder S × (I → M) × (M →+ S)
noncomputable abbrev AddMonoidHeightBase {I : Type} (x : AddMonoidHeightSystem I) : Set I := letI := x.2.2.1; IsAddIndecomposable.baseOf x.2.2.2.1 x.2.2.2.2
noncomputable abbrev AddMonoidHeightIndices {I : Type} (x : AddMonoidHeightSystem I) : Set I := letI := x.2.2.1; {i | 0 < x.2.2.2.2 (x.2.2.2.1 i)}
/-- Pointed inclusion of finitely generated submodules. -/
noncomputable abbrev MarkedFiniteStage (R : Type) [CommRing R] : Type 1 :=
  Σ M : ModuleCat.{0} R, Σ U V : {N : Submodule R M // N.FG}, PLift (U ≤ V) × Submonoid R × ↥U.val
/-- Module element carrying a multiplicative set. -/
noncomputable abbrev MarkedTorsionTest (R : Type) [CommRing R] : Type 1 :=
  Σ M : ModuleCat.{0} R, Submonoid R × ↥M
noncomputable abbrev FiniteStageTransition {R : Type} [CommRing R] (x : MarkedFiniteStage R) : MarkedTorsionTest R := ⟨x.1,x.2.2.2.2.1,(Module.fgSystem R x.1 x.2.1 x.2.2.1 x.2.2.2.1.down x.2.2.2.2.2).val⟩
noncomputable abbrev FiniteStageOriginal {R : Type} [CommRing R] (x : MarkedFiniteStage R) : MarkedTorsionTest R := ⟨x.1,x.2.2.2.2.1,x.2.2.2.2.2.val⟩
noncomputable abbrev MarkedTestTorsion {R : Type} [CommRing R] (x : MarkedTorsionTest R) : Prop := x.2.2 ∈ Submodule.torsion' R x.1 x.2.1
/-- Kernel localization datum. -/
noncomputable abbrev MarkedKernelLocalization (R : Type) [CommRing R] : Type 1 :=
  Σ _S : Submonoid R, Σ M : ModuleCat.{0} R, Σ N : ModuleCat.{0} R, Σ g : M →ₗ[R] N, ↥(LinearMap.ker g)
/-- Localized ambient vector. -/
noncomputable abbrev LocalizedAmbientVector (R : Type) [CommRing R] : Type 1 :=
  Σ S : Submonoid R, Σ M : ModuleCat.{0} R, LocalizedModule S M
noncomputable abbrev LocalizeKernelPoint {R : Type} [CommRing R] (x : MarkedKernelLocalization R) : LocalizedAmbientVector R := ⟨x.1,x.2.1,(LinearMap.toKerIsLocalized x.1 (LocalizedModule.mkLinearMap x.1 x.2.1) (LocalizedModule.mkLinearMap x.1 x.2.2.1) x.2.2.2.1 x.2.2.2.2).val⟩
noncomputable abbrev LocalizeOriginalSubmodule {R : Type} [CommRing R] (x : MarkedKernelLocalization R) : LocalizedAmbientVector R := ⟨x.1,x.2.1,(Submodule.toLocalized₀ x.1 (LocalizedModule.mkLinearMap x.1 x.2.1) (LinearMap.ker x.2.2.2.1) x.2.2.2.2).val⟩
noncomputable abbrev LocalizeExtendedSubmodule {R : Type} [CommRing R] (x : MarkedKernelLocalization R) : LocalizedAmbientVector R := ⟨x.1,x.2.1,(Submodule.toLocalized' (Localization x.1) x.1 (LocalizedModule.mkLinearMap x.1 x.2.1) (LinearMap.ker x.2.2.2.1) x.2.2.2.2).val⟩
/-- Quotient localization datum. -/
noncomputable abbrev MarkedQuotientLocalization (R : Type) [CommRing R] : Type 1 :=
  Σ _S : Submonoid R, Σ M : ModuleCat.{0} R, Submodule R M × ↥M
/-- Localized quotient class. -/
noncomputable abbrev LocalizedAmbientClass (R : Type) [CommRing R] : Type 1 :=
  Σ S : Submonoid R, Σ M : ModuleCat.{0} R, Σ U : Submodule R M, LocalizedModule S M ⧸ (U.localized' (Localization S) S (LocalizedModule.mkLinearMap S M))
noncomputable abbrev LocalizeOriginalClass {R : Type} [CommRing R] (x : MarkedQuotientLocalization R) : LocalizedAmbientClass R := ⟨x.1,x.2.1,x.2.2.1,Submodule.toLocalizedQuotient' (Localization x.1) x.1 (LocalizedModule.mkLinearMap x.1 x.2.1) x.2.2.1 (Submodule.Quotient.mk x.2.2.2)⟩
noncomputable abbrev QuotientOfLocalizedVector {R : Type} [CommRing R] (x : MarkedQuotientLocalization R) : LocalizedAmbientClass R := ⟨x.1,x.2.1,x.2.2.1,Submodule.Quotient.mk ((LocalizedModule.mkLinearMap x.1 x.2.1) x.2.2.2)⟩
/-- Linear map marked by a prime. -/
noncomputable abbrev PrimeModuleArrow (R : Type) [CommRing R] : Type 1 :=
  Σ _p : {P : Ideal R // P.IsPrime}, Σ M : ModuleCat.{0} R, Σ N : ModuleCat.{0} R, M →ₗ[R] N
/-- Module marked by a prime. -/
noncomputable abbrev PrimeMarkedModule (R : Type) [CommRing R] : Type 1 :=
  {P : Ideal R // P.IsPrime} × ModuleCat.{0} R
noncomputable abbrev PrimeModuleLocalization {R : Type} [CommRing R] (x : PrimeMarkedModule R) : PrimeModuleArrow R := letI := x.1.property; ⟨x.1,x.2,ModuleCat.of R (LocalizedModule.AtPrime x.1.val x.2),LocalizedModule.mkLinearMap _ _⟩
noncomputable abbrev PrimeArrowIsLocalization {R : Type} [CommRing R] (x : PrimeModuleArrow R) : Prop := letI := x.1.property; IsLocalizedModule.AtPrime x.1.val x.2.2.2
/-- Linear map into a module local at a prime. -/
noncomputable abbrev PrimeLiftArrow (R : Type) [CommRing R] : Type 1 :=
  Σ p : {P : Ideal R // P.IsPrime}, Σ M : ModuleCat.{0} R, letI := p.property; Σ N : ModuleCat.{0} R, (M →ₗ[R] N) × PLift (∀ s : p.val.primeCompl, IsUnit ((algebraMap R (Module.End R N)) s))
noncomputable abbrev RestrictPrimeLift {R : Type} [CommRing R] (x : PrimeLiftArrow R) : PrimeModuleArrow R := letI := x.1.property; ⟨x.1,x.2.1,x.2.2.1,(IsLocalizedModule.lift x.1.val.primeCompl (LocalizedModule.mkLinearMap x.1.val.primeCompl x.2.1) x.2.2.2.1 x.2.2.2.2.down).comp (LocalizedModule.mkLinearMap x.1.val.primeCompl x.2.1)⟩
noncomputable abbrev ForgetPrimeInversion {R : Type} [CommRing R] (x : PrimeLiftArrow R) : PrimeModuleArrow R := letI := x.1.property; ⟨x.1,x.2.1,x.2.2.1,x.2.2.2.1⟩
/-- Scalar extension datum. -/
noncomputable abbrev LieScalarMapData (R L : Type) [CommRing R] [LieRing L] [LieAlgebra R L] : Type 1 :=
  Σ A B : CommAlgCat.{0} R, (A →ₐ[R] B) × (L →ₗ⁅R⁆ L) × ↥A × L
/-- Scalar extension vector. -/
noncomputable abbrev LieExtendedVector (R L : Type) [CommRing R] [LieRing L] [LieAlgebra R L] : Type 1 :=
  Σ A : CommAlgCat.{0} R, TensorProduct R A L
noncomputable abbrev LieScalarImage {L R : Type} [CommRing R] [LieRing L] [LieAlgebra R L] (x : LieScalarMapData R L) : LieExtendedVector R L := ⟨x.2.1,LieAlgebra.ExtendScalars.map x.2.2.1 x.2.2.2.1 (TensorProduct.tmul R x.2.2.2.2.1 x.2.2.2.2.2)⟩
noncomputable abbrev LieFactorImage {L R : Type} [CommRing R] [LieRing L] [LieAlgebra R L] (x : LieScalarMapData R L) : LieExtendedVector R L := ⟨x.2.1,TensorProduct.tmul R (x.2.2.1 x.2.2.2.2.1) (x.2.2.2.1 x.2.2.2.2.2)⟩
/-- Marked lie ideal extension. -/
noncomputable abbrev LieIdealScalarTensor (R L : Type) [CommRing R] [LieRing L] [LieAlgebra R L] : Type 1 :=
  Σ A : CommAlgCat.{0} R, Σ J : LieIdeal R L, ↥A × ↥J
noncomputable abbrev LieIdealExtendedMember {L R : Type} [CommRing R] [LieRing L] [LieAlgebra R L] (x : LieIdealScalarTensor R L) : Prop := TensorProduct.tmul R x.2.2.1 x.2.2.2.val ∈ LieSubmodule.baseChange x.1 x.2.1
noncomputable abbrev LieAdjointAddAction {L : Type} [LieRing L] (x y : L) : L := LieRingModule.toEnd L L x y
/-- a translation distance and a real point -/
abbrev JBCircleTranslation : Type _ := ℝ × ℝ
noncomputable abbrev JBCircleTranslationProperty (x : JBCircleTranslation) : Prop := by
  rcases x with ⟨x,y⟩
  exact CircleDeg1Lift.toOrderIso (CircleDeg1Lift.translate (Multiplicative.ofAdd x)) y = x + y
/-- a monotone degree one lift -/
abbrev JBCircleTranslateStart : Type _ := CircleDeg1Lift
noncomputable abbrev JBCircleTranslateStartProperty (x : JBCircleTranslateStart) : Prop := by
  let s := x
  exact CircleDeg1Lift.transnumAuxSeq s 0 = s 0
/-- a real map and two subsets of the line -/
abbrev JBCoverEntropyUnion : Type _ := (ℝ → ℝ) × Set ℝ × Set ℝ
noncomputable abbrev JBCoverEntropyUnionProperty (x : JBCoverEntropyUnion) : Prop := by
  rcases x with ⟨f,s,t⟩
  exact Dynamics.coverEntropySupBotHom f (s ∪ t) = Dynamics.coverEntropySupBotHom f s ⊔ Dynamics.coverEntropySupBotHom f t
/-- a binary pattern and a translation -/
abbrev JBAddShiftedOccurrence : Type _ := SymbolicDynamics.FullShift.Pattern Bool (ℤ) × (ℤ)
noncomputable abbrev JBAddShiftedOccurrenceProperty (x : JBAddShiftedOccurrence) : Prop := by
  rcases x with ⟨p,v⟩
  exact p.occursInAt (p.shift v) v
/-- a family of forbidden binary patterns -/
abbrev JBAddShiftAvoidance : Type _ := Set (SymbolicDynamics.FullShift.Pattern Bool (ℤ))
noncomputable abbrev JBAddShiftAvoidanceProperty (x : JBAddShiftAvoidance) : Prop := by
  let s := x
  exact (SymbolicDynamics.FullShift.Subshift.ofForbidden s).carrier = SymbolicDynamics.FullShift.forbidden s ∧ SymbolicDynamics.FullShift.forbidden s ⊆ (SymbolicDynamics.FullShift.fullShift Bool (ℤ)).carrier
/-- a binary pattern and a translation -/
abbrev JBMulShiftedOccurrence : Type _ := SymbolicDynamics.FullShift.Pattern Bool (Multiplicative ℤ) × (Multiplicative ℤ)
noncomputable abbrev JBMulShiftedOccurrenceProperty (x : JBMulShiftedOccurrence) : Prop := by
  rcases x with ⟨p,v⟩
  exact p.mulOccursInAt (p.mulShift v) v
/-- a family of forbidden binary patterns -/
abbrev JBMulShiftAvoidance : Type _ := Set (SymbolicDynamics.FullShift.Pattern Bool (Multiplicative ℤ))
noncomputable abbrev JBMulShiftAvoidanceProperty (x : JBMulShiftAvoidance) : Prop := by
  let s := x
  exact (SymbolicDynamics.FullShift.MulSubshift.ofForbidden s).carrier = SymbolicDynamics.FullShift.mulForbidden s ∧ SymbolicDynamics.FullShift.mulForbidden s ⊆ (SymbolicDynamics.FullShift.mulFullShift Bool (Multiplicative ℤ)).carrier
/-- a binary subshift and a finite window -/
abbrev JBShiftRestriction : Type _ := SymbolicDynamics.FullShift.MulSubshift Bool (Multiplicative ℤ) × Finset (Multiplicative ℤ)
noncomputable abbrev JBShiftRestrictionProperty (x : JBShiftRestriction) : Prop := by
  rcases x with ⟨s,u⟩
  exact s.languageOn u = SymbolicDynamics.FullShift.LanguageOn s.carrier u ∧ ∀ x ∈ s.carrier, SymbolicDynamics.FullShift.Pattern.fromConfig x u ∈ s.languageOn u
/-- a predicate and a set -/
abbrev JBZFHereditary : Type _ := (ZFSet.{0} → Prop) × ZFSet.{0}
noncomputable abbrev JBZFHereditaryProperty (x : JBZFHereditary) : Prop := by
  rcases x with ⟨p,s⟩
  exact ZFSet.Hereditarily p s → ZFSet.sep p s = s
/-- a set and a candidate graph element -/
abbrev JBZFGraph : Type _ := ZFSet.{0} × ZFSet.{0}
noncomputable abbrev JBZFGraphProperty (x : JBZFGraph) : Prop := by
  rcases x with ⟨s,y⟩
  exact y ∈ @ZFSet.map id (Classical.allZFSetDefinable _) s ↔ y ∈ ZFSet.pairSep (· = ·) s s
/-- a set that does not contain the empty set -/
abbrev JBZFChoice : Type _ := {s : ZFSet.{0} // ∅ ∉ s}
noncomputable abbrev JBZFChoiceProperty (x : JBZFChoice) : Prop := by
  rcases x with ⟨s,h⟩
  exact ZFSet.IsFunc s (ZFSet.sUnion s) (ZFSet.choice s)
/-- a small ordinal -/
abbrev JBOrdLiftAgreement : Type _ := Ordinal.{0}
noncomputable abbrev JBOrdLiftAgreementProperty (x : JBOrdLiftAgreement) : Prop := by
  let o := x
  exact Ordinal.liftInitialSeg.{1,0} o = Ordinal.liftPrincipalSeg.{0,0} o
/-- a small cardinal -/
abbrev JBCardLiftAgreement : Type _ := Cardinal.{0}
noncomputable abbrev JBCardLiftAgreementProperty (x : JBCardLiftAgreement) : Prop := by
  let c := x
  exact Cardinal.liftInitialSeg.{0,0} c = c
/-- an ordinal -/
abbrev JBOrdPredRetraction : Type _ := Ordinal.{0}
noncomputable abbrev JBOrdPredRetractionProperty (x : JBOrdPredRetraction) : Prop := by
  let o := x
  exact Ordinal.pred_succ_gi.choice (Order.succ o) (congrArg Order.succ (Ordinal.pred_succ_gi.l_u_eq o)).le = o
/-- a cardinal -/
abbrev JBOrdCardRetraction : Type _ := Cardinal.{0}
noncomputable abbrev JBOrdCardRetractionProperty (x : JBOrdCardRetraction) : Prop := by
  let c := x
  exact Cardinal.gciOrdCard.choice (c.ord) (congrArg Cardinal.ord (Cardinal.gciOrdCard.leftInverse_u_l c)).ge = c
/-- an extended natural number -/
abbrev JBENatCardRetraction : Type _ := ENat
noncomputable abbrev JBENatCardRetractionProperty (x : JBENatCardRetraction) : Prop := by
  let n := x
  exact Cardinal.gciENat.choice ((n : Cardinal.{0})) (congrArg (fun z : ENat => (z : Cardinal.{0})) (Cardinal.gciENat.leftInverse_u_l n)).ge = n
/-- two normal ordinal notations -/
abbrev JBNONotePair : Type _ := NONote × NONote
noncomputable abbrev JBNONotePairProperty (x : JBNONotePair) : Prop := by
  rcases x with ⟨a,b⟩
  exact (NONote.cmp a b).Compares a b ∧ (NONote.opow a b).repr = a.repr ^ b.repr
/-- an exponent, positive coefficient and admissible lower tail -/
abbrev JBNONoteTerm : Type _ := Σ e : NONote, PNat × {a : NONote // NONote.below a e}
noncomputable abbrev JBNONoteTermProperty (x : JBNONoteTerm) : Prop := by
  rcases x with ⟨e,n,a,h⟩
  exact (NONote.oadd e n a h).repr = Ordinal.omega0 ^ e.repr * (n : ℕ) + a.repr
/-- a natural number -/
abbrev JBFiniteNONote : Type _ := ℕ
noncomputable abbrev JBFiniteNONoteProperty (x : JBFiniteNONote) : Prop := by
  let n := x
  exact (NONote.ofNat n).repr = n
/-- an ordinal and a predecessor of that ordinal -/
abbrev JBOrdSmallRepresentative : Type _ := Σ o : Ordinal.{0}, Set.Iio o
noncomputable abbrev JBOrdSmallRepresentativeProperty (x : JBOrdSmallRepresentative) : Prop := by
  rcases x with ⟨o,i⟩
  exact Ordinal.ToType.mk.symm (Ordinal.ToType.mk i) = i ∧ Acc Ordinal.wellFoundedRelation.rel o ∧ Acc (hasWellFounded_toType o).rel (Ordinal.ToType.mk i)
/-- a small ordinal -/
abbrev JBOrdLiftWellOrder : Type _ := Ordinal.{0}
noncomputable abbrev JBOrdLiftWellOrderProperty (x : JBOrdLiftWellOrder) : Prop := by
  let o := x
  exact Ordinal.liftOnWellOrder (@Ordinal.type o.ToType (· < ·) inferInstance) (fun α _ _ => @Ordinal.type α (· < ·) inferInstance) (fun _ _ _ _ _ _ h => h) = o
/-- a nested list with natural number atoms -/
abbrev JBListsEmptySubset : Type _ := Lists' ℕ true
noncomputable abbrev JBListsEmptySubsetProperty (x : JBListsEmptySubset) : Prop := by
  let l := x
  exact Lists'.Subset l Lists'.nil → l = Lists'.nil
/-- a sequence of optional natural numbers -/
abbrev JBSearchDefined : Type _ := ℕ → Option ℕ
noncomputable abbrev JBSearchDefinedProperty (x : JBSearchDefined) : Prop := by
  let f := x
  exact (Nat.rfindOpt f).Dom ↔ ∃ n a, a ∈ f n
/-- a transition function, starting state and proposed result -/
abbrev JBStateTerminal : Type _ := (ℕ → Option ℕ) × ℕ × ℕ
noncomputable abbrev JBStateTerminalProperty (x : JBStateTerminal) : Prop := by
  rcases x with ⟨f,a,b⟩
  exact b ∈ StateTransition.eval f a ↔ StateTransition.Reaches f a b ∧ f b = none
/-- an oracle family and a binary function -/
abbrev JBRecInTwo : Type _ := Set (ℕ → Part ℕ) × (ℕ → ℕ → ℕ)
noncomputable abbrev JBRecInTwoProperty (x : JBRecInTwo) : Prop := by
  rcases x with ⟨s,f⟩
  exact ComputableIn₂ s f → RecursiveIn₂ s (fun a b => Part.some (f a b))
/-- a binary tape, a symbol and an observed position -/
abbrev JBTapeUpdate : Type _ := Turing.Tape Bool × Bool × ℤ
noncomputable abbrev JBTapeUpdateProperty (x : JBTapeUpdate) : Prop := by
  rcases x with ⟨t,b,i⟩
  exact (t.write b).nth i = if i = 0 then b else t.nth i
/-- a blank-preserving symbol map, a tape and a symbol -/
abbrev JBTapeRecode : Type _ := Turing.PointedMap Bool ℕ × Turing.Tape Bool × Bool
noncomputable abbrev JBTapeRecodeProperty (x : JBTapeRecode) : Prop := by
  rcases x with ⟨f,t,b⟩
  exact (t.write b).map f = (t.map f).write (f b)
/-- a machine, control state and tape -/
abbrev JBMachineHalt : Type _ := Turing.TM0.Machine Bool ℕ × ℕ × Turing.Tape Bool
noncomputable abbrev JBMachineHaltProperty (x : JBMachineHalt) : Prop := by
  rcases x with ⟨m,q,t⟩
  exact Turing.TM0.step m ⟨q,t⟩ = none ↔ m q (t.nth 0) = none
/-- a program and an input list -/
abbrev JBTuringContinuation : Type _ := Turing.ToPartrec.Code × List ℕ
noncomputable abbrev JBTuringContinuationProperty (x : JBTuringContinuation) : Prop := by
  rcases x with ⟨c,l⟩
  exact (Turing.ToPartrec.Cont.comp c .halt).eval l = c.eval l
/-- a Boolean-indexed family of instructions -/
abbrev JBMachineReading : Type _ := Bool → Turing.TM1.Stmt Bool (Turing.TM1to1.Λ' Bool ℕ Unit) Unit
noncomputable abbrev JBMachineReadingProperty (x : JBMachineReading) : Prop := by
  let f := x
  exact Turing.TM1to1.read (fun v : List.Vector Bool 1 => v.head) f = Turing.TM1to1.readAux 1 (fun v => Turing.TM1to1.move 1 Turing.Dir.left (f v.head))
/-- a machine and a program label -/
abbrev JBMachineProgram : Type _ := (ℕ → Turing.TM1.Stmt Bool ℕ Unit) × ℕ
noncomputable abbrev JBMachineProgramProperty (x : JBMachineProgram) : Prop := by
  rcases x with ⟨m,l⟩
  exact Turing.TM1to1.tr (fun b => List.Vector.replicate 1 b) (fun v => v.head) m (.normal l) = Turing.TM1to1.trNormal (fun v : List.Vector Bool 1 => v.head) (m l)
/-- a Boolean machine configuration -/
abbrev JBMachineConfiguration : Type _ := Turing.TM1.Cfg Bool ℕ Unit
noncomputable abbrev JBMachineConfigurationProperty (x : JBMachineConfiguration) : Prop := by
  let c := x
  exact (Turing.TM1to1.trCfg (fun b => List.Vector.replicate 1 b) rfl c).l = c.l.map Turing.TM1to1.Λ'.normal
abbrev JBFinTwoCoordBase : Type := ℕ

/-- an inductive finite index with its bound -/
abbrev JBFinTwoCoordSource : Type _ := Σ z : JBFinTwoCoordBase, Fin2 z
/-- a natural number below the bound -/
abbrev JBFinTwoCoordTarget : Type _ := Σ z : JBFinTwoCoordBase, Fin z
noncomputable abbrev JBFinTwoCoordEquiv : JBFinTwoCoordSource ≃ JBFinTwoCoordTarget := Equiv.sigmaCongrRight fun z => Fin2.equivFin z
noncomputable abbrev JBFinTwoCoordForward (x : JBFinTwoCoordSource) : JBFinTwoCoordTarget := JBFinTwoCoordEquiv x
noncomputable abbrev JBFinTwoCoordBackward (x : JBFinTwoCoordTarget) : JBFinTwoCoordSource := JBFinTwoCoordEquiv.symm x
abbrev JBBitVectorResidueBase : Type := ℕ

/-- a bit vector with its width -/
abbrev JBBitVectorResidueSource : Type _ := Σ z : JBBitVectorResidueBase, BitVec z
/-- the representative below two to the width -/
abbrev JBBitVectorResidueTarget : Type _ := Σ z : JBBitVectorResidueBase, Fin (2 ^ z)
noncomputable abbrev JBBitVectorResidueEquiv : JBBitVectorResidueSource ≃ JBBitVectorResidueTarget := Equiv.sigmaCongrRight fun z => (BitVec.equivFin (m := z)).toEquiv
noncomputable abbrev JBBitVectorResidueForward (x : JBBitVectorResidueSource) : JBBitVectorResidueTarget := JBBitVectorResidueEquiv x
noncomputable abbrev JBBitVectorResidueBackward (x : JBBitVectorResidueTarget) : JBBitVectorResidueSource := JBBitVectorResidueEquiv.symm x
abbrev JBVectorFiniteTupleBase : Type 1 := Type × ℕ

/-- a list of prescribed length -/
abbrev JBVectorFiniteTupleSource : Type _ := Σ z : JBVectorFiniteTupleBase, List.Vector z.1 z.2
/-- the function of its finite indices -/
abbrev JBVectorFiniteTupleTarget : Type _ := Σ z : JBVectorFiniteTupleBase, Fin z.2 → z.1
noncomputable abbrev JBVectorFiniteTupleEquiv : JBVectorFiniteTupleSource ≃ JBVectorFiniteTupleTarget := Equiv.sigmaCongrRight fun z => Equiv.vectorEquivFin z.1 z.2
noncomputable abbrev JBVectorFiniteTupleForward (x : JBVectorFiniteTupleSource) : JBVectorFiniteTupleTarget := JBVectorFiniteTupleEquiv x
noncomputable abbrev JBVectorFiniteTupleBackward (x : JBVectorFiniteTupleTarget) : JBVectorFiniteTupleSource := JBVectorFiniteTupleEquiv.symm x
abbrev JBResidueAutoBase : Type := ℕ

/-- an additive automorphism of the residue group -/
abbrev JBResidueAutoSource : Type _ := Σ z : JBResidueAutoBase, AddAut (ZMod z)
/-- its invertible multiplier -/
abbrev JBResidueAutoTarget : Type _ := Σ z : JBResidueAutoBase, Additive (ZMod z)ˣ
noncomputable abbrev JBResidueAutoEquiv : JBResidueAutoSource ≃ JBResidueAutoTarget := Equiv.sigmaCongrRight fun z => (ZMod.AddAutEquivUnits z).toEquiv
noncomputable abbrev JBResidueAutoForward (x : JBResidueAutoSource) : JBResidueAutoTarget := JBResidueAutoEquiv x
noncomputable abbrev JBResidueAutoBackward (x : JBResidueAutoTarget) : JBResidueAutoSource := JBResidueAutoEquiv.symm x
abbrev JBWListCoordBase : Type 1 := Type

/-- a well-founded tree of list constructors -/
abbrev JBWListCoordSource : Type _ := Σ z : JBWListCoordBase, WType (WType.Listβ z)
/-- a list over its alphabet -/
abbrev JBWListCoordTarget : Type _ := Σ z : JBWListCoordBase, List z
noncomputable abbrev JBWListCoordEquiv : JBWListCoordSource ≃ JBWListCoordTarget := Equiv.sigmaCongrRight fun z => WType.equivList z
noncomputable abbrev JBWListCoordForward (x : JBWListCoordSource) : JBWListCoordTarget := JBWListCoordEquiv x
noncomputable abbrev JBWListCoordBackward (x : JBWListCoordTarget) : JBWListCoordSource := JBWListCoordEquiv.symm x
abbrev JBWListLabelBase : Type 1 := Type

/-- a label of a list constructor -/
abbrev JBWListLabelSource : Type _ := Σ z : JBWListLabelBase, WType.Listα z
/-- a letter or the distinguished empty constructor -/
abbrev JBWListLabelTarget : Type _ := Σ z : JBWListLabelBase, PUnit.{1} ⊕ z
noncomputable abbrev JBWListLabelEquiv : JBWListLabelSource ≃ JBWListLabelTarget := Equiv.sigmaCongrRight fun z => WType.ListαEquivPUnitSum z
noncomputable abbrev JBWListLabelForward (x : JBWListLabelSource) : JBWListLabelTarget := JBWListLabelEquiv x
noncomputable abbrev JBWListLabelBackward (x : JBWListLabelTarget) : JBWListLabelSource := JBWListLabelEquiv.symm x
abbrev JBUnorderedCoordinatesBase : Type 1 := Type

/-- an element of the symmetric square -/
abbrev JBUnorderedCoordinatesSource : Type _ := Σ z : JBUnorderedCoordinatesBase, Sym2 z
/-- a two-entry vector up to permutation -/
abbrev JBUnorderedCoordinatesTarget : Type _ := Σ z : JBUnorderedCoordinatesBase, Sym.Sym' z 2
noncomputable abbrev JBUnorderedCoordinatesEquiv : JBUnorderedCoordinatesSource ≃ JBUnorderedCoordinatesTarget := Equiv.sigmaCongrRight fun z => Sym2.sym2EquivSym' (α := z)
noncomputable abbrev JBUnorderedCoordinatesForward (x : JBUnorderedCoordinatesSource) : JBUnorderedCoordinatesTarget := JBUnorderedCoordinatesEquiv x
noncomputable abbrev JBUnorderedCoordinatesBackward (x : JBUnorderedCoordinatesTarget) : JBUnorderedCoordinatesSource := JBUnorderedCoordinatesEquiv.symm x
/-- a finitely supported integer family with optional indices -/
abbrev JBOptionalIndex : Type _ := Finsupp (Option ℕ) ℤ
noncomputable abbrev JBOptionalIndexProperty (x : JBOptionalIndex) : Prop := by
  let f := x
  exact Finsupp.optionElim (f none) (Finsupp.some f) = f
/-- a finite set of indices and an integer sequence -/
abbrev JBSparseRestriction : Type _ := Finset ℕ × (ℕ → ℤ)
noncomputable abbrev JBSparseRestrictionProperty (x : JBSparseRestriction) : Prop := by
  rcases x with ⟨s,f⟩
  exact (Finsupp.indicator s (fun i _ => f i)).support ⊆ s
/-- a finite set of natural indices -/
abbrev JBOptionalFiniteSet : Type _ := Finset ℕ
noncomputable abbrev JBOptionalFiniteSetProperty (x : JBOptionalFiniteSet) : Prop := by
  let s := x
  exact Finset.eraseNone (Finset.insertNone s) = s
/-- a pair of optional natural numbers -/
abbrev JBOptionalSum : Type _ := Option ℕ × Option ℕ
noncomputable abbrev JBOptionalSumProperty (x : JBOptionalSum) : Prop := by
  rcases x with ⟨a,b⟩
  exact ∀ z, z ∈ (Option.map₂ (· + ·) a b).toFinset ↔ ∃ x ∈ a, ∃ y ∈ b, z = x + y
/-- an optional argument, a default and a function -/
abbrev JBOptionalEvaluation : Type _ := Option ℕ × ℤ × (ℕ → ℤ)
noncomputable abbrev JBOptionalEvaluationProperty (x : JBOptionalEvaluation) : Prop := by
  rcases x with ⟨a,d,f⟩
  exact Option.elim' d f a = Option.casesOn' a d f
/-- a bounded index and extension length -/
abbrev JBInductiveIndexArith : Type _ := Σ n : ℕ, Fin2 n × ℕ
noncomputable abbrev JBInductiveIndexArithProperty (x : JBInductiveIndexArith) : Prop := by
  rcases x with ⟨n,i,k⟩
  exact (i.add k).toNat = i.toNat + k ∧ (Fin2.left k i).toNat = i.toNat ∧ i.castSucc.toNat = i.toNat
/-- an inductive index with bound -/
abbrev JBIndexInput : Type _ := Σ n : ℕ, Fin2 n
noncomputable abbrev JBIndexInputProperty (x : JBIndexInput) : Prop := by
  rcases x with ⟨n,i⟩
  exact Fin2.optOfNat i.toNat = some i ∧ Fin2.ofFin i.toFin = i
/-- a bound one below the size of the finite type -/
abbrev JBIndexBoundary : Type _ := ℕ
noncomputable abbrev JBIndexBoundaryProperty (x : JBIndexBoundary) : Prop := by
  let n := x
  exact (@Fin2.last n).toNat = n ∧ (Fin2.ofNat' 0 : Fin2 (n+1)).toNat = 0
/-- a map of finite index sets, an input and an offset -/
abbrev JBInductiveIndexMap : Type _ := Σ m : ℕ, Σ n : ℕ, (Fin2 m → Fin2 n) × Fin2 m × ℕ
noncomputable abbrev JBInductiveIndexMapProperty (x : JBInductiveIndexMap) : Prop := by
  rcases x with ⟨m,n,f,i,k⟩
  exact Fin2.remapLeft f k (i.add k) = (f i).add k
/-- an index in a finite nonempty range -/
abbrev JBIndexCase : Type _ := Σ n : ℕ, Fin2 (n+1)
noncomputable abbrev JBIndexCaseProperty (x : JBIndexCase) : Prop := by
  rcases x with ⟨n,i⟩
  exact Fin2.cases' (C := fun _ => ℕ) 0 (fun j => j.toNat.succ) i = i.toNat
/-- a function on the empty finite index type -/
abbrev JBEmptyIndexFamily : Type _ := Fin2 0 → ℕ
noncomputable abbrev JBEmptyIndexFamilyProperty (x : JBEmptyIndexFamily) : Prop := by
  let f := x
  exact f = Fin2.elim0 (C := fun _ => ℕ)
/-- Orthogonal signature datum. -/
noncomputable abbrev OrthogonalSignatureData (R : Type) [CommRing R] : Type :=
  ℕ × ℕ × {i : R // i * i = -1}
/-- Element of the indefinite orthogonal Lie algebra. -/
noncomputable abbrev IndefiniteOrthogonalPoint (R : Type) [CommRing R] : Type :=
  Σ d : OrthogonalSignatureData R, ↥(LieAlgebra.Orthogonal.so' (Fin d.1) (Fin d.2.1) R)
noncomputable abbrev IndefiniteOrthogonalPointBaseOf {R : Type} [CommRing R] (d : OrthogonalSignatureData R) (x : IndefiniteOrthogonalPoint R) : Prop := x.1 = d
/-- Element of the standard orthogonal Lie algebra. -/
noncomputable abbrev DefiniteOrthogonalPoint (R : Type) [CommRing R] : Type :=
  Σ d : OrthogonalSignatureData R, ↥(LieAlgebra.Orthogonal.so (Fin d.1 ⊕ Fin d.2.1) R)
noncomputable abbrev DefiniteOrthogonalPointBaseOf {R : Type} [CommRing R] (d : OrthogonalSignatureData R) (x : DefiniteOrthogonalPoint R) : Prop := x.1 = d
/-- Block matrix. -/
noncomputable abbrev SignatureMatrixPoint (R : Type) [CommRing R] : Type :=
  Σ d : OrthogonalSignatureData R, Matrix (Fin d.1 ⊕ Fin d.2.1) (Fin d.1 ⊕ Fin d.2.1) R
noncomputable abbrev SignatureMatrixPointBaseOf {R : Type} [CommRing R] (d : OrthogonalSignatureData R) (x : SignatureMatrixPoint R) : Prop := x.1 = d
noncomputable abbrev IndefiniteToDefinite {R : Type} [CommRing R] (x : IndefiniteOrthogonalPoint R) : DefiniteOrthogonalPoint R := let d := x.1; ⟨d,(LieAlgebra.Orthogonal.soIndefiniteEquiv (Fin d.1) (Fin d.2.1) R d.2.2.property) x.2⟩
noncomputable abbrev DefiniteToIndefinite {R : Type} [CommRing R] (x : DefiniteOrthogonalPoint R) : IndefiniteOrthogonalPoint R := let d := x.1; ⟨d,(LieAlgebra.Orthogonal.soIndefiniteEquiv (Fin d.1) (Fin d.2.1) R d.2.2.property).symm x.2⟩
noncomputable abbrev TransformedSignedForm {R : Type} [CommRing R] (d : OrthogonalSignatureData R) : SignatureMatrixPoint R := let P := LieAlgebra.Orthogonal.Pso (Fin d.1) (Fin d.2.1) R d.2.2.val; ⟨d, Matrix.transpose P * LieAlgebra.Orthogonal.indefiniteDiagonal (Fin d.1) (Fin d.2.1) R * P⟩
noncomputable abbrev TransformedDiagonalIdentity {R : Type} [CommRing R] (x : SignatureMatrixPoint R) : Prop := x.2 = 1
/-- Element of a type D Lie algebra. -/
noncomputable abbrev TypeDOrthogonalElement (R : Type) [Field R] [CharZero R] : Type :=
  Σ k : ℕ, ↥(LieAlgebra.Orthogonal.typeD (Fin k) R)
/-- Element of a split orthogonal Lie algebra. -/
noncomputable abbrev SplitOrthogonalElement (R : Type) [Field R] [CharZero R] : Type :=
  Σ k : ℕ, ↥(LieAlgebra.Orthogonal.so' (Fin k) (Fin k) R)
noncomputable abbrev TypeDToSplit {R : Type} [Field R] [CharZero R] (x : TypeDOrthogonalElement R) : SplitOrthogonalElement R := letI := invertibleOfNonzero (two_ne_zero : (2:R) ≠ 0); ⟨x.1,(LieAlgebra.Orthogonal.typeDEquivSo' (Fin x.1) R) x.2⟩
noncomputable abbrev SplitToTypeD {R : Type} [Field R] [CharZero R] (x : SplitOrthogonalElement R) : TypeDOrthogonalElement R := letI := invertibleOfNonzero (two_ne_zero : (2:R) ≠ 0); ⟨x.1,(LieAlgebra.Orthogonal.typeDEquivSo' (Fin x.1) R).symm x.2⟩
/-- Marked off diagonal coefficient. -/
noncomputable abbrev OffDiagonalCoefficient (R : Type) [CommRing R] : Type :=
  Σ k : ℕ, Σ i j : Fin k, { _x : R // i ≠ j }
/-- Element of a special linear Lie algebra. -/
noncomputable abbrev SpecialLinearPoint (R : Type) [CommRing R] : Type :=
  Σ k : ℕ, ↥(LieAlgebra.SpecialLinear.sl (Fin k) R)
noncomputable abbrev SingleSpecialMatrix {R : Type} [CommRing R] (x : OffDiagonalCoefficient R) : SpecialLinearPoint R := ⟨x.1,LieAlgebra.SpecialLinear.single x.2.1 x.2.2.1 x.2.2.2.property x.2.2.2.val⟩
noncomputable abbrev BalancedSpecialMatrix {R : Type} [CommRing R] (x : OffDiagonalCoefficient R) : SpecialLinearPoint R := ⟨x.1,LieAlgebra.SpecialLinear.singleSubSingle x.2.1 x.2.2.1 x.2.2.2.val⟩
noncomputable abbrev SpecialMatrixTraceless {R : Type} [CommRing R] (x : SpecialLinearPoint R) : Prop := Matrix.trace x.2.val = 0
noncomputable abbrev SpecialMatrixDiagonal {R : Type} [CommRing R] (x : SpecialLinearPoint R) : Prop := ∀ i j, i ≠ j → x.2.val i j = 0
/-- A full lattice in a finite real coordinate space. -/
structure RealCoordinateLatticeData (I : Type) [Fintype I] where
  L : Submodule ℤ (I → ℝ)
  [discrete : DiscreteTopology L]
  [full : IsZLattice ℝ L]
/-- Full real lattice indexed. -/
noncomputable abbrev RealCoordinateLattice (I : Type) [Finite I] : Type :=
  letI := Fintype.ofFinite I; RealCoordinateLatticeData I
/-- Integral basis of a real lattice indexed. -/
noncomputable abbrev IntegralCoordinateBasis (I : Type) [Finite I] : Type :=
  letI := Fintype.ofFinite I; Σ d : RealCoordinateLatticeData I, Module.Basis I ℤ d.L
noncomputable abbrev ChosenCoordinateBasis {I : Type} [Finite I] (d : RealCoordinateLattice I) : IntegralCoordinateBasis I := letI := Fintype.ofFinite I; letI := d.discrete; letI := d.full; ⟨d,IsZLattice.basis d.L⟩
noncomputable abbrev FullLatticeCovolume {I : Type} [Finite I] (d : RealCoordinateLattice I) : ℝ := letI := Fintype.ofFinite I; letI := d.discrete; letI := d.full; ZLattice.covolume d.L MeasureTheory.volume
noncomputable abbrev FullLatticePowerConstant {I : Type} [Finite I] (d : RealCoordinateLattice I) : ℝ := letI := Fintype.ofFinite I; letI := d.discrete; letI := d.full; ZLattice.tsumNormRPowBound d.L
noncomputable abbrev FullLatticeNormConstant {I : Type} [Finite I] (x : IntegralCoordinateBasis I) : ℝ := letI := Fintype.ofFinite I; let d := x.1; letI := d.discrete; letI := d.full; ZLattice.normBound x.2
/-- Real basis indexed. -/
noncomputable abbrev AmbientCoordinateBasis (I : Type) [Finite I] : Type :=
  Module.Basis I ℝ (I → ℝ)
noncomputable abbrev FullLatticeRealBasis {I : Type} [Finite I] (x : IntegralCoordinateBasis I) : AmbientCoordinateBasis I := letI := Fintype.ofFinite I; let d := x.1; letI := d.discrete; letI := d.full; Module.Basis.ofZLatticeBasis ℝ d.L x.2
noncomputable abbrev AmbientCoordinateIndependent {I : Type} [Finite I] (x : AmbientCoordinateBasis I) : Prop := LinearIndependent ℝ x
/-- Point in a real coordinate frame indexed. -/
noncomputable abbrev FramedCoordinatePoint (I : Type) [Finite I] : Type :=
  Module.Basis I ℝ (I → ℝ) × (I → ℝ)
noncomputable abbrev CoordinateCeiling {I : Type} [Finite I] (x : FramedCoordinatePoint I) : FramedCoordinatePoint I := letI := Fintype.ofFinite I; (x.1,(ZSpan.ceil x.1 x.2).val)
noncomputable abbrev CoordinateFraction {I : Type} [Finite I] (x : FramedCoordinatePoint I) : FramedCoordinatePoint I := letI := Fintype.ofFinite I; (x.1,(ZSpan.fractRestrict x.1 x.2).val)
noncomputable abbrev FramePointFundamental {I : Type} [Finite I] (x : FramedCoordinatePoint I) : Prop := letI := Fintype.ofFinite I; x.2 ∈ ZSpan.fundamentalDomain x.1
noncomputable abbrev FramePointIntegral {I : Type} [Finite I] (x : FramedCoordinatePoint I) : Prop := x.2 ∈ Submodule.span ℤ (Set.range x.1)
/-- Marked integral basis transport indexed. -/
noncomputable abbrev MarkedIntegralBasisTransport (I : Type) [Finite I] : Type :=
  Σ L : Submodule ℤ (I → ℝ), Module.Basis I ℤ L × ((I → ℝ) ≃ₗ[ℝ] (I → ℝ)) × I
noncomputable abbrev ComappedBasisElement {I : Type} [Finite I] (x : MarkedIntegralBasisTransport I) : I → ℝ := letI := Fintype.ofFinite I; (Module.Basis.ofZLatticeComap ℝ x.1 x.2.2.1 x.2.1 x.2.2.2).val
noncomputable abbrev MarkedBasisPreimage {I : Type} [Finite I] (x : MarkedIntegralBasisTransport I) : I → ℝ := letI := Fintype.ofFinite I; x.2.2.1.symm (x.2.1 x.2.2.2).val
/-- Marked basis of a coordinate lattice. -/
noncomputable abbrev FractionLatticeBasis (R : Type) [CommRing R] [IsDomain R] : Type :=
  Σ k : ℕ, Σ L : {L : Submodule R (Fin k → FractionRing R) // Submodule.IsLattice (FractionRing R) L}, Module.Basis (Fin k) R L.val × Fin k
/-- Marked basis of a fraction field coordinate space. -/
noncomputable abbrev FractionAmbientBasis (R : Type) [CommRing R] [IsDomain R] : Type :=
  Σ k : ℕ, Module.Basis (Fin k) (FractionRing R) (Fin k → FractionRing R) × Fin k
/-- Fraction field coordinate vector. -/
noncomputable abbrev FractionVector (R : Type) [CommRing R] [IsDomain R] : Type :=
  Σ k : ℕ, Fin k → FractionRing R
noncomputable abbrev ExtendFractionLatticeBasis {R : Type} [CommRing R] [IsDomain R] (x : FractionLatticeBasis R) : FractionAmbientBasis R := letI := x.2.1.property; ⟨x.1,Module.Basis.extendOfIsLattice (FractionRing R) x.2.2.1,x.2.2.2⟩
noncomputable abbrev FractionLatticeMarked {R : Type} [CommRing R] [IsDomain R] (x : FractionLatticeBasis R) : FractionVector R := ⟨x.1,(x.2.2.1 x.2.2.2).val⟩
noncomputable abbrev FractionAmbientMarked {R : Type} [CommRing R] [IsDomain R] (x : FractionAmbientBasis R) : FractionVector R := ⟨x.1,x.2.1 x.2.2⟩
noncomputable abbrev FractionCoordinateNonzero {R : Type} [CommRing R] [IsDomain R] (x : FractionVector R) : Prop := x.2 ≠ 0
/-- a pair of maps between partial orders in opposite directions -/
abbrev JBInsertionChoice : Type _ := Σ A : Type, Σ _p : PartialOrder A, Σ B : Type, Σ _q : PartialOrder B, (A → B) × (B → A)
noncomputable abbrev JBInsertionChoiceProperty (x : JBInsertionChoice) : Prop := by
  rcases x with ⟨A,p,B,q,f,g⟩
  exact ∀ (h : GaloisConnection f g) (k : ∀ b, b ≤ f (g b)) (x : A) (e : g (f x) ≤ x), (GaloisConnection.toGaloisInsertion h k).choice x e = f x
/-- a pair of maps between partial orders in opposite directions -/
abbrev JBCoinsertionChoice : Type _ := Σ A : Type, Σ _p : PartialOrder A, Σ B : Type, Σ _q : PartialOrder B, (A → B) × (B → A)
noncomputable abbrev JBCoinsertionChoiceProperty (x : JBCoinsertionChoice) : Prop := by
  rcases x with ⟨A,p,B,q,f,g⟩
  exact ∀ (h : GaloisConnection f g) (k : ∀ a, g (f a) ≤ a) (x : B) (e : x ≤ f (g x)), (GaloisConnection.toGaloisCoinsertion h k).choice x e = g x
/-- a pair of maps between partial orders in opposite directions -/
abbrev JBInsertionMonotone : Type _ := Σ A : Type, Σ _p : PartialOrder A, Σ B : Type, Σ _q : PartialOrder B, (A → B) × (B → A)
noncomputable abbrev JBInsertionMonotoneProperty (x : JBInsertionMonotone) : Prop := by
  rcases x with ⟨A,p,B,q,f,g⟩
  exact ∀ (u : Monotone g) (l : Monotone f) (s : ∀ a, a ≤ g (f a)) (t : ∀ b, f (g b) = b) (x : A) (e : g (f x) ≤ x), (GaloisInsertion.monotoneIntro u l s t).choice x e = f x
/-- a pair of maps between partial orders in opposite directions -/
abbrev JBCoinsertionMonotone : Type _ := Σ A : Type, Σ _p : PartialOrder A, Σ B : Type, Σ _q : PartialOrder B, (A → B) × (B → A)
noncomputable abbrev JBCoinsertionMonotoneProperty (x : JBCoinsertionMonotone) : Prop := by
  rcases x with ⟨A,p,B,q,f,g⟩
  exact ∀ (l : Monotone f) (u : Monotone g) (s : ∀ b, f (g b) ≤ b) (t : ∀ a, g (f a) = a) (x : B) (e : x ≤ f (g x)), (GaloisCoinsertion.monotoneIntro u l s t).choice x e = g x
/-- a Galois insertion between partial orders -/
abbrev JBDualityInsertion : Type _ := Σ A : Type, Σ _p : PartialOrder A, Σ B : Type, Σ _q : PartialOrder B, Σ f : A → B, Σ g : B → A, GaloisInsertion f g
noncomputable abbrev JBDualityInsertionProperty (x : JBDualityInsertion) : Prop := by
  rcases x with ⟨A,p,B,q,f,g,h⟩
  exact GaloisCoinsertion.ofDual (GaloisInsertion.dual h) = h
/-- a Galois coinsertion between partial orders -/
abbrev JBDualityCoinsertion : Type _ := Σ A : Type, Σ _p : PartialOrder A, Σ B : Type, Σ _q : PartialOrder B, Σ f : A → B, Σ g : B → A, GaloisCoinsertion f g
noncomputable abbrev JBDualityCoinsertionProperty (x : JBDualityCoinsertion) : Prop := by
  rcases x with ⟨A,p,B,q,f,g,h⟩
  exact GaloisInsertion.ofDual (GaloisCoinsertion.dual h) = h
/-- an order isomorphism between partial orders -/
abbrev JBIsomorphicInsertion : Type _ := Σ A : Type, Σ _p : PartialOrder A, Σ B : Type, Σ _q : PartialOrder B, OrderIso A B
noncomputable abbrev JBIsomorphicInsertionProperty (x : JBIsomorphicInsertion) : Prop := by
  rcases x with ⟨A,p,B,q,e⟩
  exact ∀ (x : A) (y : B), (OrderIso.toGaloisInsertion e).choice x (e.symm_apply_apply x).le = e x ∧ (OrderIso.toGaloisCoinsertion e).choice y (e.apply_symm_apply y).ge = e.symm y
/-- a closure operator on a partial order -/
abbrev JBClosureChoice : Type _ := Σ L : Type, Σ _l : PartialOrder L, ClosureOperator L
noncomputable abbrev JBClosureChoiceProperty (x : JBClosureChoice) : Prop := by
  rcases x with ⟨L,l,c⟩
  exact ∀ (x : L) (h : c x ≤ x), (ClosureOperator.gi c).choice x h = ClosureOperator.toCloseds c x
/-- a subset of a complete lattice -/
abbrev JBLowerUpperChoice : Type _ := Σ L : Type, Σ _l : CompleteLattice L, Set L
noncomputable abbrev JBLowerUpperChoiceProperty (x : JBLowerUpperChoice) : Prop := by
  rcases x with ⟨L,l,S⟩
  exact (∀ h : (lowerClosure S : Set L) ⊆ S, giLowerClosureCoe.choice S h = lowerClosure S) ∧ (∀ h : (upperClosure S : Set L) ⊆ S, giUpperClosureCoe.choice S h = OrderDual.toDual (upperClosure S))
/-- a subset of a complete lattice -/
abbrev JBSupInfChoice : Type _ := Σ L : Type, Σ _l : CompleteLattice L, Set L
noncomputable abbrev JBSupInfChoiceProperty (x : JBSupInfChoice) : Prop := by
  rcases x with ⟨L,l,S⟩
  exact (∀ h : Set.Iic (sSup S) ⊆ S, giSSupIic.choice S h = sSup S) ∧ (∀ h : Set.Ici (sInf S) ⊆ S, gciIciSInf.choice (OrderDual.toDual S) h = sInf S)
/-- a family of subsets of a type -/
abbrev JBFilterChoice : Type _ := Σ A : Type, Set (Set A)
noncomputable abbrev JBFilterChoiceProperty (x : JBFilterChoice) : Prop := by
  rcases x with ⟨A,S⟩
  exact ∀ h : (Filter.generate S).sets ⊆ S, (Filter.giGenerate A).choice S h = OrderDual.toDual (Filter.generate S)
/-- a filter on a type -/
abbrev JBKernelChoice : Type _ := Σ A : Type, Filter A
noncomputable abbrev JBKernelChoiceProperty (x : JBKernelChoice) : Prop := by
  rcases x with ⟨A,F⟩
  exact ∀ h : F ≤ Filter.principal (Filter.ker F), Filter.giPrincipalKer.choice F h = Filter.ker F
/-- a function between two types -/
abbrev JBRelationPush : Type _ := Σ A : Type, Σ B : Type, A → B
noncomputable abbrev JBRelationPushProperty (x : JBRelationPush) : Prop := by
  rcases x with ⟨A,B,f⟩
  exact ∀ (s : Function.Surjective f) (r : A → A → Prop) h, (giMapOnFun s).choice r h = Relation.Map r f f ∧ (giMapBicompl s s).choice r h = Relation.Map r f f
/-- a function between two types -/
abbrev JBRelationPull : Type _ := Σ A : Type, Σ B : Type, A → B
noncomputable abbrev JBRelationPullProperty (x : JBRelationPull) : Prop := by
  rcases x with ⟨A,B,f⟩
  exact ∀ (s : Function.Injective f) (r : B → B → Prop) h, (gciMapOnFun s).choice r h = (fun x y => r (f x) (f y)) ∧ (gciMapBicompl s s).choice r h = (fun x y => r (f x) (f y))
/-- an element of a complete lattice -/
abbrev JBExtremalChoice : Type _ := Σ L : Type, Σ _l : CompleteLattice L, L
noncomputable abbrev JBExtremalChoiceProperty (x : JBExtremalChoice) : Prop := by
  rcases x with ⟨L,l,x⟩
  exact WithBot.giUnbotDBot.choice (x : WithBot L) le_rfl = x ∧ WithTop.giUntopDTop.choice (x : WithTop L) le_rfl = x
/-- a point of a finite partial order -/
abbrev JBIrredOrderComparison : Type _ := Σ L : Type, Σ _l : PartialOrder L, Σ _f : Fintype L, L
noncomputable abbrev JBIrredOrderComparisonProperty (x : JBIrredOrderComparison) : Prop := by
  rcases x with ⟨L,l,f,x⟩
  exact OrderIso.supIrredLowerSet.symm (OrderEmbedding.supIrredLowerSet x) = x ∧ OrderIso.infIrredUpperSet.symm (OrderEmbedding.infIrredUpperSet x) = x
/-- an element of a finite distributive lattice with bottom -/
abbrev JBBirkhoffReconstruction : Type _ := Σ L : Type, Σ _l : DistribLattice L, Σ _b : OrderBot L, Σ _f : Fintype L, L
noncomputable abbrev JBBirkhoffReconstructionProperty (x : JBBirkhoffReconstruction) : Prop := by
  rcases x with ⟨L,l,b,f,x⟩
  classical
  exact ∀ y : L, OrderIso.lowerSetSupIrred.symm (OrderIso.lowerSetSupIrred x) = x ∧ LatticeHom.birkhoffSet (x ⊔ y) = LatticeHom.birkhoffSet x ⊔ LatticeHom.birkhoffSet y ∧ LatticeHom.birkhoffFinset (x ⊓ y) = LatticeHom.birkhoffFinset x ⊓ LatticeHom.birkhoffFinset y
/-- a nonempty finite chain in a partial order -/
abbrev JBFiniteChainAction : Type _ := Σ L : Type, Σ _l : PartialOrder L, PartialOrder.NonemptyFiniteChains L
noncomputable abbrev JBFiniteChainActionProperty (x : JBFiniteChainAction) : Prop := by
  rcases x with ⟨L,l,S⟩
  exact ∀ f : OrderHom L L, PartialOrder.NonemptyFiniteChains.orderHomMap f S = PartialOrder.NonemptyFiniteChains.map S f
/-- a partially ordered set -/
abbrev JBFiniteChainFunctor : Type _ := PartOrd.{0}
noncomputable abbrev JBFiniteChainFunctorProperty (x : JBFiniteChainFunctor) : Prop := by
  let X := x
  exact PartOrd.nonemptyFiniteChainsFunctor.map (CategoryTheory.CategoryStruct.id X) = CategoryTheory.CategoryStruct.id _
/-- an element of a simple bounded partial order -/
abbrev JBSimpleLatticeBool : Type _ := Σ L : Type, Σ _l : PartialOrder L, Σ _b : BoundedOrder L, Σ _h : PLift (IsSimpleOrder L), L
noncomputable abbrev JBSimpleLatticeBoolProperty (x : JBSimpleLatticeBool) : Prop := by
  rcases x with ⟨L,l,b,⟨h⟩,x⟩
  classical
  exact IsSimpleOrder.orderIsoBool.symm (IsSimpleOrder.equivBool x) = x
/-- a cofinal subset of a preorder -/
abbrev JBCofinalWitness : Type _ := Σ P : Type, Σ _p : Preorder P, Order.Cofinal P
noncomputable abbrev JBCofinalWitnessProperty (x : JBCofinalWitness) : Prop := by
  rcases x with ⟨P,p,D⟩
  exact ∀ x : P, x ≤ Order.Cofinal.above D x ∧ Order.Cofinal.above D x ∈ D
/-- a starting point and a sequence of cofinal sets in a preorder -/
abbrev JBCofinalFamily : Type _ := Σ P : Type, Σ _p : Preorder P, P × (ℕ → Order.Cofinal P)
noncomputable abbrev JBCofinalFamilyProperty (x : JBCofinalFamily) : Prop := by
  rcases x with ⟨P,p,x,D⟩
  exact Monotone (Order.sequenceOfCofinals x D) ∧ ∀ i, ∃ y : P, y ∈ D i ∧ y ∈ Order.idealOfCofinals x D
/-- a subset of a preorder -/
abbrev JBOrderIdealCarrier : Type _ := Σ P : Type, Σ _p : Preorder P, Set P
noncomputable abbrev JBOrderIdealCarrierProperty (x : JBOrderIdealCarrier) : Prop := by
  rcases x with ⟨P,p,S⟩
  exact ∀ h : Order.IsIdeal S, (Order.IsIdeal.toIdeal h : Set P) = S
/-- an ideal in a preorder -/
abbrev JBPrimeIdealPair : Type _ := Σ P : Type, Σ _p : Preorder P, Order.Ideal P
noncomputable abbrev JBPrimeIdealPairProperty (x : JBPrimeIdealPair) : Prop := by
  rcases x with ⟨P,p,I⟩
  exact ∀ h : I.IsPrime, (Order.Ideal.IsPrime.toPrimePair h).I = I ∧ IsCompl (I : Set P) ((Order.Ideal.IsPrime.toPrimePair h).F : Set P)
/-- an order filter in a preorder -/
abbrev JBPrimeFilterPair : Type _ := Σ P : Type, Σ _p : Preorder P, Order.PFilter P
noncomputable abbrev JBPrimeFilterPairProperty (x : JBPrimeFilterPair) : Prop := by
  rcases x with ⟨P,p,F⟩
  exact ∀ h : F.IsPrime, (Order.PFilter.IsPrime.toPrimePair h).F = F ∧ IsCompl ((Order.PFilter.IsPrime.toPrimePair h).I : Set P) (F : Set P)
/-- an order filter on a complete lattice -/
abbrev JBOrderFilterInf : Type _ := Σ P : Type, Σ _p : CompleteLattice P, Order.PFilter P
noncomputable abbrev JBOrderFilterInfProperty (x : JBOrderFilterInf) : Prop := by
  rcases x with ⟨P,p,F⟩
  exact ∀ h, Order.PFilter.infGi.choice (OrderDual.toDual F) h = sInf (F : Set P)
/-- a nucleus on a frame -/
abbrev JBNucleusChoice : Type _ := Σ L : Type, Σ _l : Order.Frame L, Nucleus L
noncomputable abbrev JBNucleusChoiceProperty (x : JBNucleusChoice) : Prop := by
  rcases x with ⟨L,l,s⟩
  exact ∀ (x : L) h, (Nucleus.giRestrict s).choice x h = s.restrict x
/-- a sublocale on a frame -/
abbrev JBSublocaleChoice : Type _ := Σ L : Type, Σ _l : Order.Frame L, Sublocale L
noncomputable abbrev JBSublocaleChoiceProperty (x : JBSublocaleChoice) : Prop := by
  rcases x with ⟨L,l,s⟩
  exact ∀ (x : L) h, (Sublocale.giRestrict s).choice x h = s.restrict x
/-- an element of a Heyting algebra -/
abbrev JBHeytingChoice : Type _ := Σ L : Type, Σ _l : HeytingAlgebra L, L
noncomputable abbrev JBHeytingChoiceProperty (x : JBHeytingChoice) : Prop := by
  rcases x with ⟨L,l,x⟩
  exact ∀ h, Heyting.Regular.gi.choice x h = Heyting.Regular.toRegular x
/-- a sequence in a join semilattice -/
abbrev JBPartialSupChoice : Type _ := Σ L : Type, Σ _l : SemilatticeSup L, ℕ → L
noncomputable abbrev JBPartialSupChoiceProperty (x : JBPartialSupChoice) : Prop := by
  rcases x with ⟨L,l,f⟩
  exact ∀ h, partialSups.gi.choice f h = partialSups f
/-- an ideal of finite partial isomorphisms of linear orders -/
abbrev JBPartialForward : Type _ := Σ A : Type, Σ _l : LinearOrder A, Σ B : Type, Σ _m : LinearOrder B, Order.Ideal (Order.PartialIso A B)
noncomputable abbrev JBPartialForwardProperty (x : JBPartialForward) : Prop := by
  rcases x with ⟨A,l,B,m,I⟩
  exact ∀ [DenselyOrdered B] [NoMinOrder B] [NoMaxOrder B] [Nonempty B] (x : A) (h : ∃ f, f ∈ Order.PartialIso.definedAtLeft B x ∧ f ∈ I), ∃ f ∈ I, (x, (Order.PartialIso.funOfIdeal x I h).val) ∈ f.val
/-- an ideal of finite partial isomorphisms of linear orders -/
abbrev JBPartialBackward : Type _ := Σ A : Type, Σ _l : LinearOrder A, Σ B : Type, Σ _m : LinearOrder B, Order.Ideal (Order.PartialIso A B)
noncomputable abbrev JBPartialBackwardProperty (x : JBPartialBackward) : Prop := by
  rcases x with ⟨A,l,B,m,I⟩
  exact ∀ [DenselyOrdered A] [NoMinOrder A] [NoMaxOrder A] [Nonempty A] (y : B) (h : ∃ f, f ∈ Order.PartialIso.definedAtRight A y ∧ f ∈ I), ∃ f ∈ I, ((Order.PartialIso.invOfIdeal y I h).val, y) ∈ f.val
/-- a finite partial isomorphism of linear orders -/
abbrev JBPartialReverse : Type _ := Σ A : Type, Σ _l : LinearOrder A, Σ B : Type, Σ _m : LinearOrder B, Order.PartialIso A B
noncomputable abbrev JBPartialReverseProperty (x : JBPartialReverse) : Prop := by
  rcases x with ⟨A,l,B,m,f⟩
  exact ∀ (x : A) (y : B), (x,y) ∈ f.val → (y,x) ∈ (Order.PartialIso.comm f).val
/-- a subset of a preorder -/
abbrev JBFlagTransport : Type _ := Σ L : Type, Σ _l : Preorder L, Set L
noncomputable abbrev JBFlagTransportProperty (x : JBFlagTransport) : Prop := by
  rcases x with ⟨L,l,S⟩
  exact ∀ (h : IsMaxChain (· ≤ ·) S) (e : OrderIso L L), (Flag.map e).symm (Flag.map e (Flag.ofIsMaxChain S h)) = Flag.ofIsMaxChain S h
/-- a subset of a complete lattice -/
abbrev JBPrincipalLowerInf : Type _ := Σ L : Type, Σ _l : CompleteLattice L, Set L
noncomputable abbrev JBPrincipalLowerInfProperty (x : JBPrincipalLowerInf) : Prop := by
  rcases x with ⟨L,l,S⟩
  exact LowerSet.iicsInfHom (sInf S) = sInf (LowerSet.iicsInfHom '' S)
/-- a rooted tree -/
abbrev JBImmediateSubtrees : Type _ := RootedTree.{0}
noncomputable abbrev JBImmediateSubtreesProperty (x : JBImmediateSubtrees) : Prop := by
  let t := x
  exact (RootedTree.subtrees t).PairwiseDisjoint (fun s => (s : Set t))
/-- a rooted tree with a chosen vertex -/
abbrev JBRootedRestriction : Type _ := Σ t : RootedTree.{0}, t
noncomputable abbrev JBRootedRestrictionProperty (x : JBRootedRestriction) : Prop := by
  rcases x with ⟨t,v⟩
  classical
  exact v ∈ RootedTree.subtreeOf t v ∧ (⊥ : SubRootedTree.coeTree (RootedTree.subtreeOf t v)).val = (RootedTree.subtreeOf t v).root
/-- a composition series in a Jordan Holder lattice -/
abbrev JBCompositionSeriesLength : Type _ := Σ L : Type, Σ _l : Lattice L, Σ _h : JordanHolderLattice L, CompositionSeries L
noncomputable abbrev JBCompositionSeriesLengthProperty (x : JBCompositionSeriesLength) : Prop := by
  rcases x with ⟨L,l,h,S⟩
  exact ∀ T : CompositionSeries L, CompositionSeries.Equivalent S T → S.length = T.length
/-- a nonempty chain in a chain complete partial order -/
abbrev JBSupChainBound : Type _ := Σ L : Type, Σ _l : ChainCompletePartialOrder L, NonemptyChain L
noncomputable abbrev JBSupChainBoundProperty (x : JBSupChainBound) : Prop := by
  rcases x with ⟨L,l,S⟩
  exact ∀ x : L, ChainCompletePartialOrder.cSup S ≤ x ↔ ∀ y ∈ S.carrier, y ≤ x
/-- a lattice endomorphism -/
abbrev JBLatticeKernelRelation : Type _ := Σ L : Type, Σ _l : Lattice L, LatticeHom L L
noncomputable abbrev JBLatticeKernelRelationProperty (x : JBLatticeKernelRelation) : Prop := by
  rcases x with ⟨L,l,f⟩
  exact ∀ x y : L, (LatticeCon.ker f).r x y ↔ f x = f y
/-- a point of a type with a strict relation -/
abbrev JBRecursionLT : Type _ := Σ L : Type, Σ _l : LT L, L
noncomputable abbrev JBRecursionLTProperty (x : JBRecursionLT) : Prop := by
  rcases x with ⟨L,l,x⟩
  exact ∀ [WellFoundedLT L] (F : ∀ a : L, (∀ b : L, b < a → ℕ) → ℕ), WellFoundedLT.fix (motive := fun _ => ℕ) F x = F x (fun y _ => WellFoundedLT.fix (motive := fun _ => ℕ) F y) ∧ ∀ y : L, WellFoundedLT.toWellFoundedRelation.rel x y ↔ x < y
/-- a point of a type with a strict relation -/
abbrev JBRecursionGT : Type _ := Σ L : Type, Σ _l : LT L, L
noncomputable abbrev JBRecursionGTProperty (x : JBRecursionGT) : Prop := by
  rcases x with ⟨L,l,x⟩
  exact ∀ [WellFoundedGT L] (F : ∀ a : L, (∀ b : L, b > a → ℕ) → ℕ), WellFoundedGT.fix (motive := fun _ => ℕ) F x = F x (fun y _ => WellFoundedGT.fix (motive := fun _ => ℕ) F y) ∧ ∀ y : L, WellFoundedGT.toWellFoundedRelation.rel x y ↔ x > y
/-- a point of a type with a strict relation -/
abbrev JBWellOrderRelation : Type _ := Σ L : Type, Σ _l : LT L, L
noncomputable abbrev JBWellOrderRelationProperty (x : JBWellOrderRelation) : Prop := by
  rcases x with ⟨L,l,x⟩
  exact ∀ [IsWellOrder L (· < ·)] (y : L), IsWellOrder.toHasWellFounded.rel x y ↔ (WellFounded.toWellFoundedRelation (fun x y : L => x < y)).rel x y
/-- a pair of elements equipped with a binary relation -/
abbrev JBPairRecursionProd : Type _ := Σ A : Type, Σ _r : A → A → Prop, A × A
noncomputable abbrev JBPairRecursionProdProperty (x : JBPairRecursionProd) : Prop := by
  rcases x with ⟨A,r,a,b⟩
  exact ∀ (h : WellFounded r) (F : ∀ u v : A, (∀ x y : A, Prod.GameAdd r r (x,y) (u,v) → ℕ) → ℕ), Prod.GameAdd.recursion (C := fun _ _ => ℕ) h h F a b = F a b (fun x y _ => Prod.GameAdd.recursion (C := fun _ _ => ℕ) h h F x y)
/-- a pair of elements equipped with a binary relation -/
abbrev JBPairRecursionSym2 : Type _ := Σ A : Type, Σ _r : A → A → Prop, A × A
noncomputable abbrev JBPairRecursionSym2Property (x : JBPairRecursionSym2) : Prop := by
  rcases x with ⟨A,r,a,b⟩
  exact ∀ (h : WellFounded r) (F : ∀ u v : A, (∀ x y : A, Sym2.GameAdd r (Sym2.mk x y) (Sym2.mk u v) → ℕ) → ℕ), Sym2.GameAdd.recursion (C := fun _ _ => ℕ) h F a b = F a b (fun x y _ => Sym2.GameAdd.recursion (C := fun _ _ => ℕ) h F x y)
/-- a natural valued function on a type -/
abbrev JBAdjoinedBoundsRec : Type _ := Σ L : Type, L → ℕ
noncomputable abbrev JBAdjoinedBoundsRecProperty (x : JBAdjoinedBoundsRec) : Prop := by
  rcases x with ⟨L,f⟩
  exact ∀ (b t : ℕ) (x : L), WithBotTop.rec (motive := fun _ : WithBotTop L => ℕ) b f t ⊥ = b ∧ WithBotTop.rec (motive := fun _ : WithBotTop L => ℕ) b f t x = f x ∧ WithBotTop.rec (motive := fun _ : WithBotTop L => ℕ) b f t ⊤ = t
/-- a natural valued function on a type -/
abbrev JBColexRec : Type _ := Σ L : Type, L → ℕ
noncomputable abbrev JBColexRecProperty (x : JBColexRec) : Prop := by
  rcases x with ⟨L,f⟩
  exact ∀ x : L, Colex.rec (β := fun _ : Colex L => ℕ) f (toColex x) = f x
/-- a point in a partial order -/
abbrev JBExtremalRecTop : Type _ := Σ L : Type, Σ _l : PartialOrder L, L
noncomputable abbrev JBExtremalRecTopProperty (x : JBExtremalRecTop) : Prop := by
  rcases x with ⟨L,l,x⟩
  exact ∀ (h : IsTop x), IsTop.rec (motive := fun _ _ => L) (fun [OrderTop L] => ⊤) x h = x
/-- a point in a partial order -/
abbrev JBExtremalRecBot : Type _ := Σ L : Type, Σ _l : PartialOrder L, L
noncomputable abbrev JBExtremalRecBotProperty (x : JBExtremalRecBot) : Prop := by
  rcases x with ⟨L,l,x⟩
  exact ∀ (h : IsBot x), IsBot.rec (motive := fun _ _ => L) (fun [OrderBot L] => ⊥) x h = x
/-- an element of a complete lattice -/
abbrev JBLatticeMulticofork : Type _ := Σ L : Type, Σ _l : CompleteLattice L, L
noncomputable abbrev JBLatticeMulticoforkProperty (x : JBLatticeMulticofork) : Prop := by
  rcases x with ⟨L,l,x⟩
  exact ∀ (I : Type) (u : I → L) (v : I → I → L) (d : CompleteLattice.MulticoequalizerDiagram x u v), (CompleteLattice.MulticoequalizerDiagram.multicofork d).pt = x
/-- a finite series for a relation -/
abbrev JBSeriesBothCounts : Type _ := Σ A : Type, Σ r : SetRel A A, RelSeries r
noncomputable abbrev JBSeriesBothCountsProperty (x : JBSeriesBothCounts) : Prop := by
  rcases x with ⟨A,r,P⟩
  exact let start := fun _ : A => (0 : ℕ); let left := RelSeries.inductionOn (r := r) (fun q => {n : ℕ // n = q.length}) (fun x => ⟨start x,rfl⟩) (fun _ _ _ n => ⟨n.val+1, congrArg Nat.succ (n.property.trans (Nat.zero_add _).symm)⟩) P; let right := RelSeries.inductionOn' (r := r) (fun q => {n : ℕ // n = q.length}) (fun x => ⟨start x,rfl⟩) (fun _ _ _ n => ⟨n.val+1, congrArg Nat.succ n.property⟩) P; left.val = right.val
/-- a pair of binary relations -/
abbrev JBOrderComparisonWitness : Type _ := Σ A : Type, Σ _r : A → A → Prop, Σ B : Type, B → B → Prop
noncomputable abbrev JBOrderComparisonWitnessProperty (x : JBOrderComparisonWitness) : Prop := by
  rcases x with ⟨A,r,B,s⟩
  exact ∀ [IsWellOrder A r] [IsWellOrder B s], Sum.elim (fun f : InitialSeg r s => Function.Injective f) (fun g : InitialSeg s r => Function.Injective g) (InitialSeg.total r s)
/-- a pair of binary relations -/
abbrev JBOrderTrichotomyWitness : Type _ := Σ A : Type, Σ _r : A → A → Prop, Σ B : Type, B → B → Prop
noncomputable abbrev JBOrderTrichotomyWitnessProperty (x : JBOrderTrichotomyWitness) : Prop := by
  rcases x with ⟨A,r,B,s⟩
  exact ∀ [IsWellOrder A r] [IsWellOrder B s], Sum.elim (fun f : PrincipalSeg r s => ∀ x, s (f x) f.top) (Sum.elim (fun e : RelIso r s => Function.Bijective e) (fun g : PrincipalSeg s r => ∀ y, r (g y) g.top)) (PrincipalSeg.trichotomy r s)
/-- a linear order -/
abbrev JBNaturalOrderType : Type _ := Σ L : Type, LinearOrder L
noncomputable abbrev JBNaturalOrderTypeProperty (x : JBNaturalOrderType) : Prop := by
  rcases x with ⟨L,l⟩
  exact OrderType.type L = OrderType.omega0 ↔ Nonempty (OrderIso L ℕ)
/-- a point of the singleton type -/
abbrev JBEmptySingletonSegment : Type _ := PUnit.{1}
noncomputable abbrev JBEmptySingletonSegmentProperty (x : JBEmptySingletonSegment) : Prop := by
  exact PrincipalSeg.pemptyToPUnit.{0,0}.top = x
/-- a Boolean algebra as an object of BoolAlg -/
abbrev JBReductBoolean : Type _ := BoolAlg.{0}
/-- an object of the category of bounded distributive lattices -/
abbrev JBReductDistributive : Type _ := BddDistLat.{0}
/-- an object of the category of bounded lattices -/
abbrev JBReductBounded : Type _ := BddLat.{0}
noncomputable abbrev JBForgetComplements (x : JBReductBoolean) : JBReductDistributive := BoolAlg.toBddDistLat x
noncomputable abbrev JBForgetDistributivity (x : JBReductDistributive) : JBReductBounded := BddDistLat.toBddLat x
noncomputable abbrev JBForgetBoolean (x : JBReductBoolean) : JBReductBounded := BddLat.of x
/-- two types with two marked distinct elements each -/
abbrev JBTwoPointedPair : Type _ := Σ A : Type, Σ B : Type, TwoPointing A × TwoPointing B
noncomputable abbrev JBTwoPointedPairProperty (x : JBTwoPointedPair) : Prop := by
  rcases x with ⟨A,B,p,q⟩
  exact (TwoPointing.prod p q).fst = (p.fst,q.fst) ∧ (TwoPointing.sum p q).snd = Sum.inr q.snd ∧ (TwoPointing.pi Bool p).fst true = p.fst
/-- a Boolean truth value -/
abbrev JBTwoPointedLogic : Type _ := Bool
noncomputable abbrev JBTwoPointedLogicProperty (x : JBTwoPointedLogic) : Prop := by
  exact (x = TwoPointing.bool.fst ↔ (x = true) = TwoPointing.prop.fst) ∧ (x = TwoPointing.bool.snd ↔ (x = true) = TwoPointing.prop.snd)
/-- a dependent word indexed by a type -/
abbrev JBHammingUnderlying : Type _ := Σ I : Type, Σ B : I → Type, (i : I) → B i
noncomputable abbrev JBHammingUnderlyingProperty (x : JBHammingUnderlying) : Prop := by
  rcases x with ⟨I,B,w⟩
  exact Hamming.ofHamming (Hamming.toHamming w) = w
/-- a function of an indexed tuple -/
abbrev JBTupleGraph : Type _ := Σ I : Type, Σ B : Type, (I → B) → B
noncomputable abbrev JBTupleGraphProperty (x : JBTupleGraph) : Prop := by
  rcases x with ⟨I,B,f⟩
  exact ∀ w : I → B, (fun i : Option I => i.elim (f w) w) ∈ Function.tupleGraph f
/-- a rational Cauchy sequence -/
abbrev JBRealCauchyRoundTrip : Type _ := CauSeq ℚ abs
noncomputable abbrev JBRealCauchyRoundTripProperty (x : JBRealCauchyRoundTrip) : Prop := by
  let s := x
  exact Real.ringEquivCauchy.symm (Real.equivCauchy (Real.mk s)) = Real.mk s
/-- a real number -/
abbrev JBRealNonnegativeChoice : Type _ := ℝ
noncomputable abbrev JBRealNonnegativeChoiceProperty (x : JBRealNonnegativeChoice) : Prop := by
  let s := x
  exact ∀ h, NNReal.gi.choice s h = Real.toNNReal s
/-- two elements of a linearly ordered additive group -/
abbrev JBArchimedeanReal : Type _ := Σ M : Type, Σ _a : AddCommGroup M, Σ _l : LinearOrder M, M × M
noncomputable abbrev JBArchimedeanRealProperty (x : JBArchimedeanReal) : Prop := by
  rcases x with ⟨M,a,l,x,y⟩
  exact ∀ [IsOrderedAddMonoid M] [One M] [ZeroLEOneClass M] [NeZero (1 : M)] [Archimedean M], Archimedean.embedReal M (x+y) = Archimedean.embedReal M x + Archimedean.embedReal M y
/-- Polynomial in two coordinates. -/
noncomputable abbrev HomogeneousCoordinate (R : Type) [CommRing R] : Type :=
  MvPolynomial (Fin 2) R
/-- Pair of coordinate polynomials. -/
noncomputable abbrev PolynomialCoordinatePair (R : Type) [CommRing R] : Type :=
  Fin 2 → MvPolynomial (Fin 2) R
noncomputable abbrev CanonicalHomogenization {R : Type} [CommRing R] (x : Polynomial R) : HomogeneousCoordinate R := Polynomial.homogenize x x.natDegree
noncomputable abbrev PolynomialProjectivePair {R : Type} [CommRing R] (x : Polynomial R) : PolynomialCoordinatePair R := Polynomial.toTupleMvPolynomial x
noncomputable abbrev FirstCoordinatePolynomial {R : Type} [CommRing R] (x : PolynomialCoordinatePair R) : HomogeneousCoordinate R := x 0
noncomputable abbrev SecondCoordinatePolynomial {R : Type} [CommRing R] (x : PolynomialCoordinatePair R) : HomogeneousCoordinate R := x 1
noncomputable abbrev CoordinateHomogeneous {R : Type} [CommRing R] (x : HomogeneousCoordinate R) : Prop := ∃ n : ℕ, x.IsHomogeneous n
/-- Finite coefficient vector. -/
noncomputable abbrev FiniteCoefficientVector (R : Type) [CommRing R] : Type :=
  Σ n : ℕ, Fin n → R
/-- Polynomial of strictly bounded degree. -/
noncomputable abbrev StrictDegreeBound (R : Type) [CommRing R] : Type :=
  Σ n : ℕ, {p : Polynomial R // p.degree < n}
noncomputable abbrev CoefficientVectorPolynomial {R : Type} [CommRing R] (x : FiniteCoefficientVector R) : StrictDegreeBound R := letI := Classical.decEq R; ⟨x.1,Polynomial.ofFn x.1 x.2,Polynomial.ofFn_degree_lt x.2⟩
noncomputable abbrev BoundedPolynomialVector {R : Type} [CommRing R] (x : StrictDegreeBound R) : FiniteCoefficientVector R := ⟨x.1,Polynomial.toFn x.1 x.2.val⟩
noncomputable abbrev BoundedHomogenization {R : Type} [CommRing R] (x : StrictDegreeBound R) : HomogeneousCoordinate R := Polynomial.homogenizeLM x.1 x.2.val
/-- Bivariate evaluation homomorphism. -/
noncomputable abbrev TwoVariableEvaluation (R A : Type) [CommRing R] [CommRing A] [Algebra R A] : Type :=
  Polynomial (Polynomial R) →ₐ[R] A
/-- Pair of polynomial evaluations. -/
noncomputable abbrev EvaluationMapPair (R A : Type) [CommRing R] [CommRing A] [Algebra R A] : Type :=
  PolynomialAlgebraMorphism R A × PolynomialAlgebraMorphism R A
noncomputable abbrev UnivariateAtPoint {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (x : PolynomialAlgebraMorphism R A) : A := (Polynomial.aevalEquiv R A).symm x
noncomputable abbrev CoordinateEvaluations {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (x : TwoVariableEvaluation R A) : EvaluationMapPair R A := let z := (Polynomial.aevalAevalEquiv R A).symm x; ((Polynomial.aevalEquiv R A) z.1, (Polynomial.aevalEquiv R A) z.2)
noncomputable abbrev PairedBivariateEvaluation {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (x : EvaluationMapPair R A) : TwoVariableEvaluation R A := Polynomial.aevalAeval ((Polynomial.aevalEquiv R A).symm x.1) ((Polynomial.aevalEquiv R A).symm x.2)
noncomputable abbrev FirstUnivariateEvaluation {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (x : EvaluationMapPair R A) : PolynomialAlgebraMorphism R A := x.1
noncomputable abbrev SecondUnivariateEvaluation {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (x : EvaluationMapPair R A) : PolynomialAlgebraMorphism R A := x.2
noncomputable abbrev TwoVariableEvaluationOnto {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (x : TwoVariableEvaluation R A) : Prop := Function.Surjective x
/-- Source point of a field embedding. -/
noncomputable abbrev FieldImageSource (R : Type) [Field R] : Type 1 :=
  Σ S : Type, Σ i : Field S, letI := i; Σ _f : R →+* S, R
/-- Point in the image of a field embedding. -/
noncomputable abbrev FieldImagePoint (R : Type) [Field R] : Type 1 :=
  Σ S : Type, Σ i : Field S, letI := i; Σ f : R →+* S, ↥f.fieldRange
noncomputable abbrev FieldImageOf {R : Type} [Field R] (x : FieldImageSource R) : FieldImagePoint R := letI := x.2.1; ⟨x.1,x.2.1,x.2.2.1,(RingHom.rangeRestrictFieldEquiv x.2.2.1) x.2.2.2⟩
noncomputable abbrev FieldImageInverse {R : Type} [Field R] (x : FieldImagePoint R) : FieldImageSource R := letI := x.2.1; ⟨x.1,x.2.1,x.2.2.1,(RingHom.rangeRestrictFieldEquiv x.2.2.1).symm x.2.2.2⟩
/-- Source point of a left invertible ring map. -/
noncomputable abbrev RingImageSource (R : Type) [Ring R] : Type 1 :=
  Σ S : Type, Σ i : Ring S, letI := i; Σ f : R →+* S, Σ _ : {g : S → R // Function.LeftInverse g f}, R
/-- Point in the image of a left invertible ring map. -/
noncomputable abbrev RingImagePoint (R : Type) [Ring R] : Type 1 :=
  Σ S : Type, Σ i : Ring S, letI := i; Σ f : R →+* S, Σ _ : {g : S → R // Function.LeftInverse g f}, ↥f.rangeS
noncomputable abbrev RingImageOf {R : Type} [Ring R] (x : RingImageSource R) : RingImagePoint R := letI := x.2.1; ⟨x.1,x.2.1,x.2.2.1,x.2.2.2.1,(RingEquiv.ofLeftInverseS x.2.2.2.1.property) x.2.2.2.2⟩
noncomputable abbrev RingImageInverse {R : Type} [Ring R] (x : RingImagePoint R) : RingImageSource R := letI := x.2.1; ⟨x.1,x.2.1,x.2.2.1,x.2.2.2.1,(RingEquiv.ofLeftInverseS x.2.2.2.1.property).symm x.2.2.2.2⟩
/-- Polynomial over the target of a ring map. -/
noncomputable abbrev PolynomialTargetData (R : Type) [Ring R] : Type 1 :=
  Σ S : RingCat.{0}, (R →+* S) × Polynomial S
noncomputable abbrev PolynomialLiftable {R : Type} [Ring R] (x : PolynomialTargetData R) : Prop := x.2.2 ∈ Polynomial.lifts x.2.1
noncomputable abbrev PolynomialCoefficientLiftable {R : Type} [Ring R] (x : PolynomialTargetData R) : Prop := ∀ i, x.2.2.coeff i ∈ Set.range x.2.1
/-- Polynomial over the integers in variables indexed by elements. -/
noncomputable abbrev IntegerLabelPolynomial (R : Type) [CommRing R] : Type :=
  MvPolynomial R ℤ
noncomputable abbrev IntegerNamedVariable {R : Type} [CommRing R] (x : R) : IntegerLabelPolynomial R := MvPolynomial.X x
noncomputable abbrev IntegerLabelEvaluation {R : Type} [CommRing R] (p : IntegerLabelPolynomial R) : R := MvPolynomial.counit R p
/-- Polynomial over the natural numbers in variables indexed by elements. -/
noncomputable abbrev NaturalLabelPolynomial (R : Type) [CommRing R] : Type :=
  MvPolynomial R ℕ
noncomputable abbrev NaturalNamedVariable {R : Type} [CommRing R] (x : R) : NaturalLabelPolynomial R := MvPolynomial.X x
noncomputable abbrev NaturalLabelEvaluation {R : Type} [CommRing R] (p : NaturalLabelPolynomial R) : R := MvPolynomial.counitNat R p
/-- System of prescribed variable derivatives. -/
noncomputable abbrev PrescribedVariableImages (R : Type) [CommRing R] : Type 1 :=
  Σ I : Type, I → MvPolynomial I R
/-- Linear operator on a multivariate polynomial ring. -/
noncomputable abbrev PolynomialLinearOperator (R : Type) [CommRing R] : Type 1 :=
  Σ I : Type, MvPolynomial I R →ₗ[R] MvPolynomial I R
noncomputable abbrev DerivationFromVariables {R : Type} [CommRing R] (x : PrescribedVariableImages R) : PolynomialLinearOperator R := ⟨x.1,MvPolynomial.mkDerivationₗ R x.2⟩
noncomputable abbrev VariableValuesOfOperator {R : Type} [CommRing R] (x : PolynomialLinearOperator R) : PrescribedVariableImages R := ⟨x.1,fun i => x.2 (MvPolynomial.X i)⟩
noncomputable abbrev PolynomialOperatorInjective {R : Type} [CommRing R] (x : PolynomialLinearOperator R) : Prop := Function.Injective x.2
/-- Linear map between modules carrying finite ordered bases. -/
noncomputable abbrev BasedModuleOperator (R : Type) [CommRing R] : Type 1 :=
  Σ m n : ℕ, Σ X Y : ModuleCat.{0} R, Module.Basis (Fin m) R X × Module.Basis (Fin n) R Y × (X →ₗ[R] Y)
/-- Finite rectangular matrix. -/
noncomputable abbrev CoordinateMatrixData (R : Type) [CommRing R] : Type :=
  Σ m n : ℕ, Matrix (Fin n) (Fin m) R
/-- Finite polynomial map. -/
noncomputable abbrev CoordinatePolynomialSystem (R : Type) [CommRing R] : Type :=
  Σ m n : ℕ, Fin n → MvPolynomial (Fin m) R
noncomputable abbrev BasedOperatorMatrix {R : Type} [CommRing R] (x : BasedModuleOperator R) : CoordinateMatrixData R := let d := x.2.2.2.2; ⟨x.1,x.2.1,LinearMap.toMatrix d.1 d.2.1 d.2.2⟩
noncomputable abbrev BasedOperatorPolynomial {R : Type} [CommRing R] (x : BasedModuleOperator R) : CoordinatePolynomialSystem R := let d := x.2.2.2.2; ⟨x.1,x.2.1,LinearMap.toMvPolynomial d.1 d.2.1 d.2.2⟩
noncomputable abbrev MatrixPolynomialSystem {R : Type} [CommRing R] (x : CoordinateMatrixData R) : CoordinatePolynomialSystem R := ⟨x.1,x.2.1,Matrix.toMvPolynomial x.2.2⟩
noncomputable abbrev CoordinateLinearForms {R : Type} [CommRing R] (x : CoordinatePolynomialSystem R) : Prop := ∀ i, (x.2.2 i).IsHomogeneous 1
/-- Pointed polynomial map. -/
noncomputable abbrev PolynomialMapAtPoint (R : Type) [CommRing R] : Type :=
  Σ m n : ℕ, (Fin n → MvPolynomial (Fin m) R) × (Fin m → R) × Fin n
noncomputable abbrev PolynomialMapPullbackAt {R : Type} [CommRing R] (x : PolynomialMapAtPoint R) : R := let d := x.2.2; MvPolynomial.comap (MvPolynomial.aeval d.1) d.2.1 d.2.2
noncomputable abbrev PolynomialMapEvalAt {R : Type} [CommRing R] (x : PolynomialMapAtPoint R) : R := let d := x.2.2; MvPolynomial.aeval d.2.1 (d.1 d.2.2)
/-- Multiplicative letter assignment. -/
noncomputable abbrev MultiplicativeAssignment (M : Type) [Semigroup M] : Type 1 :=
  Σ I : Type, I → M
/-- Multiplicative word homomorphism. -/
noncomputable abbrev MultiplicativeWordMap (M : Type) [Semigroup M] : Type 1 :=
  Σ I : Type, FreeSemigroup I →ₙ* M
noncomputable abbrev MultiplicativeWordEval {M : Type} [Semigroup M] (x : MultiplicativeAssignment M) : MultiplicativeWordMap M := ⟨x.1,FreeSemigroup.lift x.2⟩
noncomputable abbrev MultiplicativeLetterRestriction {M : Type} [Semigroup M] (x : MultiplicativeWordMap M) : MultiplicativeAssignment M := ⟨x.1,FreeSemigroup.lift.symm x.2⟩
noncomputable abbrev MultiplicativeWordValue {M : Type} [Semigroup M] (x : ProductWordOf M) : M := FreeSemigroup.lift id x
noncomputable abbrev MultiplicativeWordMapInjective {M : Type} [Semigroup M] (x : MultiplicativeWordMap M) : Prop := Function.Injective x.2
/-- Additive letter assignment. -/
noncomputable abbrev AdditiveAssignment (M : Type) [AddSemigroup M] : Type 1 :=
  Σ I : Type, I → M
/-- Additive word homomorphism. -/
noncomputable abbrev AdditiveWordMap (M : Type) [AddSemigroup M] : Type 1 :=
  Σ I : Type, FreeAddSemigroup I →ₙ+ M
noncomputable abbrev AdditiveWordEval {M : Type} [AddSemigroup M] (x : AdditiveAssignment M) : AdditiveWordMap M := ⟨x.1,FreeAddSemigroup.lift x.2⟩
noncomputable abbrev AdditiveLetterRestriction {M : Type} [AddSemigroup M] (x : AdditiveWordMap M) : AdditiveAssignment M := ⟨x.1,FreeAddSemigroup.lift.symm x.2⟩
noncomputable abbrev AdditiveWordValue {M : Type} [AddSemigroup M] (x : SumWordOf M) : M := FreeAddSemigroup.lift id x
noncomputable abbrev AdditiveWordMapInjective {M : Type} [AddSemigroup M] (x : AdditiveWordMap M) : Prop := Function.Injective x.2
/-- Element of the enveloping algebra of the base ring. -/
noncomputable abbrev RegularEnvelopingTensor (R : Type) [CommRing R] : Type :=
  TensorProduct R R (MulOpposite R)
/-- Linear endomorphism of the base ring. -/
noncomputable abbrev RegularEnvelopingOperator (R : Type) [CommRing R] : Type :=
  Module.End R R
noncomputable abbrev RegularEnvelopingAction {R : Type} [CommRing R] (x : RegularEnvelopingTensor R) : RegularEnvelopingOperator R := AlgHom.mulLeftRight R R x
noncomputable abbrev RegularRepresentingTensor {R : Type} [CommRing R] (x : RegularEnvelopingOperator R) : RegularEnvelopingTensor R := (IsAzumaya.tensorEquivEnd R).symm x
noncomputable abbrev RegularOperatorInjective {R : Type} [CommRing R] (x : RegularEnvelopingOperator R) : Prop := Function.Injective x
/-- Element of the enveloping algebra of a matrix algebra. -/
noncomputable abbrev MatrixEnvelopingTensor (R : Type) [CommRing R] : Type :=
  Σ k : ℕ, TensorProduct R (Matrix (Fin k) (Fin k) R) (MulOpposite (Matrix (Fin k) (Fin k) R))
/-- Linear endomorphism of a matrix algebra. -/
noncomputable abbrev MatrixEnvelopingOperator (R : Type) [CommRing R] : Type :=
  Σ k : ℕ, Module.End R (Matrix (Fin k) (Fin k) R)
noncomputable abbrev MatrixEnvelopingAction {R : Type} [CommRing R] (x : MatrixEnvelopingTensor R) : MatrixEnvelopingOperator R := ⟨x.1,AlgHom.mulLeftRight R _ x.2⟩
noncomputable abbrev MatrixRepresentingTensor {R : Type} [CommRing R] (x : MatrixEnvelopingOperator R) : MatrixEnvelopingTensor R := ⟨x.1,AlgHom.mulLeftRightMatrix_inv R (Fin x.1) x.2⟩
noncomputable abbrev MatrixOperatorInjective {R : Type} [CommRing R] (x : MatrixEnvelopingOperator R) : Prop := Function.Injective x.2
/-- A group acting by algebra automorphisms, with a distinguished group element. -/
structure AlgebraGroupActionPoint (R : Type) [CommRing R] where
  G : GrpCat.{0}
  A : AlgCat.{0} R
  [action : MulSemiringAction G A]
  [scalars : SMulCommClass G R A]
  g : G
/-- Pointed group action on an algebra. -/
noncomputable abbrev PointedAlgebraAction (R : Type) [CommRing R] : Type 1 :=
  AlgebraGroupActionPoint R
/-- Element of the algebra. -/
noncomputable abbrev ActionOperand (R : Type) [CommRing R] : Type 1 :=
  Σ d : PointedAlgebraAction R, ↥d.A
noncomputable abbrev ActionOperandBaseOf {R : Type} [CommRing R] (d : PointedAlgebraAction R) (x : ActionOperand R) : Prop := x.1 = d
/-- Subring of the algebra. -/
noncomputable abbrev ActionRingPart (R : Type) [CommRing R] : Type 1 :=
  Σ d : PointedAlgebraAction R, Subring d.A
noncomputable abbrev ActionRingPartBaseOf {R : Type} [CommRing R] (d : PointedAlgebraAction R) (x : ActionRingPart R) : Prop := x.1 = d
/-- Automorphism of the algebra. -/
noncomputable abbrev ActionAuto (R : Type) [CommRing R] : Type 1 :=
  Σ d : PointedAlgebraAction R, d.A ≃ₐ[R] d.A
noncomputable abbrev ActionAutoBaseOf {R : Type} [CommRing R] (d : PointedAlgebraAction R) (x : ActionAuto R) : Prop := x.1 = d
noncomputable abbrev AlgebraActionValue {R : Type} [CommRing R] (x : ActionOperand R) : ActionOperand R := let d := x.1; letI := d.action; letI := d.scalars; ⟨d,MulSemiringAction.toAlgHom R d.A d.g x.2⟩
noncomputable abbrev LinearActionValue {R : Type} [CommRing R] (x : ActionOperand R) : ActionOperand R := let d := x.1; letI := d.action; letI := d.scalars; ⟨d,DistribMulAction.toModuleAut R d.A d.g x.2⟩
noncomputable abbrev ForwardActionConjugate {R : Type} [CommRing R] (x : ActionAuto R) : ActionAuto R := let d := x.1; letI := d.action; letI := d.scalars; ⟨d,(AlgEquiv.autCongr (MulSemiringAction.toAlgEquiv R d.A d.g)) x.2⟩
noncomputable abbrev BackwardActionConjugate {R : Type} [CommRing R] (x : ActionAuto R) : ActionAuto R := let d := x.1; letI := d.action; letI := d.scalars; ⟨d,(AlgEquiv.autCongr (MulSemiringAction.toAlgEquiv R d.A d.g)).symm x.2⟩
noncomputable abbrev ActionInvariantSubring {R : Type} [CommRing R] (x : ActionRingPart R) : Prop := letI := x.1.action; IsInvariantSubring x.1.G x.2
noncomputable abbrev ActionStableSubring {R : Type} [CommRing R] (x : ActionRingPart R) : Prop := letI := x.1.action; ∀ y : x.1.A, y ∈ x.2 → x.1.g • y ∈ x.2
/-- Submonoid of an algebra. -/
noncomputable abbrev AlgebraSubmonoidData (R : Type) [CommRing R] : Type 1 :=
  Σ A : AlgCat.{0} R, Submonoid A
noncomputable abbrev DegreeZeroSubmonoid {R : Type} [CommRing R] (x : NatGradingData R) : AlgebraSubmonoidData R := letI := x.2.2; ⟨x.1,SetLike.GradeZero.submonoid x.2.1⟩
noncomputable abbrev AllHomogeneousSubmonoid {R : Type} [CommRing R] (x : NatGradingData R) : AlgebraSubmonoidData R := letI := x.2.2; ⟨x.1,SetLike.homogeneousSubmonoid x.2.1⟩
noncomputable abbrev AlgebraSubmonoidClosed {R : Type} [CommRing R] (x : AlgebraSubmonoidData R) : Prop := ∀ a b : x.1, a ∈ x.2 → b ∈ x.2 → a * b ∈ x.2
/-- Subsemiring of an algebra. -/
noncomputable abbrev AlgebraSubsemiringData (R : Type) [CommRing R] : Type 1 :=
  Σ A : AlgCat.{0} R, Subsemiring A
noncomputable abbrev DegreeZeroSubsemiring {R : Type} [CommRing R] (x : NatGradingData R) : AlgebraSubsemiringData R := letI := x.2.2; ⟨x.1,SetLike.GradeZero.subsemiring x.2.1⟩
noncomputable abbrev SubsemiringAsMultiplicativeSubmonoid {R : Type} [CommRing R] (x : AlgebraSubsemiringData R) : AlgebraSubmonoidData R := ⟨x.1,x.2.toSubmonoid⟩
/-- Subring of an algebra. -/
noncomputable abbrev AlgebraSubringData (R : Type) [CommRing R] : Type 1 :=
  Σ A : AlgCat.{0} R, Subring A
noncomputable abbrev DegreeZeroSubring {R : Type} [CommRing R] (x : NatGradingData R) : AlgebraSubringData R := letI := x.2.2; ⟨x.1,SetLike.GradeZero.subring x.2.1⟩
noncomputable abbrev SubringAsMultiplicativeSubmonoid {R : Type} [CommRing R] (x : AlgebraSubringData R) : AlgebraSubmonoidData R := ⟨x.1,x.2.toSubmonoid⟩
/-- Subalgebra of an algebra. -/
noncomputable abbrev AlgebraSubalgebraData (R : Type) [CommRing R] : Type 1 :=
  Σ A : AlgCat.{0} R, Subalgebra R A
noncomputable abbrev DegreeZeroSubalgebra {R : Type} [CommRing R] (x : NatGradingData R) : AlgebraSubalgebraData R := letI := x.2.2; ⟨x.1,SetLike.GradeZero.subalgebra x.2.1⟩
noncomputable abbrev SubalgebraAsMultiplicativeSubmonoid {R : Type} [CommRing R] (x : AlgebraSubalgebraData R) : AlgebraSubmonoidData R := ⟨x.1,x.2.toSubmonoid⟩
/-- Scalar and vector pair. -/
noncomputable abbrev GradedActionInput (I : Type) [AddMonoid I] : Type 1 :=
  Σ d : GradedModuleFamily I, letI := d.addA; letI := d.addM; DirectSum I d.A × DirectSum d.J d.M
noncomputable abbrev GradedActionInputBaseOf {I : Type} [AddMonoid I] (d : GradedModuleFamily I) (x : GradedActionInput I) : Prop := x.1 = d
/-- Direct sum vector. -/
noncomputable abbrev GradedActionOutput (I : Type) [AddMonoid I] : Type 1 :=
  Σ d : GradedModuleFamily I, letI := d.addA; letI := d.addM; DirectSum d.J d.M
noncomputable abbrev GradedActionOutputBaseOf {I : Type} [AddMonoid I] (d : GradedModuleFamily I) (x : GradedActionOutput I) : Prop := x.1 = d
noncomputable abbrev GradedScalarProduct {I : Type} [AddMonoid I] (x : GradedActionInput I) : GradedActionOutput I := let d := x.1; letI := d.addA; letI := d.addM; letI := d.shift; letI := d.mul; letI := d.act; letI := Classical.decEq I; letI := Classical.decEq d.J; ⟨d,DirectSum.Gmodule.smulAddMonoidHom d.A d.M x.2.1 x.2.2⟩
noncomputable abbrev GradedModuleOutputZero {I : Type} [AddMonoid I] (x : GradedActionOutput I) : Prop := let d := x.1; letI := d.addA; letI := d.addM; x.2 = 0
noncomputable abbrev GradedInputZero {I : Type} [AddMonoid I] (x : GradedActionInput I) : Prop := let d := x.1; letI := d.addA; letI := d.addM; x.2.2 = 0
/-- Element of the regular module. -/
noncomputable abbrev InternalGradedPoint (R : Type) [CommRing R] : Type 1 :=
  Σ d : NatGradingData R, ↥d.1
noncomputable abbrev InternalGradedPointBaseOf {R : Type} [CommRing R] (d : NatGradingData R) (x : InternalGradedPoint R) : Prop := x.1 = d
/-- Homogeneous decomposition. -/
noncomputable abbrev ExternalGradedPoint (R : Type) [CommRing R] : Type 1 :=
  Σ d : NatGradingData R, DirectSum ℕ (fun i => ↥(d.2.1 i))
noncomputable abbrev ExternalGradedPointBaseOf {R : Type} [CommRing R] (d : NatGradingData R) (x : ExternalGradedPoint R) : Prop := x.1 = d
noncomputable abbrev RegularComponents {R : Type} [CommRing R] (x : InternalGradedPoint R) : ExternalGradedPoint R := let d := x.1; letI := d.2.2; ⟨d,(GradedModule.linearEquiv d.2.1 d.2.1) x.2⟩
noncomputable abbrev RegularComponentsSum {R : Type} [CommRing R] (x : ExternalGradedPoint R) : InternalGradedPoint R := let d := x.1; letI := d.2.2; ⟨d,(GradedModule.linearEquiv d.2.1 d.2.1).symm x.2⟩
/-- a partition of a finite set -/
abbrev JBBlockLocation : Type _ := Σ A : Type, Σ _d : DecidableEq A, Σ s : Finset A, Finpartition s
noncomputable abbrev JBBlockLocationProperty (x : JBBlockLocation) : Prop := by
  rcases x with ⟨A,d,s,P⟩
  classical
  exact ∀ x : s, x.val ∈ Finpartition.part P x.val ∧ (Finpartition.equivSigmaParts P).symm (Finpartition.equivSigmaParts P x) = x
/-- an equivalence relation with a finite subset -/
abbrev JBBlockSetoid : Type _ := Σ A : Type, Setoid A × Finset A
noncomputable abbrev JBBlockSetoidProperty (x : JBBlockSetoid) : Prop := by
  rcases x with ⟨A,r,s⟩
  classical
  exact ∀ x y : s, y.val ∈ (Finpartition.ofSetSetoid r s).part x.val ↔ r.r x.val y.val
/-- an equivalence relation on a finite type -/
abbrev JBBlockFinite : Type _ := Σ A : Type, Σ _f : Fintype A, Setoid A
noncomputable abbrev JBBlockFiniteProperty (x : JBBlockFinite) : Prop := by
  rcases x with ⟨A,f,r⟩
  classical
  exact ∀ x y : A, y ∈ (Finpartition.ofSetoid r).part x ↔ r.r x y
/-- a finite partition of an element of a Boolean algebra -/
abbrev JBExtendPartition : Type _ := Σ L : Type, Σ _l : BooleanAlgebra L, Σ x : L, Finpartition x
noncomputable abbrev JBExtendPartitionProperty (x : JBExtendPartition) : Prop := by
  rcases x with ⟨L,l,x,P⟩
  classical
  exact ∀ (y : L) (h : x ≤ y), P.parts ⊆ (Finpartition.extendOfLE P h).parts
/-- a finite partition of an element of a Boolean algebra -/
abbrev JBAdjoinPartition : Type _ := Σ L : Type, Σ _l : BooleanAlgebra L, Σ x : L, Finpartition x
noncomputable abbrev JBAdjoinPartitionProperty (x : JBAdjoinPartition) : Prop := by
  rcases x with ⟨L,l,x,P⟩
  classical
  exact ∀ (y : L) (h : y ≠ ⊥) (e : Disjoint x y), (Finpartition.extend P h e rfl).parts.card = P.parts.card + 1
/-- a finite partition of an element of a Boolean algebra -/
abbrev JBRestrictPartition : Type _ := Σ L : Type, Σ _l : BooleanAlgebra L, Σ x : L, Finpartition x
noncomputable abbrev JBRestrictPartitionProperty (x : JBRestrictPartition) : Prop := by
  rcases x with ⟨L,l,x,P⟩
  classical
  exact ∀ (y : L) (h : y ≤ x), (Finpartition.restrict P h).parts = (P.parts.image (· ⊓ y)).erase ⊥
/-- a finite partition of an element of a Boolean algebra -/
abbrev JBAvoidPartition : Type _ := Σ L : Type, Σ _l : BooleanAlgebra L, Σ x : L, Finpartition x
noncomputable abbrev JBAvoidPartitionProperty (x : JBAvoidPartition) : Prop := by
  rcases x with ⟨L,l,x,P⟩
  classical
  exact ∀ (y z : L), z ∈ (Finpartition.avoid P y).parts ↔ ∃ w ∈ P.parts, ¬w ≤ y ∧ w \ y = z
/-- a finite partition of an element of a Boolean algebra -/
abbrev JBPartitionBinding : Type _ := Σ L : Type, Σ _l : BooleanAlgebra L, Σ x : L, Finpartition x
noncomputable abbrev JBPartitionBindingProperty (x : JBPartitionBinding) : Prop := by
  rcases x with ⟨L,l,x,P⟩
  classical
  exact ∀ (Q : ∀ i ∈ P.parts, Finpartition i) (z : L), z ∈ (Finpartition.bind P Q).parts ↔ ∃ i h, z ∈ (Q i h).parts
/-- a finite partition of an element of a Boolean algebra -/
abbrev JBPartitionAssembly : Type _ := Σ L : Type, Σ _l : BooleanAlgebra L, Σ x : L, Finpartition x
noncomputable abbrev JBPartitionAssemblyProperty (x : JBPartitionAssembly) : Prop := by
  rcases x with ⟨L,l,x,P⟩
  classical
  exact ∀ (Q : ∀ i : L, Finpartition i), (Finpartition.combine (I := P.parts) (a := id) Q P.supIndep).parts = P.parts.biUnion (fun i => (Q i).parts)
/-- a finite partition of an element of a Boolean algebra -/
abbrev JBPartitionTransport : Type _ := Σ L : Type, Σ _l : BooleanAlgebra L, Σ x : L, Finpartition x
noncomputable abbrev JBPartitionTransportProperty (x : JBPartitionTransport) : Prop := by
  rcases x with ⟨L,l,x,P⟩
  classical
  exact ∀ e : OrderIso L L, (Finpartition.map e P).parts = P.parts.map e ∧ (Finpartition.copy P rfl).parts = P.parts
/-- a finite partition of an element of a Boolean algebra -/
abbrev JBPartitionSubfamily : Type _ := Σ L : Type, Σ _l : BooleanAlgebra L, Σ x : L, Finpartition x
noncomputable abbrev JBPartitionSubfamilyProperty (x : JBPartitionSubfamily) : Prop := by
  rcases x with ⟨L,l,x,P⟩
  classical
  exact ∀ (s : Finset L) (h : s ⊆ P.parts), (Finpartition.ofSubset P h rfl).parts = s ∧ (Finpartition.ofErase P.parts P.supIndep P.sup_parts).parts = P.parts.erase ⊥
/-- a finite partition of an element of a Boolean algebra -/
abbrev JBPartitionSubtype : Type _ := Σ L : Type, Σ _l : BooleanAlgebra L, Σ x : L, Finpartition x
noncomputable abbrev JBPartitionSubtypeProperty (x : JBPartitionSubtype) : Prop := by
  rcases x with ⟨L,l,x,P⟩
  classical
  exact ∀ (R : L → Prop) (s : ∀ ⦃i j : L⦄, R i → R j → R (i ⊔ j)) (t : ∀ ⦃i j : L⦄, R i → R j → R (i ⊓ j)) (b : R ⊥) (u : R x) (h : ∀ y ∈ P.parts, R y) (z : Subtype R), letI := Subtype.lattice s t; letI := Subtype.orderBot b; z ∈ (Finpartition.toSubtype P s t b u h).parts ↔ z.val ∈ P.parts
/-- an element of a Boolean algebra -/
abbrev JBPartitionExtrema : Type _ := Σ L : Type, Σ _l : BooleanAlgebra L, L
noncomputable abbrev JBPartitionExtremaProperty (x : JBPartitionExtrema) : Prop := by
  rcases x with ⟨L,l,x⟩
  classical
  exact ∀ h : x ≠ ⊥, (Finpartition.indiscrete h).parts = {x} ∧ (Finpartition.empty L).parts = ∅
/-- a finite family of Boolean elements -/
abbrev JBPartitionDisjoint : Type _ := Σ L : Type, Σ _l : BooleanAlgebra L, Finset L
noncomputable abbrev JBPartitionDisjointProperty (x : JBPartitionDisjoint) : Prop := by
  rcases x with ⟨L,l,S⟩
  classical
  exact ∀ h : (S : Set L).PairwiseDisjoint id, (Finpartition.ofPairwiseDisjoint S h).parts = S.erase ⊥
/-- a finite set with a finite family of candidate blocks -/
abbrev JBPartitionUnique : Type _ := Σ A : Type, Finset A × Finset (Finset A)
noncomputable abbrev JBPartitionUniqueProperty (x : JBPartitionUnique) : Prop := by
  rcases x with ⟨A,s,P⟩
  classical
  exact ∀ (h : ∀ p ∈ P, p ⊆ s) (u : ∀ a ∈ s, ∃! t ∈ P, a ∈ t) (e : ∅ ∉ P), (Finpartition.ofExistsUnique P h u e).parts = P
/-- two elements of a generalized Boolean algebra -/
abbrev JBBooleanisationComparison : Type _ := Σ L : Type, Σ _l : GeneralizedBooleanAlgebra L, L × L
noncomputable abbrev JBBooleanisationComparisonProperty (x : JBBooleanisationComparison) : Prop := by
  rcases x with ⟨L,l,x,y⟩
  exact (Booleanisation.LE (Booleanisation.lift x) (Booleanisation.comp y) ↔ Disjoint x y) ∧ (Booleanisation.LT (Booleanisation.lift x) (Booleanisation.lift y) ↔ x < y)
/-- two elements of an omega complete partial order -/
abbrev JBChainStart : Type _ := Σ L : Type, Σ _l : OmegaCompletePartialOrder L, L × L
noncomputable abbrev JBChainStartProperty (x : JBChainStart) : Prop := by
  rcases x with ⟨L,l,x,y⟩
  exact ∀ (h : x ≤ y) (c : OmegaCompletePartialOrder.Chain L) (n : ℕ), OmegaCompletePartialOrder.Chain.zip (OmegaCompletePartialOrder.Chain.pair x y h) c (n+1) = (y, c (n+1))
/-- a monotone endomorphism of an omega complete partial order -/
abbrev JBChainIteration : Type _ := Σ L : Type, Σ _l : OmegaCompletePartialOrder L, OrderHom L L
noncomputable abbrev JBChainIterationProperty (x : JBChainIteration) : Prop := by
  rcases x with ⟨L,l,f⟩
  exact ∀ (x : L) (h : x ≤ f x) (n : ℕ), OmegaCompletePartialOrder.fixedPoints.iterateChain f x h (n+1) = f (OmegaCompletePartialOrder.fixedPoints.iterateChain f x h n)
/-- a continuous endomorphism of an omega complete partial order -/
abbrev JBOmegaMapTest : Type _ := Σ L : Type, Σ _l : OmegaCompletePartialOrder L, OmegaCompletePartialOrder.ContinuousHom L L
noncomputable abbrev JBOmegaMapTestProperty (x : JBOmegaMapTest) : Prop := by
  rcases x with ⟨L,l,f⟩
  exact ∀ x : L, OmegaCompletePartialOrder.ContinuousHom.comp f OmegaCompletePartialOrder.ContinuousHom.id x = OmegaCompletePartialOrder.ContinuousHom.Prod.apply (f,x) ∧ OmegaCompletePartialOrder.ContinuousHom.Simps.apply f x = OmegaCompletePartialOrder.ContinuousHom.toMono f x ∧ OmegaCompletePartialOrder.ContinuousHom.copy (fun y => f y) f rfl x = f x
/-- a family of continuous endomorphisms indexed by the order -/
abbrev JBOmegaFamilyTest : Type _ := Σ L : Type, Σ _l : OmegaCompletePartialOrder L, (L → OmegaCompletePartialOrder.ContinuousHom L L)
noncomputable abbrev JBOmegaFamilyTestProperty (x : JBOmegaFamilyTest) : Prop := by
  rcases x with ⟨L,l,f⟩
  exact ∀ x y : L, OmegaCompletePartialOrder.ContinuousHom.flip f x y = OmegaCompletePartialOrder.ContinuousHom.const (f y x) y
/-- a self map of an omega complete partial order -/
abbrev JBOmegaFunctionTest : Type _ := Σ L : Type, Σ _l : OmegaCompletePartialOrder L, (L → L)
noncomputable abbrev JBOmegaFunctionTestProperty (x : JBOmegaFunctionTest) : Prop := by
  rcases x with ⟨L,l,f⟩
  exact ∀ (h : OmegaCompletePartialOrder.ωScottContinuous f) (x : L), OmegaCompletePartialOrder.ContinuousHom.ofFun f h x = f x
/-- a continuous partial endomorphism of an omega complete partial order -/
abbrev JBOmegaPartialMap : Type _ := Σ L : Type, Σ _l : OmegaCompletePartialOrder L, OmegaCompletePartialOrder.ContinuousHom L (Part L)
noncomputable abbrev JBOmegaPartialMapProperty (x : JBOmegaPartialMap) : Prop := by
  rcases x with ⟨L,l,f⟩
  exact ∀ (g : L → L) (h : OmegaCompletePartialOrder.ContinuousHom L (L → Part L)) (k : OmegaCompletePartialOrder.ContinuousHom L (Part (L → L))) (x : L), OmegaCompletePartialOrder.ContinuousHom.map g f x = (g <$> f x) ∧ OmegaCompletePartialOrder.ContinuousHom.bind f h x = (f x >>= h x) ∧ OmegaCompletePartialOrder.ContinuousHom.seq k f x = (k x <*> f x)
/-- an increasing sequence of continuous maps -/
abbrev JBOmegaMapSup : Type _ := Σ L : Type, Σ _l : OmegaCompletePartialOrder L, OmegaCompletePartialOrder.Chain (OmegaCompletePartialOrder.ContinuousHom L L)
noncomputable abbrev JBOmegaMapSupProperty (x : JBOmegaMapSup) : Prop := by
  rcases x with ⟨L,l,f⟩
  exact ∀ x : L, OmegaCompletePartialOrder.ContinuousHom.ωSup f x = OmegaCompletePartialOrder.OrderHom.ωSup (f.map OmegaCompletePartialOrder.ContinuousHom.toMono) x
/-- an increasing sequence of ordered pairs -/
abbrev JBOmegaPairSup : Type _ := Σ L : Type, Σ _l : OmegaCompletePartialOrder L, OmegaCompletePartialOrder.Chain (L × L)
noncomputable abbrev JBOmegaPairSupProperty (x : JBOmegaPairSup) : Prop := by
  rcases x with ⟨L,l,f⟩
  exact Prod.ωSupImpl f = OmegaCompletePartialOrder.ωSup f
/-- an increasing sequence of partial values -/
abbrev JBOmegaPartSup : Type _ := Σ L : Type, OmegaCompletePartialOrder.Chain (Part L)
noncomputable abbrev JBOmegaPartSupProperty (x : JBOmegaPartSup) : Prop := by
  rcases x with ⟨L,f⟩
  exact Part.ωSup f = OmegaCompletePartialOrder.ωSup f
/-- a finite series for a relation -/
abbrev JBSeriesSplit : Type _ := Σ A : Type, Σ r : SetRel A A, RelSeries r
noncomputable abbrev JBSeriesSplitProperty (x : JBSeriesSplit) : Prop := by
  rcases x with ⟨A,r,P⟩
  exact ∀ i : Fin (P.length + 1), (RelSeries.take P i).length + (RelSeries.drop P i).length = P.length
/-- a finite series for a relation -/
abbrev JBSeriesTail : Type _ := Σ A : Type, Σ r : SetRel A A, RelSeries r
noncomputable abbrev JBSeriesTailProperty (x : JBSeriesTail) : Prop := by
  rcases x with ⟨A,r,P⟩
  exact ∀ h : P.length ≠ 0, (RelSeries.tail P h).length + 1 = P.length
/-- a finite series for a relation -/
abbrev JBSeriesMap : Type _ := Σ A : Type, Σ r : SetRel A A, RelSeries r
noncomputable abbrev JBSeriesMapProperty (x : JBSeriesMap) : Prop := by
  rcases x with ⟨A,r,P⟩
  exact ∀ (s : SetRel A A) (h : r ≤ s) (f : r.Hom s), (RelSeries.ofLE P h).length = P.length ∧ (RelSeries.map P f).length = P.length
/-- a finite series for a relation -/
abbrev JBSeriesBound : Type _ := Σ A : Type, Σ r : SetRel A A, RelSeries r
noncomputable abbrev JBSeriesBoundProperty (x : JBSeriesBound) : Prop := by
  rcases x with ⟨A,r,P⟩
  exact (∀ [r.FiniteDimensional], P.length ≤ (RelSeries.longestOf r).length) ∧ (∀ [r.InfiniteDimensional] (n : ℕ), (RelSeries.withLength r n).length = n)
/-- a finite series for a relation -/
abbrev JBSeriesDecode : Type _ := Σ A : Type, Σ r : SetRel A A, RelSeries r
noncomputable abbrev JBSeriesDecodeProperty (x : JBSeriesDecode) : Prop := by
  rcases x with ⟨A,r,P⟩
  exact RelSeries.fromListIsChain P.toList P.toList_ne_nil P.isChain_toList = P ∧ RelSeries.Equiv.symm (RelSeries.Equiv P) = P
/-- a finite series for a relation -/
abbrev JBSeriesInsert : Type _ := Σ A : Type, Σ r : SetRel A A, RelSeries r
noncomputable abbrev JBSeriesInsertProperty (x : JBSeriesInsert) : Prop := by
  rcases x with ⟨A,r,P⟩
  exact ∀ (i : Fin P.length) (x : A) (h : (P i.castSucc, x) ∈ r) (k : (x, P i.succ) ∈ r), (RelSeries.insertNth P i x h k).length = P.length + 1
/-- an initial segment between two relations -/
abbrev JBInitialSegmentTest : Type _ := Σ A : Type, Σ r : A → A → Prop, Σ B : Type, Σ s : B → B → Prop, InitialSeg r s
noncomputable abbrev JBInitialSegmentTestProperty (x : JBInitialSegmentTest) : Prop := by
  rcases x with ⟨A,r,B,s,f⟩
  exact ∀ (C : Type) (t : C → C → Prop) (g : InitialSeg s t) (x : A), InitialSeg.trans f g x = g (f x) ∧ InitialSeg.trans (InitialSeg.refl r) f x = f x
/-- an initial segment between two relations -/
abbrev JBInitialSegmentRestriction : Type _ := Σ A : Type, Σ r : A → A → Prop, Σ B : Type, Σ s : B → B → Prop, InitialSeg r s
noncomputable abbrev JBInitialSegmentRestrictionProperty (x : JBInitialSegmentRestriction) : Prop := by
  rcases x with ⟨A,r,B,s,f⟩
  exact ∀ (S : Set B) (h : ∀ x, f x ∈ S) (x : A), (InitialSeg.codRestrict S f h x).val = f x
/-- an isomorphism of two relations -/
abbrev JBInitialRelIso : Type _ := Σ A : Type, Σ r : A → A → Prop, Σ B : Type, Σ s : B → B → Prop, RelIso r s
noncomputable abbrev JBInitialRelIsoProperty (x : JBInitialRelIso) : Prop := by
  rcases x with ⟨A,r,B,s,f⟩
  exact ∀ x : A, RelIso.toInitialSeg f x = f x
/-- a principal segment between two relations -/
abbrev JBPrincipalRange : Type _ := Σ A : Type, Σ r : A → A → Prop, Σ B : Type, Σ s : B → B → Prop, PrincipalSeg r s
noncomputable abbrev JBPrincipalRangeProperty (x : JBPrincipalRange) : Prop := by
  rcases x with ⟨A,r,B,s,f⟩
  exact ∀ (x : A), PrincipalSeg.subrelIso f ⟨f x, f.lt_top x⟩ = x ∧ PrincipalSeg.ofElement s f.top ⟨f x, f.lt_top x⟩ = f x
/-- a principal segment between two relations -/
abbrev JBPrincipalCodomain : Type _ := Σ A : Type, Σ r : A → A → Prop, Σ B : Type, Σ s : B → B → Prop, PrincipalSeg r s
noncomputable abbrev JBPrincipalCodomainProperty (x : JBPrincipalCodomain) : Prop := by
  rcases x with ⟨A,r,B,s,f⟩
  exact ∀ (S : Set B) (h : ∀ x, f x ∈ S) (k : f.top ∈ S) (x : A), (PrincipalSeg.codRestrict S f h k x).val = f x
/-- a principal segment between two relations -/
abbrev JBPrincipalComposition : Type _ := Σ A : Type, Σ r : A → A → Prop, Σ B : Type, Σ s : B → B → Prop, PrincipalSeg r s
noncomputable abbrev JBPrincipalCompositionProperty (x : JBPrincipalComposition) : Prop := by
  rcases x with ⟨A,r,B,s,f⟩
  exact ∀ (C : Type) (t : C → C → Prop) [IsTrans C t] (g : PrincipalSeg s t) (u : InitialSeg s t) (x : A), PrincipalSeg.trans f g x = g (f x) ∧ PrincipalSeg.transInitial f u x = u (f x)
/-- a principal segment between two relations -/
abbrev JBPrincipalConjugation : Type _ := Σ A : Type, Σ r : A → A → Prop, Σ B : Type, Σ s : B → B → Prop, PrincipalSeg r s
noncomputable abbrev JBPrincipalConjugationProperty (x : JBPrincipalConjugation) : Prop := by
  rcases x with ⟨A,r,B,s,f⟩
  exact ∀ (u : RelIso r r) (v : RelIso s s) (x : A), PrincipalSeg.relIsoTrans u f x = f (u x) ∧ PrincipalSeg.transRelIso f v x = v (f x)
/-- an initial segment between two relations -/
abbrev JBInitialPrincipal : Type _ := Σ A : Type, Σ r : A → A → Prop, Σ B : Type, Σ s : B → B → Prop, InitialSeg r s
noncomputable abbrev JBInitialPrincipalProperty (x : JBInitialPrincipal) : Prop := by
  rcases x with ⟨A,r,B,s,f⟩
  exact ∀ [IsWellOrder B s] (C : Type) (t : C → C → Prop) [IsTrans C t] (g : PrincipalSeg s t) (x : A), InitialSeg.transPrincipal f g x = g (f x)
/-- an initial segment between two relations -/
abbrev JBOrderAntisymmetry : Type _ := Σ A : Type, Σ r : A → A → Prop, Σ B : Type, Σ s : B → B → Prop, InitialSeg r s
noncomputable abbrev JBOrderAntisymmetryProperty (x : JBOrderAntisymmetry) : Prop := by
  rcases x with ⟨A,r,B,s,f⟩
  exact ∀ [IsWellOrder B s] (g : InitialSeg s r) (x : A), g (InitialSeg.antisymm f g x) = x
/-- an initial segment between two relations -/
abbrev JBProperSegment : Type _ := Σ A : Type, Σ r : A → A → Prop, Σ B : Type, Σ s : B → B → Prop, InitialSeg r s
noncomputable abbrev JBProperSegmentProperty (x : JBProperSegment) : Prop := by
  rcases x with ⟨A,r,B,s,f⟩
  exact ∀ [IsWellOrder B s] (h : ¬ Function.Surjective f) (x : A), InitialSeg.toPrincipalSeg f h x = f x
/-- a pair of binary relations -/
abbrev JBOrderSumLeft : Type _ := Σ A : Type, Σ _r : A → A → Prop, Σ B : Type, B → B → Prop
noncomputable abbrev JBOrderSumLeftProperty (x : JBOrderSumLeft) : Prop := by
  rcases x with ⟨A,r,B,s⟩
  exact ∀ x : A, InitialSeg.leAdd r s x = Sum.inl x
/-- two elements of a partial order -/
abbrev JBClosedSegment : Type _ := Σ L : Type, Σ _l : PartialOrder L, L × L
noncomputable abbrev JBClosedSegmentProperty (x : JBClosedSegment) : Prop := by
  rcases x with ⟨L,l,i,j⟩
  exact ∀ (h : i ≤ j) (x : Set.Iic i), Set.initialSegIic j (Set.initialSegIicIicOfLE h x) = x.val
/-- two elements of a partial order -/
abbrev JBOpenSegment : Type _ := Σ L : Type, Σ _l : PartialOrder L, L × L
noncomputable abbrev JBOpenSegmentProperty (x : JBOpenSegment) : Prop := by
  rcases x with ⟨L,l,i,j⟩
  exact ∀ (h : i ≤ j) (x : Set.Iio i), (Set.principalSegIioIicOfLE h x).val = x.val
/-- a principal segment of a partial order into itself -/
abbrev JBOrderSegment : Type _ := Σ L : Type, Σ _l : PartialOrder L, PrincipalSeg (fun x y : L => x < y) (fun x y : L => x < y)
noncomputable abbrev JBOrderSegmentProperty (x : JBOrderSegment) : Prop := by
  rcases x with ⟨L,l,f⟩
  exact ∀ x : L, (PrincipalSeg.orderIsoIio f).symm (PrincipalSeg.orderIsoIio f x) = x
/-- an order automorphism of a partial order -/
abbrev JBOrderInitial : Type _ := Σ L : Type, Σ _l : PartialOrder L, OrderIso L L
noncomputable abbrev JBOrderInitialProperty (x : JBOrderInitial) : Prop := by
  rcases x with ⟨L,l,f⟩
  exact ∀ x : L, InitialSeg.toOrderEmbedding (OrderIso.toInitialSeg f) x = f x
/-- an initial segment between two relations -/
abbrev JBInitialAlternative : Type _ := Σ A : Type, Σ r : A → A → Prop, Σ B : Type, Σ s : B → B → Prop, InitialSeg r s
noncomputable abbrev JBInitialAlternativeProperty (x : JBInitialAlternative) : Prop := by
  rcases x with ⟨A,r,B,s,f⟩
  exact ∀ [IsWellOrder B s] (x : A), Sum.elim (fun g : PrincipalSeg r s => g x) (fun e : RelIso r s => e x) (InitialSeg.principalSumRelIso f) = f x
/-- a source relation and a pointed target relation -/
abbrev JBEmptyPrincipal : Type _ := Σ A : Type, Σ _r : A → A → Prop, Σ B : Type, Σ _s : B → B → Prop, B
noncomputable abbrev JBEmptyPrincipalProperty (x : JBEmptyPrincipal) : Prop := by
  rcases x with ⟨A,r,B,s,b⟩
  exact ∀ [IsEmpty A] (h : ∀ y, ¬s y b), (PrincipalSeg.ofIsEmpty r h).top = b ∧ (PrincipalSeg.ofIsEmpty r h).toRelEmbedding = (InitialSeg.ofIsEmpty r s).toRelEmbedding
/-- a family of types indexed by a preorder -/
abbrev JBDirectLift : Type _ := Σ I : Type, Σ _p : Preorder I, I → Type
noncomputable abbrev JBDirectLiftProperty (x : JBDirectLift) : Prop := by
  rcases x with ⟨I,p,F⟩
  exact ∀ [IsDirectedOrder I] (T : ∀ ⦃i j : I⦄, i ≤ j → Type) (f : ∀ i j : I, ∀ h : i ≤ j, T h) [∀ ⦃i j⦄ (h : i ≤ j), FunLike (T h) (F i) (F j)] [DirectedSystem F (f · · ·)] (C : Type) (u : ∀ i, F i → C) (h : ∀ i j e x, u i x = u j (f i j e x)) (i : I) (x : F i), DirectLimit.lift f u h ⟦⟨i,x⟩⟧ = u i x
/-- a family of types indexed by a preorder -/
abbrev JBDirectNullary : Type _ := Σ I : Type, Σ _p : Preorder I, I → Type
noncomputable abbrev JBDirectNullaryProperty (x : JBDirectNullary) : Prop := by
  rcases x with ⟨I,p,F⟩
  exact ∀ [IsDirectedOrder I] (T : ∀ ⦃i j : I⦄, i ≤ j → Type) (f : ∀ i j : I, ∀ h : i ≤ j, T h) [∀ ⦃i j⦄ (h : i ≤ j), FunLike (T h) (F i) (F j)] [DirectedSystem F (f · · ·)] [Nonempty I] (u : ∀ i, F i) (h : ∀ i j e, f i j e (u i) = u j) (i : I), DirectLimit.map₀ f u = ⟦⟨i,u i⟩⟧
/-- a family of types indexed by a preorder -/
abbrev JBDirectUnary : Type _ := Σ I : Type, Σ _p : Preorder I, I → Type
noncomputable abbrev JBDirectUnaryProperty (x : JBDirectUnary) : Prop := by
  rcases x with ⟨I,p,F⟩
  exact ∀ [IsDirectedOrder I] (T : ∀ ⦃i j : I⦄, i ≤ j → Type) (f : ∀ i j : I, ∀ h : i ≤ j, T h) [∀ ⦃i j⦄ (h : i ≤ j), FunLike (T h) (F i) (F j)] [DirectedSystem F (f · · ·)] (u : ∀ i, F i → F i) (h : ∀ i j e x, f i j e (u i x) = u j (f i j e x)) (i : I) (x : F i), DirectLimit.map f f u h ⟦⟨i,x⟩⟧ = ⟦⟨i,u i x⟩⟧
/-- a family of types indexed by a preorder -/
abbrev JBDirectBinary : Type _ := Σ I : Type, Σ _p : Preorder I, I → Type
noncomputable abbrev JBDirectBinaryProperty (x : JBDirectBinary) : Prop := by
  rcases x with ⟨I,p,F⟩
  exact ∀ [IsDirectedOrder I] (T : ∀ ⦃i j : I⦄, i ≤ j → Type) (f : ∀ i j : I, ∀ h : i ≤ j, T h) [∀ ⦃i j⦄ (h : i ≤ j), FunLike (T h) (F i) (F j)] [DirectedSystem F (f · · ·)] (u : ∀ i, F i → F i → F i) (h : ∀ i j e x y, f i j e (u i x y) = u j (f i j e x) (f i j e y)) (i : I) (x y : F i), DirectLimit.map₂ f f f u h ⟦⟨i,x⟩⟧ ⟦⟨i,y⟩⟧ = ⟦⟨i,u i x y⟩⟧
/-- a family of types on a linear order with a marked index -/
abbrev JBInverseSplit : Type _ := Σ I : Type, Σ _l : LinearOrder I, Σ _X : I → Type, I
noncomputable abbrev JBInverseSplitProperty (x : JBInverseSplit) : Prop := by
  rcases x with ⟨I,l,X,i⟩
  exact ∀ x : InverseSystem.piLT X i × X i, InverseSystem.piSplitLE.symm (InverseSystem.piSplitLE x) = x
/-- a family of types on a linear order with a marked index -/
abbrev JBInverseLimit : Type _ := Σ I : Type, Σ _l : LinearOrder I, Σ _X : I → Type, I
noncomputable abbrev JBInverseLimitProperty (x : JBInverseLimit) : Prop := by
  rcases x with ⟨I,l,X,i⟩
  exact ∀ (h : Order.IsSuccPrelimit i) (x : InverseSystem.piLT X i), (InverseSystem.piLTLim h).symm (InverseSystem.piLTLim h x) = x
/-- a family of types on a linear order with a marked index -/
abbrev JBInverseSuccessor : Type _ := Σ I : Type, Σ _l : LinearOrder I, Σ _X : I → Type, I
noncomputable abbrev JBInverseSuccessorProperty (x : JBInverseSuccessor) : Prop := by
  rcases x with ⟨I,l,X,i⟩
  exact ∀ [SuccOrder I] (F : I → Type) (e : ∀ j : Set.Iic i, F j ≃ InverseSystem.piLT X j) (b : F (Order.succ i) ≃ F i × X i) (h : ¬ IsMax i) (j : Set.Iic (Order.succ i)) (x : F j), (InverseSystem.piEquivSucc e b h j).symm (InverseSystem.piEquivSucc e b h j x) = x
/-- a family of types on a linear order with a marked index -/
abbrev JBInverseNatural : Type _ := Σ I : Type, Σ _l : LinearOrder I, Σ _X : I → Type, I
noncomputable abbrev JBInverseNaturalProperty (x : JBInverseNatural) : Prop := by
  rcases x with ⟨I,l,X,i⟩
  exact ∀ (F : I → Type) (f : ∀ ⦃j k : I⦄, j ≤ k → F k → F j) (e : ∀ j : Set.Iio i, F j ≃ InverseSystem.piLT X j) (h : InverseSystem.IsNatEquiv f e) (x : InverseSystem.limit f i), (InverseSystem.invLimEquiv h).symm (InverseSystem.invLimEquiv h x) = x
/-- a family of types on a linear order with a marked index -/
abbrev JBInversePrelimit : Type _ := Σ I : Type, Σ _l : LinearOrder I, Σ _X : I → Type, I
noncomputable abbrev JBInversePrelimitProperty (x : JBInversePrelimit) : Prop := by
  rcases x with ⟨I,l,X,i⟩
  exact ∀ (F : I → Type) (f : ∀ ⦃j k : I⦄, j ≤ k → F k → F j) (e : ∀ j : Set.Iio i, F j ≃ InverseSystem.piLT X j) (h : InverseSystem.IsNatEquiv f e) (b : F i ≃ InverseSystem.limit f i) (k : Order.IsSuccPrelimit i) (j : Set.Iic i) (x : F j), (InverseSystem.piEquivLim h b k j).symm (InverseSystem.piEquivLim h b k j x) = x
/-- a family of types on a linear order with a marked index -/
abbrev JBFamilyRestrictSplitting : Type _ := Σ I : Type, Σ _l : LinearOrder I, Σ _X : I → Type, I
noncomputable abbrev JBFamilyRestrictSplittingProperty (x : JBFamilyRestrictSplitting) : Prop := by
  rcases x with ⟨I,l,X,i⟩
  exact ∀ [SuccOrder I] [WellFoundedLT I] (F : I → Type) (f : ∀ ⦃j k : I⦄, j ≤ k → F k → F j) (b : ∀ ⦃j : I⦄, ¬IsMax j → F (Order.succ j) ≃ F j × X j) (g : InverseSystem.PEquivOn f b (Set.Iic i)) (j : Set.Iio i) (x : F j), ((InverseSystem.PEquivOn.restrict g (show Set.Iio i ⊆ Set.Iic i from Set.Iio_subset_Iic_self)).equiv j).symm (((InverseSystem.PEquivOn.restrict g (show Set.Iio i ⊆ Set.Iic i from Set.Iio_subset_Iic_self)).equiv j) x) = x
/-- a family of types on a linear order with a marked index -/
abbrev JBFamilyGlueSplitting : Type _ := Σ I : Type, Σ _l : LinearOrder I, Σ _X : I → Type, I
noncomputable abbrev JBFamilyGlueSplittingProperty (x : JBFamilyGlueSplitting) : Prop := by
  rcases x with ⟨I,l,X,i⟩
  exact ∀ [SuccOrder I] [WellFoundedLT I] (F : I → Type) (f : ∀ ⦃j k : I⦄, j ≤ k → F k → F j) (b : ∀ ⦃j : I⦄, ¬IsMax j → F (Order.succ j) ≃ F j × X j) (k : Order.IsSuccPrelimit i) (g : ∀ j : Set.Iio i, InverseSystem.PEquivOn f b (Set.Iic j)) (j : Set.Iio i) (x : F j), ((InverseSystem.pEquivOnGlue k g).equiv j).symm (((InverseSystem.pEquivOnGlue k g).equiv j) x) = x
/-- a family of types on a linear order with a marked index -/
abbrev JBFamilySuccSplitting : Type _ := Σ I : Type, Σ _l : LinearOrder I, Σ _X : I → Type, I
noncomputable abbrev JBFamilySuccSplittingProperty (x : JBFamilySuccSplitting) : Prop := by
  rcases x with ⟨I,l,X,i⟩
  exact ∀ [SuccOrder I] [WellFoundedLT I] (F : I → Type) (f : ∀ ⦃j k : I⦄, j ≤ k → F k → F j) (b : ∀ ⦃j : I⦄, ¬IsMax j → F (Order.succ j) ≃ F j × X j) [InverseSystem f] (k : ¬ IsMax i) (g : InverseSystem.PEquivOn f b (Set.Iic i)) (H : ∀ ⦃j⦄ (h : ¬IsMax j) x, (b h x).1 = f (Order.le_succ j) x) (j : Set.Iic (Order.succ i)) (x : F j), ((InverseSystem.pEquivOnSucc k g H).equiv j).symm (((InverseSystem.pEquivOnSucc k g H).equiv j) x) = x
/-- a family of types on a linear order with a marked index -/
abbrev JBFamilyLimSplitting : Type _ := Σ I : Type, Σ _l : LinearOrder I, Σ _X : I → Type, I
noncomputable abbrev JBFamilyLimSplittingProperty (x : JBFamilyLimSplitting) : Prop := by
  rcases x with ⟨I,l,X,i⟩
  exact ∀ [SuccOrder I] [WellFoundedLT I] (F : I → Type) (f : ∀ ⦃j k : I⦄, j ≤ k → F k → F j) (b : ∀ ⦃j : I⦄, ¬IsMax j → F (Order.succ j) ≃ F j × X j) [InverseSystem f] (k : Order.IsSuccPrelimit i) (g : ∀ j : Set.Iio i, InverseSystem.PEquivOn f b (Set.Iic j)) (v : F i ≃ InverseSystem.limit f i) (H : ∀ x l, (v x).1 l = f l.2.le x) (j : Set.Iic i) (x : F j), ((InverseSystem.pEquivOnLim k g v H).equiv j).symm (((InverseSystem.pEquivOnLim k g v H).equiv j) x) = x
/-- Short complex of modules. -/
noncomputable abbrev ModuleShortComplexData (R : Type) [Ring R] : Type 1 :=
  CategoryTheory.ShortComplex (ModuleCat.{0} R)
noncomputable abbrev FreePresentationComplex {R : Type} [Ring R] (M : JFModuleCatOf R) : ModuleShortComplexData R := ModuleCat.projectiveShortComplex M
noncomputable abbrev ModuleComplexFirst {R : Type} [Ring R] (S : ModuleShortComplexData R) : JFModuleCatOf R := S.X₁
noncomputable abbrev ModuleComplexMiddle {R : Type} [Ring R] (S : ModuleShortComplexData R) : JFModuleCatOf R := S.X₂
noncomputable abbrev ModuleComplexLast {R : Type} [Ring R] (S : ModuleShortComplexData R) : JFModuleCatOf R := S.X₃
noncomputable abbrev ModuleComplexExact {R : Type} [Ring R] (x : ModuleShortComplexData R) : Prop := x.ShortExact
noncomputable abbrev ModuleObjectFree {R : Type} [Ring R] (x : JFModuleCatOf R) : Prop := Module.Free R x
/-- Zero preserving group homomorphism. -/
noncomputable abbrev ZeroGroupHomData : Type 1 :=
  Σ X Y : GrpWithZero.{0}, MonoidWithZeroHom X Y
/-- Categorical arrow between groups extended by zero. -/
noncomputable abbrev ZeroGroupArrowData : Type 1 :=
  Σ X Y : GrpWithZero.{0}, Quiver.Hom X Y
noncomputable abbrev AsZeroGroupArrow (x : ZeroGroupHomData) : ZeroGroupArrowData := ⟨_,_,GrpWithZero.ofHom x.2.2⟩
noncomputable abbrev AsZeroGroupHom (x : ZeroGroupArrowData) : ZeroGroupHomData := ⟨x.1,x.2.1,x.2.2⟩
/-- A commutative square, read from left to right and top to bottom. -/
structure DifferentialRingSquare where
  A : CommRingCat.{0}
  B : CommRingCat.{0}
  C : CommRingCat.{0}
  D : CommRingCat.{0}
  top : Quiver.Hom A B
  bot : Quiver.Hom C D
  left : Quiver.Hom A C
  right : Quiver.Hom B D
  comm : CategoryTheory.CategoryStruct.comp left bot = CategoryTheory.CategoryStruct.comp top right
/-- Upper right element of a commutative ring square. -/
noncomputable abbrev SquareTopValue : Type 1 :=
  Σ S : DifferentialRingSquare, ↥S.B
/-- Lower right element of a commutative ring square. -/
noncomputable abbrev SquareBottomValue : Type 1 :=
  Σ S : DifferentialRingSquare, ↥S.D
/-- Differential along the top of a commutative ring square. -/
noncomputable abbrev SquareTopForm : Type 1 :=
  Σ S : DifferentialRingSquare, ↥(CommRingCat.KaehlerDifferential S.top)
/-- Differential along the bottom of a commutative ring square. -/
noncomputable abbrev SquareBottomForm : Type 1 :=
  Σ S : DifferentialRingSquare, ↥(CommRingCat.KaehlerDifferential S.bot)
noncomputable abbrev SquareRightImage (x : SquareTopValue) : SquareBottomValue := ⟨x.1,x.1.right x.2⟩
noncomputable abbrev SquareMapImage (x : SquareTopForm) : SquareBottomForm := ⟨x.1,CommRingCat.KaehlerDifferential.map x.1.comm x.2⟩
noncomputable abbrev SquareTopDeriv (x : SquareTopValue) : SquareTopForm := ⟨x.1,CommRingCat.KaehlerDifferential.d x.2⟩
noncomputable abbrev SquareBottomDeriv (x : SquareBottomValue) : SquareBottomForm := ⟨x.1,CommRingCat.KaehlerDifferential.d x.2⟩
/-- Automorphism of an algebra. -/
noncomputable abbrev BundledAlgebraAuto (R : Type) [CommRing R] : Type 1 :=
  Σ A : AlgCat.{0} R, A ≃ₐ[R] A
/-- Endomorphism of an algebra. -/
noncomputable abbrev BundledAlgebraEnd (R : Type) [CommRing R] : Type 1 :=
  Σ A : AlgCat.{0} R, A →ₐ[R] A
/-- Unit of an algebra endomorphism monoid. -/
noncomputable abbrev BundledAlgebraEndUnit (R : Type) [CommRing R] : Type 1 :=
  Σ A : AlgCat.{0} R, Units (A →ₐ[R] A)
/-- Linear endomorphism of an algebra. -/
noncomputable abbrev BundledAlgebraLinearEnd (R : Type) [CommRing R] : Type 1 :=
  Σ A : AlgCat.{0} R, Module.End R A
/-- Linear automorphism of an algebra. -/
noncomputable abbrev BundledAlgebraLinearAuto (R : Type) [CommRing R] : Type 1 :=
  Σ A : AlgCat.{0} R, A ≃ₗ[R] A
noncomputable abbrev AutoToEndomorphism {R : Type} [CommRing R] (x : BundledAlgebraAuto R) : BundledAlgebraEnd R := ⟨x.1,AlgEquiv.toAlgHomHom R x.1 x.2⟩
noncomputable abbrev EndomorphismToLinear {R : Type} [CommRing R] (x : BundledAlgebraEnd R) : BundledAlgebraLinearEnd R := ⟨x.1,AlgHom.toEnd x.2⟩
noncomputable abbrev AutoToLinear {R : Type} [CommRing R] (x : BundledAlgebraAuto R) : BundledAlgebraLinearEnd R := ⟨x.1,AlgEquiv.toLinearMapHom R x.1 x.2⟩
noncomputable abbrev AutoToLinearAuto {R : Type} [CommRing R] (x : BundledAlgebraAuto R) : BundledAlgebraLinearAuto R := ⟨x.1,x.2.toLinearEquiv⟩
noncomputable abbrev LinearAutoToEnd {R : Type} [CommRing R] (x : BundledAlgebraLinearAuto R) : BundledAlgebraLinearEnd R := ⟨x.1,LinearEquiv.automorphismGroup.toLinearMapMonoidHom x.2⟩
noncomputable abbrev AutoToUnit {R : Type} [CommRing R] (x : BundledAlgebraAuto R) : BundledAlgebraEndUnit R := ⟨x.1,(AlgEquiv.algHomUnitsEquiv R x.1).symm x.2⟩
noncomputable abbrev UnitToAuto {R : Type} [CommRing R] (x : BundledAlgebraEndUnit R) : BundledAlgebraAuto R := ⟨x.1,AlgEquiv.algHomUnitsEquiv R x.1 x.2⟩
noncomputable abbrev AlgebraEndomorphismBijective {R : Type} [CommRing R] (x : BundledAlgebraEnd R) : Prop := Function.Bijective x.2
/-- Algebra homomorphism over a quotient. -/
noncomputable abbrev QuotientAlgebraMap (R : Type) [CommRing R] : Type 1 :=
  Σ I : Ideal R, Σ A B : AlgCat.{0} (R ⧸ I), A →ₐ[R ⧸ I] B
/-- Restricted algebra homomorphism. -/
noncomputable abbrev RestrictedQuotientAlgebraMap (R : Type) [CommRing R] : Type 1 :=
  Σ I : Ideal R, Σ A B : AlgCat.{0} (R ⧸ I), letI : Algebra R A := Algebra.compHom _ (algebraMap R (R ⧸ I)); letI : Algebra R B := Algebra.compHom _ (algebraMap R (R ⧸ I)); A →ₐ[R] B
noncomputable abbrev RestrictQuotientAlgebraMap {R : Type} [CommRing R] (x : QuotientAlgebraMap R) : RestrictedQuotientAlgebraMap R := let ⟨I,A,B,f⟩ := x; letI : Algebra R A := Algebra.compHom _ (algebraMap R (R ⧸ I)); letI : Algebra R B := Algebra.compHom _ (algebraMap R (R ⧸ I)); letI : IsScalarTower R (R ⧸ I) A := IsScalarTower.of_algebraMap_eq' rfl; letI : IsScalarTower R (R ⧸ I) B := IsScalarTower.of_algebraMap_eq' rfl; ⟨I,A,B,f.restrictScalars R⟩
noncomputable abbrev ExtendQuotientAlgebraMap {R : Type} [CommRing R] (x : RestrictedQuotientAlgebraMap R) : QuotientAlgebraMap R := let ⟨I,A,B,f⟩ := x; letI : Algebra R A := Algebra.compHom _ (algebraMap R (R ⧸ I)); letI : Algebra R B := Algebra.compHom _ (algebraMap R (R ⧸ I)); letI : IsScalarTower R (R ⧸ I) A := IsScalarTower.of_algebraMap_eq' rfl; letI : IsScalarTower R (R ⧸ I) B := IsScalarTower.of_algebraMap_eq' rfl; ⟨I,A,B,AlgHom.extendScalarsOfSurjective (R := R) (S := R ⧸ I) (Ideal.Quotient.mk_surjective (I := I)) f⟩
/-- Algebra isomorphism over a quotient. -/
noncomputable abbrev QuotientAlgebraEquiv (R : Type) [CommRing R] : Type 1 :=
  Σ I : Ideal R, Σ A B : AlgCat.{0} (R ⧸ I), A ≃ₐ[R ⧸ I] B
/-- Restricted algebra isomorphism. -/
noncomputable abbrev RestrictedQuotientAlgebraEquiv (R : Type) [CommRing R] : Type 1 :=
  Σ I : Ideal R, Σ A B : AlgCat.{0} (R ⧸ I), letI : Algebra R A := Algebra.compHom _ (algebraMap R (R ⧸ I)); letI : Algebra R B := Algebra.compHom _ (algebraMap R (R ⧸ I)); A ≃ₐ[R] B
noncomputable abbrev RestrictQuotientAlgebraEquiv {R : Type} [CommRing R] (x : QuotientAlgebraEquiv R) : RestrictedQuotientAlgebraEquiv R := let ⟨I,A,B,f⟩ := x; letI : Algebra R A := Algebra.compHom _ (algebraMap R (R ⧸ I)); letI : Algebra R B := Algebra.compHom _ (algebraMap R (R ⧸ I)); letI : IsScalarTower R (R ⧸ I) A := IsScalarTower.of_algebraMap_eq' rfl; letI : IsScalarTower R (R ⧸ I) B := IsScalarTower.of_algebraMap_eq' rfl; ⟨I,A,B,f.restrictScalars R⟩
noncomputable abbrev ExtendQuotientAlgebraEquiv {R : Type} [CommRing R] (x : RestrictedQuotientAlgebraEquiv R) : QuotientAlgebraEquiv R := let ⟨I,A,B,f⟩ := x; letI : Algebra R A := Algebra.compHom _ (algebraMap R (R ⧸ I)); letI : Algebra R B := Algebra.compHom _ (algebraMap R (R ⧸ I)); letI : IsScalarTower R (R ⧸ I) A := IsScalarTower.of_algebraMap_eq' rfl; letI : IsScalarTower R (R ⧸ I) B := IsScalarTower.of_algebraMap_eq' rfl; ⟨I,A,B,AlgEquiv.extendScalarsOfSurjective (R := R) (S := R ⧸ I) (Ideal.Quotient.mk_surjective (I := I)) f⟩
/-- Algebra endomorphism over a quotient. -/
noncomputable abbrev QuotientAlgebraEnd (R : Type) [CommRing R] : Type 1 :=
  Σ I : Ideal R, Σ A : AlgCat.{0} (R ⧸ I), A →ₐ[R ⧸ I] A
/-- Restricted algebra endomorphism. -/
noncomputable abbrev RestrictedQuotientAlgebraEnd (R : Type) [CommRing R] : Type 1 :=
  Σ I : Ideal R, Σ A : AlgCat.{0} (R ⧸ I), letI : Algebra R A := Algebra.compHom _ (algebraMap R (R ⧸ I)); A →ₐ[R] A
noncomputable abbrev RestrictQuotientAlgebraEnd {R : Type} [CommRing R] (x : QuotientAlgebraEnd R) : RestrictedQuotientAlgebraEnd R := let ⟨I,A,f⟩ := x; letI : Algebra R A := Algebra.compHom _ (algebraMap R (R ⧸ I)); letI : IsScalarTower R (R ⧸ I) A := IsScalarTower.of_algebraMap_eq' rfl; ⟨I,A,f.restrictScalars R⟩
noncomputable abbrev ExtendQuotientAlgebraEnd {R : Type} [CommRing R] (x : RestrictedQuotientAlgebraEnd R) : QuotientAlgebraEnd R := let ⟨I,A,f⟩ := x; letI : Algebra R A := Algebra.compHom _ (algebraMap R (R ⧸ I)); letI : IsScalarTower R (R ⧸ I) A := IsScalarTower.of_algebraMap_eq' rfl; ⟨I,A,AlgHom.extendScalarsHomOfSurjective (R := R) (S := R ⧸ I) (Ideal.Quotient.mk_surjective (I := I)) f⟩
/-- Algebra automorphism over a quotient. -/
noncomputable abbrev QuotientAlgebraAuto (R : Type) [CommRing R] : Type 1 :=
  Σ I : Ideal R, Σ A : AlgCat.{0} (R ⧸ I), A ≃ₐ[R ⧸ I] A
/-- Restricted algebra automorphism. -/
noncomputable abbrev RestrictedQuotientAlgebraAuto (R : Type) [CommRing R] : Type 1 :=
  Σ I : Ideal R, Σ A : AlgCat.{0} (R ⧸ I), letI : Algebra R A := Algebra.compHom _ (algebraMap R (R ⧸ I)); A ≃ₐ[R] A
noncomputable abbrev RestrictQuotientAlgebraAuto {R : Type} [CommRing R] (x : QuotientAlgebraAuto R) : RestrictedQuotientAlgebraAuto R := let ⟨I,A,f⟩ := x; letI : Algebra R A := Algebra.compHom _ (algebraMap R (R ⧸ I)); letI : IsScalarTower R (R ⧸ I) A := IsScalarTower.of_algebraMap_eq' rfl; ⟨I,A,f.restrictScalars R⟩
noncomputable abbrev ExtendQuotientAlgebraAuto {R : Type} [CommRing R] (x : RestrictedQuotientAlgebraAuto R) : QuotientAlgebraAuto R := let ⟨I,A,f⟩ := x; letI : Algebra R A := Algebra.compHom _ (algebraMap R (R ⧸ I)); letI : IsScalarTower R (R ⧸ I) A := IsScalarTower.of_algebraMap_eq' rfl; ⟨I,A,AlgEquiv.extendScalarsHomOfSurjective (R := R) (S := R ⧸ I) (Ideal.Quotient.mk_surjective (I := I)) f⟩
/-- Linear map over a quotient. -/
noncomputable abbrev QuotientLinearMap (R : Type) [CommRing R] : Type 1 :=
  Σ I : Ideal R, Σ A B : ModuleCat.{0} (R ⧸ I), A →ₗ[R ⧸ I] B
/-- Restricted linear map. -/
noncomputable abbrev RestrictedQuotientLinearMap (R : Type) [CommRing R] : Type 1 :=
  Σ I : Ideal R, Σ A B : ModuleCat.{0} (R ⧸ I), letI : Module R A := Module.compHom _ (algebraMap R (R ⧸ I)); letI : Module R B := Module.compHom _ (algebraMap R (R ⧸ I)); A →ₗ[R] B
noncomputable abbrev RestrictQuotientLinearMap {R : Type} [CommRing R] (x : QuotientLinearMap R) : RestrictedQuotientLinearMap R := let ⟨I,A,B,f⟩ := x; letI : Module R A := Module.compHom _ (algebraMap R (R ⧸ I)); letI : Module R B := Module.compHom _ (algebraMap R (R ⧸ I)); letI : IsScalarTower R (R ⧸ I) A := IsScalarTower.of_compHom R _ _; letI : IsScalarTower R (R ⧸ I) B := IsScalarTower.of_compHom R _ _; ⟨I,A,B,f.restrictScalars R⟩
noncomputable abbrev ExtendQuotientLinearMap {R : Type} [CommRing R] (x : RestrictedQuotientLinearMap R) : QuotientLinearMap R := let ⟨I,A,B,f⟩ := x; letI : Module R A := Module.compHom _ (algebraMap R (R ⧸ I)); letI : Module R B := Module.compHom _ (algebraMap R (R ⧸ I)); letI : IsScalarTower R (R ⧸ I) A := IsScalarTower.of_compHom R _ _; letI : IsScalarTower R (R ⧸ I) B := IsScalarTower.of_compHom R _ _; ⟨I,A,B,LinearMap.extendScalarsOfSurjectiveEquiv (R := R) (S := R ⧸ I) (Ideal.Quotient.mk_surjective (I := I)) f⟩
/-- Linear equivalence over a quotient. -/
noncomputable abbrev QuotientLinearEquiv (R : Type) [CommRing R] : Type 1 :=
  Σ I : Ideal R, Σ A B : ModuleCat.{0} (R ⧸ I), A ≃ₗ[R ⧸ I] B
/-- Restricted linear equivalence. -/
noncomputable abbrev RestrictedQuotientLinearEquiv (R : Type) [CommRing R] : Type 1 :=
  Σ I : Ideal R, Σ A B : ModuleCat.{0} (R ⧸ I), letI : Module R A := Module.compHom _ (algebraMap R (R ⧸ I)); letI : Module R B := Module.compHom _ (algebraMap R (R ⧸ I)); A ≃ₗ[R] B
noncomputable abbrev RestrictQuotientLinearEquiv {R : Type} [CommRing R] (x : QuotientLinearEquiv R) : RestrictedQuotientLinearEquiv R := let ⟨I,A,B,f⟩ := x; letI : Module R A := Module.compHom _ (algebraMap R (R ⧸ I)); letI : Module R B := Module.compHom _ (algebraMap R (R ⧸ I)); letI : IsScalarTower R (R ⧸ I) A := IsScalarTower.of_compHom R _ _; letI : IsScalarTower R (R ⧸ I) B := IsScalarTower.of_compHom R _ _; ⟨I,A,B,f.restrictScalars R⟩
noncomputable abbrev ExtendQuotientLinearEquiv {R : Type} [CommRing R] (x : RestrictedQuotientLinearEquiv R) : QuotientLinearEquiv R := let ⟨I,A,B,f⟩ := x; letI : Module R A := Module.compHom _ (algebraMap R (R ⧸ I)); letI : Module R B := Module.compHom _ (algebraMap R (R ⧸ I)); letI : IsScalarTower R (R ⧸ I) A := IsScalarTower.of_compHom R _ _; letI : IsScalarTower R (R ⧸ I) B := IsScalarTower.of_compHom R _ _; ⟨I,A,B,LinearEquiv.extendScalarsOfSurjective (R := R) (S := R ⧸ I) (Ideal.Quotient.mk_surjective (I := I)) f⟩
section
attribute [local instance] TensorProduct.Algebra.module
/-- Natural tensor subbimodule of the regular bimodule. -/
noncomputable abbrev RegularNatSubbimodule (R : Type) [Ring R] : Type :=
  Submodule (TensorProduct ℕ R (MulOpposite R)) R
/-- Integer tensor subbimodule of the regular bimodule. -/
noncomputable abbrev RegularIntSubbimodule (R : Type) [Ring R] : Type :=
  Submodule (TensorProduct ℤ R (MulOpposite R)) R
noncomputable abbrev RegularSubbimoduleAsInt {R : Type} [Ring R] (x : RegularNatSubbimodule R) : RegularIntSubbimodule R := Subbimodule.toSubbimoduleInt R (MulOpposite R) R x
noncomputable abbrev RegularSubbimoduleAsNat {R : Type} [Ring R] (x : RegularIntSubbimodule R) : RegularNatSubbimodule R := Subbimodule.toSubbimoduleNat R (MulOpposite R) R x
noncomputable abbrev RegularReconstructed {R : Type} [Ring R] (x : RegularIntSubbimodule R) : RegularIntSubbimodule R := Subbimodule.mk x.toAddSubmonoid (Subbimodule.smul_mem x) (Subbimodule.smul_mem' x)
noncomputable abbrev RegularLeftIdealCarrier {R : Type} [Ring R] (x : RegularIntSubbimodule R) : Set R := (Subbimodule.toSubmodule x : Set R)
noncomputable abbrev RegularRightIdealCarrier {R : Type} [Ring R] (x : RegularIntSubbimodule R) : Set R := (Subbimodule.toSubmodule' x : Set R)
noncomputable abbrev RegularSubbimoduleTrivial {R : Type} [Ring R] (x : RegularIntSubbimodule R) : Prop := x = ⊥
end
/-- Splitting tower datum. -/
noncomputable abbrev TowerSplittingData (F L : Type) [Field F] [Field L] [Algebra F L] : Type 1 :=
  Σ K : Type, Σ f : Field K, letI := f; Σ a : Algebra F K, letI := a; Σ A : Type, Σ g : Field A, letI := g; {_b : Algebra L A // Algebra.IsAlgebraic F K ∧ ∀ x : K, ((minpoly F x).map (algebraMap F L)).Splits}
/-- Upper embedding. -/
noncomputable abbrev TowerEmbedding (F L : Type) [Field F] [Field L] [Algebra F L] : Type 1 :=
  Σ d : TowerSplittingData F L, letI := d.2.1; letI := d.2.2.1; letI := d.2.2.2.2.1; letI := d.2.2.2.2.2.val; letI : Algebra F d.2.2.2.1 := Algebra.compHom _ (algebraMap F L); d.1 →ₐ[F] d.2.2.2.1
noncomputable abbrev TowerEmbeddingBaseOf {L F : Type} [Field F] [Field L] [Algebra F L] (d : TowerSplittingData F L) (x : TowerEmbedding F L) : Prop := x.1 = d
/-- Lower embedding. -/
noncomputable abbrev TowerLowerEmbedding (F L : Type) [Field F] [Field L] [Algebra F L] : Type 1 :=
  Σ d : TowerSplittingData F L, letI := d.2.1; letI := d.2.2.1; letI := d.2.2.2.2.1; letI := d.2.2.2.2.2.val; letI : Algebra F d.2.2.2.1 := Algebra.compHom _ (algebraMap F L); d.1 →ₐ[F] L
noncomputable abbrev TowerLowerEmbeddingBaseOf {L F : Type} [Field F] [Field L] [Algebra F L] (d : TowerSplittingData F L) (x : TowerLowerEmbedding F L) : Prop := x.1 = d
noncomputable abbrev LowerEmbeddingFactor {L F : Type} [Field F] [Field L] [Algebra F L] (x : TowerEmbedding F L) : TowerLowerEmbedding F L := let d := x.1; letI := d.2.1; letI := d.2.2.1; letI := d.2.2.2.2.1; letI := d.2.2.2.2.2.val; letI : Algebra F d.2.2.2.1 := Algebra.compHom _ (algebraMap F L); letI := d.2.2.2.2.2.property.1; letI : IsScalarTower F L d.2.2.2.1 := IsScalarTower.of_algebraMap_eq' rfl; ⟨d,(Algebra.IsAlgebraic.algHomEquivAlgHomOfSplits (F := F) (K := d.1) d.2.2.2.1 L d.2.2.2.2.2.property.2).symm x.2⟩
noncomputable abbrev TowerEmbeddingComposite {L F : Type} [Field F] [Field L] [Algebra F L] (x : TowerLowerEmbedding F L) : TowerEmbedding F L := let d := x.1; letI := d.2.1; letI := d.2.2.1; letI := d.2.2.2.2.1; letI := d.2.2.2.2.2.val; letI : Algebra F d.2.2.2.1 := Algebra.compHom _ (algebraMap F L); letI := d.2.2.2.2.2.property.1; letI : IsScalarTower F L d.2.2.2.1 := IsScalarTower.of_algebraMap_eq' rfl; ⟨d,(Algebra.IsAlgebraic.algHomEquivAlgHomOfSplits (F := F) (K := d.1) d.2.2.2.1 L d.2.2.2.2.2.property.2) x.2⟩
noncomputable abbrev UpperEmbeddingSurjective {L F : Type} [Field F] [Field L] [Algebra F L] (x : TowerEmbedding F L) : Prop := let d := x.1; letI := d.2.1; letI := d.2.2.1; letI := d.2.2.2.2.1; letI := d.2.2.2.2.2.val; letI : Algebra F d.2.2.2.1 := Algebra.compHom _ (algebraMap F L); Function.Surjective x.2
/-- Embedding comparison datum. -/
noncomputable abbrev SplittingEmbeddingComparison (F L : Type) [Field F] [Field L] [Algebra F L] : Type 1 :=
  Σ K : Type, Σ f : Field K, letI := f; Σ a : Algebra F K, letI := a; Σ A : Type, Σ g : Field A, letI := g; {_b : Algebra F A // Algebra.IsAlgebraic F K ∧ ∀ x : K, ((minpoly F x).map (algebraMap F L)).Splits}
/-- Embedding comparison map. -/
noncomputable abbrev ComparisonInjection (F L : Type) [Field F] [Field L] [Algebra F L] : Type 1 :=
  Σ d : SplittingEmbeddingComparison F L, letI := d.2.1; letI := d.2.2.1; letI := d.2.2.2.2.1; letI := d.2.2.2.2.2.val; (d.1 →ₐ[F] d.2.2.2.1) → (d.1 →ₐ[F] L)
noncomputable abbrev ComparisonInjectionBaseOf {L F : Type} [Field F] [Field L] [Algebra F L] (d : SplittingEmbeddingComparison F L) (x : ComparisonInjection F L) : Prop := x.1 = d
noncomputable abbrev EmbeddingSetInjection {L F : Type} [Field F] [Field L] [Algebra F L] (d : SplittingEmbeddingComparison F L) : ComparisonInjection F L := letI := d.2.1; letI := d.2.2.1; letI := d.2.2.2.2.1; letI := d.2.2.2.2.2.val; letI := d.2.2.2.2.2.property.1; ⟨d,(Algebra.IsAlgebraic.algHomEmbeddingOfSplits (F := F) (K := d.1) (L := L) d.2.2.2.2.2.property.2 d.2.2.2.1)⟩
noncomputable abbrev EmbeddingComparisonInjective {L F : Type} [Field F] [Field L] [Algebra F L] (x : ComparisonInjection F L) : Prop := let d := x.1; letI := d.2.1; letI := d.2.2.1; letI := d.2.2.2.2.1; letI := d.2.2.2.2.2.val; Function.Injective x.2
noncomputable abbrev EmbeddingComparisonSurjective {L F : Type} [Field F] [Field L] [Algebra F L] (x : ComparisonInjection F L) : Prop := let d := x.1; letI := d.2.1; letI := d.2.2.1; letI := d.2.2.2.2.1; letI := d.2.2.2.2.2.val; Function.Surjective x.2
noncomputable abbrev EmbeddingComparisonBijective {L F : Type} [Field F] [Field L] [Algebra F L] (x : ComparisonInjection F L) : Prop := let d := x.1; letI := d.2.1; letI := d.2.2.1; letI := d.2.2.2.2.1; letI := d.2.2.2.2.2.val; Function.Bijective x.2
/-- Compatible algebraic closures of a ring and a domain over it. -/
structure DomainClosureComparisonData (R : Type) [CommRing R] where
  S : Type
  [ringS : CommRing S]
  [domS : IsDomain S]
  [baseS : Algebra R S]
  [freeS : Module.IsTorsionFree R S]
  L : Type
  [fieldL : Field L]
  [baseL : Algebra R L]
  [overL : Algebra S L]
  [tower : IsScalarTower R S L]
  [freeL : Module.IsTorsionFree S L]
  [closureL : IsAlgClosure S L]
  [algL : Algebra.IsAlgebraic R L]
  M : Type
  [fieldM : Field M]
  [baseM : Algebra R M]
  [freeM : Module.IsTorsionFree R M]
  [closureM : IsAlgClosure R M]
/-- Pair of algebraic closures along a domain extension. -/
noncomputable abbrev DomainClosureDatum (R : Type) [CommRing R] : Type 1 :=
  DomainClosureComparisonData R
/-- Element of the extension closure. -/
noncomputable abbrev DomainClosurePoint (R : Type) [CommRing R] : Type 1 :=
  Σ d : DomainClosureDatum R, d.L
noncomputable abbrev DomainClosurePointBaseOf {R : Type} [CommRing R] (d : DomainClosureDatum R) (x : DomainClosurePoint R) : Prop := x.1 = d
/-- Element of the base closure. -/
noncomputable abbrev BaseClosurePoint (R : Type) [CommRing R] : Type 1 :=
  Σ d : DomainClosureDatum R, d.M
noncomputable abbrev BaseClosurePointBaseOf {R : Type} [CommRing R] (d : DomainClosureDatum R) (x : BaseClosurePoint R) : Prop := x.1 = d
noncomputable abbrev DomainClosureImage {R : Type} [CommRing R] [IsDomain R] (x : DomainClosurePoint R) : BaseClosurePoint R := let d := x.1; letI := d.ringS; letI := d.domS; letI := d.baseS; letI := d.freeS; letI := d.fieldL; letI := d.baseL; letI := d.overL; letI := d.tower; letI := d.freeL; letI := d.closureL; letI := d.algL; letI := d.fieldM; letI := d.baseM; letI := d.freeM; letI := d.closureM; ⟨d,(IsAlgClosure.equivOfAlgebraic' R d.S d.L d.M) x.2⟩
noncomputable abbrev DomainClosurePreimage {R : Type} [CommRing R] [IsDomain R] (x : BaseClosurePoint R) : DomainClosurePoint R := let d := x.1; letI := d.ringS; letI := d.domS; letI := d.baseS; letI := d.freeS; letI := d.fieldL; letI := d.baseL; letI := d.overL; letI := d.tower; letI := d.freeL; letI := d.closureL; letI := d.algL; letI := d.fieldM; letI := d.baseM; letI := d.freeM; letI := d.closureM; ⟨d,(IsAlgClosure.equivOfAlgebraic' R d.S d.L d.M).symm x.2⟩
noncomputable abbrev DomainClosureZero {R : Type} [CommRing R] (x : DomainClosurePoint R) : Prop := letI := x.1.fieldL; x.2 = 0
noncomputable abbrev LeftTranslationByUnit {M : Type} [Monoid M] (x : MultiplicativeUnitChoice M) : ChosenPermutationData M := Units.mulLeft x
noncomputable abbrev RightTranslationByUnit {M : Type} [Monoid M] (x : MultiplicativeUnitChoice M) : ChosenPermutationData M := Units.mulRight x
noncomputable abbrev InverseUnitChoice {M : Type} [Monoid M] (x : MultiplicativeUnitChoice M) : MultiplicativeUnitChoice M := x⁻¹
/-- Homomorphism from a group. -/
noncomputable abbrev HomFromGroup (M : Type) [CommMonoid M] : Type 1 :=
  Σ G : GrpCat.{0}, G →* M
/-- Unit valued homomorphism from a group. -/
noncomputable abbrev UnitHomFromGroup (M : Type) [CommMonoid M] : Type 1 :=
  Σ G : GrpCat.{0}, G →* Units M
noncomputable abbrev LiftFromGroupHom {M : Type} [CommMonoid M] (x : HomFromGroup M) : UnitHomFromGroup M := ⟨x.1,MonoidHom.toHomUnitsMulEquiv x.2⟩
noncomputable abbrev FromGroupHomForget {M : Type} [CommMonoid M] (x : UnitHomFromGroup M) : HomFromGroup M := ⟨x.1,(Units.coeHom _).comp x.2⟩
noncomputable abbrev HomFromGroupInjective {M : Type} [CommMonoid M] (x : HomFromGroup M) : Prop := Function.Injective x.2
noncomputable abbrev AdditiveLeftTranslationByUnit {M : Type} [AddMonoid M] (x : AddUnitsCarrier M) : ChosenPermutationData M := AddUnits.addLeft x
noncomputable abbrev AdditiveRightTranslationByUnit {M : Type} [AddMonoid M] (x : AddUnitsCarrier M) : ChosenPermutationData M := AddUnits.addRight x
noncomputable abbrev AdditiveInverseUnitChoice {M : Type} [AddMonoid M] (x : AddUnitsCarrier M) : AddUnitsCarrier M := -x
/-- Additive homomorphism from a group. -/
noncomputable abbrev AdditiveHomFromGroup (M : Type) [AddMonoid M] : Type 1 :=
  Σ G : AddGrpCat.{0}, G →+ M
/-- Additive unit valued homomorphism from a group. -/
noncomputable abbrev AdditiveUnitHomFromGroup (M : Type) [AddMonoid M] : Type 1 :=
  Σ G : AddGrpCat.{0}, G →+ AddUnits M
noncomputable abbrev AdditiveLiftFromGroupHom {M : Type} [AddMonoid M] (x : AdditiveHomFromGroup M) : AdditiveUnitHomFromGroup M := ⟨x.1,AddMonoidHom.toHomAddUnits x.2⟩
noncomputable abbrev AdditiveFromGroupHomForget {M : Type} [AddMonoid M] (x : AdditiveUnitHomFromGroup M) : AdditiveHomFromGroup M := ⟨x.1,(AddUnits.coeHom _).comp x.2⟩
noncomputable abbrev AdditiveHomFromGroupInjective {M : Type} [AddMonoid M] (x : AdditiveHomFromGroup M) : Prop := Function.Injective x.2
noncomputable abbrev ChosenInversePermutation {M : Type} (x : ChosenPermutationData M) : ChosenPermutationData M := x.symm
/-- Linear equivalence between modules. -/
noncomputable abbrev ArbitraryModuleEquiv (R : Type) [CommRing R] : Type 1 :=
  Σ X Y : ModuleCat.{0} R, X ≃ₗ[R] Y
/-- Submodule of the source. -/
noncomputable abbrev EquivSourceSubmodule (R : Type) [CommRing R] : Type 1 :=
  Σ d : ArbitraryModuleEquiv R, Submodule R d.1
noncomputable abbrev EquivSourceSubmoduleBaseOf {R : Type} [CommRing R] (d : ArbitraryModuleEquiv R) (x : EquivSourceSubmodule R) : Prop := x.1 = d
/-- Submodule of the target. -/
noncomputable abbrev EquivTargetSubmodule (R : Type) [CommRing R] : Type 1 :=
  Σ d : ArbitraryModuleEquiv R, Submodule R d.2.1
noncomputable abbrev EquivTargetSubmoduleBaseOf {R : Type} [CommRing R] (d : ArbitraryModuleEquiv R) (x : EquivTargetSubmodule R) : Prop := x.1 = d
noncomputable abbrev ForwardSubmodule {R : Type} [CommRing R] (x : EquivSourceSubmodule R) : EquivTargetSubmodule R := let d := x.1; ⟨d,(Submodule.orderIsoMapComapOfBijective d.2.2.toLinearMap d.2.2.bijective) x.2⟩
noncomputable abbrev BackwardSubmodule {R : Type} [CommRing R] (x : EquivTargetSubmodule R) : EquivSourceSubmodule R := let d := x.1; ⟨d,(Submodule.orderIsoMapComapOfBijective d.2.2.toLinearMap d.2.2.bijective).symm x.2⟩
noncomputable abbrev RestrictedImageEquiv {R : Type} [CommRing R] (x : EquivSourceSubmodule R) : ArbitraryModuleEquiv R := let d := x.1; ⟨ModuleCat.of R x.2, ModuleCat.of R (x.2.map d.2.2.toLinearMap), d.2.2.ofSubmodules x.2 _ rfl⟩
noncomputable abbrev ArbitraryEquivBijective {R : Type} [CommRing R] (x : ArbitraryModuleEquiv R) : Prop := Function.Bijective x.2.2
/-- Submodule in the image of a linear injection. -/
noncomputable abbrev SubmoduleInsideImage (R : Type) [CommRing R] : Type 1 :=
  Σ f : ModulePairMap R, {p : Submodule R f.2.1 // Function.Injective f.2.2 ∧ p ≤ LinearMap.range f.2.2}
noncomputable abbrev RestrictedPreimageEquiv {R : Type} [CommRing R] (x : SubmoduleInsideImage R) : ArbitraryModuleEquiv R := let d := x.1; ⟨ModuleCat.of R (x.2.val.comap d.2.2), ModuleCat.of R x.2.val, Submodule.comap_equiv_self_of_inj_of_le x.2.property.1 x.2.property.2⟩
/-- Linear map between modules carrying distinguished submodules. -/
noncomputable abbrev SubmoduleMapData (R : Type) [CommRing R] : Type 1 :=
  Σ f : ModulePairMap R, Submodule R f.1 × Submodule R f.2.1
noncomputable abbrev TwiceCompatibleMap {R : Type} [CommRing R] (x : SubmoduleMapData R) : SubmoduleMapData R := ⟨⟨x.1.1,x.1.2.1,x.1.2.2+x.1.2.2⟩,x.2⟩
noncomputable abbrev ConditionCompatibleMap {R : Type} [CommRing R] (x : SubmoduleMapData R) : Prop := x.1.2.2 ∈ (Submodule.compatibleMaps x.2.1 x.2.2)
noncomputable abbrev TwiceModulePairMap {R : Type} [CommRing R] (x : ModulePairMap R) : ModulePairMap R := ⟨x.1,x.2.1,x.2.2+x.2.2⟩
noncomputable abbrev ConditionModulePairMap {R : Type} [CommRing R] (x : ModulePairMap R) : Prop := x.2.2 ∈ (LinearMap.finiteRange R x.1 x.2.1)
/-- Linear map from the base ring to a module. -/
noncomputable abbrev LinearMapFromRing (R : Type) [CommRing R] : Type 1 :=
  Σ M : ModuleCat.{0} R, R →ₗ[R] M
/-- Element of a module. -/
noncomputable abbrev ModuleVectorData (R : Type) [CommRing R] : Type 1 :=
  Σ M : ModuleCat.{0} R, ↥M
noncomputable abbrev LinearMapValueAtOne {R : Type} [CommRing R] (x : LinearMapFromRing R) : ModuleVectorData R := ⟨x.1,(LinearMap.ringLmapEquivSelf R R x.1) x.2⟩
noncomputable abbrev VectorAsScalarMap {R : Type} [CommRing R] (x : ModuleVectorData R) : LinearMapFromRing R := ⟨x.1,(LinearMap.ringLmapEquivSelf R R x.1).symm x.2⟩
/-- A short exact sequence of modules. -/
structure LinearShortExactData (R : Type) [Ring R] where
  X : ModuleCat.{0} R
  Y : ModuleCat.{0} R
  Z : ModuleCat.{0} R
  f : X →ₗ[R] Y
  g : Y →ₗ[R] Z
  inj : Function.Injective f
  ex : Function.Exact f g
  sur : Function.Surjective g
/-- Short exact sequence of modules. -/
noncomputable abbrev ShortExactModuleSequence (R : Type) [Ring R] : Type 1 :=
  LinearShortExactData R
/-- Left splitting. -/
noncomputable abbrev ModuleLeftSplitting (R : Type) [Ring R] : Type 1 :=
  Σ d : ShortExactModuleSequence R, {l : d.Y →ₗ[R] d.X // l.comp d.f = LinearMap.id}
noncomputable abbrev ModuleLeftSplittingBaseOf {R : Type} [Ring R] (d : ShortExactModuleSequence R) (x : ModuleLeftSplitting R) : Prop := x.1 = d
/-- Right splitting. -/
noncomputable abbrev ModuleRightSplitting (R : Type) [Ring R] : Type 1 :=
  Σ d : ShortExactModuleSequence R, {l : d.Z →ₗ[R] d.Y // d.g.comp l = LinearMap.id}
noncomputable abbrev ModuleRightSplittingBaseOf {R : Type} [Ring R] (d : ShortExactModuleSequence R) (x : ModuleRightSplitting R) : Prop := x.1 = d
/-- Compatible product decomposition. -/
noncomputable abbrev SequenceDecomposition (R : Type) [Ring R] : Type 1 :=
  Σ d : ShortExactModuleSequence R, {e : d.Y ≃ₗ[R] d.X × d.Z // d.f = e.symm.toLinearMap.comp (LinearMap.inl R d.X d.Z) ∧ d.g = (LinearMap.snd R d.X d.Z).comp e.toLinearMap}
noncomputable abbrev SequenceDecompositionBaseOf {R : Type} [Ring R] (d : ShortExactModuleSequence R) (x : SequenceDecomposition R) : Prop := x.1 = d
noncomputable abbrev DecompositionFromLeft {R : Type} [Ring R] (x : ModuleLeftSplitting R) : SequenceDecomposition R := let d := x.1; ⟨d,(Function.Exact.splitInjectiveEquiv d.ex d.sur) x.2⟩
noncomputable abbrev InducedLeftSplitting {R : Type} [Ring R] (x : SequenceDecomposition R) : ModuleLeftSplitting R := let d := x.1; ⟨d,(Function.Exact.splitInjectiveEquiv d.ex d.sur).symm x.2⟩
noncomputable abbrev DecompositionFromRight {R : Type} [Ring R] (x : ModuleRightSplitting R) : SequenceDecomposition R := let d := x.1; ⟨d,(Function.Exact.splitSurjectiveEquiv d.ex d.inj) x.2⟩
noncomputable abbrev InducedRightSplitting {R : Type} [Ring R] (x : SequenceDecomposition R) : ModuleRightSplitting R := let d := x.1; ⟨d,(Function.Exact.splitSurjectiveEquiv d.ex d.inj).symm x.2⟩
/-- Homomorphism from the additive monoid of natural numbers. -/
noncomputable abbrev NatToAdditive (M : Type) [AddMonoid M] : Type :=
  ℕ →+ M
noncomputable abbrev MultiplesAsHom {M : Type} [AddMonoid M] (x : M) : NatToAdditive M := multiplesHom M x
noncomputable abbrev NatAdditiveAtOne {M : Type} [AddMonoid M] (f : NatToAdditive M) : M := (multiplesHom M).symm f
/-- Linear map from the natural numbers. -/
noncomputable abbrev NatToLinear (M : Type) [AddCommMonoid M] : Type :=
  ℕ →ₗ[ℕ] M
noncomputable abbrev NatAdditiveToLinear {M : Type} [AddCommMonoid M] (x : NatToAdditive M) : NatToLinear M := (addMonoidHomLequivNat (A := ℕ) (B := M) ℕ) x
noncomputable abbrev NatLinearToAdditive {M : Type} [AddCommMonoid M] (x : NatToLinear M) : NatToAdditive M := (addMonoidHomLequivNat (A := ℕ) (B := M) ℕ).symm x
noncomputable abbrev NatToLinearInjective {M : Type} [AddCommMonoid M] (x : NatToLinear M) : Prop := Function.Injective x
noncomputable abbrev LinearMultiplesHom {M : Type} [AddCommMonoid M] (x : M) : NatToLinear M := (addMonoidHomLequivNat (A := ℕ) (B := M) ℕ) (multiplesAddHom M x)
/-- Additive map from the integers. -/
noncomputable abbrev IntToAdditive (M : Type) [AddCommGroup M] : Type :=
  ℤ →+ M
/-- Linear map from the integers. -/
noncomputable abbrev IntToLinear (M : Type) [AddCommGroup M] : Type :=
  ℤ →ₗ[ℤ] M
noncomputable abbrev IntAdditiveToLinear {M : Type} [AddCommGroup M] (x : IntToAdditive M) : IntToLinear M := (addMonoidHomLequivInt (A := ℤ) (B := M) ℤ) x
noncomputable abbrev IntLinearToAdditive {M : Type} [AddCommGroup M] (x : IntToLinear M) : IntToAdditive M := (addMonoidHomLequivInt (A := ℤ) (B := M) ℤ).symm x
noncomputable abbrev IntToLinearInjective {M : Type} [AddCommGroup M] (x : IntToLinear M) : Prop := Function.Injective x
/-- Homomorphism from a finite product. -/
noncomputable abbrev MultiplicativePiHom (M : Type) [CommMonoid M] : Type 1 :=
  Σ I : Type, Σ _ : Fintype I, Σ A : I → CommMonCat.{0}, ((i : I) → A i) →* M
/-- Finite system of homomorphisms. -/
noncomputable abbrev MultiplicativeComponentHom (M : Type) [CommMonoid M] : Type 1 :=
  Σ I : Type, Σ _ : Fintype I, Σ A : I → CommMonCat.{0}, (i : I) → (A i →* M)
noncomputable abbrev MultiplicativeComponentMaps {M : Type} [CommMonoid M] (x : MultiplicativePiHom M) : MultiplicativeComponentHom M := letI := x.2.1; letI := Classical.decEq x.1; ⟨x.1,x.2.1,x.2.2.1,(Pi.monoidHomMulEquiv (fun i => ↥(x.2.2.1 i)) M) x.2.2.2⟩
noncomputable abbrev MultiplicativeAssembledMap {M : Type} [CommMonoid M] (x : MultiplicativeComponentHom M) : MultiplicativePiHom M := letI := x.2.1; letI := Classical.decEq x.1; ⟨x.1,x.2.1,x.2.2.1,(Pi.monoidHomMulEquiv (fun i => ↥(x.2.2.1 i)) M).symm x.2.2.2⟩
/-- Additive homomorphism from a finite product. -/
noncomputable abbrev AdditivePiHom (M : Type) [AddCommMonoid M] : Type 1 :=
  Σ I : Type, Σ _ : Fintype I, Σ A : I → AddCommMonCat.{0}, ((i : I) → A i) →+ M
/-- Finite system of additive homomorphisms. -/
noncomputable abbrev AdditiveComponentHom (M : Type) [AddCommMonoid M] : Type 1 :=
  Σ I : Type, Σ _ : Fintype I, Σ A : I → AddCommMonCat.{0}, (i : I) → (A i →+ M)
noncomputable abbrev AdditiveComponentMaps {M : Type} [AddCommMonoid M] (x : AdditivePiHom M) : AdditiveComponentHom M := letI := x.2.1; letI := Classical.decEq x.1; ⟨x.1,x.2.1,x.2.2.1,(Pi.addMonoidHomAddEquiv (fun i => ↥(x.2.2.1 i)) M) x.2.2.2⟩
noncomputable abbrev AdditiveAssembledMap {M : Type} [AddCommMonoid M] (x : AdditiveComponentHom M) : AdditivePiHom M := letI := x.2.1; letI := Classical.decEq x.1; ⟨x.1,x.2.1,x.2.2.1,(Pi.addMonoidHomAddEquiv (fun i => ↥(x.2.2.1 i)) M).symm x.2.2.2⟩
/-- Indexed system of additive maps. -/
noncomputable abbrev ComponentHomSystem (M : Type) [AddCommMonoid M] : Type 1 :=
  Σ I : Type, Σ A : AddMonCat.{0}, I → A →+ M
/-- Additive map from finitely supported functions. -/
noncomputable abbrev SupportSumHom (M : Type) [AddCommMonoid M] : Type 1 :=
  Σ I : Type, Σ A : AddMonCat.{0}, (I →₀ A) →+ M
noncomputable abbrev SupportLiftedMap {M : Type} [AddCommMonoid M] (x : ComponentHomSystem M) : SupportSumHom M := ⟨x.1,x.2.1,(Finsupp.liftAddHom (α := x.1) (M := x.2.1) (N := M)) x.2.2⟩
noncomputable abbrev SupportCoordinates {M : Type} [AddCommMonoid M] (x : SupportSumHom M) : ComponentHomSystem M := ⟨x.1,x.2.1,(Finsupp.liftAddHom (α := x.1) (M := x.2.1) (N := M)).symm x.2.2⟩
noncomputable abbrev SupportSumInjective {M : Type} [AddCommMonoid M] (x : SupportSumHom M) : Prop := Function.Injective x.2.2
/-- Vector indexed by a singleton. -/
noncomputable abbrev SingletonSupportVector (M : Type) [AddCommMonoid M] : Type 1 :=
  Σ I : Type, Σ _ : Unique I, (I →₀ M)
noncomputable abbrev OnlyCoordinate {M : Type} [AddCommMonoid M] (x : SingletonSupportVector M) : M := letI := x.2.1; (Finsupp.uniqueAddEquiv (M := M) (default : x.1)) x.2.2
noncomputable abbrev ConstantOnSingleton {M : Type} [AddCommMonoid M] (x : SingletonSupportVector M) : SingletonSupportVector M := letI := x.2.1; ⟨x.1,x.2.1,(Finsupp.uniqueAddEquiv (M := M) (default : x.1)).symm (OnlyCoordinate x)⟩
/-- Permutation of a subset. -/
noncomputable abbrev SubsetPermutationData (X : Type) : Type :=
  Σ s : Set X, Equiv.Perm s
noncomputable abbrev ExtendedSubsetPerm {X : Type} (x : SubsetPermutationData X) : ChosenPermutationData X := letI : DecidablePred (fun z => z ∈ x.1) := Classical.decPred _; (Equiv.Perm.ofSubtype (p := fun z => z ∈ x.1)) x.2
noncomputable abbrev SquareSubsetPerm {X : Type} (x : SubsetPermutationData X) : SubsetPermutationData X := ⟨x.1,x.2 * x.2⟩
/-- Pair of complementary permutations. -/
noncomputable abbrev TwoPartPermutationData (X : Type) : Type :=
  Σ s : Set X, Equiv.Perm s × Equiv.Perm {z : X // z ∉ s}
noncomputable abbrev ExtendedTwoPartPerm {X : Type} (x : TwoPartPermutationData X) : ChosenPermutationData X := letI : DecidablePred (fun z => z ∈ x.1) := Classical.decPred _; (Equiv.Perm.subtypeCongrHom (fun z => z ∈ x.1)) x.2
noncomputable abbrev SquareTwoPartPerm {X : Type} (x : TwoPartPermutationData X) : TwoPartPermutationData X := ⟨x.1,x.2 * x.2⟩
/-- Permutation on a parametrized subset. -/
noncomputable abbrev ParametrizedPermutationData (X : Type) : Type 1 :=
  Σ s : Set X, Σ Y : Type, (Y ≃ s) × Equiv.Perm Y
noncomputable abbrev ExtendedParametrizedPerm {X : Type} (x : ParametrizedPermutationData X) : ChosenPermutationData X := letI : DecidablePred (fun z => z ∈ x.1) := Classical.decPred _; (Equiv.Perm.extendDomainHom (p := fun z => z ∈ x.1) x.2.2.1) x.2.2.2
noncomputable abbrev SquareParametrizedPerm {X : Type} (x : ParametrizedPermutationData X) : ParametrizedPermutationData X := ⟨x.1,x.2.1,x.2.2.1,x.2.2.2 * x.2.2.2⟩
noncomputable abbrev SquareChosenPermutation {X : Type} (x : ChosenPermutationData X) : ChosenPermutationData X := x.trans x
noncomputable abbrev ChosenPermutationDerangement {X : Type} (x : ChosenPermutationData X) : Prop := ∀ y, x y ≠ y
/-- Additive antidiagonal entry. -/
noncomputable abbrev AdditiveDiagonalEntry (M : Type) [AddMonoid M] [Finset.HasAntidiagonal M] : Type :=
  Σ m : M, ↥(Finset.HasAntidiagonal.antidiagonal m)
noncomputable abbrev AdditiveDiagonalFirst {M : Type} [AddMonoid M] [Finset.HasAntidiagonal M] (x : AdditiveDiagonalEntry M) : M := (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd x).1
noncomputable abbrev AdditiveDiagonalSecond {M : Type} [AddMonoid M] [Finset.HasAntidiagonal M] (x : AdditiveDiagonalEntry M) : M := (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd x).2
noncomputable abbrev AdditiveAssembleDiagonal {M : Type} [AddMonoid M] [Finset.HasAntidiagonal M] (x : AdditiveDiagonalEntry M) : AdditiveDiagonalEntry M := Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.symm (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd x).swap
noncomputable abbrev AdditiveDiagonalSymmetric {M : Type} [AddMonoid M] [Finset.HasAntidiagonal M] (x : AdditiveDiagonalEntry M) : Prop := x.2.val.1 = x.2.val.2
/-- Multiplicative antidiagonal entry. -/
noncomputable abbrev MultiplicativeDiagonalEntry (M : Type) [Monoid M] [Finset.HasMulAntidiagonal M] : Type :=
  Σ m : M, ↥(Finset.HasMulAntidiagonal.mulAntidiagonal m)
noncomputable abbrev MultiplicativeDiagonalFirst {M : Type} [Monoid M] [Finset.HasMulAntidiagonal M] (x : MultiplicativeDiagonalEntry M) : M := (Finset.HasMulAntidiagonal.sigmaMulAntidiagonalEquivProd x).1
noncomputable abbrev MultiplicativeDiagonalSecond {M : Type} [Monoid M] [Finset.HasMulAntidiagonal M] (x : MultiplicativeDiagonalEntry M) : M := (Finset.HasMulAntidiagonal.sigmaMulAntidiagonalEquivProd x).2
noncomputable abbrev MultiplicativeAssembleDiagonal {M : Type} [Monoid M] [Finset.HasMulAntidiagonal M] (x : MultiplicativeDiagonalEntry M) : MultiplicativeDiagonalEntry M := Finset.HasMulAntidiagonal.sigmaMulAntidiagonalEquivProd.symm (Finset.HasMulAntidiagonal.sigmaMulAntidiagonalEquivProd x).swap
noncomputable abbrev MultiplicativeDiagonalSymmetric {M : Type} [Monoid M] [Finset.HasMulAntidiagonal M] (x : MultiplicativeDiagonalEntry M) : Prop := x.2.val.1 = x.2.val.2
/-- Supported weight distribution. -/
noncomputable abbrev AmbientSupportEntry (I : Type) : Type :=
  letI := Classical.decEq I; Σ s : Finset I, Σ n : ℕ, ↥(Finset.finsuppAntidiag s n)
/-- Weight distribution on a finite subset. -/
noncomputable abbrev RestrictedSupportEntry (I : Type) : Type :=
  letI := Classical.decEq I; Σ s : Finset I, Σ n : ℕ, {f : ↥s →₀ ℕ // (f.sum fun _ => id) = n}
/-- Multiset drawn from a finite subset. -/
noncomputable abbrev FiniteSupportMultiset (I : Type) : Type :=
  letI := Classical.decEq I; Σ s : Finset I, Σ n : ℕ, Sym (↥s) n
noncomputable abbrev RestrictSupportEntry {I : Type} (x : AmbientSupportEntry I) : RestrictedSupportEntry I := letI := Classical.decEq I; ⟨x.1,x.2.1,(Finset.finsuppAntidiagEquivSubtype x.1 x.2.1) x.2.2⟩
noncomputable abbrev UndoRestrictSupportEntry {I : Type} (x : RestrictedSupportEntry I) : AmbientSupportEntry I := letI := Classical.decEq I; ⟨x.1,x.2.1,(Finset.finsuppAntidiagEquivSubtype x.1 x.2.1).symm x.2.2⟩
noncomputable abbrev SelectSupportEntry {I : Type} (x : AmbientSupportEntry I) : FiniteSupportMultiset I := letI := Classical.decEq I; ⟨x.1,x.2.1,(Finset.finsuppAntidiagEquiv x.1 x.2.1) x.2.2⟩
noncomputable abbrev UndoSelectSupportEntry {I : Type} (x : FiniteSupportMultiset I) : AmbientSupportEntry I := letI := Classical.decEq I; ⟨x.1,x.2.1,(Finset.finsuppAntidiagEquiv x.1 x.2.1).symm x.2.2⟩
noncomputable abbrev SupportMultisetEmpty {I : Type} (x : FiniteSupportMultiset I) : Prop := x.2.1 = 0
/-- Position in a finite sequence of blocks. -/
noncomputable abbrev FiniteBlockIndex : Type :=
  Σ m : ℕ, Σ n : Fin m → ℕ, Σ i : Fin m, Fin (n i)
/-- Position in a concatenation of blocks. -/
noncomputable abbrev FiniteFlatIndex : Type :=
  Σ m : ℕ, Σ n : Fin m → ℕ, Fin (Finset.univ.sum n)
noncomputable abbrev FlattenBlockIndex (x : FiniteBlockIndex) : FiniteFlatIndex := ⟨x.1,x.2.1,(finSigmaFinEquiv (n := x.2.1)) x.2.2⟩
noncomputable abbrev UnflattenBlockIndex (x : FiniteFlatIndex) : FiniteBlockIndex := ⟨x.1,x.2.1,(finSigmaFinEquiv (n := x.2.1)).symm x.2.2⟩
/-- Two term vector. -/
noncomputable abbrev TwoEntryVector (M : Type) [AddCommMonoid M] : Type :=
  Fin 2 →₀ M
noncomputable abbrev TwoVectorFirst {M : Type} [AddCommMonoid M] (x : TwoEntryVector M) : M := (finTwoArrowEquiv' M x).1
noncomputable abbrev TwoVectorSecond {M : Type} [AddCommMonoid M] (x : TwoEntryVector M) : M := (finTwoArrowEquiv' M x).2
noncomputable abbrev TwoVectorSum {M : Type} [AddCommMonoid M] (x : TwoEntryVector M) : M := x.sum fun _ z => z
noncomputable abbrev TwoVectorConstant {M : Type} [AddCommMonoid M] (x : TwoEntryVector M) : Prop := x 0 = x 1
noncomputable abbrev SwapTwoVector {M : Type} [AddCommMonoid M] (x : TwoEntryVector M) : TwoEntryVector M := (finTwoArrowEquiv' M).symm (finTwoArrowEquiv' M x).swap
/-- a complex with tensor signs in a monoidal abelian category -/
abbrev JBUnitTensorLaw0 : Type _ := Σ V : Type, Σ _v : CategoryTheory.Category.{0} V, Σ _a : CategoryTheory.Abelian V, Σ _m : CategoryTheory.MonoidalCategory V, Σ I : Type, Σ _n : AddMonoid I, Σ c : ComplexShape I, Σ _t : c.TensorSigns, HomologicalComplex V c
noncomputable abbrev JBUnitTensorLaw0Property (x : JBUnitTensorLaw0) : Prop := by
  rcases x with ⟨V, v, a, m, I, n, c, t, X⟩
  classical
  exact ∀ [(CategoryTheory.MonoidalCategory.curriedTensor V).Additive] [∀ Y : V, ((CategoryTheory.MonoidalCategory.curriedTensor V).obj Y).Additive] [∀ Y : V, CategoryTheory.Limits.PreservesColimit (CategoryTheory.Functor.empty.{0} V) ((CategoryTheory.MonoidalCategory.curriedTensor V).flip.obj Y)], CategoryTheory.CategoryStruct.comp (HomologicalComplex.leftUnitor X).hom (HomologicalComplex.leftUnitor X).inv = CategoryTheory.CategoryStruct.id _ ∧ CategoryTheory.CategoryStruct.comp (HomologicalComplex.leftUnitor' X).hom (HomologicalComplex.leftUnitor' X).inv = CategoryTheory.CategoryStruct.id _
/-- a complex with tensor signs in a monoidal abelian category -/
abbrev JBUnitTensorLaw1 : Type _ := Σ V : Type, Σ _v : CategoryTheory.Category.{0} V, Σ _a : CategoryTheory.Abelian V, Σ _m : CategoryTheory.MonoidalCategory V, Σ I : Type, Σ _n : AddMonoid I, Σ c : ComplexShape I, Σ _t : c.TensorSigns, HomologicalComplex V c
noncomputable abbrev JBUnitTensorLaw1Property (x : JBUnitTensorLaw1) : Prop := by
  rcases x with ⟨V, v, a, m, I, n, c, t, X⟩
  classical
  exact ∀ [(CategoryTheory.MonoidalCategory.curriedTensor V).Additive] [∀ Y : V, ((CategoryTheory.MonoidalCategory.curriedTensor V).obj Y).Additive] [∀ Y : V, CategoryTheory.Limits.PreservesColimit (CategoryTheory.Functor.empty.{0} V) ((CategoryTheory.MonoidalCategory.curriedTensor V).obj Y)], CategoryTheory.CategoryStruct.comp (HomologicalComplex.rightUnitor X).hom (HomologicalComplex.rightUnitor X).inv = CategoryTheory.CategoryStruct.id _ ∧ CategoryTheory.CategoryStruct.comp (HomologicalComplex.rightUnitor' X).hom (HomologicalComplex.rightUnitor' X).inv = CategoryTheory.CategoryStruct.id _
/-- a complex in a monoidal abelian category -/
abbrev JBAssociativeTensor : Type _ := Σ V : Type, Σ _v : CategoryTheory.Category.{0} V, Σ _a : CategoryTheory.Abelian V, Σ _m : CategoryTheory.MonoidalCategory V, Σ I : Type, Σ _n : AddMonoid I, Σ c : ComplexShape I, Σ _t : c.TensorSigns, HomologicalComplex V c
noncomputable abbrev JBAssociativeTensorProperty (x : JBAssociativeTensor) : Prop := by
  rcases x with ⟨V, v, a, m, I, n, c, t, X⟩
  classical
  exact ∀ [(CategoryTheory.MonoidalCategory.curriedTensor V).Additive] [∀ Y : V, ((CategoryTheory.MonoidalCategory.curriedTensor V).obj Y).Additive] (Y Z : HomologicalComplex V c) [X.HasTensor Y] [Y.HasTensor Z] [(X.tensorObj Y).HasTensor Z] [X.HasTensor (Y.tensorObj Z)] [X.HasGoodTensor₁₂ Y Z] [X.HasGoodTensor₂₃ Y Z], CategoryTheory.CategoryStruct.comp (HomologicalComplex.associator X Y Z).hom (HomologicalComplex.associator X Y Z).inv = CategoryTheory.CategoryStruct.id _
/-- a complex in an abelian category -/
abbrev JBComplexFlip : Type _ := Σ V : Type, Σ _v : CategoryTheory.Category.{0} V, Σ _a : CategoryTheory.Abelian V, Σ I : Type, Σ c : ComplexShape I, HomologicalComplex V c
noncomputable abbrev JBComplexFlipProperty (x : JBComplexFlip) : Prop := by
  rcases x with ⟨V, v, a, I, c, X⟩
  classical
  exact ∀ (F : CategoryTheory.Functor V (CategoryTheory.Functor V V)) [F.Additive] [∀ W : V, (F.obj W).Additive] [TotalComplexShape c c c] [TotalComplexShapeSymmetry c c c] (Y : HomologicalComplex V c) [X.HasMapBifunctor Y F c], CategoryTheory.CategoryStruct.comp (HomologicalComplex.mapBifunctorFlipIso X Y F c).hom (HomologicalComplex.mapBifunctorFlipIso X Y F c).inv = CategoryTheory.CategoryStruct.id _
/-- a complex in an abelian category -/
abbrev JBComplexBiAction : Type _ := Σ V : Type, Σ _v : CategoryTheory.Category.{0} V, Σ _a : CategoryTheory.Abelian V, Σ I : Type, Σ c : ComplexShape I, HomologicalComplex V c
noncomputable abbrev JBComplexBiActionProperty (x : JBComplexBiAction) : Prop := by
  rcases x with ⟨V, v, a, I, c, X⟩
  classical
  exact ∀ (F : CategoryTheory.Functor V (CategoryTheory.Functor V V)) [F.Additive] [∀ W : V, (F.obj W).Additive] [TotalComplexShape c c c] [∀ A B : HomologicalComplex V c, A.HasMapBifunctor B F c], (F.map₂HomologicalComplex c c c).map (CategoryTheory.CategoryStruct.id X) = CategoryTheory.CategoryStruct.id _
/-- a complex in an abelian category -/
abbrev JBComplexAssocTotal : Type _ := Σ V : Type, Σ _v : CategoryTheory.Category.{0} V, Σ _a : CategoryTheory.Abelian V, Σ I : Type, Σ c : ComplexShape I, HomologicalComplex V c
noncomputable abbrev JBComplexAssocTotalProperty (x : JBComplexAssocTotal) : Prop := by
  rcases x with ⟨V, v, a, I, c, X⟩
  classical
  exact ∀ (F : CategoryTheory.Functor V (CategoryTheory.Functor V V)) [F.Additive] [∀ W : V, (F.obj W).Additive] [TotalComplexShape c c c] [ComplexShape.Associative c c c c c c] (e : CategoryTheory.Iso (CategoryTheory.bifunctorComp₁₂ F F) (CategoryTheory.bifunctorComp₂₃ F F)) (Y Z : HomologicalComplex V c) [X.HasMapBifunctor Y F c] [Y.HasMapBifunctor Z F c] [(X.mapBifunctor Y F c).HasMapBifunctor Z F c] [X.HasMapBifunctor (Y.mapBifunctor Z F c) F c] [HomologicalComplex.HasGoodTrifunctor₁₂Obj F F X Y Z c c] [HomologicalComplex.HasGoodTrifunctor₂₃Obj F F X Y Z c c c], CategoryTheory.CategoryStruct.comp (HomologicalComplex.mapBifunctorAssociator e X Y Z c c c).hom (HomologicalComplex.mapBifunctorAssociator e X Y Z c c c).inv = CategoryTheory.CategoryStruct.id _
/-- a complex in an abelian category -/
abbrev JBComplexAssocInclusion : Type _ := Σ V : Type, Σ _v : CategoryTheory.Category.{0} V, Σ _a : CategoryTheory.Abelian V, Σ I : Type, Σ c : ComplexShape I, HomologicalComplex V c
noncomputable abbrev JBComplexAssocInclusionProperty (x : JBComplexAssocInclusion) : Prop := by
  rcases x with ⟨V, v, a, I, c, X⟩
  classical
  exact ∀ (F : CategoryTheory.Functor V (CategoryTheory.Functor V V)) [F.Additive] [∀ W : V, (F.obj W).Additive] [TotalComplexShape c c c] [ComplexShape.Associative c c c c c c] (e : CategoryTheory.Iso (CategoryTheory.bifunctorComp₁₂ F F) (CategoryTheory.bifunctorComp₂₃ F F)) (Y Z : HomologicalComplex V c) [X.HasMapBifunctor Y F c] [Y.HasMapBifunctor Z F c] [(X.mapBifunctor Y F c).HasMapBifunctor Z F c] [X.HasMapBifunctor (Y.mapBifunctor Z F c) F c] [HomologicalComplex.HasGoodTrifunctor₁₂Obj F F X Y Z c c] [HomologicalComplex.HasGoodTrifunctor₂₃Obj F F X Y Z c c c] (i j k o : I) (h : ComplexShape.r c c c c c (i,j,k) = o), CategoryTheory.CategoryStruct.comp (HomologicalComplex.mapBifunctor₁₂.ι F F X Y Z c c i j k o h) (HomologicalComplex.mapBifunctorAssociatorX e X Y Z c c c o).hom = CategoryTheory.CategoryStruct.comp (((e.hom.app (X.X i)).app (Y.X j)).app (Z.X k)) (HomologicalComplex.mapBifunctor₂₃.ι F F X Y Z c c c i j k o h)
/-- a bounded below complex of injectives in an abelian category -/
abbrev JBInjectiveLocalizers : Type _ := Σ V : Type, Σ _v : CategoryTheory.Category.{0} V, Σ _a : CategoryTheory.Abelian V, CochainComplex.Plus (CategoryTheory.InjectiveObject V)
noncomputable abbrev JBInjectiveLocalizersProperty (x : JBInjectiveLocalizers) : Prop := by
  rcases x with ⟨V, v, a, X⟩
  exact (CochainComplex.Plus.localizerMorphism V).functor.map (CategoryTheory.CategoryStruct.id X) = CategoryTheory.CategoryStruct.id _ ∧ (CochainComplex.Plus.fibrantObjectLocalizerMorphism V).functor.map (CategoryTheory.CategoryStruct.id X) = CategoryTheory.CategoryStruct.id _
/-- a triangle of cochain complexes in an abelian category -/
abbrev JBExactTriangleBoundary : Type _ := Σ V : Type, Σ _v : CategoryTheory.Category.{0} V, Σ _a : CategoryTheory.Abelian V, CategoryTheory.Pretriangulated.Triangle (CochainComplex V ℤ)
noncomputable abbrev JBExactTriangleBoundaryProperty (x : JBExactTriangleBoundary) : Prop := by
  rcases x with ⟨V, v, a, T⟩
  exact ∀ [HasDerivedCategory.{0} V], DerivedCategory.Q.mapTriangle.obj T ∈ CategoryTheory.Pretriangulated.distinguishedTriangles → ∀ n : ℤ, CategoryTheory.CategoryStruct.comp (CochainComplex.homologyδOfTriangle T n (n+1) rfl) (HomologicalComplex.homologyMap T.mor₁ (n+1)) = 0
/-- a short complex in an abelian category -/
abbrev JBExtBoundary : Type _ := Σ V : Type, Σ _v : CategoryTheory.Category.{0} V, Σ _a : CategoryTheory.Abelian V, CategoryTheory.ShortComplex V
noncomputable abbrev JBExtBoundaryProperty (x : JBExtBoundary) : Prop := by
  rcases x with ⟨V, v, a, S⟩
  exact ∀ [CategoryTheory.HasExt.{0} V] (h : S.ShortExact) (Y : V) (n : ℕ), CategoryTheory.Abelian.Ext.δ (Y := Y) h n (n+1) rfl 0 = 0
/-- a cochain complex in an abelian category -/
abbrev JBConeSquareTest : Type _ := Σ V : Type, Σ _v : CategoryTheory.Category.{0} V, Σ _a : CategoryTheory.Abelian V, CochainComplex V ℤ
noncomputable abbrev JBConeSquareTestProperty (x : JBConeSquareTest) : Prop := by
  rcases x with ⟨V, v, a, X⟩
  exact ∀ (Y Z W : CochainComplex V ℤ) (f : Quiver.Hom X Y) (g : Quiver.Hom Z W) (p : Quiver.Hom X Z) (q : Quiver.Hom Y W) (H : Homotopy (CategoryTheory.CategoryStruct.comp f q) (CategoryTheory.CategoryStruct.comp p g)), (CochainComplex.mappingCone.trianglehMapOfHomotopy H).hom₁ = (HomotopyCategory.quotient V (ComplexShape.up ℤ)).map p
/-- a cochain complex in an abelian category -/
abbrev JBBifunctorShiftTest : Type _ := Σ V : Type, Σ _v : CategoryTheory.Category.{0} V, Σ _a : CategoryTheory.Abelian V, CochainComplex V ℤ
noncomputable abbrev JBBifunctorShiftTestProperty (x : JBBifunctorShiftTest) : Prop := by
  rcases x with ⟨V, v, a, X⟩
  exact ∀ (F : CategoryTheory.Functor V (CategoryTheory.Functor V V)) [F.Additive] [∀ W : V, (F.obj W).Additive] (Y : CochainComplex V ℤ) (n : ℤ) [CochainComplex.HasMapBifunctor X Y F], CategoryTheory.CategoryStruct.comp (CochainComplex.mapBifunctorShift₁Iso X Y F n).hom (CochainComplex.mapBifunctorShift₁Iso X Y F n).inv = CategoryTheory.CategoryStruct.id _ ∧ CategoryTheory.CategoryStruct.comp (CochainComplex.mapBifunctorShift₂Iso X Y F n).hom (CochainComplex.mapBifunctorShift₂Iso X Y F n).inv = CategoryTheory.CategoryStruct.id _
/-- a cochain complex in an abelian category -/
abbrev JBBifunctorCochainTest : Type _ := Σ V : Type, Σ _v : CategoryTheory.Category.{0} V, Σ _a : CategoryTheory.Abelian V, CochainComplex V ℤ
noncomputable abbrev JBBifunctorCochainTestProperty (x : JBBifunctorCochainTest) : Prop := by
  rcases x with ⟨V, v, a, X⟩
  exact ∀ (F : CategoryTheory.Functor V (CategoryTheory.Functor V V)) [F.Additive] [∀ W : V, (F.obj W).Additive] [∀ A B : CochainComplex V ℤ, CochainComplex.HasMapBifunctor A B F], F.map₂CochainComplex.map (CategoryTheory.CategoryStruct.id X) = CategoryTheory.CategoryStruct.id _
/-- a cochain complex in an abelian category -/
abbrev JBConeMappedDegree : Type _ := Σ V : Type, Σ _v : CategoryTheory.Category.{0} V, Σ _a : CategoryTheory.Abelian V, CochainComplex V ℤ
noncomputable abbrev JBConeMappedDegreeProperty (x : JBConeMappedDegree) : Prop := by
  rcases x with ⟨V, v, a, X⟩
  exact ∀ (Y : CochainComplex V ℤ) (f : Quiver.Hom X Y) (F : CategoryTheory.Functor V V) [F.Additive] (n : ℤ), CategoryTheory.CategoryStruct.comp (CochainComplex.mappingCone.mapHomologicalComplexXIso' f F n (n+1) rfl).hom (CochainComplex.mappingCone.mapHomologicalComplexXIso' f F n (n+1) rfl).inv = CategoryTheory.CategoryStruct.id _
/-- a complex in an abelian category -/
abbrev JBHomologyNatural0 : Type _ := Σ V : Type, Σ _v : CategoryTheory.Category.{0} V, Σ _a : CategoryTheory.Abelian V, Σ I : Type, Σ c : ComplexShape I, HomologicalComplex V c
noncomputable abbrev JBHomologyNatural0Property (x : JBHomologyNatural0) : Prop := by
  rcases x with ⟨V, v, a, I, c, X⟩
  exact ∀ (Y : HomologicalComplex V c) (f : Quiver.Hom X Y) (i : I), CategoryTheory.CategoryStruct.comp ((HomologicalComplex.natTransHomologyπ V c i).app X) ((HomologicalComplex.homologyFunctor V c i).map f) = CategoryTheory.CategoryStruct.comp ((HomologicalComplex.cyclesFunctor V c i).map f) ((HomologicalComplex.natTransHomologyπ V c i).app Y)
/-- a complex in an abelian category -/
abbrev JBHomologyNatural1 : Type _ := Σ V : Type, Σ _v : CategoryTheory.Category.{0} V, Σ _a : CategoryTheory.Abelian V, Σ I : Type, Σ c : ComplexShape I, HomologicalComplex V c
noncomputable abbrev JBHomologyNatural1Property (x : JBHomologyNatural1) : Prop := by
  rcases x with ⟨V, v, a, I, c, X⟩
  exact ∀ (Y : HomologicalComplex V c) (f : Quiver.Hom X Y) (i : I), CategoryTheory.CategoryStruct.comp ((HomologicalComplex.natTransHomologyι V c i).app X) ((HomologicalComplex.opcyclesFunctor V c i).map f) = CategoryTheory.CategoryStruct.comp ((HomologicalComplex.homologyFunctor V c i).map f) ((HomologicalComplex.natTransHomologyι V c i).app Y)
/-- a complex in an abelian category -/
abbrev JBScComparison : Type _ := Σ V : Type, Σ _v : CategoryTheory.Category.{0} V, Σ _a : CategoryTheory.Abelian V, Σ I : Type, Σ c : ComplexShape I, HomologicalComplex V c
noncomputable abbrev JBScComparisonProperty (x : JBScComparison) : Prop := by
  rcases x with ⟨V, v, a, I, c, X⟩
  exact ∀ (i j k : I) (h : c.prev j = i) (l : c.next j = k), CategoryTheory.CategoryStruct.comp (HomologicalComplex.isoSc' X i j k h l).hom (HomologicalComplex.isoSc' X i j k h l).inv = CategoryTheory.CategoryStruct.id _
/-- a complex in an abelian category -/
abbrev JBQuasiFunctorAction : Type _ := Σ V : Type, Σ _v : CategoryTheory.Category.{0} V, Σ _a : CategoryTheory.Abelian V, Σ I : Type, Σ c : ComplexShape I, HomologicalComplex V c
noncomputable abbrev JBQuasiFunctorActionProperty (x : JBQuasiFunctorAction) : Prop := by
  rcases x with ⟨V, v, a, I, c, X⟩
  exact ∀ (F : CategoryTheory.Functor V V) [F.Additive] [F.PreservesHomology], (F.mapHomologicalComplexUpToQuasiIsoLocalizerMorphism c).functor.map (CategoryTheory.CategoryStruct.id X) = CategoryTheory.CategoryStruct.id _
/-- an object in an abelian category -/
abbrev JBPullbackShort : Type _ := Σ V : Type, Σ _v : CategoryTheory.Category.{0} V, Σ _a : CategoryTheory.Abelian V, V
noncomputable abbrev JBPullbackShortProperty (x : JBPullbackShort) : Prop := by
  rcases x with ⟨V, v, a, X⟩
  exact ∀ (A B Y : V) (p : Quiver.Hom X A) (q : Quiver.Hom X B) (f : Quiver.Hom A Y) (g : Quiver.Hom B Y) (h : CategoryTheory.IsPullback p q f g), CategoryTheory.Mono h.toCommSq.shortComplex'.f
/-- an arrow of cochain complexes in an abelian category -/
abbrev JBSpectralConeArrow : Type _ := Σ V : Type, Σ _v : CategoryTheory.Category.{0} V, Σ _a : CategoryTheory.Abelian V, CategoryTheory.ComposableArrows (CochainComplex V ℤ) 1
noncomputable abbrev JBSpectralConeArrowProperty (x : JBSpectralConeArrow) : Prop := by
  rcases x with ⟨V, v, a, X⟩
  exact (HomotopyCategory.spectralObjectMappingCone V).ω₁.map (CategoryTheory.CategoryStruct.id X) = CategoryTheory.CategoryStruct.id _
/-- an object in an abelian category -/
abbrev JBExtLinearTransfer : Type _ := Σ V : Type, Σ _v : CategoryTheory.Category.{0} V, Σ _a : CategoryTheory.Abelian V, V
noncomputable abbrev JBExtLinearTransferProperty (x : JBExtLinearTransfer) : Prop := by
  rcases x with ⟨V, v, a, X⟩
  exact ∀ [CategoryTheory.HasExt.{0} V] (F G : CategoryTheory.Functor V V) [F.Additive] [G.Additive] [CategoryTheory.Limits.PreservesFiniteLimits F] [CategoryTheory.Limits.PreservesFiniteColimits F] [CategoryTheory.Limits.PreservesFiniteLimits G] [CategoryTheory.Limits.PreservesFiniteColimits G] (e : CategoryTheory.Adjunction F G) (R : Type) [Ring R] [CategoryTheory.Linear R V] [CategoryTheory.Functor.Linear R G] (Y : V) (n : ℕ) (r : R) (x : CategoryTheory.Abelian.Ext (F.obj X) Y n), (CategoryTheory.Adjunction.extLinearEquiv (X := X) (Y := Y) (n := n) e R) (r • x) = r • (CategoryTheory.Adjunction.extLinearEquiv (X := X) (Y := Y) (n := n) e R) x
/-- a complex shape on an additive monoid with a monoidal abelian coefficient category -/
abbrev JBTensorShapeData : Type _ := Σ V : Type, Σ _v : CategoryTheory.Category.{0} V, Σ _a : CategoryTheory.Abelian V, Σ _m : CategoryTheory.MonoidalCategory V, Σ I : Type, Σ _n : AddMonoid I, ComplexShape I
noncomputable abbrev JBTensorShapeDataProperty (x : JBTensorShapeData) : Prop := by
  rcases x with ⟨V, v, a, m, I, n, c⟩
  classical
  exact ∀ i j : I, (HomologicalComplex.tensorUnit V c).d i j = 0
/-- top preserving self map on a complete lattice -/
abbrev JBCompleteTopHomA : Type _ := Σ L : Type, Σ _l : CompleteLattice L, TopHom L L
/-- BotHom on the order dual of a complete lattice -/
abbrev JBCompleteTopHomB : Type _ := Σ L : Type, Σ _l : CompleteLattice L, BotHom (OrderDual L) (OrderDual L)
noncomputable abbrev JBCompleteTopHomDual (x : JBCompleteTopHomA) : JBCompleteTopHomB := by
  rcases x with ⟨L, l, f⟩
  exact ⟨L, l, TopHom.dual f⟩
noncomputable abbrev JBCompleteTopHomPrimal (x : JBCompleteTopHomB) : JBCompleteTopHomA := by
  rcases x with ⟨L, l, f⟩
  exact ⟨L, l, TopHom.dual.symm f⟩
/-- bottom preserving self map on a complete lattice -/
abbrev JBCompleteBotHomA : Type _ := Σ L : Type, Σ _l : CompleteLattice L, BotHom L L
/-- TopHom on the order dual of a complete lattice -/
abbrev JBCompleteBotHomB : Type _ := Σ L : Type, Σ _l : CompleteLattice L, TopHom (OrderDual L) (OrderDual L)
noncomputable abbrev JBCompleteBotHomDual (x : JBCompleteBotHomA) : JBCompleteBotHomB := by
  rcases x with ⟨L, l, f⟩
  exact ⟨L, l, BotHom.dual f⟩
noncomputable abbrev JBCompleteBotHomPrimal (x : JBCompleteBotHomB) : JBCompleteBotHomA := by
  rcases x with ⟨L, l, f⟩
  exact ⟨L, l, BotHom.dual.symm f⟩
/-- bounded order endomorphism on a complete lattice -/
abbrev JBCompleteBoundedOrderHomA : Type _ := Σ L : Type, Σ _l : CompleteLattice L, BoundedOrderHom L L
/-- BoundedOrderHom on the order dual of a complete lattice -/
abbrev JBCompleteBoundedOrderHomB : Type _ := Σ L : Type, Σ _l : CompleteLattice L, BoundedOrderHom (OrderDual L) (OrderDual L)
noncomputable abbrev JBCompleteBoundedOrderHomDual (x : JBCompleteBoundedOrderHomA) : JBCompleteBoundedOrderHomB := by
  rcases x with ⟨L, l, f⟩
  exact ⟨L, l, BoundedOrderHom.dual f⟩
noncomputable abbrev JBCompleteBoundedOrderHomPrimal (x : JBCompleteBoundedOrderHomB) : JBCompleteBoundedOrderHomA := by
  rcases x with ⟨L, l, f⟩
  exact ⟨L, l, BoundedOrderHom.dual.symm f⟩
/-- complete meet preserving self map on a complete lattice -/
abbrev JBCompletesInfHomA : Type _ := Σ L : Type, Σ _l : CompleteLattice L, sInfHom L L
/-- sSupHom on the order dual of a complete lattice -/
abbrev JBCompletesInfHomB : Type _ := Σ L : Type, Σ _l : CompleteLattice L, sSupHom (OrderDual L) (OrderDual L)
noncomputable abbrev JBCompletesInfHomDual (x : JBCompletesInfHomA) : JBCompletesInfHomB := by
  rcases x with ⟨L, l, f⟩
  exact ⟨L, l, sInfHom.dual f⟩
noncomputable abbrev JBCompletesInfHomPrimal (x : JBCompletesInfHomB) : JBCompletesInfHomA := by
  rcases x with ⟨L, l, f⟩
  exact ⟨L, l, sInfHom.dual.symm f⟩
/-- complete join preserving self map on a complete lattice -/
abbrev JBCompletesSupHomA : Type _ := Σ L : Type, Σ _l : CompleteLattice L, sSupHom L L
/-- sInfHom on the order dual of a complete lattice -/
abbrev JBCompletesSupHomB : Type _ := Σ L : Type, Σ _l : CompleteLattice L, sInfHom (OrderDual L) (OrderDual L)
noncomputable abbrev JBCompletesSupHomDual (x : JBCompletesSupHomA) : JBCompletesSupHomB := by
  rcases x with ⟨L, l, f⟩
  exact ⟨L, l, sSupHom.dual f⟩
noncomputable abbrev JBCompletesSupHomPrimal (x : JBCompletesSupHomB) : JBCompletesSupHomA := by
  rcases x with ⟨L, l, f⟩
  exact ⟨L, l, sSupHom.dual.symm f⟩
/-- complete lattice endomorphism on a complete lattice -/
abbrev JBCompleteCompleteLatticeHomA : Type _ := Σ L : Type, Σ _l : CompleteLattice L, CompleteLatticeHom L L
/-- CompleteLatticeHom on the order dual of a complete lattice -/
abbrev JBCompleteCompleteLatticeHomB : Type _ := Σ L : Type, Σ _l : CompleteLattice L, CompleteLatticeHom (OrderDual L) (OrderDual L)
noncomputable abbrev JBCompleteCompleteLatticeHomDual (x : JBCompleteCompleteLatticeHomA) : JBCompleteCompleteLatticeHomB := by
  rcases x with ⟨L, l, f⟩
  exact ⟨L, l, CompleteLatticeHom.dual f⟩
noncomputable abbrev JBCompleteCompleteLatticeHomPrimal (x : JBCompleteCompleteLatticeHomB) : JBCompleteCompleteLatticeHomA := by
  rcases x with ⟨L, l, f⟩
  exact ⟨L, l, CompleteLatticeHom.dual.symm f⟩
/-- meet preserving self map on a complete lattice -/
abbrev JBCompleteInfHomA : Type _ := Σ L : Type, Σ _l : CompleteLattice L, InfHom L L
/-- SupHom on the order dual of a complete lattice -/
abbrev JBCompleteInfHomB : Type _ := Σ L : Type, Σ _l : CompleteLattice L, SupHom (OrderDual L) (OrderDual L)
noncomputable abbrev JBCompleteInfHomDual (x : JBCompleteInfHomA) : JBCompleteInfHomB := by
  rcases x with ⟨L, l, f⟩
  exact ⟨L, l, InfHom.dual f⟩
noncomputable abbrev JBCompleteInfHomPrimal (x : JBCompleteInfHomB) : JBCompleteInfHomA := by
  rcases x with ⟨L, l, f⟩
  exact ⟨L, l, InfHom.dual.symm f⟩
/-- join preserving self map on a complete lattice -/
abbrev JBCompleteSupHomA : Type _ := Σ L : Type, Σ _l : CompleteLattice L, SupHom L L
/-- InfHom on the order dual of a complete lattice -/
abbrev JBCompleteSupHomB : Type _ := Σ L : Type, Σ _l : CompleteLattice L, InfHom (OrderDual L) (OrderDual L)
noncomputable abbrev JBCompleteSupHomDual (x : JBCompleteSupHomA) : JBCompleteSupHomB := by
  rcases x with ⟨L, l, f⟩
  exact ⟨L, l, SupHom.dual f⟩
noncomputable abbrev JBCompleteSupHomPrimal (x : JBCompleteSupHomB) : JBCompleteSupHomA := by
  rcases x with ⟨L, l, f⟩
  exact ⟨L, l, SupHom.dual.symm f⟩
/-- lattice endomorphism on a complete lattice -/
abbrev JBCompleteLatticeHomA : Type _ := Σ L : Type, Σ _l : CompleteLattice L, LatticeHom L L
/-- LatticeHom on the order dual of a complete lattice -/
abbrev JBCompleteLatticeHomB : Type _ := Σ L : Type, Σ _l : CompleteLattice L, LatticeHom (OrderDual L) (OrderDual L)
noncomputable abbrev JBCompleteLatticeHomDual (x : JBCompleteLatticeHomA) : JBCompleteLatticeHomB := by
  rcases x with ⟨L, l, f⟩
  exact ⟨L, l, LatticeHom.dual f⟩
noncomputable abbrev JBCompleteLatticeHomPrimal (x : JBCompleteLatticeHomB) : JBCompleteLatticeHomA := by
  rcases x with ⟨L, l, f⟩
  exact ⟨L, l, LatticeHom.dual.symm f⟩
/-- finite meet preserving self map on a complete lattice -/
abbrev JBCompleteInfTopHomA : Type _ := Σ L : Type, Σ _l : CompleteLattice L, InfTopHom L L
/-- SupBotHom on the order dual of a complete lattice -/
abbrev JBCompleteInfTopHomB : Type _ := Σ L : Type, Σ _l : CompleteLattice L, SupBotHom (OrderDual L) (OrderDual L)
noncomputable abbrev JBCompleteInfTopHomDual (x : JBCompleteInfTopHomA) : JBCompleteInfTopHomB := by
  rcases x with ⟨L, l, f⟩
  exact ⟨L, l, InfTopHom.dual f⟩
noncomputable abbrev JBCompleteInfTopHomPrimal (x : JBCompleteInfTopHomB) : JBCompleteInfTopHomA := by
  rcases x with ⟨L, l, f⟩
  exact ⟨L, l, InfTopHom.dual.symm f⟩
/-- finite join preserving self map on a complete lattice -/
abbrev JBCompleteSupBotHomA : Type _ := Σ L : Type, Σ _l : CompleteLattice L, SupBotHom L L
/-- InfTopHom on the order dual of a complete lattice -/
abbrev JBCompleteSupBotHomB : Type _ := Σ L : Type, Σ _l : CompleteLattice L, InfTopHom (OrderDual L) (OrderDual L)
noncomputable abbrev JBCompleteSupBotHomDual (x : JBCompleteSupBotHomA) : JBCompleteSupBotHomB := by
  rcases x with ⟨L, l, f⟩
  exact ⟨L, l, SupBotHom.dual f⟩
noncomputable abbrev JBCompleteSupBotHomPrimal (x : JBCompleteSupBotHomB) : JBCompleteSupBotHomA := by
  rcases x with ⟨L, l, f⟩
  exact ⟨L, l, SupBotHom.dual.symm f⟩
/-- bounded lattice endomorphism on a complete lattice -/
abbrev JBCompleteBoundedLatticeHomA : Type _ := Σ L : Type, Σ _l : CompleteLattice L, BoundedLatticeHom L L
/-- BoundedLatticeHom on the order dual of a complete lattice -/
abbrev JBCompleteBoundedLatticeHomB : Type _ := Σ L : Type, Σ _l : CompleteLattice L, BoundedLatticeHom (OrderDual L) (OrderDual L)
noncomputable abbrev JBCompleteBoundedLatticeHomDual (x : JBCompleteBoundedLatticeHomA) : JBCompleteBoundedLatticeHomB := by
  rcases x with ⟨L, l, f⟩
  exact ⟨L, l, BoundedLatticeHom.dual f⟩
noncomputable abbrev JBCompleteBoundedLatticeHomPrimal (x : JBCompleteBoundedLatticeHomB) : JBCompleteBoundedLatticeHomA := by
  rcases x with ⟨L, l, f⟩
  exact ⟨L, l, BoundedLatticeHom.dual.symm f⟩
/-- top preserving self map on a complete lattice -/
abbrev JBRebundleTopHom : Type _ := Σ L : Type, Σ _l : CompleteLattice L, TopHom L L
noncomputable abbrev JBRebundleTopHomStable (x : JBRebundleTopHom) : Prop := by
  rcases x with ⟨L, l, f⟩
  exact TopHom.comp f (TopHom.id L) = f ∧ ∀ (g : L → L) (h : g = ⇑f), TopHom.copy f g h = f
/-- bottom preserving self map on a complete lattice -/
abbrev JBRebundleBotHom : Type _ := Σ L : Type, Σ _l : CompleteLattice L, BotHom L L
noncomputable abbrev JBRebundleBotHomStable (x : JBRebundleBotHom) : Prop := by
  rcases x with ⟨L, l, f⟩
  exact BotHom.comp f (BotHom.id L) = f ∧ ∀ (g : L → L) (h : g = ⇑f), BotHom.copy f g h = f
/-- bounded order endomorphism on a complete lattice -/
abbrev JBRebundleBoundedOrderHom : Type _ := Σ L : Type, Σ _l : CompleteLattice L, BoundedOrderHom L L
noncomputable abbrev JBRebundleBoundedOrderHomStable (x : JBRebundleBoundedOrderHom) : Prop := by
  rcases x with ⟨L, l, f⟩
  exact BoundedOrderHom.comp f (BoundedOrderHom.id L) = f ∧ ∀ (g : L → L) (h : g = ⇑f), BoundedOrderHom.copy f g h = f
/-- complete meet preserving self map on a complete lattice -/
abbrev JBRebundlesInfHom : Type _ := Σ L : Type, Σ _l : CompleteLattice L, sInfHom L L
noncomputable abbrev JBRebundlesInfHomStable (x : JBRebundlesInfHom) : Prop := by
  rcases x with ⟨L, l, f⟩
  exact sInfHom.comp f (sInfHom.id L) = f ∧ ∀ (g : L → L) (h : g = ⇑f), sInfHom.copy f g h = f
/-- complete join preserving self map on a complete lattice -/
abbrev JBRebundlesSupHom : Type _ := Σ L : Type, Σ _l : CompleteLattice L, sSupHom L L
noncomputable abbrev JBRebundlesSupHomStable (x : JBRebundlesSupHom) : Prop := by
  rcases x with ⟨L, l, f⟩
  exact sSupHom.comp f (sSupHom.id L) = f ∧ ∀ (g : L → L) (h : g = ⇑f), sSupHom.copy f g h = f
/-- complete lattice endomorphism on a complete lattice -/
abbrev JBRebundleCompleteLatticeHom : Type _ := Σ L : Type, Σ _l : CompleteLattice L, CompleteLatticeHom L L
noncomputable abbrev JBRebundleCompleteLatticeHomStable (x : JBRebundleCompleteLatticeHom) : Prop := by
  rcases x with ⟨L, l, f⟩
  exact CompleteLatticeHom.comp f (CompleteLatticeHom.id L) = f ∧ ∀ (g : L → L) (h : g = ⇑f), CompleteLatticeHom.copy f g h = f
/-- meet preserving self map on a complete lattice -/
abbrev JBRebundleInfHom : Type _ := Σ L : Type, Σ _l : CompleteLattice L, InfHom L L
noncomputable abbrev JBRebundleInfHomStable (x : JBRebundleInfHom) : Prop := by
  rcases x with ⟨L, l, f⟩
  exact InfHom.comp f (InfHom.id L) = f ∧ ∀ (g : L → L) (h : g = ⇑f), InfHom.copy f g h = f
/-- join preserving self map on a complete lattice -/
abbrev JBRebundleSupHom : Type _ := Σ L : Type, Σ _l : CompleteLattice L, SupHom L L
noncomputable abbrev JBRebundleSupHomStable (x : JBRebundleSupHom) : Prop := by
  rcases x with ⟨L, l, f⟩
  exact SupHom.comp f (SupHom.id L) = f ∧ ∀ (g : L → L) (h : g = ⇑f), SupHom.copy f g h = f
/-- lattice endomorphism on a complete lattice -/
abbrev JBRebundleLatticeHom : Type _ := Σ L : Type, Σ _l : CompleteLattice L, LatticeHom L L
noncomputable abbrev JBRebundleLatticeHomStable (x : JBRebundleLatticeHom) : Prop := by
  rcases x with ⟨L, l, f⟩
  exact LatticeHom.comp f (LatticeHom.id L) = f ∧ ∀ (g : L → L) (h : g = ⇑f), LatticeHom.copy f g h = f
/-- finite meet preserving self map on a complete lattice -/
abbrev JBRebundleInfTopHom : Type _ := Σ L : Type, Σ _l : CompleteLattice L, InfTopHom L L
noncomputable abbrev JBRebundleInfTopHomStable (x : JBRebundleInfTopHom) : Prop := by
  rcases x with ⟨L, l, f⟩
  exact InfTopHom.comp f (InfTopHom.id L) = f ∧ ∀ (g : L → L) (h : g = ⇑f), InfTopHom.copy f g h = f
/-- finite join preserving self map on a complete lattice -/
abbrev JBRebundleSupBotHom : Type _ := Σ L : Type, Σ _l : CompleteLattice L, SupBotHom L L
noncomputable abbrev JBRebundleSupBotHomStable (x : JBRebundleSupBotHom) : Prop := by
  rcases x with ⟨L, l, f⟩
  exact SupBotHom.comp f (SupBotHom.id L) = f ∧ ∀ (g : L → L) (h : g = ⇑f), SupBotHom.copy f g h = f
/-- bounded lattice endomorphism on a complete lattice -/
abbrev JBRebundleBoundedLatticeHom : Type _ := Σ L : Type, Σ _l : CompleteLattice L, BoundedLatticeHom L L
noncomputable abbrev JBRebundleBoundedLatticeHomStable (x : JBRebundleBoundedLatticeHom) : Prop := by
  rcases x with ⟨L, l, f⟩
  exact BoundedLatticeHom.comp f (BoundedLatticeHom.id L) = f ∧ ∀ (g : L → L) (h : g = ⇑f), BoundedLatticeHom.copy f g h = f
/-- frame endomorphism on a complete lattice -/
abbrev JBRebundleFrameHom : Type _ := Σ L : Type, Σ _l : CompleteLattice L, FrameHom L L
noncomputable abbrev JBRebundleFrameHomStable (x : JBRebundleFrameHom) : Prop := by
  rcases x with ⟨L, l, f⟩
  exact FrameHom.comp f (FrameHom.id L) = f ∧ ∀ (g : L → L) (h : g = ⇑f), FrameHom.copy f g h = f
/-- meet preserving self map on a complete lattice -/
abbrev JBExtendInfHom : Type _ := Σ L : Type, Σ _l : CompleteLattice L, InfHom L L
noncomputable abbrev JBExtendInfHomProperty (x : JBExtendInfHom) : Prop := by
  rcases x with ⟨L, l, f⟩
  exact ∀ x : L, InfHom.withTop f (x : WithTop (L)) = ((f x) : WithTop (L)) ∧ InfHom.withTop' f (x : WithTop (L)) = f x ∧ InfHom.withBot f (x : WithBot (L)) = ((f x) : WithBot (L)) ∧ InfHom.withBot' f (x : WithBot (L)) = f x
/-- join preserving self map on a complete lattice -/
abbrev JBExtendSupHom : Type _ := Σ L : Type, Σ _l : CompleteLattice L, SupHom L L
noncomputable abbrev JBExtendSupHomProperty (x : JBExtendSupHom) : Prop := by
  rcases x with ⟨L, l, f⟩
  exact ∀ x : L, SupHom.withTop f (x : WithTop (L)) = ((f x) : WithTop (L)) ∧ SupHom.withTop' f (x : WithTop (L)) = f x ∧ SupHom.withBot f (x : WithBot (L)) = ((f x) : WithBot (L)) ∧ SupHom.withBot' f (x : WithBot (L)) = f x
/-- lattice endomorphism on a complete lattice -/
abbrev JBExtendLatticeHom : Type _ := Σ L : Type, Σ _l : CompleteLattice L, LatticeHom L L
noncomputable abbrev JBExtendLatticeHomProperty (x : JBExtendLatticeHom) : Prop := by
  rcases x with ⟨L, l, f⟩
  exact ∀ x : L, LatticeHom.withTop f (x : WithTop (L)) = ((f x) : WithTop (L)) ∧ LatticeHom.withTop' f (x : WithTop (L)) = f x ∧ LatticeHom.withBot f (x : WithBot (L)) = ((f x) : WithBot (L)) ∧ LatticeHom.withBot' f (x : WithBot (L)) = f x ∧ LatticeHom.withTopWithBot f ((x : WithBot (L)) : WithTop (WithBot (L))) = (((f x) : WithBot (L)) : WithTop (WithBot (L))) ∧ LatticeHom.withTopWithBot' f ((x : WithBot (L)) : WithTop (WithBot (L))) = f x ∧ LatticeHom.withBotWithTop f ((x : WithTop (L)) : WithBot (WithTop (L))) = (((f x) : WithTop (L)) : WithBot (WithTop (L))) ∧ LatticeHom.withBotWithTop' f ((x : WithTop (L)) : WithBot (WithTop (L))) = f x
/-- a pair of elements of a complete lattice -/
abbrev JBProductBounds : Type _ := Σ L : Type, Σ _l : CompleteLattice L, L × L
noncomputable abbrev JBProductBoundsProperty (x : JBProductBounds) : Prop := by
  rcases x with ⟨L, l, x, y⟩
  exact supsSupHom (x,y) = LatticeHom.fst (x,y) ⊔ LatticeHom.snd (x,y) ∧ infsInfHom (x,y) = LatticeHom.fst (x,y) ⊓ LatticeHom.snd (x,y)
/-- a constant value and an evaluation point in a complete lattice -/
abbrev JBProductConstant : Type _ := Σ L : Type, Σ _l : CompleteLattice L, L × L
noncomputable abbrev JBProductConstantProperty (x : JBProductConstant) : Prop := by
  rcases x with ⟨L, l, x, y⟩
  exact SupHom.const (α := L) x y = x ∧ InfHom.const (α := L) x y = x ∧ Pi.evalLatticeHom (α := fun _ : L => L) y (fun _ => x) = x
/-- a map between two types -/
abbrev JBImageConnection : Type _ := Σ A : Type, Σ B : Type, A → B
noncomputable abbrev JBImageConnectionProperty (x : JBImageConnection) : Prop := by
  rcases x with ⟨A,B,f⟩
  exact ∀ (S : Set A) (T : Set B), sSupHom.setImage f S ⊆ T ↔ S ⊆ CompleteLatticeHom.setPreimage f T
/-- a predicate on a complete lattice -/
abbrev JBSublatticeMaps : Type _ := Σ L : Type, Σ _l : CompleteLattice L, L → Prop
noncomputable abbrev JBSublatticeMapsProperty (x : JBSublatticeMaps) : Prop := by
  rcases x with ⟨L, l, P⟩
  exact ∀ (b : P ⊥) (t : P ⊤) (s : ∀ ⦃x y : L⦄, P x → P y → P (x ⊔ y)) (i : ∀ ⦃x y : L⦄, P x → P y → P (x ⊓ y)) (x : Subtype P), SupHom.subtypeVal s x = x.val ∧ InfHom.subtypeVal i x = x.val ∧ SupBotHom.subtypeVal b s x = x.val ∧ InfTopHom.subtypeVal t i x = x.val ∧ LatticeHom.subtypeVal s i x = x.val ∧ BoundedLatticeHom.subtypeVal b t s i x = x.val
/-- bounded lattice endomorphism on a complete lattice -/
abbrev JBForgetBoundedLatticeHom : Type _ := Σ L : Type, Σ _l : CompleteLattice L, BoundedLatticeHom L L
noncomputable abbrev JBForgetBoundedLatticeHomProperty (x : JBForgetBoundedLatticeHom) : Prop := by
  rcases x with ⟨L, l, f⟩
  exact ∀ x : L, BoundedLatticeHom.toBoundedOrderHom f x = f x ∧ BoundedLatticeHom.toInfTopHom f x = f x ∧ BoundedLatticeHom.toSupBotHom f x = f x
/-- complete lattice endomorphism on a complete lattice -/
abbrev JBForgetCompleteLatticeHom : Type _ := Σ L : Type, Σ _l : CompleteLattice L, CompleteLatticeHom L L
noncomputable abbrev JBForgetCompleteLatticeHomProperty (x : JBForgetCompleteLatticeHom) : Prop := by
  rcases x with ⟨L, l, f⟩
  exact ∀ x : L, CompleteLatticeHom.toBoundedLatticeHom f x = f x ∧ CompleteLatticeHom.tosSupHom f x = f x
/-- frame endomorphism on a complete lattice -/
abbrev JBForgetFrameHom : Type _ := Σ L : Type, Σ _l : CompleteLattice L, FrameHom L L
noncomputable abbrev JBForgetFrameHomProperty (x : JBForgetFrameHom) : Prop := by
  rcases x with ⟨L, l, f⟩
  exact ∀ x : L, FrameHom.toLatticeHom f x = f x
/-- finite meet preserving self map on a complete lattice -/
abbrev JBForgetInfTopHom : Type _ := Σ L : Type, Σ _l : CompleteLattice L, InfTopHom L L
noncomputable abbrev JBForgetInfTopHomProperty (x : JBForgetInfTopHom) : Prop := by
  rcases x with ⟨L, l, f⟩
  exact ∀ x : L, InfTopHom.toTopHom f x = f x
/-- finite join preserving self map on a complete lattice -/
abbrev JBForgetSupBotHom : Type _ := Σ L : Type, Σ _l : CompleteLattice L, SupBotHom L L
noncomputable abbrev JBForgetSupBotHomProperty (x : JBForgetSupBotHom) : Prop := by
  rcases x with ⟨L, l, f⟩
  exact ∀ x : L, SupBotHom.toBotHom f x = f x
/-- bounded order endomorphism on a complete lattice -/
abbrev JBForgetBoundedOrderHom : Type _ := Σ L : Type, Σ _l : CompleteLattice L, BoundedOrderHom L L
noncomputable abbrev JBForgetBoundedOrderHomProperty (x : JBForgetBoundedOrderHom) : Prop := by
  rcases x with ⟨L, l, f⟩
  exact ∀ x : L, BoundedOrderHom.toBotHom f x = f x ∧ BoundedOrderHom.toTopHom f x = f x
/-- a monotone endomorphism of a complete lattice -/
abbrev JBOrderRelEquiv : Type _ := Σ L : Type, Σ _l : CompleteLattice L, OrderHom L L
noncomputable abbrev JBOrderRelEquivProperty (x : JBOrderRelEquiv) : Prop := by
  rcases x with ⟨L, l, f⟩
  exact (OrderHom.equivRelHom L L).symm (OrderHom.equivRelHom L L f) = f
/-- a strictly monotone self map on a complete lattice -/
abbrev JBStrictRelMap : Type _ := Σ L : Type, Σ _l : CompleteLattice L, @RelHom L L (· < ·) (· < ·)
noncomputable abbrev JBStrictRelMapProperty (x : JBStrictRelMap) : Prop := by
  rcases x with ⟨L, l, f⟩
  exact ∀ x : L, RelHom.toOrderHom f x = f x
/-- an order automorphism of a complete lattice -/
abbrev JBOrderIsoMapViews : Type _ := Σ L : Type, Σ _l : CompleteLattice L, OrderIso L L
noncomputable abbrev JBOrderIsoMapViewsProperty (x : JBOrderIsoMapViews) : Prop := by
  rcases x with ⟨L, l, f⟩
  exact ∀ x : L, CompleteLatticeHom.OrderIso.toCompleteLatticeHom f x = f x ∧ TopHomClass.toTopHom f x = f x ∧ BotHomClass.toBotHom f x = f x ∧ BoundedOrderHomClass.toBoundedOrderHom f x = f x
/-- a monotone self map of a linear order -/
abbrev JBLinearOrderViews : Type _ := Σ L : Type, Σ _l : LinearOrder L, OrderHom L L
noncomputable abbrev JBLinearOrderViewsProperty (x : JBLinearOrderViews) : Prop := by
  rcases x with ⟨L, l, f⟩
  exact ∀ x : L, OrderHomClass.toLatticeHom L L f x = f x
/-- an order isomorphism between objects of PartOrd -/
abbrev JBIsoOfPartOrd : Type _ := Σ X : PartOrd.{0}, Σ Y : PartOrd.{0}, OrderIso X Y
noncomputable abbrev JBIsoOfPartOrdProperty (x : JBIsoOfPartOrd) : Prop := by
  rcases x with ⟨X,Y,f⟩
  exact CategoryTheory.CategoryStruct.comp (PartOrd.Iso.mk (α := X) (β := Y) f).hom (PartOrd.Iso.mk (α := X) (β := Y) f).inv = CategoryTheory.CategoryStruct.id _ ∧ CategoryTheory.CategoryStruct.comp (PartOrd.dualEquiv.unitIso.app X).hom (PartOrd.dualEquiv.unitIso.app X).inv = CategoryTheory.CategoryStruct.id _
/-- an order isomorphism between objects of Preord -/
abbrev JBIsoOfPreord : Type _ := Σ X : Preord.{0}, Σ Y : Preord.{0}, OrderIso X Y
noncomputable abbrev JBIsoOfPreordProperty (x : JBIsoOfPreord) : Prop := by
  rcases x with ⟨X,Y,f⟩
  exact CategoryTheory.CategoryStruct.comp (Preord.Iso.mk (α := X) (β := Y) f).hom (Preord.Iso.mk (α := X) (β := Y) f).inv = CategoryTheory.CategoryStruct.id _ ∧ CategoryTheory.CategoryStruct.comp (Preord.dualEquiv.unitIso.app X).hom (Preord.dualEquiv.unitIso.app X).inv = CategoryTheory.CategoryStruct.id _
/-- an order isomorphism between objects of PartOrdEmb -/
abbrev JBIsoOfPartOrdEmb : Type _ := Σ X : PartOrdEmb.{0}, Σ Y : PartOrdEmb.{0}, OrderIso X Y
noncomputable abbrev JBIsoOfPartOrdEmbProperty (x : JBIsoOfPartOrdEmb) : Prop := by
  rcases x with ⟨X,Y,f⟩
  exact CategoryTheory.CategoryStruct.comp (PartOrdEmb.Iso.mk (α := X) (β := Y) f).hom (PartOrdEmb.Iso.mk (α := X) (β := Y) f).inv = CategoryTheory.CategoryStruct.id _ ∧ CategoryTheory.CategoryStruct.comp (PartOrdEmb.dualEquiv.unitIso.app X).hom (PartOrdEmb.dualEquiv.unitIso.app X).inv = CategoryTheory.CategoryStruct.id _
/-- an order isomorphism between objects of LinOrd -/
abbrev JBIsoOfLinOrd : Type _ := Σ X : LinOrd.{0}, Σ Y : LinOrd.{0}, OrderIso X Y
noncomputable abbrev JBIsoOfLinOrdProperty (x : JBIsoOfLinOrd) : Prop := by
  rcases x with ⟨X,Y,f⟩
  exact CategoryTheory.CategoryStruct.comp (LinOrd.Iso.mk (α := X) (β := Y) f).hom (LinOrd.Iso.mk (α := X) (β := Y) f).inv = CategoryTheory.CategoryStruct.id _ ∧ CategoryTheory.CategoryStruct.comp (LinOrd.dualEquiv.unitIso.app X).hom (LinOrd.dualEquiv.unitIso.app X).inv = CategoryTheory.CategoryStruct.id _
/-- an order isomorphism between objects of Lat -/
abbrev JBIsoOfLat : Type _ := Σ X : Lat.{0}, Σ Y : Lat.{0}, OrderIso X Y
noncomputable abbrev JBIsoOfLatProperty (x : JBIsoOfLat) : Prop := by
  rcases x with ⟨X,Y,f⟩
  exact CategoryTheory.CategoryStruct.comp (Lat.Iso.mk (α := X) (β := Y) f).hom (Lat.Iso.mk (α := X) (β := Y) f).inv = CategoryTheory.CategoryStruct.id _ ∧ CategoryTheory.CategoryStruct.comp (Lat.dualEquiv.unitIso.app X).hom (Lat.dualEquiv.unitIso.app X).inv = CategoryTheory.CategoryStruct.id _
/-- an order isomorphism between objects of BddLat -/
abbrev JBIsoOfBddLat : Type _ := Σ X : BddLat.{0}, Σ Y : BddLat.{0}, OrderIso X Y
noncomputable abbrev JBIsoOfBddLatProperty (x : JBIsoOfBddLat) : Prop := by
  rcases x with ⟨X,Y,f⟩
  exact CategoryTheory.CategoryStruct.comp (BddLat.Iso.mk (α := X) (β := Y) f).hom (BddLat.Iso.mk (α := X) (β := Y) f).inv = CategoryTheory.CategoryStruct.id _ ∧ CategoryTheory.CategoryStruct.comp (BddLat.dualEquiv.unitIso.app X).hom (BddLat.dualEquiv.unitIso.app X).inv = CategoryTheory.CategoryStruct.id _
/-- an order isomorphism between objects of BddOrd -/
abbrev JBIsoOfBddOrd : Type _ := Σ X : BddOrd.{0}, Σ Y : BddOrd.{0}, OrderIso X Y
noncomputable abbrev JBIsoOfBddOrdProperty (x : JBIsoOfBddOrd) : Prop := by
  rcases x with ⟨X,Y,f⟩
  exact CategoryTheory.CategoryStruct.comp (BddOrd.Iso.mk (α := X) (β := Y) f).hom (BddOrd.Iso.mk (α := X) (β := Y) f).inv = CategoryTheory.CategoryStruct.id _ ∧ CategoryTheory.CategoryStruct.comp (BddOrd.dualEquiv.unitIso.app X).hom (BddOrd.dualEquiv.unitIso.app X).inv = CategoryTheory.CategoryStruct.id _
/-- an order isomorphism between objects of DistLat -/
abbrev JBIsoOfDistLat : Type _ := Σ X : DistLat.{0}, Σ Y : DistLat.{0}, OrderIso X Y
noncomputable abbrev JBIsoOfDistLatProperty (x : JBIsoOfDistLat) : Prop := by
  rcases x with ⟨X,Y,f⟩
  exact CategoryTheory.CategoryStruct.comp (DistLat.Iso.mk (α := X) (β := Y) f).hom (DistLat.Iso.mk (α := X) (β := Y) f).inv = CategoryTheory.CategoryStruct.id _ ∧ CategoryTheory.CategoryStruct.comp (DistLat.dualEquiv.unitIso.app X).hom (DistLat.dualEquiv.unitIso.app X).inv = CategoryTheory.CategoryStruct.id _
/-- an order isomorphism between objects of BddDistLat -/
abbrev JBIsoOfBddDistLat : Type _ := Σ X : BddDistLat.{0}, Σ Y : BddDistLat.{0}, OrderIso X Y
noncomputable abbrev JBIsoOfBddDistLatProperty (x : JBIsoOfBddDistLat) : Prop := by
  rcases x with ⟨X,Y,f⟩
  exact CategoryTheory.CategoryStruct.comp (BddDistLat.Iso.mk (α := X) (β := Y) f).hom (BddDistLat.Iso.mk (α := X) (β := Y) f).inv = CategoryTheory.CategoryStruct.id _ ∧ CategoryTheory.CategoryStruct.comp (BddDistLat.dualEquiv.unitIso.app X).hom (BddDistLat.dualEquiv.unitIso.app X).inv = CategoryTheory.CategoryStruct.id _
/-- an order isomorphism between objects of BoolAlg -/
abbrev JBIsoOfBoolAlg : Type _ := Σ X : BoolAlg.{0}, Σ Y : BoolAlg.{0}, OrderIso X Y
noncomputable abbrev JBIsoOfBoolAlgProperty (x : JBIsoOfBoolAlg) : Prop := by
  rcases x with ⟨X,Y,f⟩
  exact CategoryTheory.CategoryStruct.comp (BoolAlg.Iso.mk (α := X) (β := Y) f).hom (BoolAlg.Iso.mk (α := X) (β := Y) f).inv = CategoryTheory.CategoryStruct.id _ ∧ CategoryTheory.CategoryStruct.comp (BoolAlg.dualEquiv.unitIso.app X).hom (BoolAlg.dualEquiv.unitIso.app X).inv = CategoryTheory.CategoryStruct.id _
/-- an order isomorphism between objects of CompleteLat -/
abbrev JBIsoOfCompleteLat : Type _ := Σ X : CompleteLat.{0}, Σ Y : CompleteLat.{0}, OrderIso X Y
noncomputable abbrev JBIsoOfCompleteLatProperty (x : JBIsoOfCompleteLat) : Prop := by
  rcases x with ⟨X,Y,f⟩
  exact CategoryTheory.CategoryStruct.comp (CompleteLat.Iso.mk (α := X) (β := Y) f).hom (CompleteLat.Iso.mk (α := X) (β := Y) f).inv = CategoryTheory.CategoryStruct.id _ ∧ CategoryTheory.CategoryStruct.comp (CompleteLat.dualEquiv.unitIso.app X).hom (CompleteLat.dualEquiv.unitIso.app X).inv = CategoryTheory.CategoryStruct.id _
/-- an order isomorphism between objects of FinPartOrd -/
abbrev JBIsoOfFinPartOrd : Type _ := Σ X : FinPartOrd.{0}, Σ Y : FinPartOrd.{0}, OrderIso X Y
noncomputable abbrev JBIsoOfFinPartOrdProperty (x : JBIsoOfFinPartOrd) : Prop := by
  rcases x with ⟨X,Y,f⟩
  exact CategoryTheory.CategoryStruct.comp (FinPartOrd.Iso.mk (α := X) (β := Y) f).hom (FinPartOrd.Iso.mk (α := X) (β := Y) f).inv = CategoryTheory.CategoryStruct.id _ ∧ CategoryTheory.CategoryStruct.comp (FinPartOrd.dualEquiv.unitIso.app X).hom (FinPartOrd.dualEquiv.unitIso.app X).inv = CategoryTheory.CategoryStruct.id _
/-- an order isomorphism between objects of FinBddDistLat -/
abbrev JBIsoOfFinBddDistLat : Type _ := Σ X : FinBddDistLat.{0}, Σ Y : FinBddDistLat.{0}, OrderIso X Y
noncomputable abbrev JBIsoOfFinBddDistLatProperty (x : JBIsoOfFinBddDistLat) : Prop := by
  rcases x with ⟨X,Y,f⟩
  exact CategoryTheory.CategoryStruct.comp (FinBddDistLat.Iso.mk (α := X) (β := Y) f).hom (FinBddDistLat.Iso.mk (α := X) (β := Y) f).inv = CategoryTheory.CategoryStruct.id _ ∧ CategoryTheory.CategoryStruct.comp (FinBddDistLat.dualEquiv.unitIso.app X).hom (FinBddDistLat.dualEquiv.unitIso.app X).inv = CategoryTheory.CategoryStruct.id _
/-- an order isomorphism between objects of FinBoolAlg -/
abbrev JBIsoOfFinBoolAlg : Type _ := Σ X : FinBoolAlg.{0}, Σ Y : FinBoolAlg.{0}, OrderIso X Y
noncomputable abbrev JBIsoOfFinBoolAlgProperty (x : JBIsoOfFinBoolAlg) : Prop := by
  rcases x with ⟨X,Y,f⟩
  exact CategoryTheory.CategoryStruct.comp (FinBoolAlg.Iso.mk (α := X) (β := Y) f).hom (FinBoolAlg.Iso.mk (α := X) (β := Y) f).inv = CategoryTheory.CategoryStruct.id _ ∧ CategoryTheory.CategoryStruct.comp (FinBoolAlg.dualEquiv.unitIso.app X).hom (FinBoolAlg.dualEquiv.unitIso.app X).inv = CategoryTheory.CategoryStruct.id _
/-- an order isomorphism between objects of NonemptyFinLinOrd -/
abbrev JBIsoOfNonemptyFinLinOrd : Type _ := Σ X : NonemptyFinLinOrd.{0}, Σ Y : NonemptyFinLinOrd.{0}, OrderIso X Y
noncomputable abbrev JBIsoOfNonemptyFinLinOrdProperty (x : JBIsoOfNonemptyFinLinOrd) : Prop := by
  rcases x with ⟨X,Y,f⟩
  exact CategoryTheory.CategoryStruct.comp (NonemptyFinLinOrd.Iso.mk (α := X) (β := Y) f).hom (NonemptyFinLinOrd.Iso.mk (α := X) (β := Y) f).inv = CategoryTheory.CategoryStruct.id _ ∧ CategoryTheory.CategoryStruct.comp (NonemptyFinLinOrd.dualEquiv.unitIso.app X).hom (NonemptyFinLinOrd.dualEquiv.unitIso.app X).inv = CategoryTheory.CategoryStruct.id _
/-- an order isomorphism between objects of Frm -/
abbrev JBIsoOfFrm : Type _ := Σ X : Frm.{0}, Σ Y : Frm.{0}, OrderIso X Y
noncomputable abbrev JBIsoOfFrmProperty (x : JBIsoOfFrm) : Prop := by
  rcases x with ⟨X,Y,f⟩
  exact CategoryTheory.CategoryStruct.comp (Frm.Iso.mk (α := X) (β := Y) f).hom (Frm.Iso.mk (α := X) (β := Y) f).inv = CategoryTheory.CategoryStruct.id _
/-- an order isomorphism between objects of HeytAlg -/
abbrev JBIsoOfHeytAlg : Type _ := Σ X : HeytAlg.{0}, Σ Y : HeytAlg.{0}, OrderIso X Y
noncomputable abbrev JBIsoOfHeytAlgProperty (x : JBIsoOfHeytAlg) : Prop := by
  rcases x with ⟨X,Y,f⟩
  exact CategoryTheory.CategoryStruct.comp (HeytAlg.Iso.mk (α := X) (β := Y) f).hom (HeytAlg.Iso.mk (α := X) (β := Y) f).inv = CategoryTheory.CategoryStruct.id _
/-- an order isomorphism between objects of SemilatInfCat -/
abbrev JBIsoOfSemilatInfCat : Type _ := Σ X : SemilatInfCat.{0}, Σ Y : SemilatInfCat.{0}, OrderIso X Y
noncomputable abbrev JBIsoOfSemilatInfCatProperty (x : JBIsoOfSemilatInfCat) : Prop := by
  rcases x with ⟨X,Y,f⟩
  exact CategoryTheory.CategoryStruct.comp (SemilatInfCat.Iso.mk (α := X) (β := Y) f).hom (SemilatInfCat.Iso.mk (α := X) (β := Y) f).inv = CategoryTheory.CategoryStruct.id _
/-- an order isomorphism between objects of SemilatSupCat -/
abbrev JBIsoOfSemilatSupCat : Type _ := Σ X : SemilatSupCat.{0}, Σ Y : SemilatSupCat.{0}, OrderIso X Y
noncomputable abbrev JBIsoOfSemilatSupCatProperty (x : JBIsoOfSemilatSupCat) : Prop := by
  rcases x with ⟨X,Y,f⟩
  exact CategoryTheory.CategoryStruct.comp (SemilatSupCat.Iso.mk (α := X) (β := Y) f).hom (SemilatSupCat.Iso.mk (α := X) (β := Y) f).inv = CategoryTheory.CategoryStruct.id _
/-- an arrow in PartOrd -/
abbrev JBCompositionPartOrd : Type _ := Σ X : PartOrd.{0}, Σ Y : PartOrd.{0}, Quiver.Hom X Y
noncomputable abbrev JBCompositionPartOrdProperty (x : JBCompositionPartOrd) : Prop := by
  rcases x with ⟨X,Y,f⟩
  exact ∀ (Z : PartOrd.{0}) (g : Quiver.Hom Y Z) (x : X), PartOrd.Hom.Simps.hom X Z (CategoryTheory.CategoryStruct.comp f g) x = PartOrd.Hom.Simps.hom Y Z g (PartOrd.Hom.hom f x)
/-- an arrow in Preord -/
abbrev JBCompositionPreord : Type _ := Σ X : Preord.{0}, Σ Y : Preord.{0}, Quiver.Hom X Y
noncomputable abbrev JBCompositionPreordProperty (x : JBCompositionPreord) : Prop := by
  rcases x with ⟨X,Y,f⟩
  exact ∀ (Z : Preord.{0}) (g : Quiver.Hom Y Z) (x : X), Preord.Hom.Simps.hom X Z (CategoryTheory.CategoryStruct.comp f g) x = Preord.Hom.Simps.hom Y Z g (Preord.Hom.hom f x)
/-- an arrow in PartOrdEmb -/
abbrev JBCompositionPartOrdEmb : Type _ := Σ X : PartOrdEmb.{0}, Σ Y : PartOrdEmb.{0}, Quiver.Hom X Y
noncomputable abbrev JBCompositionPartOrdEmbProperty (x : JBCompositionPartOrdEmb) : Prop := by
  rcases x with ⟨X,Y,f⟩
  exact ∀ (Z : PartOrdEmb.{0}) (g : Quiver.Hom Y Z) (x : X), PartOrdEmb.Hom.Simps.hom X Z (CategoryTheory.CategoryStruct.comp f g) x = PartOrdEmb.Hom.Simps.hom Y Z g (PartOrdEmb.Hom.hom f x)
/-- an arrow in LinOrd -/
abbrev JBCompositionLinOrd : Type _ := Σ X : LinOrd.{0}, Σ Y : LinOrd.{0}, Quiver.Hom X Y
noncomputable abbrev JBCompositionLinOrdProperty (x : JBCompositionLinOrd) : Prop := by
  rcases x with ⟨X,Y,f⟩
  exact ∀ (Z : LinOrd.{0}) (g : Quiver.Hom Y Z) (x : X), LinOrd.Hom.Simps.hom X Z (CategoryTheory.CategoryStruct.comp f g) x = LinOrd.Hom.Simps.hom Y Z g (LinOrd.Hom.hom f x)
/-- an arrow in Lat -/
abbrev JBCompositionLat : Type _ := Σ X : Lat.{0}, Σ Y : Lat.{0}, Quiver.Hom X Y
noncomputable abbrev JBCompositionLatProperty (x : JBCompositionLat) : Prop := by
  rcases x with ⟨X,Y,f⟩
  exact ∀ (Z : Lat.{0}) (g : Quiver.Hom Y Z) (x : X), Lat.Hom.Simps.hom X Z (CategoryTheory.CategoryStruct.comp f g) x = Lat.Hom.Simps.hom Y Z g (Lat.Hom.hom f x)
/-- an arrow in BddLat -/
abbrev JBCompositionBddLat : Type _ := Σ X : BddLat.{0}, Σ Y : BddLat.{0}, Quiver.Hom X Y
noncomputable abbrev JBCompositionBddLatProperty (x : JBCompositionBddLat) : Prop := by
  rcases x with ⟨X,Y,f⟩
  exact ∀ (Z : BddLat.{0}) (g : Quiver.Hom Y Z) (x : X), BddLat.Hom.Simps.hom X Z (CategoryTheory.CategoryStruct.comp f g) x = BddLat.Hom.Simps.hom Y Z g (BddLat.Hom.hom f x)
/-- an arrow in BddOrd -/
abbrev JBCompositionBddOrd : Type _ := Σ X : BddOrd.{0}, Σ Y : BddOrd.{0}, Quiver.Hom X Y
noncomputable abbrev JBCompositionBddOrdProperty (x : JBCompositionBddOrd) : Prop := by
  rcases x with ⟨X,Y,f⟩
  exact ∀ (Z : BddOrd.{0}) (g : Quiver.Hom Y Z) (x : X), BddOrd.Hom.Simps.hom X Z (CategoryTheory.CategoryStruct.comp f g) x = BddOrd.Hom.Simps.hom Y Z g (BddOrd.Hom.hom f x)
/-- an arrow in DistLat -/
abbrev JBCompositionDistLat : Type _ := Σ X : DistLat.{0}, Σ Y : DistLat.{0}, Quiver.Hom X Y
noncomputable abbrev JBCompositionDistLatProperty (x : JBCompositionDistLat) : Prop := by
  rcases x with ⟨X,Y,f⟩
  exact ∀ (Z : DistLat.{0}) (g : Quiver.Hom Y Z) (x : X), DistLat.Hom.Simps.hom X Z (CategoryTheory.CategoryStruct.comp f g) x = DistLat.Hom.Simps.hom Y Z g (DistLat.Hom.hom f x)
/-- an arrow in BddDistLat -/
abbrev JBCompositionBddDistLat : Type _ := Σ X : BddDistLat.{0}, Σ Y : BddDistLat.{0}, Quiver.Hom X Y
noncomputable abbrev JBCompositionBddDistLatProperty (x : JBCompositionBddDistLat) : Prop := by
  rcases x with ⟨X,Y,f⟩
  exact ∀ (Z : BddDistLat.{0}) (g : Quiver.Hom Y Z) (x : X), BddDistLat.Hom.Simps.hom X Z (CategoryTheory.CategoryStruct.comp f g) x = BddDistLat.Hom.Simps.hom Y Z g (BddDistLat.Hom.hom f x)
/-- an arrow in BoolAlg -/
abbrev JBCompositionBoolAlg : Type _ := Σ X : BoolAlg.{0}, Σ Y : BoolAlg.{0}, Quiver.Hom X Y
noncomputable abbrev JBCompositionBoolAlgProperty (x : JBCompositionBoolAlg) : Prop := by
  rcases x with ⟨X,Y,f⟩
  exact ∀ (Z : BoolAlg.{0}) (g : Quiver.Hom Y Z) (x : X), BoolAlg.Hom.Simps.hom X Z (CategoryTheory.CategoryStruct.comp f g) x = BoolAlg.Hom.Simps.hom Y Z g (BoolAlg.Hom.hom f x)
/-- an arrow in FinBddDistLat -/
abbrev JBCompositionFinBddDistLat : Type _ := Σ X : FinBddDistLat.{0}, Σ Y : FinBddDistLat.{0}, Quiver.Hom X Y
noncomputable abbrev JBCompositionFinBddDistLatProperty (x : JBCompositionFinBddDistLat) : Prop := by
  rcases x with ⟨X,Y,f⟩
  exact ∀ (Z : FinBddDistLat.{0}) (g : Quiver.Hom Y Z) (x : X), FinBddDistLat.Hom.Simps.hom X Z (CategoryTheory.CategoryStruct.comp f g) x = FinBddDistLat.Hom.Simps.hom Y Z g (f x)
/-- an arrow in Frm -/
abbrev JBCompositionFrm : Type _ := Σ X : Frm.{0}, Σ Y : Frm.{0}, Quiver.Hom X Y
noncomputable abbrev JBCompositionFrmProperty (x : JBCompositionFrm) : Prop := by
  rcases x with ⟨X,Y,f⟩
  exact ∀ (Z : Frm.{0}) (g : Quiver.Hom Y Z) (x : X), Frm.Hom.Simps.hom X Z (CategoryTheory.CategoryStruct.comp f g) x = Frm.Hom.Simps.hom Y Z g (Frm.Hom.hom f x)
/-- an arrow in HeytAlg -/
abbrev JBCompositionHeytAlg : Type _ := Σ X : HeytAlg.{0}, Σ Y : HeytAlg.{0}, Quiver.Hom X Y
noncomputable abbrev JBCompositionHeytAlgProperty (x : JBCompositionHeytAlg) : Prop := by
  rcases x with ⟨X,Y,f⟩
  exact ∀ (Z : HeytAlg.{0}) (g : Quiver.Hom Y Z) (x : X), HeytAlg.Hom.Simps.hom X Z (CategoryTheory.CategoryStruct.comp f g) x = HeytAlg.Hom.Simps.hom Y Z g (HeytAlg.Hom.hom f x)
/-- an object of Preord -/
abbrev JBDualityComparisonPreord : Type _ := Preord.{0}
noncomputable abbrev JBDualityComparisonPreordProperty (x : JBDualityComparisonPreord) : Prop := by
  let X := x
  exact CategoryTheory.CategoryStruct.comp (preordToPartOrdCompToDualIsoToDualCompPreordToPartOrd.app X).hom (preordToPartOrdCompToDualIsoToDualCompPreordToPartOrd.app X).inv = CategoryTheory.CategoryStruct.id _
/-- an object of Lat -/
abbrev JBDualityComparisonLat : Type _ := Lat.{0}
noncomputable abbrev JBDualityComparisonLatProperty (x : JBDualityComparisonLat) : Prop := by
  let X := x
  exact CategoryTheory.CategoryStruct.comp (latToBddLatCompDualIsoDualCompLatToBddLat.app X).hom (latToBddLatCompDualIsoDualCompLatToBddLat.app X).inv = CategoryTheory.CategoryStruct.id _
/-- an object of NonemptyFinLinOrd -/
abbrev JBDualityComparisonNonemptyFinLinOrd : Type _ := NonemptyFinLinOrd.{0}
noncomputable abbrev JBDualityComparisonNonemptyFinLinOrdProperty (x : JBDualityComparisonNonemptyFinLinOrd) : Prop := by
  let X := x
  exact CategoryTheory.CategoryStruct.comp (nonemptyFinLinOrdDualCompForgetToFinPartOrd.app X).hom (nonemptyFinLinOrdDualCompForgetToFinPartOrd.app X).inv = CategoryTheory.CategoryStruct.id _
/-- an object of SemilatSupCat -/
abbrev JBDualityComparisonSemilatSupCat : Type _ := SemilatSupCat.{0}
noncomputable abbrev JBDualityComparisonSemilatSupCatProperty (x : JBDualityComparisonSemilatSupCat) : Prop := by
  let X := x
  exact CategoryTheory.CategoryStruct.comp (SemilatSupCatEquivSemilatInfCat.unitIso.app X).hom (SemilatSupCatEquivSemilatInfCat.unitIso.app X).inv = CategoryTheory.CategoryStruct.id _
/-- an object of Preord -/
abbrev JBOrderFunctorPreord : Type _ := Preord.{0}
noncomputable abbrev JBOrderFunctorPreordProperty (x : JBOrderFunctorPreord) : Prop := by
  let X := x
  exact preordToCat.{0}.map (CategoryTheory.CategoryStruct.id X) = CategoryTheory.CategoryStruct.id _
/-- an object of PartOrd -/
abbrev JBOrderFunctorPartOrd : Type _ := PartOrd.{0}
noncomputable abbrev JBOrderFunctorPartOrdProperty (x : JBOrderFunctorPartOrd) : Prop := by
  let X := x
  exact PartOrd.uliftFunctor.{0,0}.map (CategoryTheory.CategoryStruct.id X) = CategoryTheory.CategoryStruct.id _
/-- an object of Type -/
abbrev JBOrderFunctorType : Type _ := Type
noncomputable abbrev JBOrderFunctorTypeProperty (x : JBOrderFunctorType) : Prop := by
  let X := x
  exact typeToBoolAlgOp.{0}.map (CategoryTheory.CategoryStruct.id X) = CategoryTheory.CategoryStruct.id _
/-- an object of FintypeCat -/
abbrev JBOrderFunctorFintypeCat : Type _ := FintypeCat.{0}
noncomputable abbrev JBOrderFunctorFintypeCatProperty (x : JBOrderFunctorFintypeCat) : Prop := by
  let X := x
  exact fintypeToFinBoolAlgOp.{0}.map (CategoryTheory.CategoryStruct.id X) = CategoryTheory.CategoryStruct.id _
/-- an isomorphism in the category of partially ordered sets and embeddings -/
abbrev JBEmbeddingIsoComparison : Type _ := Σ X : PartOrdEmb.{0}, Σ Y : PartOrdEmb.{0}, CategoryTheory.Iso X Y
noncomputable abbrev JBEmbeddingIsoComparisonProperty (x : JBEmbeddingIsoComparison) : Prop := by
  rcases x with ⟨X,Y,f⟩
  exact PartOrdEmb.orderIsoEquivIso.symm (PartOrdEmb.orderIsoOfIso f) = f
/-- a family of subsets of a partially ordered set -/
abbrev JBDirectedUnion : Type _ := Σ X : PartOrdEmb.{0}, Set X → Prop
noncomputable abbrev JBDirectedUnionProperty (x : JBDirectedUnion) : Prop := by
  rcases x with ⟨X,P⟩
  exact ∀ [IsDirectedOrder (Subtype P)] [Nonempty (Subtype P)] (h : ∀ a : X, ∃ J : Set X, P J ∧ a ∈ J) (c : CategoryTheory.Limits.Cocone (PartOrdEmb.functorOfPredicateSet P)) (j : Subtype P), CategoryTheory.CategoryStruct.comp ((PartOrdEmb.coconeOfPredicateSet P).ι.app j) ((PartOrdEmb.isColimitOfPredicateSet P h).desc c) = c.ι.app j
/-- a family of omega complete partial orders -/
abbrev JBOmegaProductTest : Type _ := Σ I : Type, I → ωCPO.{0}
noncomputable abbrev JBOmegaProductTestProperty (x : JBOmegaProductTest) : Prop := by
  rcases x with ⟨I,F⟩
  exact ∀ (c : CategoryTheory.Limits.Fan F) (i : I), CategoryTheory.CategoryStruct.comp ((ωCPO.HasProducts.isProduct I F).lift c) ((ωCPO.HasProducts.product F).π.app ⟨i⟩) = c.π.app ⟨i⟩
/-- two continuous maps of omega complete partial orders -/
abbrev JBOmegaEqualizerTest : Type _ := Σ X : ωCPO.{0}, Σ Y : ωCPO.{0}, Quiver.Hom X Y × Quiver.Hom X Y
noncomputable abbrev JBOmegaEqualizerTestProperty (x : JBOmegaEqualizerTest) : Prop := by
  rcases x with ⟨X,Y,f,g⟩
  exact ∀ c : CategoryTheory.Limits.Fork f g, CategoryTheory.CategoryStruct.comp ((ωCPO.HasEqualizers.isEqualizer f g).lift c) ((ωCPO.HasEqualizers.equalizer f g).ι) = c.ι ∧ CategoryTheory.CategoryStruct.comp ((ωCPO.HasEqualizers.isEqualizer f g).lift c) (ωCPO.HasEqualizers.equalizerι f g) = c.ι
/-- a small diagram of order embeddings -/
abbrev JBEmbeddingColimit : Type _ := Σ J : Type, Σ _j : CategoryTheory.Category.{0} J, CategoryTheory.Functor J PartOrdEmb.{0}
noncomputable abbrev JBEmbeddingColimitProperty (x : JBEmbeddingColimit) : Prop := by
  rcases x with ⟨J,j,F⟩
  exact ∀ [CategoryTheory.IsFiltered J] (c : CategoryTheory.Limits.Cocone (F.comp (CategoryTheory.forget PartOrdEmb))) (h : CategoryTheory.Limits.IsColimit c) (s : CategoryTheory.Limits.Cocone F) (i : J), CategoryTheory.CategoryStruct.comp ((PartOrdEmb.Limits.cocone h).ι.app i) ((PartOrdEmb.Limits.isColimitCocone h).desc s) = s.ι.app i ∧ ((PartOrdEmb.Limits.isColimitCocone h).desc s).hom = PartOrdEmb.Limits.CoconePt.desc h s
/-- an object of Lat -/
abbrev JBFreeOrderLat : Type _ := Lat.{0}
noncomputable abbrev JBFreeOrderLatProperty (x : JBFreeOrderLat) : Prop := by
  let X := x
  exact CategoryTheory.CategoryStruct.comp (latToBddLat.map (latToBddLatForgetAdjunction.unit.app X)) (latToBddLatForgetAdjunction.counit.app (latToBddLat.obj X)) = CategoryTheory.CategoryStruct.id _
/-- an object of Preord -/
abbrev JBFreeOrderPreord : Type _ := Preord.{0}
noncomputable abbrev JBFreeOrderPreordProperty (x : JBFreeOrderPreord) : Prop := by
  let X := x
  exact CategoryTheory.CategoryStruct.comp (preordToPartOrd.map (preordToPartOrdForgetAdjunction.unit.app X)) (preordToPartOrdForgetAdjunction.counit.app (preordToPartOrd.obj X)) = CategoryTheory.CategoryStruct.id _
/-- a Boolean algebra -/
abbrev JBBooleanUnderlying : Type _ := BoolAlg.{0}
noncomputable abbrev JBBooleanUnderlyingProperty (x : JBBooleanUnderlying) : Prop := by
  let X := x
  exact ∀ x y : X, ((x ⊓ y : X) : BddDistLat.toBddLat (BoolAlg.toBddDistLat X)) = (x : BddDistLat.toBddLat (BoolAlg.toBddDistLat X)) ⊓ y
/-- a finite nonempty distributive lattice -/
abbrev JBFiniteUnderlying : Type _ := Σ L : Type, Σ _l : DistribLattice L, Σ _f : Fintype L, PLift (Nonempty L)
noncomputable abbrev JBFiniteUnderlyingProperty (x : JBFiniteUnderlying) : Prop := by
  rcases x with ⟨L,l,f,⟨h⟩⟩
  exact letI : BoundedOrder L := (FinBddDistLat.of' L).isBoundedOrder; ∀ x : L, ⊥ ≤ x ∧ x ≤ ⊤
/-- Heyting endomorphism on a biheyting algebra -/
abbrev JBRebundleHeytingHom : Type _ := Σ L : Type, Σ _l : BiheytingAlgebra L, HeytingHom L L
noncomputable abbrev JBRebundleHeytingHomStable (x : JBRebundleHeytingHom) : Prop := by
  rcases x with ⟨L, l, f⟩
  exact HeytingHom.comp f (HeytingHom.id L) = f ∧ ∀ (g : L → L) (h : g = ⇑f), HeytingHom.copy f g h = f
/-- coheyting endomorphism on a biheyting algebra -/
abbrev JBRebundleCoheytingHom : Type _ := Σ L : Type, Σ _l : BiheytingAlgebra L, CoheytingHom L L
noncomputable abbrev JBRebundleCoheytingHomStable (x : JBRebundleCoheytingHom) : Prop := by
  rcases x with ⟨L, l, f⟩
  exact CoheytingHom.comp f (CoheytingHom.id L) = f ∧ ∀ (g : L → L) (h : g = ⇑f), CoheytingHom.copy f g h = f
/-- biheyting endomorphism on a biheyting algebra -/
abbrev JBRebundleBiheytingHom : Type _ := Σ L : Type, Σ _l : BiheytingAlgebra L, BiheytingHom L L
noncomputable abbrev JBRebundleBiheytingHomStable (x : JBRebundleBiheytingHom) : Prop := by
  rcases x with ⟨L, l, f⟩
  exact BiheytingHom.comp f (BiheytingHom.id L) = f ∧ ∀ (g : L → L) (h : g = ⇑f), BiheytingHom.copy f g h = f
/-- a chain complex and a cochain complex indexed by natural numbers -/
abbrev JBConnectDegree : Type _ := Σ V : Type, Σ _v : CategoryTheory.Category.{0} V, Σ _a : CategoryTheory.Abelian V, ChainComplex V ℕ × CochainComplex V ℕ
noncomputable abbrev JBConnectDegreeProperty (x : JBConnectDegree) : Prop := by
  rcases x with ⟨V,v,a,K,L⟩
  exact ∀ n : ℕ, CochainComplex.ConnectData.X K L n = L.X n ∧ CochainComplex.ConnectData.X K L (.negSucc n) = K.X n
/-- a cochain complex in an abelian category -/
abbrev JBIteratedConeProjection : Type _ := Σ V : Type, Σ _v : CategoryTheory.Category.{0} V, Σ _a : CategoryTheory.Abelian V, CochainComplex V ℤ
noncomputable abbrev JBIteratedConeProjectionProperty (x : JBIteratedConeProjection) : Prop := by
  rcases x with ⟨V,v,a,X⟩
  exact ∀ (Y Z : CochainComplex V ℤ) (f : Quiver.Hom X Y) (g : Quiver.Hom Y Z), CategoryTheory.CategoryStruct.comp (CochainComplex.MappingConeCompHomotopyEquiv.hom f g) (CochainComplex.MappingConeCompHomotopyEquiv.inv f g) = CategoryTheory.CategoryStruct.id _
/-- a complex in an abelian category -/
abbrev JBComplexInducedEquiv : Type _ := Σ V : Type, Σ _v : CategoryTheory.Category.{0} V, Σ _a : CategoryTheory.Abelian V, Σ I : Type, Σ c : ComplexShape I, HomologicalComplex V c
noncomputable abbrev JBComplexInducedEquivProperty (x : JBComplexInducedEquiv) : Prop := by
  rcases x with ⟨V,v,a,I,c,X⟩
  exact ∀ (e : CategoryTheory.Equivalence V V) [e.functor.PreservesZeroMorphisms], CategoryTheory.CategoryStruct.comp ((CategoryTheory.Equivalence.mapHomologicalComplex e c).unitIso.app X).hom ((CategoryTheory.Equivalence.mapHomologicalComplex e c).unitIso.app X).inv = CategoryTheory.CategoryStruct.id _
/-- a complex in an abelian category -/
abbrev JBHomologyShortComparison : Type _ := Σ V : Type, Σ _v : CategoryTheory.Category.{0} V, Σ _a : CategoryTheory.Abelian V, Σ I : Type, Σ c : ComplexShape I, HomologicalComplex V c
noncomputable abbrev JBHomologyShortComparisonProperty (x : JBHomologyShortComparison) : Prop := by
  rcases x with ⟨V,v,a,I,c,X⟩
  exact ∀ i : I, CategoryTheory.CategoryStruct.comp ((HomologicalComplex.homologyFunctorIso V c i).app X).hom ((HomologicalComplex.homologyFunctorIso V c i).app X).inv = CategoryTheory.CategoryStruct.id _
/-- a complex shape with abelian coefficient category -/
abbrev JBZeroComplexTest : Type _ := Σ V : Type, Σ _v : CategoryTheory.Category.{0} V, Σ _a : CategoryTheory.Abelian V, Σ I : Type, ComplexShape I
noncomputable abbrev JBZeroComplexTestProperty (x : JBZeroComplexTest) : Prop := by
  rcases x with ⟨V,v,a,I,c⟩
  exact CategoryTheory.Limits.IsZero (HomologicalComplex.zero : HomologicalComplex V c)
/-- a finite sequence of composable arrows in an abelian category -/
abbrev JBExactConsecutive : Type _ := Σ V : Type, Σ _v : CategoryTheory.Category.{0} V, Σ _a : CategoryTheory.Abelian V, Σ n : ℕ, CategoryTheory.ComposableArrows V n
noncomputable abbrev JBExactConsecutiveProperty (x : JBExactConsecutive) : Prop := by
  rcases x with ⟨V,v,a,n,S⟩
  exact ∀ (h : S.Exact) (i : ℕ) (k : i + 2 ≤ n), (CategoryTheory.ComposableArrows.Exact.sc' h i (i+1) (i+2) rfl rfl k).Exact
/-- a complete lattice endomorphism -/
abbrev JBCompleteSubMap : Type _ := Σ L : Type, Σ _l : CompleteLattice L, CompleteLatticeHom L L
noncomputable abbrev JBCompleteSubMapProperty (x : JBCompleteSubMap) : Prop := by
  rcases x with ⟨L,l,f⟩
  exact ∀ A B : CompleteSublattice L, CompleteSublattice.map f A ≤ B ↔ A ≤ CompleteSublattice.comap f B
/-- a complete lattice endomorphism -/
abbrev JBCompleteSubRange : Type _ := Σ L : Type, Σ _l : CompleteLattice L, CompleteLatticeHom L L
noncomputable abbrev JBCompleteSubRangeProperty (x : JBCompleteSubRange) : Prop := by
  rcases x with ⟨L,l,f⟩
  exact ∀ (h : Function.Injective f) (x : L), CompleteSublattice.subtype (CompleteLatticeHom.range f) (CompleteLatticeHom.toOrderIsoRangeOfInjective f h x) = f x
/-- a complete sublattice -/
abbrev JBCompleteSubCarrier : Type _ := Σ L : Type, Σ _l : CompleteLattice L, CompleteSublattice L
noncomputable abbrev JBCompleteSubCarrierProperty (x : JBCompleteSubCarrier) : Prop := by
  rcases x with ⟨L,l,S⟩
  exact ∀ (T : Set L) (h : T = S.carrier), CompleteSublattice.copy S T h = S ∧ CompleteSublattice.mk' S.carrier S.sSupClosed' S.sInfClosed' = S
/-- a sublattice of a lattice -/
abbrev JBLatticeInclusion : Type _ := Σ L : Type, Σ _l : Lattice L, Sublattice L
noncomputable abbrev JBLatticeInclusionProperty (x : JBLatticeInclusion) : Prop := by
  rcases x with ⟨L,l,S⟩
  exact ∀ (T : Sublattice L) (h : S ≤ T) (x : S), Sublattice.subtype T (Sublattice.inclusion h x) = Sublattice.subtype S x
/-- a Boolean subalgebra -/
abbrev JBBooleanInclusion : Type _ := Σ L : Type, Σ _l : BooleanAlgebra L, BooleanSubalgebra L
noncomputable abbrev JBBooleanInclusionProperty (x : JBBooleanInclusion) : Prop := by
  rcases x with ⟨L,l,S⟩
  exact ∀ (T : BooleanSubalgebra L) (h : S ≤ T) (x : S), (BooleanSubalgebra.inclusion h x).val = x.val
/-- a lattice endomorphism -/
abbrev JBLatticeRange : Type _ := Σ L : Type, Σ _l : Lattice L, LatticeHom L L
noncomputable abbrev JBLatticeRangeProperty (x : JBLatticeRange) : Prop := by
  rcases x with ⟨L,l,f⟩
  exact ∀ x : L, f x ∈ Sublattice.LatticeHom.range f
/-- an endomorphism of a binary relation -/
abbrev JBRelHomTransport : Type _ := Σ A : Type, Σ r : A → A → Prop, RelHom r r
noncomputable abbrev JBRelHomTransportProperty (x : JBRelHomTransport) : Prop := by
  rcases x with ⟨A,r,f⟩
  exact RelHom.comp f (RelHom.id r) = f ∧ RelHom.swapEquiv.symm (RelHom.swap f) = f ∧ ∀ e : RelIso r r, (RelIso.relHomCongr e e).symm (RelIso.relHomCongr e e f) = f
/-- a self map and a binary relation -/
abbrev JBRelUnderlying : Type _ := Σ A : Type, Σ _r : A → A → Prop, (A → A)
noncomputable abbrev JBRelUnderlyingProperty (x : JBRelUnderlying) : Prop := by
  rcases x with ⟨A,r,f⟩
  exact ∀ x : A, RelHom.ofOnFun r f x = f x ∧ RelHom.preimage f r x = f x ∧ RelHom.toMap r f x = f x
/-- a relation and an equivalence relation on a type -/
abbrev JBQuotientRelation : Type _ := Σ A : Type, Σ _r : A → A → Prop, Setoid A
noncomputable abbrev JBQuotientRelationProperty (x : JBQuotientRelation) : Prop := by
  rcases x with ⟨A,r,s⟩
  exact ∀ (h : ∀ a b c d : A, a ≈ c → b ≈ d → r a b = r c d) (x : A), Quotient.mkRelHom h x = Quotient.mk s x
/-- a real valued germ along a filter -/
abbrev JBGermPullback : Type _ := Σ A : Type, Σ l : Filter A, Filter.Germ l ℝ
noncomputable abbrev JBGermPullbackProperty (x : JBGermPullback) : Prop := by
  rcases x with ⟨A,l,f⟩
  exact ∀ (B : Type) (m : Filter B) (g : B → A) (h : Filter.Tendsto g m l), Filter.Germ.compTendsto' f (g : Filter.Germ m A) h = Filter.Germ.compTendsto f g h
/-- a real valued germ along a filter -/
abbrev JBGermLift : Type _ := Σ A : Type, Σ l : Filter A, Filter.Germ l ℝ
noncomputable abbrev JBGermLiftProperty (x : JBGermLift) : Prop := by
  rcases x with ⟨A,l,f⟩
  exact Filter.Germ.liftOn f (fun g => (g : Filter.Germ l ℝ)) (by intro x y h; exact Quotient.sound h) = f ∧ Filter.Germ.map' (lc := l) (fun g => g) (by intro x y h; exact h) f = f
/-- a pair of real valued germs along a filter -/
abbrev JBGermSum : Type _ := Σ A : Type, Σ l : Filter A, Filter.Germ l ℝ × Filter.Germ l ℝ
noncomputable abbrev JBGermSumProperty (x : JBGermSum) : Prop := by
  rcases x with ⟨A,l,f,g⟩
  exact Filter.Germ.map₂ (· + ·) f g = f + g ∧ (Filter.Germ.LiftRel (· ≤ ·) f g ↔ f ≤ g)
/-- a filter with two real valued functions -/
abbrev JBGermQuotientMaps : Type _ := Σ A : Type, Σ _l : Filter A, (A → ℝ) × (A → ℝ)
noncomputable abbrev JBGermQuotientMapsProperty (x : JBGermQuotientMaps) : Prop := by
  rcases x with ⟨A,l,f,g⟩
  exact Filter.Germ.coeRingHom l (f + g) = Filter.Germ.coeAddHom l f + Filter.Germ.coeAddHom l g ∧ Filter.Germ.coeRingHom l (f * g) = Filter.Germ.coeMulHom l f * Filter.Germ.coeMulHom l g
/-- a filter on a type -/
abbrev JBFilterAdjoint : Type _ := Σ A : Type, Filter A
noncomputable abbrev JBFilterAdjointProperty (x : JBFilterAdjoint) : Prop := by
  rcases x with ⟨A,F⟩
  exact (∀ S : Set (Set A), F ≤ Filter.generate S ↔ S ⊆ F.sets) ∧ (∀ s : Set A, Filter.principal s ≤ F ↔ s ⊆ Filter.ker F)
/-- an ultrafilter on a type -/
abbrev JBUltrafilterBind : Type _ := Σ A : Type, Ultrafilter A
noncomputable abbrev JBUltrafilterBindProperty (x : JBUltrafilterBind) : Prop := by
  rcases x with ⟨A,F⟩
  exact Ultrafilter.bind F (fun a => pure a) = F
/-- Vector of a Lie submodule. -/
noncomputable abbrev LiePartVector (R L : Type) [CommRing R] [LieRing L] [LieAlgebra R L] : Type 1 :=
  Σ x : LieRepresentationPart R L, let d := x.1; letI := d.2.val; letI := d.2.property; ↥x.2
noncomputable abbrev LiePartVectorBaseOf {L R : Type} [CommRing R] [LieRing L] [LieAlgebra R L] (d : LieRepresentationPart R L) (x : LiePartVector R L) : Prop := x.1 = d
noncomputable abbrev LiePartAmbient {L R : Type} [CommRing R] [LieRing L] [LieAlgebra R L] (x : LiePartVector R L) : LieRepresentationVector R L := ⟨x.1.1,x.2.val⟩
noncomputable abbrev LiePartIncrease {L R : Type} [CommRing R] [LieRing L] [LieAlgebra R L] (x : LiePartVector R L) : LiePartVector R L := let d := x.1.1; letI := d.2.val; letI := d.2.property; ⟨⟨d,x.1.2.normalizer⟩,LieSubmodule.inclusion (LieSubmodule.le_normalizer x.1.2) x.2⟩
/-- Representative modulo a Lie submodule. -/
noncomputable abbrev LiePartRepresentative (R L : Type) [CommRing R] [LieRing L] [LieAlgebra R L] : Type 1 :=
  Σ x : LieRepresentationPart R L, x.1.1
noncomputable abbrev LiePartRepresentativeBaseOf {L R : Type} [CommRing R] [LieRing L] [LieAlgebra R L] (d : LieRepresentationPart R L) (x : LiePartRepresentative R L) : Prop := x.1 = d
noncomputable abbrev LiePartIn {L R : Type} [CommRing R] [LieRing L] [LieAlgebra R L] (x : LiePartRepresentative R L) : Prop := let d := x.1.1; letI := d.2.val; letI := d.2.property; x.2 ∈ x.1.2
noncomputable abbrev LiePartQuotientZero {L R : Type} [CommRing R] [LieRing L] [LieAlgebra R L] (x : LiePartRepresentative R L) : Prop := let d := x.1.1; letI := d.2.val; letI := d.2.property; LieSubmodule.Quotient.mk' x.1.2 x.2 = 0
noncomputable abbrev LiePartCyclic {L R : Type} [CommRing R] [LieRing L] [LieAlgebra R L] (x : LieRepresentationVector R L) : LieRepresentationPart R L := let d := x.1; letI := d.2.val; letI := d.2.property; ⟨d,LieSubmodule.lieSpan R L {x.2}⟩
noncomputable abbrev LiePartNormalizer {L R : Type} [CommRing R] [LieRing L] [LieAlgebra R L] (x : LieRepresentationPart R L) : LieRepresentationPart R L := let d := x.1; letI := d.2.val; letI := d.2.property; ⟨d,x.2.normalizer⟩
noncomputable abbrev LiePartFirstUpper {L R : Type} [CommRing R] [LieRing L] [LieAlgebra R L] (x : LieRepresentationPart R L) : LieRepresentationPart R L := let d := x.1; letI := d.2.val; letI := d.2.property; ⟨d,x.2.ucs 1⟩
noncomputable abbrev LiePartFirstLower {L R : Type} [CommRing R] [LieRing L] [LieAlgebra R L] (x : LieRepresentationPart R L) : LieRepresentationPart R L := let d := x.1; letI := d.2.val; letI := d.2.property; ⟨d,x.2.lcs 1⟩
noncomputable abbrev LiePartIdealizer {L R : Type} [CommRing R] [LieRing L] [LieAlgebra R L] (x : LieRepresentationPart R L) : Set L := let d := x.1; letI := d.2.val; letI := d.2.property; (x.2.idealizer : Set L)
noncomputable abbrev LiePartZero {L R : Type} [CommRing R] [LieRing L] [LieAlgebra R L] (x : LieRepresentationPart R L) : Prop := let d := x.1; letI := d.2.val; letI := d.2.property; x.2 = ⊥
/-- Quadratic coefficient pair. -/
noncomputable abbrev QuadraticCoefficientPair (R : Type) [CommRing R] : Type :=
  R × R
noncomputable abbrev QuadraticDistinguishedGenerator {R : Type} [CommRing R] (a b : R) : QuadraticElementData R := ⟨a,b,QuadraticAlgebra.omega⟩
noncomputable abbrev QuadraticConstant {R : Type} [CommRing R] (r a b : R) : QuadraticElementData R := ⟨a,b,QuadraticAlgebra.C r⟩
noncomputable abbrev QuadraticBasisSecond {R : Type} [CommRing R] (a b : R) : QuadraticElementData R := ⟨a,b,QuadraticAlgebra.basis a b 1⟩
noncomputable abbrev QuadraticElementNorm {R : Type} [CommRing R] (x : QuadraticElementData R) : R := QuadraticAlgebra.norm x.2.2
noncomputable abbrev QuadraticElementTrace {R : Type} [CommRing R] (x : QuadraticElementData R) : R := QuadraticAlgebra.trace x.2.2
noncomputable abbrev QuadraticPair {R : Type} [CommRing R] (x : QuadraticElementData R) : QuadraticCoefficientPair R := QuadraticAlgebra.equivProd x.1 x.2.1 x.2.2
noncomputable abbrev QuadraticRebuild {R : Type} [CommRing R] (x : QuadraticCoefficientPair R) (a b : R) : QuadraticElementData R := ⟨a,b,(QuadraticAlgebra.linearEquivTuple a b).symm ((finTwoArrowEquiv R).symm x)⟩
noncomputable abbrev QuadraticReZero {R : Type} [CommRing R] (x : QuadraticElementData R) : Prop := QuadraticAlgebra.reₗ x.1 x.2.1 x.2.2 = 0
noncomputable abbrev QuadraticImZero {R : Type} [CommRing R] (x : QuadraticElementData R) : Prop := QuadraticAlgebra.imₗ x.1 x.2.1 x.2.2 = 0
/-- Quaternion coordinate tuple. -/
noncomputable abbrev QuaternionCoefficientList (R : Type) [CommRing R] : Type :=
  Fin 4 → R
noncomputable abbrev QuaternionRealProjection {R : Type} [CommRing R] (x : GeneralQuaternionData R) : R := QuaternionAlgebra.reₗ x.1 x.2.1 x.2.2.1 x.2.2.2
noncomputable abbrev QuaternionScalarComponent {R : Type} [CommRing R] (x : GeneralQuaternionData R) : GeneralQuaternionData R := ⟨x.1,x.2.1,x.2.2.1,QuaternionAlgebra.coe (QuaternionRealProjection x)⟩
noncomputable abbrev QuaternionImagComponent {R : Type} [CommRing R] (x : GeneralQuaternionData R) : GeneralQuaternionData R := ⟨x.1,x.2.1,x.2.2.1,QuaternionAlgebra.im x.2.2.2⟩
noncomputable abbrev QuaternionWithoutI {R : Type} [CommRing R] (x : GeneralQuaternionData R) : Prop := QuaternionAlgebra.imIₗ x.1 x.2.1 x.2.2.1 x.2.2.2 = 0
noncomputable abbrev QuaternionWithoutJ {R : Type} [CommRing R] (x : GeneralQuaternionData R) : Prop := QuaternionAlgebra.imJₗ x.1 x.2.1 x.2.2.1 x.2.2.2 = 0
noncomputable abbrev QuaternionWithoutK {R : Type} [CommRing R] (x : GeneralQuaternionData R) : Prop := QuaternionAlgebra.imKₗ x.1 x.2.1 x.2.2.1 x.2.2.2 = 0
noncomputable abbrev QuaternionTuple {R : Type} [CommRing R] (x : GeneralQuaternionData R) : QuaternionCoefficientList R := QuaternionAlgebra.equivTuple x.1 x.2.1 x.2.2.1 x.2.2.2
noncomputable abbrev QuaternionRebuild {R : Type} [CommRing R] (r : QuaternionCoefficientList R) (x : GeneralQuaternionData R) : GeneralQuaternionData R := ⟨x.1,x.2.1,x.2.2.1,(QuaternionAlgebra.linearEquivTuple x.1 x.2.1 x.2.2.1 ).symm r⟩
noncomputable abbrev QuaternionImagSupport {R : Type} [CommRing R] (x : GeneralQuaternionData R) : Prop := 0 ∉ ((QuaternionAlgebra.basisOneIJK x.1 x.2.1 x.2.2.1 ).repr x.2.2.2).support
/-- Point of the punctured stabilizer action. -/
noncomputable abbrev ActionAwayPoint (G X : Type) [Group G] [MulAction G X] : Type :=
  Σ x : X, ↥(SubMulAction.ofStabilizer G x)
noncomputable abbrev ActionAwayPointLocation {X G : Type} [Group G] [MulAction G X] (s : X) (x : ActionAwayPoint G X) : Prop := x.1 = s
noncomputable abbrev ActionAwayPointAmbient {X G : Type} [Group G] [MulAction G X] (x : ActionAwayPoint G X) : X := SubMulAction.subtype (SubMulAction.ofStabilizer G x.1) x.2
noncomputable abbrev ActionAwayPointTransport {X G : Type} [Group G] [MulAction G X] (x : ActionAwayPoint G X) (g : G) : ActionAwayPoint G X := ⟨g • x.1,SubMulAction.ofStabilizer.conjMap (g := g) (a := x.1) rfl x.2⟩
noncomputable abbrev ActionAwayPointFixed {X G : Type} [Group G] [MulAction G X] (x : ActionAwayPoint G X) : Prop := ∀ g : G, g • (x.2.val : X) = x.2.val
/-- Point of the punctured pointwise stabilizer action. -/
noncomputable abbrev ActionAwaySubset (G X : Type) [Group G] [MulAction G X] : Type :=
  Σ x : Set X, ↥(SubMulAction.ofFixingSubgroup G x)
noncomputable abbrev ActionAwaySubsetLocation {X G : Type} [Group G] [MulAction G X] (s : Set X) (x : ActionAwaySubset G X) : Prop := x.1 = s
noncomputable abbrev ActionAwaySubsetAmbient {X G : Type} [Group G] [MulAction G X] (x : ActionAwaySubset G X) : X := SubMulAction.ofFixingSubgroup_equivariantMap G x.1 x.2
noncomputable abbrev ActionAwaySubsetTransport {X G : Type} [Group G] [MulAction G X] (x : ActionAwaySubset G X) (g : G) : ActionAwaySubset G X := ⟨Set.image (fun z : X => g • z) x.1,SubMulAction.conjMap_ofFixingSubgroup (g := g) (t := x.1) rfl x.2⟩
noncomputable abbrev ActionAwaySubsetFixed {X G : Type} [Group G] [MulAction G X] (x : ActionAwaySubset G X) : Prop := ∀ g : G, g • (x.2.val : X) = x.2.val
/-- Point of the additive punctured stabilizer action. -/
noncomputable abbrev AddActionAwayPoint (G X : Type) [AddGroup G] [AddAction G X] : Type :=
  Σ x : X, ↥(SubAddAction.ofStabilizer G x)
noncomputable abbrev AddActionAwayPointLocation {X G : Type} [AddGroup G] [AddAction G X] (s : X) (x : AddActionAwayPoint G X) : Prop := x.1 = s
noncomputable abbrev AddActionAwayPointAmbient {X G : Type} [AddGroup G] [AddAction G X] (x : AddActionAwayPoint G X) : X := SubAddAction.subtype (SubAddAction.ofStabilizer G x.1) x.2
noncomputable abbrev AddActionAwayPointTransport {X G : Type} [AddGroup G] [AddAction G X] (x : AddActionAwayPoint G X) (g : G) : AddActionAwayPoint G X := ⟨g +ᵥ x.1,SubAddAction.ofStabilizer.conjMap (g := g) (a := x.1) rfl x.2⟩
noncomputable abbrev AddActionAwayPointFixed {X G : Type} [AddGroup G] [AddAction G X] (x : AddActionAwayPoint G X) : Prop := ∀ g : G, g +ᵥ (x.2.val : X) = x.2.val
/-- Point of the additive punctured pointwise stabilizer action. -/
noncomputable abbrev AddActionAwaySubset (G X : Type) [AddGroup G] [AddAction G X] : Type :=
  Σ x : Set X, ↥(SubAddAction.ofFixingAddSubgroup G x)
noncomputable abbrev AddActionAwaySubsetLocation {X G : Type} [AddGroup G] [AddAction G X] (s : Set X) (x : AddActionAwaySubset G X) : Prop := x.1 = s
noncomputable abbrev AddActionAwaySubsetAmbient {X G : Type} [AddGroup G] [AddAction G X] (x : AddActionAwaySubset G X) : X := SubAddAction.ofFixingAddSubgroup_equivariantMap G x.1 x.2
noncomputable abbrev AddActionAwaySubsetTransport {X G : Type} [AddGroup G] [AddAction G X] (x : AddActionAwaySubset G X) (g : G) : AddActionAwaySubset G X := ⟨Set.image (fun z : X => g +ᵥ z) x.1,SubAddAction.addConjMap_ofFixingAddSubgroup (g := g) (t := x.1) rfl x.2⟩
noncomputable abbrev AddActionAwaySubsetFixed {X G : Type} [AddGroup G] [AddAction G X] (x : AddActionAwaySubset G X) : Prop := ∀ g : G, g +ᵥ (x.2.val : X) = x.2.val
/-- Group valuation. -/
noncomputable abbrev ChosenGroupValuation (G R : Type) [Ring R] [LinearOrderedCommGroupWithZero G] : Type :=
  Valuation R G
/-- Positive valuation threshold. -/
noncomputable abbrev ChosenValuationCut (G R : Type) [Ring R] [LinearOrderedCommGroupWithZero G] : Type :=
  Σ _ : ChosenGroupValuation G R, Gˣ
noncomputable abbrev ValuationRadiusOf {R G : Type} [Ring R] [LinearOrderedCommGroupWithZero G] (d : ChosenGroupValuation G R) (x : ChosenValuationCut G R) : Prop := x.1 = d
noncomputable abbrev ValuationCutleSubmodule {R G : Type} [Ring R] [LinearOrderedCommGroupWithZero G] (v : ChosenGroupValuation G R) (g : G) : Set R := ((v.leSubmodule g) : Set R)
noncomputable abbrev ValuationCutleIdeal {R G : Type} [Ring R] [LinearOrderedCommGroupWithZero G] (v : ChosenGroupValuation G R) (g : G) : Set R := Subtype.val '' ((v.leIdeal g) : Set v.integer)
noncomputable abbrev ValuationCutltSubmodule {R G : Type} [Ring R] [LinearOrderedCommGroupWithZero G] (t : ChosenValuationCut G R) : Set R := ((t.1.ltSubmodule t.2) : Set R)
noncomputable abbrev ValuationCutltIdeal {R G : Type} [Ring R] [LinearOrderedCommGroupWithZero G] (t : ChosenValuationCut G R) : Set R := Subtype.val '' ((t.1.ltIdeal t.2) : Set t.1.integer)
noncomputable abbrev ValuationCutltAddSubgroup {R G : Type} [Ring R] [LinearOrderedCommGroupWithZero G] (t : ChosenValuationCut G R) : Set R := ((t.1.ltAddSubgroup t.2) : Set R)
noncomputable abbrev ThresholdOne {R G : Type} [Ring R] [LinearOrderedCommGroupWithZero G] (x : ChosenValuationCut G R) : Prop := x.2 = 1
/-- Discrete valuation of rank one. -/
noncomputable abbrev DiscreteValuationData (G R : Type) [Ring R] [LinearOrderedCommGroupWithZero G] : Type :=
  {v : Valuation R G // v.IsRankOneDiscrete}
noncomputable abbrev DiscreteValueGenerator {R G : Type} [Ring R] [LinearOrderedCommGroupWithZero G] (v : DiscreteValuationData G R) : G := letI := v.property; (Valuation.IsRankOneDiscrete.generator v.val : G)
noncomputable abbrev DiscreteValueGroupCyclic {R G : Type} [Ring R] [LinearOrderedCommGroupWithZero G] (x : DiscreteValuationData G R) : Prop := letI := x.property; Subgroup.zpowers (Valuation.IsRankOneDiscrete.generator' x.val) = ⊤ ∧ Valuation.IsRankOneDiscrete.generator' x.val < 1
noncomputable abbrev RankOneValuationNorm {K G : Type} [Field K] [LinearOrderedCommGroupWithZero G] (x : K) (v : RankOneData G K) : ℝ := letI := v.2; Valuation.norm v.1 x
/-- Linearly disjoint generating pair of intermediate fields. -/
noncomputable abbrev IntermediateFieldPair (F E : Type) [Field F] [Field E] [Algebra F E] : Type :=
  {z : IntermediateField F E × IntermediateField F E // z.1.LinearDisjoint z.2 ∧ z.1.toSubalgebra ⊔ z.2.toSubalgebra = ⊤}
/-- Finite ordered basis of the first field. -/
noncomputable abbrev IntermediateLeftBasis (F E : Type) [Field F] [Field E] [Algebra F E] : Type :=
  Σ d : IntermediateFieldPair F E, Σ k : ℕ, Module.Basis (Fin k) F ↥d.val.1
noncomputable abbrev IntermediateLeftBasisParentOf {E F : Type} [Field F] [Field E] [Algebra F E] (d : IntermediateFieldPair F E) (x : IntermediateLeftBasis F E) : Prop := x.1 = d
noncomputable abbrev IntermediateLeftBasisBaseChange {E F : Type} [Field F] [Field E] [Algebra F E] (x : IntermediateLeftBasis F E) : Prop := ∀ i, IntermediateField.LinearDisjoint.basisOfBasisLeft x.1.property.1 x.1.property.2 x.2.2 i = algebraMap (↥x.1.val.1) E (x.2.2 i)
/-- Finite ordered basis of the second field. -/
noncomputable abbrev IntermediateRightBasis (F E : Type) [Field F] [Field E] [Algebra F E] : Type :=
  Σ d : IntermediateFieldPair F E, Σ k : ℕ, Module.Basis (Fin k) F ↥d.val.2
noncomputable abbrev IntermediateRightBasisParentOf {E F : Type} [Field F] [Field E] [Algebra F E] (d : IntermediateFieldPair F E) (x : IntermediateRightBasis F E) : Prop := x.1 = d
noncomputable abbrev IntermediateRightBasisBaseChange {E F : Type} [Field F] [Field E] [Algebra F E] (x : IntermediateRightBasis F E) : Prop := ∀ i, IntermediateField.LinearDisjoint.basisOfBasisRight x.1.property.1 x.1.property.2 x.2.2 i = algebraMap (↥x.1.val.2) E (x.2.2 i)
noncomputable abbrev IntermediateIsBase {E F : Type} [Field F] [Field E] [Algebra F E] (x : ChoiceOfIntermediateField F E) : Prop := x = ⊥
noncomputable abbrev IntermediateFieldPairFirstMeet {E F : Type} [Field F] [Field E] [Algebra F E] (d : IntermediateFieldPair F E) : ChoiceOfIntermediateField F E := d.val.1 ⊓ d.val.2
noncomputable abbrev IntermediateRelativeDegree {E F : Type} [Field F] [Field E] [Algebra F E] [Module.Finite F E] (A B : ChoiceOfIntermediateField F E) : ℝ := IntermediateField.relfinrank B A
/-- Localization presentation. -/
noncomputable abbrev LocalizationWitness (R S : Type) [CommRing R] [CommRing S] [Algebra R S] : Type :=
  {M : Submonoid R // IsLocalization M S}
noncomputable abbrev LocalizationWitnessScalars {S R : Type} [CommRing R] [CommRing S] [Algebra R S] (r : R) (d : LocalizationWitness R S) : S := letI := d.property; IsLocalization.toLocalizationMap d.val S r
noncomputable abbrev LocalizationStandardFraction {S R : Type} [CommRing R] [CommRing S] [Algebra R S] (z : S) (d : LocalizationWitness R S) : QALocalizedOf R := letI := d.property; ⟨d.val,IsLocalization.algEquiv d.val S (Localization d.val) z⟩
noncomputable abbrev LocalizationContractIdeal {S R : Type} [CommRing R] [CommRing S] [Algebra R S] (I : IdealChoice S) (d : LocalizationWitness R S) : Set R := letI := d.property; (IsLocalization.orderEmbedding d.val S I.i : Set R)
/-- Ring map inverting the denominators. -/
noncomputable abbrev InvertingMap (R S : Type) [CommRing R] [CommRing S] [Algebra R S] : Type :=
  Σ d : LocalizationWitness R S, {f : R →+* S // ∀ y : d.val, IsUnit (f y)}
noncomputable abbrev InvertingMapBaseOf {S R : Type} [CommRing R] [CommRing S] [Algebra R S] (d : LocalizationWitness R S) (x : InvertingMap R S) : Prop := x.1 = d
noncomputable abbrev InvertingMapLift {S R : Type} [CommRing R] [CommRing S] [Algebra R S] (x : InvertingMap R S) : S → S := letI := x.1.property; IsLocalization.lift (g := x.2.val) x.2.property
/-- Endomorphism preserving the denominators. -/
noncomputable abbrev DenominatorEndomorphism (R S : Type) [CommRing R] [CommRing S] [Algebra R S] : Type :=
  Σ d : LocalizationWitness R S, {f : R →+* R // d.val ≤ d.val.comap f}
noncomputable abbrev DenominatorEndomorphismBaseOf {S R : Type} [CommRing R] [CommRing S] [Algebra R S] (d : LocalizationWitness R S) (x : DenominatorEndomorphism R S) : Prop := x.1 = d
noncomputable abbrev DenominatorEndomorphismLift {S R : Type} [CommRing R] [CommRing S] [Algebra R S] (x : DenominatorEndomorphism R S) : S → S := letI := x.1.property; IsLocalization.map S x.2.val x.2.property
/-- Localization presentation at units. -/
noncomputable abbrev LocalizationByUnits (R S : Type) [CommRing R] [CommRing S] [Algebra R S] : Type :=
  {d : LocalizationWitness R S // d.val ≤ IsUnit.submonoid R}
noncomputable abbrev LocalizationBack {S R : Type} [CommRing R] [CommRing S] [Algebra R S] (d : LocalizationByUnits R S) : S → R := letI := d.val.property; (IsLocalization.atUnits (S := S) R d.val.val d.property).symm
noncomputable abbrev LocalizationSupported {S R : Type} [CommRing R] [CommRing S] [Algebra R S] (x : LocalizationWitness R S) : Prop := x.val ≤ IsUnit.submonoid R
/-- Specialization of a localized element. -/
noncomputable abbrev PrincipalSpecialization (R S : Type) [CommRing R] [CommRing S] : Type :=
  Σ f : R →+* S, Σ x : {x : R // IsUnit (f x)}, Localization.Away x.val
noncomputable abbrev PrincipalSpecializationValue {S R : Type} [CommRing R] [CommRing S] (d : PrincipalSpecialization R S) : S := IsLocalization.Away.lift (S := Localization.Away d.2.1.val) d.2.1.val (g := d.1) d.2.1.property d.2.2
noncomputable abbrev PrincipalSpecializationImage {S R : Type} [CommRing R] [CommRing S] (d : PrincipalSpecialization R S) : AwayClassData S := ⟨d.1 d.2.1.val, IsLocalization.Away.map (Localization.Away d.2.1.val) (Localization.Away (d.1 d.2.1.val)) d.1 d.2.1.val d.2.2⟩
noncomputable abbrev PrincipalSpecializationDescent {S R : Type} [CommRing R] [CommRing S] (d : PrincipalSpecialization R S) : S := (IsLocalization.atUnit S (Localization.Away (d.1 d.2.1.val)) (d.1 d.2.1.val) d.2.1.property).symm (PrincipalSpecializationImage d).2
noncomputable abbrev PrincipalSpecializationUnit {S R : Type} [CommRing R] [CommRing S] (x : PrincipalSpecialization R S) : Prop := IsUnit x.2.2
noncomputable abbrev PrincipalRestriction {R : Type} [CommRing R] (u : AwayClassData R) (y : R) : AwayClassData R := ⟨u.1 * y, IsLocalization.Away.awayToAwayRight u.1 y u.2⟩
/-- Point of a localization spectrum. -/
noncomputable abbrev LocalizedSpectrumPoint (R : Type) [CommRing R] : Type :=
  Σ d : Submonoid R, PrimeSpectrum (Localization d)
/-- Prime avoiding a multiplicative set. -/
noncomputable abbrev LocalizedAdmissiblePrime (R : Type) [CommRing R] : Type :=
  Σ d : Submonoid R, {I : Ideal R // I.IsPrime ∧ Disjoint (d : Set R) (I : Set R)}
noncomputable abbrev LocalizedSpectrumContraction {R : Type} [CommRing R] (x : LocalizedSpectrumPoint R) : LocalizedAdmissiblePrime R := let y := IsLocalization.primeSpectrumOrderIso x.1 (Localization x.1) x.2; ⟨x.1,y.val.asIdeal,y.val.isPrime,y.property⟩
noncomputable abbrev LocalizedSpectrumExtension {R : Type} [CommRing R] (x : LocalizedAdmissiblePrime R) : LocalizedSpectrumPoint R := let y := (IsLocalization.orderIsoOfPrime x.1 (Localization x.1)).symm x.2; ⟨x.1,y.val,y.property⟩
noncomputable abbrev LocalizedOverZero {R : Type} [CommRing R] (x : LocalizedSpectrumPoint R) : Prop := x.2.asIdeal.under R = ⊥
noncomputable abbrev LocalizedZeroPrime {R : Type} [CommRing R] (x : LocalizedAdmissiblePrime R) : Prop := x.2.val = ⊥
/-- Point of a prime localization spectrum. -/
noncomputable abbrev LocalRingSpectrumPoint (R : Type) [CommRing R] : Type :=
  Σ d : PrimeSpectrum R, PrimeSpectrum (Localization.AtPrime d.asIdeal)
/-- Nested pair of primes. -/
noncomputable abbrev LocalRingAdmissiblePrime (R : Type) [CommRing R] : Type :=
  Σ d : PrimeSpectrum R, {I : Ideal R // I.IsPrime ∧ I ≤ d.asIdeal}
noncomputable abbrev LocalRingSpectrumContraction {R : Type} [CommRing R] (x : LocalRingSpectrumPoint R) : LocalRingAdmissiblePrime R := let y := IsLocalization.AtPrime.primeSpectrumOrderIso (Localization.AtPrime x.1.asIdeal) x.1.asIdeal x.2; ⟨x.1,y.val.asIdeal,y.val.isPrime,y.property⟩
noncomputable abbrev LocalRingSpectrumExtension {R : Type} [CommRing R] (x : LocalRingAdmissiblePrime R) : LocalRingSpectrumPoint R := let y := (IsLocalization.AtPrime.orderIsoOfPrime (Localization.AtPrime x.1.asIdeal) x.1.asIdeal).symm x.2; ⟨x.1,y.val,y.property⟩
noncomputable abbrev LocalRingOverZero {R : Type} [CommRing R] (x : LocalRingSpectrumPoint R) : Prop := x.2.asIdeal.under R = ⊥
noncomputable abbrev LocalRingZeroPrime {R : Type} [CommRing R] (x : LocalRingAdmissiblePrime R) : Prop := x.2.val = ⊥
/-- Module over a localization. -/
noncomputable abbrev LocalizationModuleObject (R : Type) [CommRing R] : Type 1 :=
  Σ s : Submonoid R, Σ M : ModuleCat.{0} R, {a : Module (Localization s) M // letI := a; IsScalarTower R (Localization s) M}
/-- Base ring module tensor. -/
noncomputable abbrev LocalizationModuleTensor (R : Type) [CommRing R] : Type 1 :=
  Σ d : LocalizationModuleObject R, TensorProduct R (Localization d.1) d.2.1
noncomputable abbrev LocalizationModuleTensorBaseOf {R : Type} [CommRing R] (d : LocalizationModuleObject R) (x : LocalizationModuleTensor R) : Prop := x.1 = d
/-- Localized scalar module tensor. -/
noncomputable abbrev LocalizationModuleLocalized (R : Type) [CommRing R] : Type 1 :=
  Σ d : LocalizationModuleObject R, letI := d.2.2.val; letI := d.2.2.property; TensorProduct (Localization d.1) (Localization d.1) d.2.1
noncomputable abbrev LocalizationModuleLocalizedBaseOf {R : Type} [CommRing R] (d : LocalizationModuleObject R) (x : LocalizationModuleLocalized R) : Prop := x.1 = d
/-- Local module element. -/
noncomputable abbrev LocalizationModuleElement (R : Type) [CommRing R] : Type 1 :=
  Σ d : LocalizationModuleObject R, ↥d.2.1
noncomputable abbrev LocalizationModuleElementBaseOf {R : Type} [CommRing R] (d : LocalizationModuleObject R) (x : LocalizationModuleElement R) : Prop := x.1 = d
noncomputable abbrev LocalizationModuleForget {R : Type} [CommRing R] (x : LocalizationModuleLocalized R) : LocalizationModuleTensor R := let d := x.1; letI := d.2.2.val; letI := d.2.2.property; ⟨d,(IsLocalization.moduleTensorEquiv d.1 (Localization d.1) (Localization d.1) d.2.1) x.2⟩
noncomputable abbrev LocalizationModuleEnrich {R : Type} [CommRing R] (x : LocalizationModuleTensor R) : LocalizationModuleLocalized R := let d := x.1; letI := d.2.2.val; letI := d.2.2.property; ⟨d,((IsLocalization.moduleTensorEquiv d.1 (Localization d.1) (Localization d.1) d.2.1).symm) x.2⟩
noncomputable abbrev LocalizationModuleContract {R : Type} [CommRing R] (x : LocalizationModuleTensor R) : LocalizationModuleElement R := let d := x.1; letI := d.2.2.val; letI := d.2.2.property; ⟨d,(IsLocalization.moduleLid d.1 (Localization d.1) d.2.1) x.2⟩
noncomputable abbrev LocalizationModuleUnit {R : Type} [CommRing R] (x : LocalizationModuleElement R) : LocalizationModuleTensor R := let d := x.1; letI := d.2.2.val; letI := d.2.2.property; ⟨d,((IsLocalization.moduleLid d.1 (Localization d.1) d.2.1).symm) x.2⟩
noncomputable abbrev LocalizationModuleZero {R : Type} [CommRing R] (x : LocalizationModuleTensor R) : Prop := x.2 = 0
noncomputable abbrev LocalizationModuleElementZero {R : Type} [CommRing R] (x : LocalizationModuleElement R) : Prop := x.2 = 0
/-- Commutative algebra over a localization. -/
noncomputable abbrev LocalizationAlgebraObject (R : Type) [CommRing R] : Type 1 :=
  Σ s : Submonoid R, Σ M : CommAlgCat.{0} R, {a : Algebra (Localization s) M // letI := a; IsScalarTower R (Localization s) M}
/-- Base ring algebra tensor. -/
noncomputable abbrev LocalizationAlgebraTensor (R : Type) [CommRing R] : Type 1 :=
  Σ d : LocalizationAlgebraObject R, TensorProduct R (Localization d.1) d.2.1
noncomputable abbrev LocalizationAlgebraTensorBaseOf {R : Type} [CommRing R] (d : LocalizationAlgebraObject R) (x : LocalizationAlgebraTensor R) : Prop := x.1 = d
/-- Localized scalar algebra tensor. -/
noncomputable abbrev LocalizationAlgebraLocalized (R : Type) [CommRing R] : Type 1 :=
  Σ d : LocalizationAlgebraObject R, letI := d.2.2.val; letI := d.2.2.property; TensorProduct (Localization d.1) (Localization d.1) d.2.1
noncomputable abbrev LocalizationAlgebraLocalizedBaseOf {R : Type} [CommRing R] (d : LocalizationAlgebraObject R) (x : LocalizationAlgebraLocalized R) : Prop := x.1 = d
/-- Local algebra element. -/
noncomputable abbrev LocalizationAlgebraElement (R : Type) [CommRing R] : Type 1 :=
  Σ d : LocalizationAlgebraObject R, ↥d.2.1
noncomputable abbrev LocalizationAlgebraElementBaseOf {R : Type} [CommRing R] (d : LocalizationAlgebraObject R) (x : LocalizationAlgebraElement R) : Prop := x.1 = d
noncomputable abbrev LocalizationAlgebraForget {R : Type} [CommRing R] (x : LocalizationAlgebraLocalized R) : LocalizationAlgebraTensor R := let d := x.1; letI := d.2.2.val; letI := d.2.2.property; ⟨d,(IsLocalization.algebraTensorEquiv d.1 (Localization d.1) (Localization d.1) d.2.1) x.2⟩
noncomputable abbrev LocalizationAlgebraEnrich {R : Type} [CommRing R] (x : LocalizationAlgebraTensor R) : LocalizationAlgebraLocalized R := let d := x.1; letI := d.2.2.val; letI := d.2.2.property; ⟨d,((IsLocalization.algebraTensorEquiv d.1 (Localization d.1) (Localization d.1) d.2.1).symm) x.2⟩
noncomputable abbrev LocalizationAlgebraContract {R : Type} [CommRing R] (x : LocalizationAlgebraTensor R) : LocalizationAlgebraElement R := let d := x.1; letI := d.2.2.val; letI := d.2.2.property; ⟨d,(IsLocalization.algebraLid d.1 (Localization d.1) d.2.1) x.2⟩
noncomputable abbrev LocalizationAlgebraUnit {R : Type} [CommRing R] (x : LocalizationAlgebraElement R) : LocalizationAlgebraTensor R := let d := x.1; letI := d.2.2.val; letI := d.2.2.property; ⟨d,((IsLocalization.algebraLid d.1 (Localization d.1) d.2.1).symm) x.2⟩
noncomputable abbrev LocalizationAlgebraZero {R : Type} [CommRing R] (x : LocalizationAlgebraTensor R) : Prop := x.2 = 0
noncomputable abbrev LocalizationAlgebraElementZero {R : Type} [CommRing R] (x : LocalizationAlgebraElement R) : Prop := x.2 = 0
/-- Module localization presentation. -/
noncomputable abbrev ModuleLocalizationWitness (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] : Type 1 :=
  Σ S : Submonoid R, Σ N : ModuleCat.{0} R, {f : M →ₗ[R] N // IsLocalizedModule S f}
/-- Target vector. -/
noncomputable abbrev ModuleLocalizationVector (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] : Type 1 :=
  Σ d : ModuleLocalizationWitness R M, ↥d.2.1
noncomputable abbrev ModuleLocalizationVectorBaseOf {M R : Type} [CommRing R] [AddCommGroup M] [Module R M] (d : ModuleLocalizationWitness R M) (x : ModuleLocalizationVector R M) : Prop := x.1 = d
/-- Standard module fraction. -/
noncomputable abbrev ModuleLocalizationFraction (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] : Type 1 :=
  Σ d : ModuleLocalizationWitness R M, LocalizedModule d.1 M
noncomputable abbrev ModuleLocalizationFractionBaseOf {M R : Type} [CommRing R] [AddCommGroup M] [Module R M] (d : ModuleLocalizationWitness R M) (x : ModuleLocalizationFraction R M) : Prop := x.1 = d
noncomputable abbrev ModuleLocalizationImage {M R : Type} [CommRing R] [AddCommGroup M] [Module R M] (x : ModuleLocalizationFraction R M) : ModuleLocalizationVector R M := let d := x.1; letI := d.2.2.property; ⟨d,IsLocalizedModule.fromLocalizedModule d.1 d.2.2.val x.2⟩
noncomputable abbrev ModuleLocalizationBack {M R : Type} [CommRing R] [AddCommGroup M] [Module R M] (x : ModuleLocalizationVector R M) : ModuleLocalizationFraction R M := let d := x.1; letI := d.2.2.property; ⟨d,(IsLocalizedModule.iso d.1 d.2.2.val).symm x.2⟩
noncomputable abbrev ModuleLocalizationBaseChange {M R : Type} [CommRing R] [AddCommGroup M] [Module R M] (x : M) (d : ModuleLocalizationWitness R M) : ModuleLocalizationVector R M := ⟨d,d.2.2.val x⟩
noncomputable abbrev ModuleLocalizationAtOne {M R : Type} [CommRing R] [AddCommGroup M] [Module R M] (x : M) (d : ModuleLocalizationWitness R M) : ModuleLocalizationVector R M := letI := d.2.2.property; ⟨d,IsLocalizedModule.mk' d.2.2.val x (1 : d.1)⟩
noncomputable abbrev ModuleTargetZero {M R : Type} [CommRing R] [AddCommGroup M] [Module R M] (x : ModuleLocalizationVector R M) : Prop := x.2 = 0
noncomputable abbrev ModuleFractionVanishes {M R : Type} [CommRing R] [AddCommGroup M] [Module R M] (x : ModuleLocalizationFraction R M) : Prop := let d := x.1; letI := d.2.2.property; IsLocalizedModule.fromLocalizedModule' d.1 d.2.2.val x.2 = 0
/-- Parallel localization pair. -/
noncomputable abbrev PairedLocalizations (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] : Type 1 :=
  Σ S : Submonoid R, Σ N : ModuleCat.{0} R, Σ P : ModuleCat.{0} R, {f : M →ₗ[R] N // IsLocalizedModule S f} × {g : M →ₗ[R] P // IsLocalizedModule S g}
/-- First target vector. -/
noncomputable abbrev PairedLocalizationsFirst (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] : Type 1 :=
  Σ d : PairedLocalizations R M, ↥d.2.1
noncomputable abbrev PairedLocalizationsFirstBaseOf {M R : Type} [CommRing R] [AddCommGroup M] [Module R M] (d : PairedLocalizations R M) (x : PairedLocalizationsFirst R M) : Prop := x.1 = d
/-- Second target vector. -/
noncomputable abbrev PairedLocalizationsSecond (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] : Type 1 :=
  Σ d : PairedLocalizations R M, ↥d.2.2.1
noncomputable abbrev PairedLocalizationsSecondBaseOf {M R : Type} [CommRing R] [AddCommGroup M] [Module R M] (d : PairedLocalizations R M) (x : PairedLocalizationsSecond R M) : Prop := x.1 = d
noncomputable abbrev PairedLocalizationsTransfer {M R : Type} [CommRing R] [AddCommGroup M] [Module R M] (x : PairedLocalizationsFirst R M) : PairedLocalizationsSecond R M := let d := x.1; letI := d.2.2.2.1.property; letI := d.2.2.2.2.property; ⟨d,IsLocalizedModule.linearEquiv d.1 d.2.2.2.1.val d.2.2.2.2.val x.2⟩
noncomputable abbrev PairedLocalizationsReverse {M R : Type} [CommRing R] [AddCommGroup M] [Module R M] (x : PairedLocalizationsSecond R M) : PairedLocalizationsFirst R M := let d := x.1; letI := d.2.2.2.1.property; letI := d.2.2.2.2.property; ⟨d,(IsLocalizedModule.linearEquiv d.1 d.2.2.2.1.val d.2.2.2.2.val).symm x.2⟩
noncomputable abbrev PairedLocalizationsAction {M R : Type} [CommRing R] [AddCommGroup M] [Module R M] (φ : ChosenLinearEnd R M) (x : PairedLocalizationsFirst R M) : PairedLocalizationsSecond R M := let d := x.1; letI := d.2.2.2.1.property; letI := d.2.2.2.2.property; ⟨d,IsLocalizedModule.map d.1 d.2.2.2.1.val d.2.2.2.2.val φ x.2⟩
noncomputable abbrev PairedLocalizationsZero {M R : Type} [CommRing R] [AddCommGroup M] [Module R M] (x : PairedLocalizationsSecond R M) : Prop := x.2 = 0
noncomputable abbrev PairedLocalizationsFirstZero {M R : Type} [CommRing R] [AddCommGroup M] [Module R M] (x : PairedLocalizationsFirst R M) : Prop := x.2 = 0
/-- Nested localization pair. -/
noncomputable abbrev NestedLocalizations (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] : Type 1 :=
  Σ S : Submonoid R, Σ T : {T : Submonoid R // S ≤ T}, Σ N : ModuleCat.{0} R, Σ P : ModuleCat.{0} R, {f : M →ₗ[R] N // IsLocalizedModule S f} × {g : M →ₗ[R] P // IsLocalizedModule T.val g}
/-- First stage vector. -/
noncomputable abbrev NestedLocalizationsFirst (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] : Type 1 :=
  Σ d : NestedLocalizations R M, ↥d.2.2.1
noncomputable abbrev NestedLocalizationsFirstBaseOf {M R : Type} [CommRing R] [AddCommGroup M] [Module R M] (d : NestedLocalizations R M) (x : NestedLocalizationsFirst R M) : Prop := x.1 = d
/-- Second stage vector. -/
noncomputable abbrev NestedLocalizationsSecond (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] : Type 1 :=
  Σ d : NestedLocalizations R M, ↥d.2.2.2.1
noncomputable abbrev NestedLocalizationsSecondBaseOf {M R : Type} [CommRing R] [AddCommGroup M] [Module R M] (d : NestedLocalizations R M) (x : NestedLocalizationsSecond R M) : Prop := x.1 = d
noncomputable abbrev NestedLocalizationsFirstImage {M R : Type} [CommRing R] [AddCommGroup M] [Module R M] (x : M) (d : NestedLocalizations R M) : NestedLocalizationsFirst R M := ⟨d,d.2.2.2.2.1.val x⟩
noncomputable abbrev NestedLocalizationsSecondImage {M R : Type} [CommRing R] [AddCommGroup M] [Module R M] (x : M) (d : NestedLocalizations R M) : NestedLocalizationsSecond R M := ⟨d,d.2.2.2.2.2.val x⟩
noncomputable abbrev NestedLocalizationsTransition {M R : Type} [CommRing R] [AddCommGroup M] [Module R M] (x : NestedLocalizationsFirst R M) : NestedLocalizationsSecond R M := let d := x.1; letI := d.2.2.2.2.1.property; letI := d.2.2.2.2.2.property; ⟨d,IsLocalizedModule.liftOfLE d.1 d.2.1.val d.2.1.property d.2.2.2.2.1.val d.2.2.2.2.2.val x.2⟩
/-- Module base change. -/
noncomputable abbrev ModuleBaseChangeData (R A : Type) [CommRing R] [CommRing A] [Algebra R A] : Type 1 :=
  Σ M : ModuleCat.{0} R, Σ N : ModuleCat.{0} R, Σ b : {a : Module A N // letI := a; IsScalarTower R A N}, letI := b.val; letI := b.property; {f : M →ₗ[R] N // IsBaseChange A f}
/-- Source endomorphism. -/
noncomputable abbrev ScalarSourceEnd (R A : Type) [CommRing R] [CommRing A] [Algebra R A] : Type 1 :=
  Σ d : ModuleBaseChangeData R A, Module.End R d.1
noncomputable abbrev ScalarSourceEndBaseOf {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (d : ModuleBaseChangeData R A) (x : ScalarSourceEnd R A) : Prop := x.1 = d
/-- Target endomorphism. -/
noncomputable abbrev ScalarTargetEnd (R A : Type) [CommRing R] [CommRing A] [Algebra R A] : Type 1 :=
  Σ d : ModuleBaseChangeData R A, letI := d.2.2.1.val; letI := d.2.2.1.property; Module.End A d.2.1
noncomputable abbrev ScalarTargetEndBaseOf {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (d : ModuleBaseChangeData R A) (x : ScalarTargetEnd R A) : Prop := x.1 = d
/-- Source functional. -/
noncomputable abbrev ScalarSourceDual (R A : Type) [CommRing R] [CommRing A] [Algebra R A] : Type 1 :=
  Σ d : ModuleBaseChangeData R A, Module.Dual R d.1
noncomputable abbrev ScalarSourceDualBaseOf {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (d : ModuleBaseChangeData R A) (x : ScalarSourceDual R A) : Prop := x.1 = d
/-- Target functional. -/
noncomputable abbrev ScalarTargetDual (R A : Type) [CommRing R] [CommRing A] [Algebra R A] : Type 1 :=
  Σ d : ModuleBaseChangeData R A, letI := d.2.2.1.val; letI := d.2.2.1.property; Module.Dual A d.2.1
noncomputable abbrev ScalarTargetDualBaseOf {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (d : ModuleBaseChangeData R A) (x : ScalarTargetDual R A) : Prop := x.1 = d
/-- Base change tensor. -/
noncomputable abbrev ScalarBaseTensor (R A : Type) [CommRing R] [CommRing A] [Algebra R A] : Type 1 :=
  Σ d : ModuleBaseChangeData R A, TensorProduct R A d.1
noncomputable abbrev ScalarBaseTensorBaseOf {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (d : ModuleBaseChangeData R A) (x : ScalarBaseTensor R A) : Prop := x.1 = d
/-- Base change vector. -/
noncomputable abbrev ScalarBaseVector (R A : Type) [CommRing R] [CommRing A] [Algebra R A] : Type 1 :=
  Σ d : ModuleBaseChangeData R A, ↥d.2.1
noncomputable abbrev ScalarBaseVectorBaseOf {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (d : ModuleBaseChangeData R A) (x : ScalarBaseVector R A) : Prop := x.1 = d
noncomputable abbrev ScalarExtendEnd {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (x : ScalarSourceEnd R A) : ScalarTargetEnd R A := let d := x.1; letI := d.2.2.1.val; letI := d.2.2.1.property; ⟨d,d.2.2.2.property.endHom x.2⟩
noncomputable abbrev ScalarLiftEnd {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (x : ScalarSourceEnd R A) : ScalarTargetEnd R A := let d := x.1; letI := d.2.2.1.val; letI := d.2.2.1.property; ⟨d,d.2.2.2.property.lift (d.2.2.2.val.comp x.2)⟩
noncomputable abbrev ScalarExtendDual {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (x : ScalarSourceDual R A) : ScalarTargetDual R A := let d := x.1; letI := d.2.2.1.val; letI := d.2.2.1.property; ⟨d,d.2.2.2.property.toDual x.2⟩
noncomputable abbrev ScalarTensorImage {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (x : ScalarBaseTensor R A) : ScalarBaseVector R A := let d := x.1; letI := d.2.2.1.val; letI := d.2.2.1.property; ⟨d,d.2.2.2.property.equiv x.2⟩
noncomputable abbrev ScalarTensorBack {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (x : ScalarBaseVector R A) : ScalarBaseTensor R A := let d := x.1; letI := d.2.2.1.val; letI := d.2.2.1.property; ⟨d,d.2.2.2.property.equiv.symm x.2⟩
noncomputable abbrev SourceDualZero {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (x : ScalarSourceDual R A) : Prop := x.2 = 0
noncomputable abbrev TargetDualZero {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (x : ScalarTargetDual R A) : Prop := let d := x.1; letI := d.2.2.1.val; letI := d.2.2.1.property; x.2 = 0
/-- Tensor product presentation. -/
noncomputable abbrev UniversalTensorData (R : Type) [CommRing R] : Type 1 :=
  Σ A B C : ModuleCat.{0} R, {f : A →ₗ[R] B →ₗ[R] C // IsTensorProduct f}
/-- Presented tensor. -/
noncomputable abbrev UniversalTensorVector (R : Type) [CommRing R] : Type 1 :=
  Σ d : UniversalTensorData R, ↥d.2.2.1
noncomputable abbrev UniversalTensorVectorBaseOf {R : Type} [CommRing R] (d : UniversalTensorData R) (x : UniversalTensorVector R) : Prop := x.1 = d
/-- Canonical tensor. -/
noncomputable abbrev UniversalStandardTensor (R : Type) [CommRing R] : Type 1 :=
  Σ d : UniversalTensorData R, TensorProduct R d.1 d.2.1
noncomputable abbrev UniversalStandardTensorBaseOf {R : Type} [CommRing R] (d : UniversalTensorData R) (x : UniversalStandardTensor R) : Prop := x.1 = d
/-- Tensor endomorphism. -/
noncomputable abbrev PresentedEnd (R : Type) [CommRing R] : Type 1 :=
  Σ d : UniversalTensorData R, Module.End R d.2.2.1
noncomputable abbrev PresentedEndBaseOf {R : Type} [CommRing R] (d : UniversalTensorData R) (x : PresentedEnd R) : Prop := x.1 = d
/-- Bilinear map into the target. -/
noncomputable abbrev PresentedBilinear (R : Type) [CommRing R] : Type 1 :=
  Σ d : UniversalTensorData R, d.1 →ₗ[R] d.2.1 →ₗ[R] d.2.2.1
noncomputable abbrev PresentedBilinearBaseOf {R : Type} [CommRing R] (d : UniversalTensorData R) (x : PresentedBilinear R) : Prop := x.1 = d
/-- Pair of factor endomorphisms. -/
noncomputable abbrev PresentedFactorEnd (R : Type) [CommRing R] : Type 1 :=
  Σ d : UniversalTensorData R, Module.End R d.1 × Module.End R d.2.1
noncomputable abbrev PresentedFactorEndBaseOf {R : Type} [CommRing R] (d : UniversalTensorData R) (x : PresentedFactorEnd R) : Prop := x.1 = d
noncomputable abbrev TensorPresentationBackward {R : Type} [CommRing R] (x : UniversalTensorVector R) : UniversalStandardTensor R := ⟨x.1,x.1.2.2.2.property.equiv.symm x.2⟩
noncomputable abbrev TensorPresentationForward {R : Type} [CommRing R] (x : UniversalStandardTensor R) : UniversalTensorVector R := ⟨x.1,x.1.2.2.2.property.equiv x.2⟩
noncomputable abbrev PresentedLift {R : Type} [CommRing R] (x : PresentedBilinear R) : PresentedEnd R := ⟨x.1,x.1.2.2.2.property.lift x.2⟩
noncomputable abbrev PresentedInduced {R : Type} [CommRing R] (x : PresentedFactorEnd R) : PresentedEnd R := ⟨x.1,x.1.2.2.2.property.map x.1.2.2.2.property x.2.1 x.2.2⟩
noncomputable abbrev PresentedEndIsId {R : Type} [CommRing R] (x : PresentedEnd R) : Prop := x.2 = LinearMap.id
noncomputable abbrev PresentedFactorIdentity {R : Type} [CommRing R] (x : PresentedFactorEnd R) : Prop := x.2 = (LinearMap.id,LinearMap.id)
noncomputable abbrev PresentedBilinearIsDefining {R : Type} [CommRing R] (x : PresentedBilinear R) : Prop := x.2 = x.1.2.2.2.val
noncomputable abbrev PresentedTensorZero {R : Type} [CommRing R] (x : UniversalTensorVector R) : Prop := x.2 = 0
noncomputable abbrev CanonicalTensorZero {R : Type} [CommRing R] (x : UniversalStandardTensor R) : Prop := x.2 = 0
/-- Witt vector with a marked coordinate. -/
noncomputable abbrev WittCoordinateData (R : Type) [CommRing R] : Type :=
  Σ p : Nat.Primes, ℕ × WittVector p.val R
/-- Pair of Witt vectors with a common marked coordinate. -/
noncomputable abbrev WittCoordinatePair (R : Type) [CommRing R] : Type :=
  Σ p : Nat.Primes, ℕ × WittVector p.val R × WittVector p.val R
noncomputable abbrev WittMarkedValue {R : Type} [CommRing R] (x : WittCoordinateData R) : R := x.2.2.coeff x.2.1
noncomputable abbrev WittInitialMark {R : Type} [CommRing R] (x : WittCoordinateData R) : Prop := x.2.1 = 0
noncomputable abbrev MarkedWittAdd {R : Type} [CommRing R] (x : WittCoordinatePair R) : WittCoordinateData R := letI : Fact x.1.val.Prime := ⟨x.1.property⟩; ⟨x.1,x.2.1,x.2.2.1 + x.2.2.2⟩
noncomputable abbrev EvaluateWittAdd {R : Type} [CommRing R] (x : WittCoordinatePair R) : R := letI : Fact x.1.val.Prime := ⟨x.1.property⟩; WittVector.peval (WittVector.wittAdd x.1.val x.2.1) ![x.2.2.1.coeff,x.2.2.2.coeff]
noncomputable abbrev MarkedWittSub {R : Type} [CommRing R] (x : WittCoordinatePair R) : WittCoordinateData R := letI : Fact x.1.val.Prime := ⟨x.1.property⟩; ⟨x.1,x.2.1,x.2.2.1 - x.2.2.2⟩
noncomputable abbrev EvaluateWittSub {R : Type} [CommRing R] (x : WittCoordinatePair R) : R := letI : Fact x.1.val.Prime := ⟨x.1.property⟩; WittVector.peval (WittVector.wittSub x.1.val x.2.1) ![x.2.2.1.coeff,x.2.2.2.coeff]
noncomputable abbrev MarkedWittMul {R : Type} [CommRing R] (x : WittCoordinatePair R) : WittCoordinateData R := letI : Fact x.1.val.Prime := ⟨x.1.property⟩; ⟨x.1,x.2.1,x.2.2.1 * x.2.2.2⟩
noncomputable abbrev EvaluateWittMul {R : Type} [CommRing R] (x : WittCoordinatePair R) : R := letI : Fact x.1.val.Prime := ⟨x.1.property⟩; WittVector.peval (WittVector.wittMul x.1.val x.2.1) ![x.2.2.1.coeff,x.2.2.2.coeff]
noncomputable abbrev MarkedWittNeg {R : Type} [CommRing R] (x : WittCoordinateData R) : WittCoordinateData R := letI : Fact x.1.val.Prime := ⟨x.1.property⟩; ⟨x.1,x.2.1,-x.2.2⟩
noncomputable abbrev EvaluateWittNeg {R : Type} [CommRing R] (x : WittCoordinateData R) : R := letI : Fact x.1.val.Prime := ⟨x.1.property⟩; WittVector.peval (WittVector.wittNeg x.1.val x.2.1) ![x.2.2.coeff]
noncomputable abbrev EvaluateWittZero {R : Type} [CommRing R] (x : WittCoordinateData R) : R := letI : Fact x.1.val.Prime := ⟨x.1.property⟩; WittVector.peval (WittVector.wittZero x.1.val x.2.1) ![]
noncomputable abbrev EvaluateWittOne {R : Type} [CommRing R] (x : WittCoordinateData R) : R := letI : Fact x.1.val.Prime := ⟨x.1.property⟩; WittVector.peval (WittVector.wittOne x.1.val x.2.1) ![]
/-- Marked witt natural multiple. -/
noncomputable abbrev WittNaturalMultiple (R : Type) [CommRing R] : Type :=
  WittCoordinateData R × ℕ
noncomputable abbrev WittNaturalCoefficient {R : Type} [CommRing R] (x : WittNaturalMultiple R) : R := letI : Fact x.1.1.val.Prime := ⟨x.1.1.property⟩; WittVector.peval (WittVector.wittNSMul x.1.1.val x.2 x.1.2.1) ![x.1.2.2.coeff]
noncomputable abbrev WittNaturalMultipleResult {R : Type} [CommRing R] (x : WittNaturalMultiple R) : WittCoordinateData R := letI : Fact x.1.1.val.Prime := ⟨x.1.1.property⟩; ⟨x.1.1,x.1.2.1,x.2 • x.1.2.2⟩
noncomputable abbrev WittMultiplicationByNatural {R : Type} [CommRing R] (x : WittNaturalMultiple R) : R := letI : Fact x.1.1.val.Prime := ⟨x.1.1.property⟩; MvPolynomial.aeval x.1.2.2.coeff (WittVector.wittMulN x.1.1.val x.2 x.1.2.1)
/-- Marked witt integral multiple. -/
noncomputable abbrev WittIntegralMultiple (R : Type) [CommRing R] : Type :=
  WittCoordinateData R × ℤ
noncomputable abbrev WittIntegralMultipleCoefficient {R : Type} [CommRing R] (x : WittIntegralMultiple R) : R := letI : Fact x.1.1.val.Prime := ⟨x.1.1.property⟩; WittVector.peval (WittVector.wittZSMul x.1.1.val x.2 x.1.2.1) ![x.1.2.2.coeff]
noncomputable abbrev WittIntegralMultipleResult {R : Type} [CommRing R] (x : WittIntegralMultiple R) : WittCoordinateData R := letI : Fact x.1.1.val.Prime := ⟨x.1.1.property⟩; ⟨x.1.1,x.1.2.1,x.2 • x.1.2.2⟩
/-- Marked witt power. -/
noncomputable abbrev WittPower (R : Type) [CommRing R] : Type :=
  WittCoordinateData R × ℕ
noncomputable abbrev WittPowerCoefficient {R : Type} [CommRing R] (x : WittPower R) : R := letI : Fact x.1.1.val.Prime := ⟨x.1.1.property⟩; WittVector.peval (WittVector.wittPow x.1.1.val x.2 x.1.2.1) ![x.1.2.2.coeff]
noncomputable abbrev WittPowerResult {R : Type} [CommRing R] (x : WittPower R) : WittCoordinateData R := letI : Fact x.1.1.val.Prime := ⟨x.1.1.property⟩; ⟨x.1.1,x.1.2.1,x.1.2.2 ^ x.2⟩
noncomputable abbrev WittPowerZero {R : Type} [CommRing R] (x : WittPower R) : Prop := x.2 = 0
noncomputable abbrev WittMarkedOne {R : Type} [CommRing R] (x : WittCoordinateData R) : Prop := letI : Fact x.1.val.Prime := ⟨x.1.property⟩; x.2.2 = 1
/-- Witt index. -/
noncomputable abbrev PrimeCoordinate : Type :=
  Nat.Primes × ℕ
/-- Integral coordinate polynomial. -/
noncomputable abbrev IntegralCoordinatePolynomial : Type :=
  MvPolynomial ℕ ℤ
/-- Rational coordinate polynomial. -/
noncomputable abbrev RationalCoordinatePolynomial : Type :=
  MvPolynomial ℕ ℚ
/-- Polynomial in two coordinate families. -/
noncomputable abbrev TwoFamilyPolynomial : Type :=
  MvPolynomial (Fin 2 × ℕ) ℤ
noncomputable abbrev IntegralGhostPolynomial (x : PrimeCoordinate) : IntegralCoordinatePolynomial := letI : Fact x.1.val.Prime := ⟨x.1.property⟩; wittPolynomial x.1.val ℤ x.2
noncomputable abbrev IntegralFrobeniusPolynomial (x : PrimeCoordinate) : IntegralCoordinatePolynomial := letI : Fact x.1.val.Prime := ⟨x.1.property⟩; WittVector.frobeniusPoly x.1.val x.2
noncomputable abbrev RationalFrobeniusPolynomial (x : PrimeCoordinate) : RationalCoordinatePolynomial := letI : Fact x.1.val.Prime := ⟨x.1.property⟩; WittVector.frobeniusPolyRat x.1.val x.2
noncomputable abbrev WittRationalization (x : IntegralCoordinatePolynomial) : RationalCoordinatePolynomial := MvPolynomial.map (Int.castRingHom ℚ) x
noncomputable abbrev ShiftPolynomial (x : PrimeCoordinate) : IntegralCoordinatePolynomial := letI : Fact x.1.val.Prime := ⟨x.1.property⟩; WittVector.verschiebungPoly x.2
noncomputable abbrev PrimeInitial (x : PrimeCoordinate) : Prop := x.2 = 0
noncomputable abbrev CoordinateNoConstant (x : IntegralCoordinatePolynomial) : Prop := MvPolynomial.constantCoeff x = 0
noncomputable abbrev CoordinateIsZero (x : IntegralCoordinatePolynomial) : Prop := x = 0
noncomputable abbrev WittBinarywittPolyProd (x : PrimeCoordinate) : TwoFamilyPolynomial := letI : Fact x.1.val.Prime := ⟨x.1.property⟩; WittVector.wittPolyProd x.1.val x.2
noncomputable abbrev WittBinarypolyOfInterest (x : PrimeCoordinate) : TwoFamilyPolynomial := letI : Fact x.1.val.Prime := ⟨x.1.property⟩; WittVector.polyOfInterest x.1.val x.2
noncomputable abbrev WittBinaryBound (x : TwoFamilyPolynomial) (d : PrimeCoordinate) : Prop := x.vars ⊆ Finset.univ ×ˢ Finset.range (d.2 + 1)
/-- Indexed system of submodules. -/
noncomputable abbrev SubmoduleFamilyData (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] : Type 1 :=
  Σ I : Type, I → Submodule R M
/-- Direct sum vector. -/
noncomputable abbrev SumFamilyVector (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] : Type 1 :=
  Σ d : SubmoduleFamilyData R M, DirectSum d.1 fun i => ↥(d.2 i)
noncomputable abbrev SumFamilyVectorBaseOf {M R : Type} [CommRing R] [AddCommGroup M] [Module R M] (d : SubmoduleFamilyData R M) (x : SumFamilyVector R M) : Prop := x.1 = d
/-- Component vector. -/
noncomputable abbrev SumComponent (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] : Type 1 :=
  Σ d : SubmoduleFamilyData R M, Σ i : d.1, ↥(d.2 i)
noncomputable abbrev SumComponentBaseOf {M R : Type} [CommRing R] [AddCommGroup M] [Module R M] (d : SubmoduleFamilyData R M) (x : SumComponent R M) : Prop := x.1 = d
noncomputable abbrev DirectSumAssembly {M R : Type} [CommRing R] [AddCommGroup M] [Module R M] (x : SumFamilyVector R M) : M := letI := Classical.decEq x.1.1; DirectSum.coeLinearMap x.1.2 x.2
noncomputable abbrev DirectSumSingle {M R : Type} [CommRing R] [AddCommGroup M] [Module R M] (x : SumComponent R M) : SumFamilyVector R M := letI := Classical.decEq x.1.1; ⟨x.1,DirectSum.lof R x.1.1 (fun i => ↥(x.1.2 i)) x.2.1 x.2.2⟩
noncomputable abbrev SumAmbientValue {M R : Type} [CommRing R] [AddCommGroup M] [Module R M] (x : SumComponent R M) : M := x.2.2.val
noncomputable abbrev SumZero {M R : Type} [CommRing R] [AddCommGroup M] [Module R M] (x : SumFamilyVector R M) : Prop := x.2 = 0
/-- System of linear component maps. -/
noncomputable abbrev SumLinearSystem (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] : Type 1 :=
  Σ d : SubmoduleFamilyData R M, (i : d.1) → ↥(d.2 i) →ₗ[R] M
noncomputable abbrev SumLinearSystemBaseOf {M R : Type} [CommRing R] [AddCommGroup M] [Module R M] (d : SubmoduleFamilyData R M) (x : SumLinearSystem R M) : Prop := x.1 = d
/-- Linear map from the direct sum. -/
noncomputable abbrev SumLinearSystemExtension (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] : Type 1 :=
  Σ d : SubmoduleFamilyData R M, (DirectSum d.1 fun i => ↥(d.2 i)) →ₗ[R] M
noncomputable abbrev SumLinearSystemExtensionBaseOf {M R : Type} [CommRing R] [AddCommGroup M] [Module R M] (d : SubmoduleFamilyData R M) (x : SumLinearSystemExtension R M) : Prop := x.1 = d
noncomputable abbrev SumLinearSystemMap {M R : Type} [CommRing R] [AddCommGroup M] [Module R M] (x : SumLinearSystem R M) : SumLinearSystemExtension R M := letI := Classical.decEq x.1.1; ⟨x.1,DirectSum.toModule R x.1.1 M x.2⟩
noncomputable abbrev SumLinearSystemEmpty {M R : Type} [CommRing R] [AddCommGroup M] [Module R M] (x : SumLinearSystem R M) : Prop := ∀ i, x.2 i = 0
noncomputable abbrev SumLinearSystemZero {M R : Type} [CommRing R] [AddCommGroup M] [Module R M] (x : SumLinearSystemExtension R M) : Prop := x.2 = 0
/-- System of additive component maps. -/
noncomputable abbrev SumAdditiveSystem (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] : Type 1 :=
  Σ d : SubmoduleFamilyData R M, (i : d.1) → ↥(d.2 i) →+ M
noncomputable abbrev SumAdditiveSystemBaseOf {M R : Type} [CommRing R] [AddCommGroup M] [Module R M] (d : SubmoduleFamilyData R M) (x : SumAdditiveSystem R M) : Prop := x.1 = d
/-- Additive map from the direct sum. -/
noncomputable abbrev SumAdditiveSystemExtension (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] : Type 1 :=
  Σ d : SubmoduleFamilyData R M, (DirectSum d.1 fun i => ↥(d.2 i)) →+ M
noncomputable abbrev SumAdditiveSystemExtensionBaseOf {M R : Type} [CommRing R] [AddCommGroup M] [Module R M] (d : SubmoduleFamilyData R M) (x : SumAdditiveSystemExtension R M) : Prop := x.1 = d
noncomputable abbrev SumAdditiveSystemMap {M R : Type} [CommRing R] [AddCommGroup M] [Module R M] (x : SumAdditiveSystem R M) : SumAdditiveSystemExtension R M := letI := Classical.decEq x.1.1; ⟨x.1,DirectSum.toAddMonoid x.2⟩
noncomputable abbrev SumAdditiveSystemEmpty {M R : Type} [CommRing R] [AddCommGroup M] [Module R M] (x : SumAdditiveSystem R M) : Prop := ∀ i, x.2 i = 0
noncomputable abbrev SumAdditiveSystemZero {M R : Type} [CommRing R] [AddCommGroup M] [Module R M] (x : SumAdditiveSystemExtension R M) : Prop := x.2 = 0
/-- Doubly indexed system of modules. -/
noncomputable abbrev IndexedModuleTable (R : Type) [CommRing R] : Type 1 :=
  Σ I : Type, Σ J : I → Type, (i : I) → J i → ModuleCat.{0} R
/-- Vector in the total direct sum. -/
noncomputable abbrev FlatModuleSum (R : Type) [CommRing R] : Type 1 :=
  Σ d : IndexedModuleTable R, DirectSum (Sigma d.2.1) fun s => ↥(d.2.2 s.1 s.2)
noncomputable abbrev FlatModuleSumBaseOf {R : Type} [CommRing R] (d : IndexedModuleTable R) (x : FlatModuleSum R) : Prop := x.1 = d
/-- Vector in the iterated direct sum. -/
noncomputable abbrev NestedModuleSum (R : Type) [CommRing R] : Type 1 :=
  Σ d : IndexedModuleTable R, DirectSum d.1 fun i => DirectSum (d.2.1 i) fun j => ↥(d.2.2 i j)
noncomputable abbrev NestedModuleSumBaseOf {R : Type} [CommRing R] (d : IndexedModuleTable R) (x : NestedModuleSum R) : Prop := x.1 = d
noncomputable abbrev ModuleSumByRows {R : Type} [CommRing R] (x : FlatModuleSum R) : NestedModuleSum R := letI := Classical.decEq x.1.1; ⟨x.1,DirectSum.sigmaLcurry R (δ := fun i j => ↥(x.1.2.2 i j)) x.2⟩
noncomputable abbrev ModuleSumFlatten {R : Type} [CommRing R] (x : NestedModuleSum R) : FlatModuleSum R := letI := Classical.decEq x.1.1; ⟨x.1,DirectSum.sigmaLuncurry R (δ := fun i j => ↥(x.1.2.2 i j)) x.2⟩
noncomputable abbrev FlatModuleSumZero {R : Type} [CommRing R] (x : FlatModuleSum R) : Prop := x.2 = 0
noncomputable abbrev NestedModuleSumZero {R : Type} [CommRing R] (x : NestedModuleSum R) : Prop := x.2 = 0
/-- Linear identification of the two sums. -/
noncomputable abbrev SumLinearIdentification (R : Type) [CommRing R] : Type 1 :=
  Σ d : IndexedModuleTable R, (DirectSum (Sigma d.2.1) fun s => ↥(d.2.2 s.1 s.2)) ≃ₗ[R] (DirectSum d.1 fun i => DirectSum (d.2.1 i) fun j => ↥(d.2.2 i j))
noncomputable abbrev SumLinearIdentificationBaseOf {R : Type} [CommRing R] (d : IndexedModuleTable R) (x : SumLinearIdentification R) : Prop := x.1 = d
/-- Additive identification of the two sums. -/
noncomputable abbrev SumAdditiveIdentification (R : Type) [CommRing R] : Type 1 :=
  Σ d : IndexedModuleTable R, (DirectSum (Sigma d.2.1) fun s => ↥(d.2.2 s.1 s.2)) ≃+ (DirectSum d.1 fun i => DirectSum (d.2.1 i) fun j => ↥(d.2.2 i j))
noncomputable abbrev SumAdditiveIdentificationBaseOf {R : Type} [CommRing R] (d : IndexedModuleTable R) (x : SumAdditiveIdentification R) : Prop := x.1 = d
noncomputable abbrev LinearRowIdentification {R : Type} [CommRing R] (d : IndexedModuleTable R) : SumLinearIdentification R := letI := Classical.decEq d.1; ⟨d,DirectSum.sigmaLcurryEquiv R (δ := fun i j => ↥(d.2.2 i j))⟩
noncomputable abbrev AdditiveRowIdentification {R : Type} [CommRing R] (d : IndexedModuleTable R) : SumAdditiveIdentification R := letI := Classical.decEq d.1; ⟨d,DirectSum.sigmaCurryEquiv (δ := fun i j => ↥(d.2.2 i j))⟩
noncomputable abbrev UnderlyingRowIdentification {R : Type} [CommRing R] (f : SumLinearIdentification R) : SumAdditiveIdentification R := ⟨f.1,f.2.toAddEquiv⟩
/-- Variable substitution. -/
noncomputable abbrev PolynomialVariableSubstitution (X R : Type) [CommRing R] : Type :=
  X → MvPolynomial X R
noncomputable abbrev SubstituteVariables {R X : Type} [CommRing R] (f : PolynomialVariableSubstitution X R) (u : MvPolynomial X R) : MvPolynomial X R := MvPolynomial.bind₁ f u
noncomputable abbrev TrivialVariableSubstitution {R X : Type} [CommRing R] (x : PolynomialVariableSubstitution X R) : Prop := x = MvPolynomial.X
/-- Polynomial with polynomial variables. -/
noncomputable abbrev NestedVariablePolynomial (X R : Type) [CommRing R] : Type :=
  MvPolynomial (MvPolynomial X R) R
noncomputable abbrev NestedVariablePolynomialExpand {R X : Type} [CommRing R] (v : NestedVariablePolynomial X R) : MvPolynomial X R := MvPolynomial.join₁ v
noncomputable abbrev NestedVariablePolynomialInclude {R X : Type} [CommRing R] (u : MvPolynomial X R) : NestedVariablePolynomial X R := MvPolynomial.X u
/-- Coefficient substitution. -/
noncomputable abbrev PolynomialCoefficientSubstitution (X R : Type) [CommRing R] : Type :=
  R →+* MvPolynomial X R
noncomputable abbrev SubstituteCoefficients {R X : Type} [CommRing R] (f : PolynomialCoefficientSubstitution X R) (u : MvPolynomial X R) : MvPolynomial X R := MvPolynomial.bind₂ f u
noncomputable abbrev TrivialCoefficientSubstitution {R X : Type} [CommRing R] (x : PolynomialCoefficientSubstitution X R) : Prop := x = MvPolynomial.C
/-- Polynomial with polynomial coefficients. -/
noncomputable abbrev NestedCoefficientPolynomial (X R : Type) [CommRing R] : Type :=
  MvPolynomial X (MvPolynomial X R)
noncomputable abbrev NestedCoefficientPolynomialExpand {R X : Type} [CommRing R] (v : NestedCoefficientPolynomial X R) : MvPolynomial X R := MvPolynomial.join₂ v
noncomputable abbrev NestedCoefficientPolynomialInclude {R X : Type} [CommRing R] (u : MvPolynomial X R) : NestedCoefficientPolynomial X R := MvPolynomial.C u
/-- Polynomial in an extra variable. -/
noncomputable abbrev ExtraVariablePolynomial (X R : Type) [CommRing R] : Type :=
  MvPolynomial (Option X) R
/-- Polynomial in the main variable. -/
noncomputable abbrev MainVariableExpansion (X R : Type) [CommRing R] : Type :=
  Polynomial (MvPolynomial X R)
/-- Polynomial with a parameter. -/
noncomputable abbrev ParameterExpansion (X R : Type) [CommRing R] : Type :=
  MvPolynomial X (Polynomial R)
noncomputable abbrev ExtraVariableIsX {R X : Type} [CommRing R] (x : ExtraVariablePolynomial X R) : Prop := x = MvPolynomial.X none
noncomputable abbrev ExpandExtraVariable {R X : Type} [CommRing R] (v : ExtraVariablePolynomial X R) : MainVariableExpansion X R := MvPolynomial.optionEquivLeft R X v
noncomputable abbrev RecombineExtraVariable {R X : Type} [CommRing R] (v : MainVariableExpansion X R) : ExtraVariablePolynomial X R := (MvPolynomial.optionEquivLeft R X).symm v
noncomputable abbrev IsExtraVariableItself {R X : Type} [CommRing R] (x : MainVariableExpansion X R) : Prop := x = Polynomial.X
noncomputable abbrev ExpandParameter {R X : Type} [CommRing R] (v : ExtraVariablePolynomial X R) : ParameterExpansion X R := MvPolynomial.optionEquivRight R X v
noncomputable abbrev RecombineParameter {R X : Type} [CommRing R] (v : ParameterExpansion X R) : ExtraVariablePolynomial X R := (MvPolynomial.optionEquivRight R X).symm v
noncomputable abbrev IsParameterItself {R X : Type} [CommRing R] (x : ParameterExpansion X R) : Prop := x = MvPolynomial.C Polynomial.X
/-- Pair of module families. -/
noncomputable abbrev PairedModuleFamilies (R : Type) [CommRing R] : Type 1 :=
  Σ I : Type, (I → ModuleCat.{0} R) × (I → ModuleCat.{0} R)
/-- System of linear maps between the summands. -/
noncomputable abbrev LinearSummandMaps (R : Type) [CommRing R] : Type 1 :=
  Σ d : PairedModuleFamilies R, (i : d.1) → ↥(d.2.1 i) →ₗ[R] ↥(d.2.2 i)
noncomputable abbrev LinearSummandMapsBaseOf {R : Type} [CommRing R] (d : PairedModuleFamilies R) (x : LinearSummandMaps R) : Prop := x.1 = d
/-- System of linear isomorphisms between the summands. -/
noncomputable abbrev LinearSummandIsos (R : Type) [CommRing R] : Type 1 :=
  Σ d : PairedModuleFamilies R, (i : d.1) → ↥(d.2.1 i) ≃ₗ[R] ↥(d.2.2 i)
noncomputable abbrev LinearSummandIsosBaseOf {R : Type} [CommRing R] (d : PairedModuleFamilies R) (x : LinearSummandIsos R) : Prop := x.1 = d
/-- Linear map between the direct sums. -/
noncomputable abbrev LinearSumMorphisms (R : Type) [CommRing R] : Type 1 :=
  Σ d : PairedModuleFamilies R, (DirectSum d.1 fun i => ↥(d.2.1 i)) →ₗ[R] (DirectSum d.1 fun i => ↥(d.2.2 i))
noncomputable abbrev LinearSumMorphismsBaseOf {R : Type} [CommRing R] (d : PairedModuleFamilies R) (x : LinearSumMorphisms R) : Prop := x.1 = d
/-- Linear isomorphism between the direct sums. -/
noncomputable abbrev LinearSumEquivalences (R : Type) [CommRing R] : Type 1 :=
  Σ d : PairedModuleFamilies R, (DirectSum d.1 fun i => ↥(d.2.1 i)) ≃ₗ[R] (DirectSum d.1 fun i => ↥(d.2.2 i))
noncomputable abbrev LinearSumEquivalencesBaseOf {R : Type} [CommRing R] (d : PairedModuleFamilies R) (x : LinearSumEquivalences R) : Prop := x.1 = d
noncomputable abbrev LinearSummandMapsSum {R : Type} [CommRing R] (x : LinearSummandMaps R) : LinearSumMorphisms R := ⟨x.1,DirectSum.lmap x.2⟩
noncomputable abbrev LinearSummandIsosSum {R : Type} [CommRing R] (x : LinearSummandIsos R) : LinearSumEquivalences R := ⟨x.1,DirectSum.congrLinearEquiv x.2⟩
noncomputable abbrev LinearSummandIsosForget {R : Type} [CommRing R] (x : LinearSummandIsos R) : LinearSummandMaps R := ⟨x.1,fun i => (x.2 i).toLinearMap⟩
noncomputable abbrev LinearSumEquivalencesForget {R : Type} [CommRing R] (x : LinearSumEquivalences R) : LinearSumMorphisms R := ⟨x.1,x.2.toLinearMap⟩
noncomputable abbrev LinearSummandMapsZero {R : Type} [CommRing R] (x : LinearSummandMaps R) : Prop := ∀ i, x.2 i = 0
noncomputable abbrev LinearSumMorphismsZero {R : Type} [CommRing R] (x : LinearSumMorphisms R) : Prop := x.2 = 0
/-- System of additive maps between the summands. -/
noncomputable abbrev AdditiveSummandMaps (R : Type) [CommRing R] : Type 1 :=
  Σ d : PairedModuleFamilies R, (i : d.1) → ↥(d.2.1 i) →+ ↥(d.2.2 i)
noncomputable abbrev AdditiveSummandMapsBaseOf {R : Type} [CommRing R] (d : PairedModuleFamilies R) (x : AdditiveSummandMaps R) : Prop := x.1 = d
/-- System of additive isomorphisms between the summands. -/
noncomputable abbrev AdditiveSummandIsos (R : Type) [CommRing R] : Type 1 :=
  Σ d : PairedModuleFamilies R, (i : d.1) → ↥(d.2.1 i) ≃+ ↥(d.2.2 i)
noncomputable abbrev AdditiveSummandIsosBaseOf {R : Type} [CommRing R] (d : PairedModuleFamilies R) (x : AdditiveSummandIsos R) : Prop := x.1 = d
/-- Additive map between the direct sums. -/
noncomputable abbrev AdditiveSumMorphisms (R : Type) [CommRing R] : Type 1 :=
  Σ d : PairedModuleFamilies R, (DirectSum d.1 fun i => ↥(d.2.1 i)) →+ (DirectSum d.1 fun i => ↥(d.2.2 i))
noncomputable abbrev AdditiveSumMorphismsBaseOf {R : Type} [CommRing R] (d : PairedModuleFamilies R) (x : AdditiveSumMorphisms R) : Prop := x.1 = d
/-- Additive isomorphism between the direct sums. -/
noncomputable abbrev AdditiveSumEquivalences (R : Type) [CommRing R] : Type 1 :=
  Σ d : PairedModuleFamilies R, (DirectSum d.1 fun i => ↥(d.2.1 i)) ≃+ (DirectSum d.1 fun i => ↥(d.2.2 i))
noncomputable abbrev AdditiveSumEquivalencesBaseOf {R : Type} [CommRing R] (d : PairedModuleFamilies R) (x : AdditiveSumEquivalences R) : Prop := x.1 = d
noncomputable abbrev AdditiveSummandMapsSum {R : Type} [CommRing R] (x : AdditiveSummandMaps R) : AdditiveSumMorphisms R := ⟨x.1,DirectSum.map x.2⟩
noncomputable abbrev AdditiveSummandIsosSum {R : Type} [CommRing R] (x : AdditiveSummandIsos R) : AdditiveSumEquivalences R := ⟨x.1,DirectSum.congrAddEquiv x.2⟩
noncomputable abbrev AdditiveSummandIsosForget {R : Type} [CommRing R] (x : AdditiveSummandIsos R) : AdditiveSummandMaps R := ⟨x.1,fun i => (x.2 i).toAddMonoidHom⟩
noncomputable abbrev AdditiveSumEquivalencesForget {R : Type} [CommRing R] (x : AdditiveSumEquivalences R) : AdditiveSumMorphisms R := ⟨x.1,x.2.toAddMonoidHom⟩
noncomputable abbrev AdditiveSummandMapsZero {R : Type} [CommRing R] (x : AdditiveSummandMaps R) : Prop := ∀ i, x.2 i = 0
noncomputable abbrev AdditiveSumMorphismsZero {R : Type} [CommRing R] (x : AdditiveSumMorphisms R) : Prop := x.2 = 0
/-- Doubly indexed system of additive subgroups. -/
noncomputable abbrev IndexedAdditiveTable (R : Type) [AddCommGroup R] : Type 1 :=
  Σ I : Type, Σ J : I → Type, (i : I) → J i → AddSubgroup R
/-- Element of the total direct sum. -/
noncomputable abbrev FlatAdditiveSum (R : Type) [AddCommGroup R] : Type 1 :=
  Σ d : IndexedAdditiveTable R, DirectSum (Sigma d.2.1) fun s => ↥(d.2.2 s.1 s.2)
noncomputable abbrev FlatAdditiveSumBaseOf {R : Type} [AddCommGroup R] (d : IndexedAdditiveTable R) (x : FlatAdditiveSum R) : Prop := x.1 = d
/-- Element of the iterated direct sum. -/
noncomputable abbrev NestedAdditiveSum (R : Type) [AddCommGroup R] : Type 1 :=
  Σ d : IndexedAdditiveTable R, DirectSum d.1 fun i => DirectSum (d.2.1 i) fun j => ↥(d.2.2 i j)
noncomputable abbrev NestedAdditiveSumBaseOf {R : Type} [AddCommGroup R] (d : IndexedAdditiveTable R) (x : NestedAdditiveSum R) : Prop := x.1 = d
noncomputable abbrev AdditiveSumByRows {R : Type} [AddCommGroup R] (x : FlatAdditiveSum R) : NestedAdditiveSum R := letI := Classical.decEq x.1.1; ⟨x.1,DirectSum.sigmaCurry (δ := fun i j => ↥(x.1.2.2 i j)) x.2⟩
noncomputable abbrev AdditiveSumFlatten {R : Type} [AddCommGroup R] (x : NestedAdditiveSum R) : FlatAdditiveSum R := letI := Classical.decEq x.1.1; ⟨x.1,DirectSum.sigmaUncurry (δ := fun i j => ↥(x.1.2.2 i j)) x.2⟩
noncomputable abbrev FlatAdditiveSumZero {R : Type} [AddCommGroup R] (x : FlatAdditiveSum R) : Prop := x.2 = 0
noncomputable abbrev NestedAdditiveSumZero {R : Type} [AddCommGroup R] (x : NestedAdditiveSum R) : Prop := x.2 = 0
/-- Marked system of modules. -/
noncomputable abbrev PointedModuleSystem (R : Type) [CommRing R] : Type 1 :=
  Σ I : Type, Option I → ModuleCat.{0} R
/-- Vector in the marked direct sum. -/
noncomputable abbrev PointedModuleElement (R : Type) [CommRing R] : Type 1 :=
  Σ d : PointedModuleSystem R, DirectSum (Option d.1) fun i => ↥(d.2 i)
noncomputable abbrev PointedModuleElementBaseOf {R : Type} [CommRing R] (d : PointedModuleSystem R) (x : PointedModuleElement R) : Prop := x.1 = d
/-- Pair of separated components. -/
noncomputable abbrev SeparatedModuleElement (R : Type) [CommRing R] : Type 1 :=
  Σ d : PointedModuleSystem R, ↥(d.2 none) × (DirectSum d.1 fun i => ↥(d.2 (some i)))
noncomputable abbrev SeparatedModuleElementBaseOf {R : Type} [CommRing R] (d : PointedModuleSystem R) (x : SeparatedModuleElement R) : Prop := x.1 = d
noncomputable abbrev PointedModuleElementForward {R : Type} [CommRing R] (x : PointedModuleElement R) : SeparatedModuleElement R := ⟨x.1,(DirectSum.lequivProdDirectSum R (α := fun i => ↥(x.1.2 i))) x.2⟩
noncomputable abbrev SeparatedModuleElementBackward {R : Type} [CommRing R] (x : SeparatedModuleElement R) : PointedModuleElement R := ⟨x.1,(DirectSum.lequivProdDirectSum R (α := fun i => ↥(x.1.2 i))).symm x.2⟩
noncomputable abbrev PointedModuleElementZero {R : Type} [CommRing R] (x : PointedModuleElement R) : Prop := x.2 = 0
noncomputable abbrev SeparatedModuleElementZero {R : Type} [CommRing R] (x : SeparatedModuleElement R) : Prop := x.2 = 0
/-- Reindexed system of modules. -/
noncomputable abbrev ReindexedModuleSystem (R : Type) [CommRing R] : Type 1 :=
  Σ I : Type, Σ J : Type, (I ≃ J) × (I → ModuleCat.{0} R)
/-- Vector in the original direct sum. -/
noncomputable abbrev OldModuleElement (R : Type) [CommRing R] : Type 1 :=
  Σ d : ReindexedModuleSystem R, DirectSum d.1 fun i => ↥(d.2.2.2 i)
noncomputable abbrev OldModuleElementBaseOf {R : Type} [CommRing R] (d : ReindexedModuleSystem R) (x : OldModuleElement R) : Prop := x.1 = d
/-- Vector in the reindexed direct sum. -/
noncomputable abbrev NewModuleElement (R : Type) [CommRing R] : Type 1 :=
  Σ d : ReindexedModuleSystem R, DirectSum d.2.1 fun j => ↥(d.2.2.2 (d.2.2.1.symm j))
noncomputable abbrev NewModuleElementBaseOf {R : Type} [CommRing R] (d : ReindexedModuleSystem R) (x : NewModuleElement R) : Prop := x.1 = d
noncomputable abbrev OldModuleElementForward {R : Type} [CommRing R] (x : OldModuleElement R) : NewModuleElement R := ⟨x.1,(DirectSum.lequivCongrLeft R (M := fun i => ↥(x.1.2.2.2 i)) x.1.2.2.1) x.2⟩
noncomputable abbrev NewModuleElementBackward {R : Type} [CommRing R] (x : NewModuleElement R) : OldModuleElement R := ⟨x.1,(DirectSum.lequivCongrLeft R (M := fun i => ↥(x.1.2.2.2 i)) x.1.2.2.1).symm x.2⟩
noncomputable abbrev OldModuleElementZero {R : Type} [CommRing R] (x : OldModuleElement R) : Prop := x.2 = 0
noncomputable abbrev NewModuleElementZero {R : Type} [CommRing R] (x : NewModuleElement R) : Prop := x.2 = 0
/-- Marked system of additive subgroups. -/
noncomputable abbrev PointedAdditiveSystem (R : Type) [AddCommGroup R] : Type 1 :=
  Σ I : Type, Option I → AddSubgroup R
/-- Element of the marked direct sum. -/
noncomputable abbrev PointedAdditiveElement (R : Type) [AddCommGroup R] : Type 1 :=
  Σ d : PointedAdditiveSystem R, DirectSum (Option d.1) fun i => ↥(d.2 i)
noncomputable abbrev PointedAdditiveElementBaseOf {R : Type} [AddCommGroup R] (d : PointedAdditiveSystem R) (x : PointedAdditiveElement R) : Prop := x.1 = d
/-- Pair of separated additive components. -/
noncomputable abbrev SeparatedAdditiveElement (R : Type) [AddCommGroup R] : Type 1 :=
  Σ d : PointedAdditiveSystem R, ↥(d.2 none) × (DirectSum d.1 fun i => ↥(d.2 (some i)))
noncomputable abbrev SeparatedAdditiveElementBaseOf {R : Type} [AddCommGroup R] (d : PointedAdditiveSystem R) (x : SeparatedAdditiveElement R) : Prop := x.1 = d
noncomputable abbrev PointedAdditiveElementForward {R : Type} [AddCommGroup R] (x : PointedAdditiveElement R) : SeparatedAdditiveElement R := ⟨x.1,(DirectSum.addEquivProdDirectSum (α := fun i => ↥(x.1.2 i))) x.2⟩
noncomputable abbrev SeparatedAdditiveElementBackward {R : Type} [AddCommGroup R] (x : SeparatedAdditiveElement R) : PointedAdditiveElement R := ⟨x.1,(DirectSum.addEquivProdDirectSum (α := fun i => ↥(x.1.2 i))).symm x.2⟩
noncomputable abbrev PointedAdditiveElementZero {R : Type} [AddCommGroup R] (x : PointedAdditiveElement R) : Prop := x.2 = 0
noncomputable abbrev SeparatedAdditiveElementZero {R : Type} [AddCommGroup R] (x : SeparatedAdditiveElement R) : Prop := x.2 = 0
/-- Reindexed system of additive subgroups. -/
noncomputable abbrev ReindexedAdditiveSystem (R : Type) [AddCommGroup R] : Type 1 :=
  Σ I : Type, Σ J : Type, (I ≃ J) × (I → AddSubgroup R)
/-- Element of the original direct sum. -/
noncomputable abbrev OldAdditiveElement (R : Type) [AddCommGroup R] : Type 1 :=
  Σ d : ReindexedAdditiveSystem R, DirectSum d.1 fun i => ↥(d.2.2.2 i)
noncomputable abbrev OldAdditiveElementBaseOf {R : Type} [AddCommGroup R] (d : ReindexedAdditiveSystem R) (x : OldAdditiveElement R) : Prop := x.1 = d
/-- Element of the reindexed direct sum. -/
noncomputable abbrev NewAdditiveElement (R : Type) [AddCommGroup R] : Type 1 :=
  Σ d : ReindexedAdditiveSystem R, DirectSum d.2.1 fun j => ↥(d.2.2.2 (d.2.2.1.symm j))
noncomputable abbrev NewAdditiveElementBaseOf {R : Type} [AddCommGroup R] (d : ReindexedAdditiveSystem R) (x : NewAdditiveElement R) : Prop := x.1 = d
noncomputable abbrev OldAdditiveElementForward {R : Type} [AddCommGroup R] (x : OldAdditiveElement R) : NewAdditiveElement R := ⟨x.1,(DirectSum.equivCongrLeft (β := fun i => ↥(x.1.2.2.2 i)) x.1.2.2.1) x.2⟩
noncomputable abbrev NewAdditiveElementBackward {R : Type} [AddCommGroup R] (x : NewAdditiveElement R) : OldAdditiveElement R := ⟨x.1,(DirectSum.equivCongrLeft (β := fun i => ↥(x.1.2.2.2 i)) x.1.2.2.1).symm x.2⟩
noncomputable abbrev OldAdditiveElementZero {R : Type} [AddCommGroup R] (x : OldAdditiveElement R) : Prop := x.2 = 0
noncomputable abbrev NewAdditiveElementZero {R : Type} [AddCommGroup R] (x : NewAdditiveElement R) : Prop := x.2 = 0
/-- Pair of representations. -/
noncomputable abbrev PairedRepresentations (R G : Type) [Ring R] [Monoid G] : Type 1 :=
  LinearActionData R G × LinearActionData R G
noncomputable abbrev ProductRepLeftInclusion {G R : Type} [Ring R] [Monoid G] (x : PairedRepresentations R G) : LinearActionHomData R G := ⟨x.1, Rep.of (x.1.ρ.prod x.2.ρ), Rep.ofHom (Representation.IntertwiningMap.inl R x.1.ρ x.2.ρ)⟩
noncomputable abbrev ProductRepRightInclusion {G R : Type} [Ring R] [Monoid G] (x : PairedRepresentations R G) : LinearActionHomData R G := ⟨x.2, Rep.of (x.1.ρ.prod x.2.ρ), Rep.ofHom (Representation.IntertwiningMap.inr R x.1.ρ x.2.ρ)⟩
noncomputable abbrev ProductRepLeftProjection {G R : Type} [Ring R] [Monoid G] (x : PairedRepresentations R G) : LinearActionHomData R G := ⟨Rep.of (x.1.ρ.prod x.2.ρ), x.1, Rep.ofHom (Representation.IntertwiningMap.fst R x.1.ρ x.2.ρ)⟩
noncomputable abbrev ProductRepRightProjection {G R : Type} [Ring R] [Monoid G] (x : PairedRepresentations R G) : LinearActionHomData R G := ⟨Rep.of (x.1.ρ.prod x.2.ρ), x.2, Rep.ofHom (Representation.IntertwiningMap.snd R x.1.ρ x.2.ρ)⟩
noncomputable abbrev ProductRepKernel {G R : Type} [Ring R] [Monoid G] (x : LinearActionHomData R G) : LinearActionSubData R G := ⟨x.1, x.2.2.hom'.ker⟩
noncomputable abbrev ProductRepImage {G R : Type} [Ring R] [Monoid G] (x : LinearActionHomData R G) : LinearActionSubData R G := ⟨x.2.1, x.2.2.hom'.range⟩
noncomputable abbrev ProductRepSurjective {G R : Type} [Ring R] [Monoid G] (x : LinearActionHomData R G) : Prop := Function.Surjective x.2.2.hom'
/-- Invariant functional on a representation. -/
noncomputable abbrev ActionInvariantFunctional (R G : Type) [CommRing R] [Monoid G] : Type 1 :=
  Σ d : LinearActionData R G, {f : d.V →ₗ[R] R // ∀ g : G, f.comp (d.ρ g) = f}
/-- Linear functional on the coinvariants of a representation. -/
noncomputable abbrev CoinvariantFunctional (R G : Type) [CommRing R] [Monoid G] : Type 1 :=
  Σ d : LinearActionData R G, d.ρ.Coinvariants →ₗ[R] R
noncomputable abbrev InvariantDescent {G R : Type} [CommRing R] [Monoid G] (x : ActionInvariantFunctional R G) : CoinvariantFunctional R G := ⟨x.1, Representation.Coinvariants.lift x.1.ρ x.2.val x.2.property⟩
noncomputable abbrev CoinvariantPullback {G R : Type} [CommRing R] [Monoid G] (x : CoinvariantFunctional R G) : ActionInvariantFunctional R G := ⟨x.1, x.2.comp (Representation.Coinvariants.mk x.1.ρ), fun g => LinearMap.ext fun v => congrArg x.2 (Representation.Coinvariants.mk_self_apply x.1.ρ g v)⟩
/-- Linear map on coinvariants. -/
noncomputable abbrev ActionCoinvariantMap (R G : Type) [CommRing R] [Monoid G] : Type 1 :=
  Σ d e : LinearActionData R G, d.ρ.Coinvariants →ₗ[R] e.ρ.Coinvariants
noncomputable abbrev InvariantSource {G R : Type} [CommRing R] [Monoid G] (x : ActionInvariantFunctional R G) : LinearActionHomData R G := LinearActionIdentity x.1
noncomputable abbrev RepCoinvariantFunctor {G R : Type} [CommRing R] [Monoid G] (x : LinearActionHomData R G) : ActionCoinvariantMap R G := ⟨x.1,x.2.1,Representation.Coinvariants.map x.1.ρ x.2.1.ρ x.2.2.hom'⟩
noncomputable abbrev ActionCoinvariantIdentity {G R : Type} [CommRing R] [Monoid G] (x : ActionCoinvariantMap R G) : Prop := ∃ d : LinearActionData R G, x = ⟨d,d,LinearMap.id⟩
/-- Coinvariant system. -/
noncomputable abbrev RepNormalSubgroup (R G : Type) [CommRing R] [Group G] : Type 1 :=
  Σ _ : LinearActionData R G, {S : Subgroup G // S.Normal}
/-- Short complex of representations. -/
noncomputable abbrev RepShortComplex (R G : Type) [CommRing R] [Group G] : Type 1 :=
  CategoryTheory.ShortComplex (Rep.{0} R G)
noncomputable abbrev NormalCoinvariantComplex {G R : Type} [CommRing R] [Group G] (x : RepNormalSubgroup R G) : RepShortComplex R G := letI := x.2.property; Rep.coinvariantsShortComplex x.1 x.2.val
noncomputable abbrev NormalCoinvariantTarget {G R : Type} [CommRing R] [Group G] (x : RepNormalSubgroup R G) : LinearActionData R G := letI := x.2.property; Rep.toCoinvariants x.1 x.2.val
noncomputable abbrev NormalCoinvariantKernel {G R : Type} [CommRing R] [Group G] (x : RepNormalSubgroup R G) : LinearActionData R G := letI := x.2.property; Rep.toCoinvariantsKer x.1 x.2.val
noncomputable abbrev NormalCoinvariantProjection {G R : Type} [CommRing R] [Group G] (x : RepNormalSubgroup R G) : LinearActionHomData R G := letI := x.2.property; ⟨x.1, Rep.toCoinvariants x.1 x.2.val, Rep.toCoinvariantsMkQ x.1 x.2.val⟩
noncomputable abbrev RepComplexExact {G R : Type} [CommRing R] [Group G] (x : RepShortComplex R G) : Prop := x.ShortExact
noncomputable abbrev RepShortComplexFirst {G R : Type} [CommRing R] [Group G] (x : RepShortComplex R G) : LinearActionData R G := x.X₁
noncomputable abbrev RepShortComplexLast {G R : Type} [CommRing R] [Group G] (x : RepShortComplex R G) : LinearActionData R G := x.X₃
noncomputable abbrev RepShortComplexMap {G R : Type} [CommRing R] [Group G] (x : RepShortComplex R G) : LinearActionHomData R G := ⟨x.X₂,x.X₃,x.g⟩
/-- Action on a set. -/
noncomputable abbrev SetActionData (G : Type) [Monoid G] : Type 1 :=
  Action (Type 0) G
/-- Morphism of set actions. -/
noncomputable abbrev SetActionMap (G : Type) [Monoid G] : Type 1 :=
  Σ X Y : SetActionData G, Action.Hom X Y
noncomputable abbrev SetActionSourceOf {G : Type} [Monoid G] (d : SetActionData G) (x : SetActionMap G) : Prop := x.1 = d
noncomputable abbrev SetActionTargetOf {G : Type} [Monoid G] (d : SetActionData G) (x : SetActionMap G) : Prop := x.2.1 = d
/-- Vector in a linearized action. -/
noncomputable abbrev SetActionVector (R G : Type) [Ring R] [Monoid G] : Type 1 :=
  Σ X : SetActionData G, MonoidAlgebra R X.V
noncomputable abbrev SetActionVectorOf {G R : Type} [Ring R] [Monoid G] (d : SetActionData G) (x : SetActionVector R G) : Prop := x.1 = d
/-- Vector in the linearized source. -/
noncomputable abbrev LinearizedSourceVector (R G : Type) [Ring R] [Monoid G] : Type 1 :=
  Σ f : SetActionMap G, MonoidAlgebra R f.1.V
noncomputable abbrev SetMapVectorOf {G R : Type} [Ring R] [Monoid G] (d : SetActionMap G) (x : LinearizedSourceVector R G) : Prop := x.1 = d
noncomputable abbrev SetActionPushForward {G R : Type} [Ring R] [Monoid G] (x : LinearizedSourceVector R G) : SetActionVector R G := ⟨x.1.2.1,Representation.linearizeMap (k := R) x.1.2.2 x.2⟩
noncomputable abbrev SetActionTranslate {G R : Type} [Ring R] [Monoid G] (x : SetActionVector R G) (g : G) : SetActionVector R G := ⟨x.1,Representation.linearize R G x.1 g x.2⟩
noncomputable abbrev SetActionZero {G R : Type} [Ring R] [Monoid G] (x : SetActionVector R G) : Prop := x.2 = 0
noncomputable abbrev SetActionSourceZero {G R : Type} [Ring R] [Monoid G] (x : LinearizedSourceVector R G) : Prop := x.2 = 0
/-- Vector in a tensor product of linearized actions. -/
noncomputable abbrev LinearizedTensorData (R G : Type) [CommRing R] [Monoid G] : Type 1 :=
  Σ X Y : Action (Type 0) G, TensorProduct R (MonoidAlgebra R X.V) (MonoidAlgebra R Y.V)
/-- Vector in a linearized product action. -/
noncomputable abbrev LinearizedProductData (R G : Type) [CommRing R] [Monoid G] : Type 1 :=
  Σ X Y : Action (Type 0) G, MonoidAlgebra R (X.V × Y.V)
noncomputable abbrev LinearizedTensorProductMap {G R : Type} [CommRing R] [Monoid G] (x : LinearizedTensorData R G) : LinearizedProductData R G := ⟨x.1,x.2.1,Representation.LinearizeMonoidal.μ (k := R) x.1 x.2.1 x.2.2⟩
noncomputable abbrev LinearizedTensorProductZero {G R : Type} [CommRing R] [Monoid G] (x : LinearizedTensorData R G) : Prop := x.2.2 = 0
noncomputable abbrev LinearizedTensorTensorMap {G R : Type} [CommRing R] [Monoid G] (x : LinearizedProductData R G) : LinearizedTensorData R G := ⟨x.1,x.2.1,Representation.LinearizeMonoidal.δ (k := R) x.1 x.2.1 x.2.2⟩
noncomputable abbrev LinearizedTensorTensorZero {G R : Type} [CommRing R] [Monoid G] (x : LinearizedProductData R G) : Prop := x.2.2 = 0
/-- Vector in the trivial scalar representation. -/
noncomputable abbrev TrivialScalarVector (R G : Type) [Ring R] [Monoid G] : Type :=
  (Rep.of (Representation.trivial R G R)).V
/-- Vector in the linearized singleton action. -/
noncomputable abbrev PointActionVector (R G : Type) [Ring R] [Monoid G] : Type :=
  (Rep.of (Representation.linearize R G (CategoryTheory.MonoidalCategoryStruct.tensorUnit (Action (Type 0) G)))).V
noncomputable abbrev PointActionExpansion {G R : Type} [Ring R] [Monoid G] (x : TrivialScalarVector R G) : PointActionVector R G := Representation.LinearizeMonoidal.ε R G x
noncomputable abbrev PointActionCoefficient {G R : Type} [Ring R] [Monoid G] (x : PointActionVector R G) : TrivialScalarVector R G := Representation.LinearizeMonoidal.η R G x
noncomputable abbrev PointActionEmpty {G R : Type} [Ring R] [Monoid G] (x : PointActionVector R G) : Prop := x = 0
noncomputable abbrev TrivialScalarEmpty {G R : Type} [Ring R] [Monoid G] (x : TrivialScalarVector R G) : Prop := x = 0
/-- Module over the monoid algebra. -/
noncomputable abbrev ActionAlgebraModule (R G : Type) [CommRing R] [Monoid G] : Type 1 :=
  ModuleCat.{0} (MonoidAlgebra R G)
/-- Monoid algebra homomorphism of modules. -/
noncomputable abbrev ActionAlgebraMorphism (R G : Type) [CommRing R] [Monoid G] : Type 1 :=
  Σ X Y : ActionAlgebraModule R G, Quiver.Hom X Y
noncomputable abbrev ActionModuleSourceOf {G R : Type} [CommRing R] [Monoid G] (d : ActionAlgebraModule R G) (x : ActionAlgebraMorphism R G) : Prop := x.1 = d
noncomputable abbrev ActionModuleTargetOf {G R : Type} [CommRing R] [Monoid G] (d : ActionAlgebraModule R G) (x : ActionAlgebraMorphism R G) : Prop := x.2.1 = d
set_option backward.isDefEq.respectTransparency false in
noncomputable abbrev MonoidModuleToRep {G R : Type} [CommRing R] [Monoid G] (x : ActionAlgebraModule R G) : LinearActionData R G := Rep.of (Representation.ofModule x)
noncomputable abbrev MonoidModuleFromRep {G R : Type} [CommRing R] [Monoid G] (x : LinearActionData R G) : ActionAlgebraModule R G := Rep.toModuleMonoidAlgebra.obj x
noncomputable abbrev MonoidModuleCounit {G R : Type} [CommRing R] [Monoid G] (x : ActionAlgebraModule R G) : ActionAlgebraMorphism R G := ⟨_,x,(Rep.equivalenceModuleMonoidAlgebra.counitIso.app x).hom⟩
noncomputable abbrev MonoidModuleSource {G R : Type} [CommRing R] [Monoid G] (x : ActionAlgebraMorphism R G) : ActionAlgebraModule R G := x.1
noncomputable abbrev MonoidModuleIso {G R : Type} [CommRing R] [Monoid G] (x : ActionAlgebraMorphism R G) : Prop := CategoryTheory.IsIso x.2.2
/-- Automorphism of a representation. -/
noncomputable abbrev RepresentationAut (R G : Type) [Ring R] [Monoid G] : Type 1 :=
  Σ d : LinearActionData R G, Representation.Equiv d.ρ d.ρ
/-- Automorphism in the representation category. -/
noncomputable abbrev RepresentationAutoIso (R G : Type) [Ring R] [Monoid G] : Type 1 :=
  Σ d : LinearActionData R G, CategoryTheory.Iso d d
noncomputable abbrev RepAutCategorical {G R : Type} [Ring R] [Monoid G] (x : RepresentationAut R G) : RepresentationAutoIso R G := ⟨x.1,Rep.mkIso x.2⟩
noncomputable abbrev RepAutUnderlying {G R : Type} [Ring R] [Monoid G] (x : RepresentationAutoIso R G) : RepresentationAut R G := ⟨x.1,Representation.equivOfIso x.2⟩
noncomputable abbrev RepAutInverse {G R : Type} [Ring R] [Monoid G] (x : RepresentationAut R G) : RepresentationAut R G := ⟨x.1,x.2.symm⟩
noncomputable abbrev RepAutSquare {G R : Type} [Ring R] [Monoid G] (x : RepresentationAut R G) : RepresentationAut R G := ⟨x.1,x.2.trans x.2⟩
noncomputable abbrev RepAutInvolutive {G R : Type} [Ring R] [Monoid G] (x : RepresentationAut R G) : Prop := x.2.symm = x.2
noncomputable abbrev RepAutIdentity {G R : Type} [Ring R] [Monoid G] (x : RepresentationAut R G) : Prop := x.2 = Representation.Equiv.refl x.1.ρ
/-- Pair of intertwining maps. -/
noncomputable abbrev IntertwiningPair (R G : Type) [CommRing R] [Monoid G] : Type 1 :=
  LinearActionHomData R G × LinearActionHomData R G
/-- Pair of source vectors. -/
noncomputable abbrev IntertwiningInputs (R G : Type) [CommRing R] [Monoid G] : Type 1 :=
  Σ d : IntertwiningPair R G, d.1.1.V × d.2.1.V
noncomputable abbrev IntertwiningInputsBaseOf {G R : Type} [CommRing R] [Monoid G] (d : IntertwiningPair R G) (x : IntertwiningInputs R G) : Prop := x.1 = d
/-- Pair of target vectors. -/
noncomputable abbrev IntertwiningOutputs (R G : Type) [CommRing R] [Monoid G] : Type 1 :=
  Σ d : IntertwiningPair R G, d.1.2.1.V × d.2.2.1.V
noncomputable abbrev IntertwiningOutputsBaseOf {G R : Type} [CommRing R] [Monoid G] (d : IntertwiningPair R G) (x : IntertwiningOutputs R G) : Prop := x.1 = d
/-- Tensor in the source. -/
noncomputable abbrev IntertwiningSourceTensor (R G : Type) [CommRing R] [Monoid G] : Type 1 :=
  Σ d : IntertwiningPair R G, TensorProduct R d.1.1.V d.2.1.V
noncomputable abbrev IntertwiningSourceTensorBaseOf {G R : Type} [CommRing R] [Monoid G] (d : IntertwiningPair R G) (x : IntertwiningSourceTensor R G) : Prop := x.1 = d
/-- Tensor in the target. -/
noncomputable abbrev IntertwiningTargetTensor (R G : Type) [CommRing R] [Monoid G] : Type 1 :=
  Σ d : IntertwiningPair R G, TensorProduct R d.1.2.1.V d.2.2.1.V
noncomputable abbrev IntertwiningTargetTensorBaseOf {G R : Type} [CommRing R] [Monoid G] (d : IntertwiningPair R G) (x : IntertwiningTargetTensor R G) : Prop := x.1 = d
/-- Tensor in the reversed source. -/
noncomputable abbrev IntertwiningSwapped (R G : Type) [CommRing R] [Monoid G] : Type 1 :=
  Σ d : IntertwiningPair R G, TensorProduct R d.2.1.V d.1.1.V
noncomputable abbrev IntertwiningSwappedBaseOf {G R : Type} [CommRing R] [Monoid G] (d : IntertwiningPair R G) (x : IntertwiningSwapped R G) : Prop := x.1 = d
noncomputable abbrev IntertwiningEvaluate {G R : Type} [CommRing R] [Monoid G] (x : IntertwiningInputs R G) : IntertwiningOutputs R G := ⟨x.1,(x.1.1.2.2.hom' x.2.1,x.1.2.2.2.hom' x.2.2)⟩
noncomputable abbrev IntertwiningInputTensor {G R : Type} [CommRing R] [Monoid G] (x : IntertwiningInputs R G) : IntertwiningSourceTensor R G := ⟨x.1,TensorProduct.tmul R x.2.1 x.2.2⟩
noncomputable abbrev IntertwiningOutputTensor {G R : Type} [CommRing R] [Monoid G] (x : IntertwiningOutputs R G) : IntertwiningTargetTensor R G := ⟨x.1,TensorProduct.tmul R x.2.1 x.2.2⟩
noncomputable abbrev IntertwiningTensorImage {G R : Type} [CommRing R] [Monoid G] (x : IntertwiningSourceTensor R G) : IntertwiningTargetTensor R G := ⟨x.1,Representation.IntertwiningMap.tensor x.1.1.2.2.hom' x.1.2.2.2.hom' x.2⟩
noncomputable abbrev IntertwiningCommutor {G R : Type} [CommRing R] [Monoid G] (x : IntertwiningSourceTensor R G) : IntertwiningSwapped R G := ⟨x.1,Representation.TensorProduct.comm x.1.1.1.ρ x.1.2.1.ρ x.2⟩
noncomputable abbrev IntertwiningReversed {G R : Type} [CommRing R] [Monoid G] (x : IntertwiningInputs R G) : IntertwiningSwapped R G := ⟨x.1,TensorProduct.tmul R x.2.2 x.2.1⟩
noncomputable abbrev IntertwiningSourceZero {G R : Type} [CommRing R] [Monoid G] (x : IntertwiningSourceTensor R G) : Prop := x.2 = 0
noncomputable abbrev IntertwiningTargetZero {G R : Type} [CommRing R] [Monoid G] (x : IntertwiningTargetTensor R G) : Prop := x.2 = 0
/-- Linear action on a module. -/
noncomputable abbrev ModuleActionData (R G : Type) [Ring R] [Monoid G] : Type 1 :=
  Σ M : ModuleCat.{0} R, {a : DistribMulAction G M // letI := a; SMulCommClass G R M}
/-- Vector in the underlying module. -/
noncomputable abbrev ModuleActionVector (R G : Type) [Ring R] [Monoid G] : Type 1 :=
  Σ d : ModuleActionData R G, ↥d.1
noncomputable abbrev ModuleActionVectorBaseOf {G R : Type} [Ring R] [Monoid G] (d : ModuleActionData R G) (x : ModuleActionVector R G) : Prop := x.1 = d
noncomputable abbrev ModuleActionRep {G R : Type} [Ring R] [Monoid G] (x : ModuleActionData R G) : LinearActionData R G := letI := x.2.val; letI := x.2.property; Rep.ofDistribMulAction R G x.1
noncomputable abbrev ModuleActionValue {G R : Type} [Ring R] [Monoid G] (x : ModuleActionVector R G) (g : G) : ModuleActionVector R G := letI := x.1.2.val; letI := x.1.2.property; ⟨x.1,Representation.ofDistribMulAction R G x.1.1 g x.2⟩
noncomputable abbrev ModuleActionPoint {G R : Type} [Ring R] [Monoid G] (x : ModuleActionVector R G) : LinearActionPointData R G := ⟨ModuleActionRep x.1,(ModuleActionRep x.1).ρ.asModuleEquiv.symm x.2⟩
noncomputable abbrev ModulePointRep {G R : Type} [Ring R] [Monoid G] (x : LinearActionPointData R G) : LinearActionData R G := x.1
noncomputable abbrev ModuleActionPointZero {G R : Type} [Ring R] [Monoid G] (x : ModuleActionVector R G) : Prop := x.2 = 0
/-- Vector in the first diagonal representation. -/
noncomputable abbrev DiagonalVectorData (R G : Type) [Ring R] [Monoid G] : Type :=
  (Rep.diagonal R G 1).V
/-- Vector in the left regular representation. -/
noncomputable abbrev RegularVectorData (R G : Type) [Ring R] [Monoid G] : Type :=
  (Rep.leftRegular R G).V
/-- Vector in a diagonal representation. -/
noncomputable abbrev DiagonalPowerData (R G : Type) [Ring R] [Monoid G] : Type :=
  Σ n : ℕ, (Rep.diagonal R G n).V
noncomputable abbrev RegularDiagonalLift {G R : Type} [Ring R] [Monoid G] (x : RegularVectorData R G) : DiagonalVectorData R G := (Rep.diagonalOneIsoLeftRegular R G).inv x
noncomputable abbrev RegularDiagonalImage {G R : Type} [Ring R] [Monoid G] (x : DiagonalVectorData R G) : RegularVectorData R G := Representation.diagonalOneEquivLeftRegular R G x
noncomputable abbrev DiagonalActionValue {G R : Type} [Ring R] [Monoid G] (x : DiagonalPowerData R G) (g : G) : DiagonalPowerData R G := ⟨x.1,Representation.diagonal R G x.1 g x.2⟩
noncomputable abbrev DiagonalVectorZero {G R : Type} [Ring R] [Monoid G] (x : DiagonalPowerData R G) : Prop := x.2 = 0
/-- Derivation of the polynomial ring. -/
noncomputable abbrev UnivariateDerivation (R : Type) [CommRing R] : Type :=
  Derivation R (Polynomial R) (Polynomial R)
noncomputable abbrev UnivariateDerivationBuild {R : Type} [CommRing R] (p : Polynomial R) : UnivariateDerivation R := Polynomial.mkDerivation R p
noncomputable abbrev UnivariateDerivationExtract {R : Type} [CommRing R] (d : UnivariateDerivation R) : Polynomial R := (Polynomial.mkDerivationEquiv R).symm d
/-- Derivation of the multivariate polynomial ring. -/
noncomputable abbrev MultivariateDerivation (X R : Type) [CommRing R] : Type :=
  Derivation R (MvPolynomial X R) (MvPolynomial X R)
/-- System of variable derivatives. -/
noncomputable abbrev VariableDerivatives (X R : Type) [CommRing R] : Type :=
  X → MvPolynomial X R
noncomputable abbrev MultivariateDerivationBuild {R X : Type} [CommRing R] (v : VariableDerivatives X R) : MultivariateDerivation X R := MvPolynomial.mkDerivation R v
noncomputable abbrev MultivariateDerivationExtract {R X : Type} [CommRing R] (x : MultivariateDerivation X R) : VariableDerivatives X R := (MvPolynomial.mkDerivationEquiv R).symm x
noncomputable abbrev MultivariateDerivationZero {R X : Type} [CommRing R] (x : MultivariateDerivation X R) : Prop := x = 0
noncomputable abbrev VariableDerivativesZero {R X : Type} [CommRing R] (x : VariableDerivatives X R) : Prop := x = 0
/-- Monomial coordinate vector. -/
noncomputable abbrev PolynomialCoefficientSequence (R : Type) [CommRing R] : Type :=
  ℕ →₀ R
/-- Finitely supported polynomial sequence. -/
noncomputable abbrev PolynomialDerivativeSequence (R : Type) [CommRing R] : Type :=
  ℕ →₀ Polynomial R
noncomputable abbrev PolynomialCoordinates {R : Type} [CommRing R] (x : Polynomial R) : PolynomialCoefficientSequence R := (Polynomial.basisMonomials R).repr x
noncomputable abbrev PolynomialExpansion {R : Type} [CommRing R] (x : PolynomialCoefficientSequence R) : Polynomial R := (Polynomial.basisMonomials R).repr.symm x
noncomputable abbrev PolynomialFromCoordinates {R : Type} [CommRing R] (x : FiniteCoefficientSequence R) : PolynomialCoefficientSequence R := (Polynomial.basisMonomials R).repr ((Polynomial.toFinsuppIsoLinear R).symm x)
noncomputable abbrev PolynomialIterates {R : Type} [CommRing R] (x : Polynomial R) : PolynomialDerivativeSequence R := Polynomial.derivativeFinsupp x
noncomputable abbrev PolynomialAtZero {R : Type} [CommRing R] (x : PolynomialDerivativeSequence R) : Polynomial R := x 0
noncomputable abbrev PolynomialSequenceZero {R : Type} [CommRing R] (x : PolynomialDerivativeSequence R) : Prop := x = 0
noncomputable abbrev PolynomialIsTrivial {R : Type} [CommRing R] (x : Polynomial R) : Prop := x = 0
/-- Ring isomorphism to the convolution algebra. -/
noncomputable abbrev CoeffRingMap (R : Type) [CommRing R] : Type :=
  Polynomial R ≃+* AddMonoidAlgebra R ℕ
noncomputable abbrev CoeffRingMapApply {R : Type} [CommRing R] (x : Polynomial R) (f : CoeffRingMap R) : FiniteCoefficientSequence R := f x
noncomputable abbrev CoeffRingMapCanonical {R : Type} [CommRing R] (x : CoeffRingMap R) : Prop := x = Polynomial.toFinsuppIso R
/-- Linear isomorphism to the convolution algebra. -/
noncomputable abbrev CoeffLinearMap (R : Type) [CommRing R] : Type :=
  Polynomial R ≃ₗ[R] AddMonoidAlgebra R ℕ
noncomputable abbrev CoeffLinearMapApply {R : Type} [CommRing R] (x : Polynomial R) (f : CoeffLinearMap R) : FiniteCoefficientSequence R := f x
noncomputable abbrev CoeffLinearMapCanonical {R : Type} [CommRing R] (x : CoeffLinearMap R) : Prop := x = Polynomial.toFinsuppIsoLinear R
/-- Algebra isomorphism to the convolution algebra. -/
noncomputable abbrev CoeffAlgebraMap (R : Type) [CommRing R] : Type :=
  Polynomial R ≃ₐ[R] AddMonoidAlgebra R ℕ
noncomputable abbrev CoeffAlgebraMapApply {R : Type} [CommRing R] (x : Polynomial R) (f : CoeffAlgebraMap R) : FiniteCoefficientSequence R := f x
noncomputable abbrev CoeffAlgebraMapCanonical {R : Type} [CommRing R] (x : CoeffAlgebraMap R) : Prop := x = Polynomial.toFinsuppIsoAlg R
/-- Specialization of a generic monic polynomial. -/
noncomputable abbrev MonicParameterData (R : Type) [Field R] : Type :=
  Σ n : ℕ, MvPolynomial (Fin n) R →ₐ[R] R
/-- Monic polynomial of specified degree. -/
noncomputable abbrev MonicPolynomialData (R : Type) [Field R] : Type :=
  Σ n : ℕ, Polynomial.MonicDegreeEq R n
/-- Polynomial in the universal coefficients. -/
noncomputable abbrev MonicCoefficientPolynomial (R : Type) [Field R] : Type :=
  Σ n : ℕ, Polynomial (MvPolynomial (Fin n) R)
noncomputable abbrev ParameterSpecialization {R : Type} [Field R] (x : MonicParameterData R) : MonicPolynomialData R := ⟨x.1,(Polynomial.MonicDegreeEq.freeMonic R x.1).map x.2.toRingHom⟩
noncomputable abbrev MonicUniversalParameter {R : Type} [Field R] (x : MonicPolynomialData R) : MonicParameterData R := ⟨x.1,(MvPolynomial.mapEquivMonic R R x.1).symm x.2⟩
noncomputable abbrev UniversalMonicPolynomial {R : Type} [Field R] (x : MonicParameterData R) : MonicCoefficientPolynomial R := ⟨x.1,Polynomial.freeMonic R x.1⟩
noncomputable abbrev MonicPolynomialUnderlying {R : Type} [Field R] (x : MonicPolynomialData R) : Polynomial R := x.2.val
noncomputable abbrev MonicUniversalCheck {R : Type} [Field R] (x : MonicCoefficientPolynomial R) : Prop := x.2.Monic
/-- Polynomial pair in the universal factorization ring. -/
noncomputable abbrev UniversalFactorPair (R : Type) [CommRing R] : Type :=
  Σ d : FactorizationProblem R, Polynomial (Polynomial.UniversalFactorizationRing d.m d.k rfl d.p) × Polynomial (Polynomial.UniversalFactorizationRing d.m d.k rfl d.p)
noncomputable abbrev UniversalFactorPairBaseOf {R : Type} [CommRing R] (d : FactorizationProblem R) (x : UniversalFactorPair R) : Prop := x.1 = d
/-- Polynomial in the universal factorization ring. -/
noncomputable abbrev UniversalFactorPolynomial (R : Type) [CommRing R] : Type :=
  Σ d : FactorizationProblem R, Polynomial (Polynomial.UniversalFactorizationRing d.m d.k rfl d.p)
noncomputable abbrev UniversalFactorPolynomialBaseOf {R : Type} [CommRing R] (d : FactorizationProblem R) (x : UniversalFactorPolynomial R) : Prop := x.1 = d
noncomputable abbrev UniversalFactorPairMap {R : Type} [CommRing R] (x : FactorizationProblem R) : UniversalFactorPair R := ⟨x,(Polynomial.UniversalFactorizationRing.factor₁ x.m x.k rfl x.p).val,(Polynomial.UniversalFactorizationRing.factor₂ x.m x.k rfl x.p).val⟩
noncomputable abbrev UniversalFactorPolynomialMap {R : Type} [CommRing R] (x : FactorizationProblem R) : UniversalFactorPolynomial R := ⟨x,(Polynomial.UniversalFactorizationRing.monicDegreeEq x.m x.k rfl x.p).val⟩
noncomputable abbrev UniversalFactorPairMultiply {R : Type} [CommRing R] (x : UniversalFactorPair R) : UniversalFactorPolynomial R := ⟨x.1,x.2.1 * x.2.2⟩
/-- Polynomial pair in the universal coprime factorization ring. -/
noncomputable abbrev UniversalCoprimeFactorPair (R : Type) [CommRing R] : Type :=
  Σ d : FactorizationProblem R, Polynomial (Polynomial.UniversalCoprimeFactorizationRing d.m d.k rfl d.p) × Polynomial (Polynomial.UniversalCoprimeFactorizationRing d.m d.k rfl d.p)
noncomputable abbrev UniversalCoprimeFactorPairBaseOf {R : Type} [CommRing R] (d : FactorizationProblem R) (x : UniversalCoprimeFactorPair R) : Prop := x.1 = d
/-- Polynomial in the universal coprime factorization ring. -/
noncomputable abbrev UniversalCoprimeFactorPolynomial (R : Type) [CommRing R] : Type :=
  Σ d : FactorizationProblem R, Polynomial (Polynomial.UniversalCoprimeFactorizationRing d.m d.k rfl d.p)
noncomputable abbrev UniversalCoprimeFactorPolynomialBaseOf {R : Type} [CommRing R] (d : FactorizationProblem R) (x : UniversalCoprimeFactorPolynomial R) : Prop := x.1 = d
noncomputable abbrev UniversalCoprimeFactorPairMap {R : Type} [CommRing R] (x : FactorizationProblem R) : UniversalCoprimeFactorPair R := ⟨x,(Polynomial.UniversalCoprimeFactorizationRing.factor₁ x.m x.k rfl x.p).val,(Polynomial.UniversalCoprimeFactorizationRing.factor₂ x.m x.k rfl x.p).val⟩
noncomputable abbrev UniversalCoprimeFactorPolynomialMap {R : Type} [CommRing R] (x : FactorizationProblem R) : UniversalCoprimeFactorPolynomial R := ⟨x,x.p.val.map (algebraMap R (Polynomial.UniversalCoprimeFactorizationRing x.m x.k rfl x.p))⟩
noncomputable abbrev UniversalCoprimeFactorPairMultiply {R : Type} [CommRing R] (x : UniversalCoprimeFactorPair R) : UniversalCoprimeFactorPolynomial R := ⟨x.1,x.2.1 * x.2.2⟩
noncomputable abbrev UniversalCoprimeFactorPairIsCoprime {R : Type} [CommRing R] (x : UniversalCoprimeFactorPair R) : Prop := IsCoprime x.2.1 x.2.2
/-- Specialization of the universal factorization ring. -/
noncomputable abbrev FactorizationMapData (R : Type) [CommRing R] : Type 1 :=
  Σ d : FactorizationProblem R, Σ S : CommAlgCat.{0} R, (Polynomial.UniversalFactorizationRing d.m d.k rfl d.p →ₐ[R] S)
noncomputable abbrev FactorizationMapDataBaseOf {R : Type} [CommRing R] (d : FactorizationProblem R) (x : FactorizationMapData R) : Prop := x.1 = d
/-- Ordered solution. -/
noncomputable abbrev FactorizationSolutionData (R : Type) [CommRing R] : Type 1 :=
  Σ d : FactorizationProblem R, Σ S : CommAlgCat.{0} R, { q : Polynomial.MonicDegreeEq S d.m × Polynomial.MonicDegreeEq S d.k // q.1.1 * q.2.1 = d.p.1.map (algebraMap R S) }
noncomputable abbrev FactorizationSolutionDataBaseOf {R : Type} [CommRing R] (d : FactorizationProblem R) (x : FactorizationSolutionData R) : Prop := x.1 = d
noncomputable abbrev FactorizationEvaluate {R : Type} [CommRing R] (x : FactorizationMapData R) : FactorizationSolutionData R := ⟨x.1,x.2.1,(Polynomial.UniversalFactorizationRing.homEquiv x.2.1 x.1.m x.1.k rfl x.1.p) x.2.2⟩
noncomputable abbrev FactorizationClassify {R : Type} [CommRing R] (x : FactorizationSolutionData R) : FactorizationMapData R := ⟨x.1,x.2.1,(Polynomial.UniversalFactorizationRing.homEquiv x.2.1 x.1.m x.1.k rfl x.1.p).symm x.2.2⟩
noncomputable abbrev FactorizationSolutionCoprime {R : Type} [CommRing R] (x : FactorizationSolutionData R) : Prop := IsCoprime x.2.2.val.1.val x.2.2.val.2.val
/-- Specialization of the universal coprime factorization ring. -/
noncomputable abbrev CoprimeFactorizationMapData (R : Type) [CommRing R] : Type 1 :=
  Σ d : FactorizationProblem R, Σ S : CommAlgCat.{0} R, (Polynomial.UniversalCoprimeFactorizationRing d.m d.k rfl d.p →ₐ[R] S)
noncomputable abbrev CoprimeFactorizationMapDataBaseOf {R : Type} [CommRing R] (d : FactorizationProblem R) (x : CoprimeFactorizationMapData R) : Prop := x.1 = d
/-- Coprime solution. -/
noncomputable abbrev CoprimeFactorizationSolutionData (R : Type) [CommRing R] : Type 1 :=
  Σ d : FactorizationProblem R, Σ S : CommAlgCat.{0} R, { q : Polynomial.MonicDegreeEq S d.m × Polynomial.MonicDegreeEq S d.k // q.1.1 * q.2.1 = d.p.1.map (algebraMap R S) ∧ IsCoprime q.1.1 q.2.1 }
noncomputable abbrev CoprimeFactorizationSolutionDataBaseOf {R : Type} [CommRing R] (d : FactorizationProblem R) (x : CoprimeFactorizationSolutionData R) : Prop := x.1 = d
noncomputable abbrev CoprimeFactorizationEvaluate {R : Type} [CommRing R] (x : CoprimeFactorizationMapData R) : CoprimeFactorizationSolutionData R := ⟨x.1,x.2.1,(Polynomial.UniversalCoprimeFactorizationRing.homEquiv x.2.1 x.1.m x.1.k rfl x.1.p) x.2.2⟩
noncomputable abbrev CoprimeFactorizationClassify {R : Type} [CommRing R] (x : CoprimeFactorizationSolutionData R) : CoprimeFactorizationMapData R := ⟨x.1,x.2.1,(Polynomial.UniversalCoprimeFactorizationRing.homEquiv x.2.1 x.1.m x.1.k rfl x.1.p).symm x.2.2⟩
noncomputable abbrev CoprimeFactorizationForget {R : Type} [CommRing R] (x : CoprimeFactorizationSolutionData R) : FactorizationSolutionData R := ⟨x.1,x.2.1,x.2.2.val,x.2.2.property.1⟩
/-- Polynomial in the input coefficients. -/
noncomputable abbrev InputCoefficientExpression (R : Type) [CommRing R] : Type :=
  Σ d : FactorizationProblem R, MvPolynomial (Fin (d.m+d.k)) R
noncomputable abbrev InputCoefficientExpressionBaseOf {R : Type} [CommRing R] (d : FactorizationProblem R) (x : InputCoefficientExpression R) : Prop := x.1 = d
/-- Polynomial in the factor coefficients. -/
noncomputable abbrev TensorCoefficientExpression (R : Type) [CommRing R] : Type :=
  Σ d : FactorizationProblem R, TensorProduct R (MvPolynomial (Fin d.m) R) (MvPolynomial (Fin d.k) R)
noncomputable abbrev TensorCoefficientExpressionBaseOf {R : Type} [CommRing R] (d : FactorizationProblem R) (x : TensorCoefficientExpression R) : Prop := x.1 = d
noncomputable abbrev SubstituteProductCoefficients {R : Type} [CommRing R] (x : InputCoefficientExpression R) : TensorCoefficientExpression R := ⟨x.1,MvPolynomial.universalFactorizationMap R (x.1.m+x.1.k) x.1.m x.1.k rfl x.2⟩
noncomputable abbrev UniversalFactorEvaluation {R : Type} [CommRing R] (x : TensorCoefficientExpression R) : UniversalFactorizationRingPoint R := ⟨x.1,Polynomial.UniversalFactorizationRing.fromTensor x.1.m x.1.k rfl x.1.p x.2⟩
noncomputable abbrev UniversalInputEvaluation {R : Type} [CommRing R] (x : InputCoefficientExpression R) : UniversalFactorizationRingPoint R := ⟨x.1,algebraMap R _ ((MvPolynomial.mapEquivMonic R R (x.1.m+x.1.k)).symm x.1.p x.2)⟩
noncomputable abbrev InputCoefficientZero {R : Type} [CommRing R] (x : InputCoefficientExpression R) : Prop := x.2 = 0
noncomputable abbrev TensorCoefficientZero {R : Type} [CommRing R] (x : TensorCoefficientExpression R) : Prop := x.2 = 0
/-- Subgroup of the units. -/
noncomputable abbrev SubgroupOfUnitsData (M : Type) [Monoid M] : Type :=
  Subgroup (Units M)
noncomputable abbrev SubmonoidUnitGroup {M : Type} [Monoid M] (x : Set M) : SubgroupOfUnitsData M := Submonoid.units (Submonoid.closure x)
noncomputable abbrev SubmonoidHasUnits {M : Type} [Monoid M] (x : Set M) : Prop := ∀ u : Units M, u.val ∈ x
noncomputable abbrev SubmonoidAllUnits {M : Type} [Monoid M] (x : SubgroupOfUnitsData M) : Prop := x = ⊤
/-- Additive subgroup of the additive units. -/
noncomputable abbrev AddSubgroupOfUnitsData (M : Type) [AddMonoid M] : Type :=
  AddSubgroup (AddUnits M)
noncomputable abbrev AddSubmonoidUnitGroup {M : Type} [AddMonoid M] (x : Set M) : AddSubgroupOfUnitsData M := AddSubmonoid.addUnits (AddSubmonoid.closure x)
noncomputable abbrev AddSubmonoidHasUnits {M : Type} [AddMonoid M] (x : Set M) : Prop := ∀ u : AddUnits M, u.val ∈ x
noncomputable abbrev AddSubmonoidAllUnits {M : Type} [AddMonoid M] (x : AddSubgroupOfUnitsData M) : Prop := x = ⊤
/-- Action permutation. -/
noncomputable abbrev ActingPermutation (G X : Type) [Group G] [MulAction G X] : Type :=
  ↥(MulAction.toPermHom G X).range
noncomputable abbrev ActingPermutationPreimage {X G : Type} [Group G] [MulAction G X] [FaithfulSMul G X] (x : ActingPermutation G X) : G := (Equiv.Perm.subgroupOfMulAction G X).symm x
noncomputable abbrev ActingPermutationValue {X G : Type} [Group G] [MulAction G X] (x : ActingPermutation G X) (y : X) : X := x.val y
noncomputable abbrev ActingPermutationInverse {X G : Type} [Group G] [MulAction G X] (x : ActingPermutation G X) : ActingPermutation G X := x⁻¹
noncomputable abbrev ActingPermutationIdentity {X G : Type} [Group G] [MulAction G X] (x : ActingPermutation G X) : Prop := x = 1
/-- Orbit coordinate. -/
noncomputable abbrev MulStabilizerCoordinate (G X : Type) [Group G] [MulAction G X] : Type :=
  Σ q : MulAction.orbitRel.Quotient G X, G ⧸ MulAction.stabilizer G q.out
noncomputable abbrev MulOrbitCoordinate {X G : Type} [Group G] [MulAction G X] (x : X) : MulStabilizerCoordinate G X := (MulAction.selfEquivSigmaOrbitsQuotientStabilizer G X) x
noncomputable abbrev MulOrbitPoint {X G : Type} [Group G] [MulAction G X] (x : MulStabilizerCoordinate G X) : X := (MulAction.selfEquivSigmaOrbitsQuotientStabilizer G X).symm x
noncomputable abbrev MulOrbitBase {X G : Type} [Group G] [MulAction G X] (x : MulStabilizerCoordinate G X) : X := x.1.out
noncomputable abbrev MulOrbitAtBase {X G : Type} [Group G] [MulAction G X] (x : MulStabilizerCoordinate G X) : Prop := (MulAction.selfEquivSigmaOrbitsQuotientStabilizer G X).symm x = x.1.out
/-- Additive orbit coordinate. -/
noncomputable abbrev AddStabilizerCoordinate (G X : Type) [AddGroup G] [AddAction G X] : Type :=
  Σ q : AddAction.orbitRel.Quotient G X, G ⧸ AddAction.stabilizer G q.out
noncomputable abbrev AddOrbitCoordinate {X G : Type} [AddGroup G] [AddAction G X] (x : X) : AddStabilizerCoordinate G X := (AddAction.selfEquivSigmaOrbitsQuotientStabilizer G X) x
noncomputable abbrev AddOrbitPoint {X G : Type} [AddGroup G] [AddAction G X] (x : AddStabilizerCoordinate G X) : X := (AddAction.selfEquivSigmaOrbitsQuotientStabilizer G X).symm x
noncomputable abbrev AddOrbitBase {X G : Type} [AddGroup G] [AddAction G X] (x : AddStabilizerCoordinate G X) : X := x.1.out
noncomputable abbrev AddOrbitAtBase {X G : Type} [AddGroup G] [AddAction G X] (x : AddStabilizerCoordinate G X) : Prop := (AddAction.selfEquivSigmaOrbitsQuotientStabilizer G X).symm x = x.1.out
/-- Fixed point pair. -/
noncomputable abbrev MulFixedPair (G X : Type) [Group G] [MulAction G X] : Type :=
  Σ g : G, MulAction.fixedBy X g
/-- Orbit pair. -/
noncomputable abbrev MulBurnsidePair (G X : Type) [Group G] [MulAction G X] : Type :=
  MulAction.orbitRel.Quotient G X × G
noncomputable abbrev MulBurnsideForward {X G : Type} [Group G] [MulAction G X] (x : MulFixedPair G X) : MulBurnsidePair G X := (MulAction.sigmaFixedByEquivOrbitsProdGroup G X) x
noncomputable abbrev MulBurnsideBackward {X G : Type} [Group G] [MulAction G X] (x : MulBurnsidePair G X) : MulFixedPair G X := (MulAction.sigmaFixedByEquivOrbitsProdGroup G X).symm x
noncomputable abbrev MulFixedGroupComponent {X G : Type} [Group G] [MulAction G X] (x : MulFixedPair G X) : G := x.1
noncomputable abbrev MulFixedIdentity {X G : Type} [Group G] [MulAction G X] (x : MulFixedPair G X) : Prop := x.1 = 1
/-- Additive fixed point pair. -/
noncomputable abbrev AddFixedPair (G X : Type) [AddGroup G] [AddAction G X] : Type :=
  Σ g : G, AddAction.fixedBy X g
/-- Additive orbit pair. -/
noncomputable abbrev AddBurnsidePair (G X : Type) [AddGroup G] [AddAction G X] : Type :=
  AddAction.orbitRel.Quotient G X × G
noncomputable abbrev AddBurnsideForward {X G : Type} [AddGroup G] [AddAction G X] (x : AddFixedPair G X) : AddBurnsidePair G X := (AddAction.sigmaFixedByEquivOrbitsProdAddGroup G X) x
noncomputable abbrev AddBurnsideBackward {X G : Type} [AddGroup G] [AddAction G X] (x : AddBurnsidePair G X) : AddFixedPair G X := (AddAction.sigmaFixedByEquivOrbitsProdAddGroup G X).symm x
noncomputable abbrev AddFixedGroupComponent {X G : Type} [AddGroup G] [AddAction G X] (x : AddFixedPair G X) : G := x.1
noncomputable abbrev AddFixedIdentity {X G : Type} [AddGroup G] [AddAction G X] (x : AddFixedPair G X) : Prop := x.1 = 0
/-- Fiber pair. -/
noncomputable abbrev MulFiberSystem (G H : Type) [Group G] [Group H] : Type :=
  {f : G →* H // Function.Surjective f} × H × H
/-- Element of the first fiber. -/
noncomputable abbrev MulFirstFiber (G H : Type) [Group G] [Group H] : Type :=
  Σ d : MulFiberSystem G H, ↥(d.1.val ⁻¹' {d.2.1})
noncomputable abbrev MulFirstFiberBaseOf {H G : Type} [Group G] [Group H] (d : MulFiberSystem G H) (x : MulFirstFiber G H) : Prop := x.1 = d
/-- Element of the second fiber. -/
noncomputable abbrev MulSecondFiber (G H : Type) [Group G] [Group H] : Type :=
  Σ d : MulFiberSystem G H, ↥(d.1.val ⁻¹' {d.2.2})
noncomputable abbrev MulSecondFiberBaseOf {H G : Type} [Group G] [Group H] (d : MulFiberSystem G H) (x : MulSecondFiber G H) : Prop := x.1 = d
/-- Element of the common kernel. -/
noncomputable abbrev MulFiberKernel (G H : Type) [Group G] [Group H] : Type :=
  Σ d : MulFiberSystem G H, ↥d.1.val.ker
noncomputable abbrev MulFiberKernelBaseOf {H G : Type} [Group G] [Group H] (d : MulFiberSystem G H) (x : MulFiberKernel G H) : Prop := x.1 = d
noncomputable abbrev MulFiberTransfer {H G : Type} [Group G] [Group H] (x : MulFirstFiber G H) : MulSecondFiber G H := ⟨x.1,(MonoidHom.fiberEquivOfSurjective x.1.1.property x.1.2.1 x.1.2.2) x.2⟩
noncomputable abbrev MulFiberInverse {H G : Type} [Group G] [Group H] (x : MulSecondFiber G H) : MulFirstFiber G H := ⟨x.1,(MonoidHom.fiberEquivOfSurjective x.1.1.property x.1.2.1 x.1.2.2).symm x.2⟩
noncomputable abbrev MulFirstCoordinate {H G : Type} [Group G] [Group H] (x : MulFirstFiber G H) : MulFiberKernel G H := ⟨x.1,(MonoidHom.fiberEquivKerOfSurjective x.1.1.property x.1.2.1) x.2⟩
noncomputable abbrev MulSecondCoordinate {H G : Type} [Group G] [Group H] (x : MulSecondFiber G H) : MulFiberKernel G H := ⟨x.1,(MonoidHom.fiberEquivKerOfSurjective x.1.1.property x.1.2.2) x.2⟩
noncomputable abbrev MulKernelIdentity {H G : Type} [Group G] [Group H] (x : MulFiberKernel G H) : Prop := x.2 = 1
/-- Additive fiber pair. -/
noncomputable abbrev AddFiberSystem (G H : Type) [AddGroup G] [AddGroup H] : Type :=
  {f : G →+ H // Function.Surjective f} × H × H
/-- Element of the first additive fiber. -/
noncomputable abbrev AddFirstFiber (G H : Type) [AddGroup G] [AddGroup H] : Type :=
  Σ d : AddFiberSystem G H, ↥(d.1.val ⁻¹' {d.2.1})
noncomputable abbrev AddFirstFiberBaseOf {H G : Type} [AddGroup G] [AddGroup H] (d : AddFiberSystem G H) (x : AddFirstFiber G H) : Prop := x.1 = d
/-- Element of the second additive fiber. -/
noncomputable abbrev AddSecondFiber (G H : Type) [AddGroup G] [AddGroup H] : Type :=
  Σ d : AddFiberSystem G H, ↥(d.1.val ⁻¹' {d.2.2})
noncomputable abbrev AddSecondFiberBaseOf {H G : Type} [AddGroup G] [AddGroup H] (d : AddFiberSystem G H) (x : AddSecondFiber G H) : Prop := x.1 = d
/-- Element of the common additive kernel. -/
noncomputable abbrev AddFiberKernel (G H : Type) [AddGroup G] [AddGroup H] : Type :=
  Σ d : AddFiberSystem G H, ↥d.1.val.ker
noncomputable abbrev AddFiberKernelBaseOf {H G : Type} [AddGroup G] [AddGroup H] (d : AddFiberSystem G H) (x : AddFiberKernel G H) : Prop := x.1 = d
noncomputable abbrev AddFiberTransfer {H G : Type} [AddGroup G] [AddGroup H] (x : AddFirstFiber G H) : AddSecondFiber G H := ⟨x.1,(AddMonoidHom.fiberEquivOfSurjective x.1.1.property x.1.2.1 x.1.2.2) x.2⟩
noncomputable abbrev AddFiberInverse {H G : Type} [AddGroup G] [AddGroup H] (x : AddSecondFiber G H) : AddFirstFiber G H := ⟨x.1,(AddMonoidHom.fiberEquivOfSurjective x.1.1.property x.1.2.1 x.1.2.2).symm x.2⟩
noncomputable abbrev AddFirstCoordinate {H G : Type} [AddGroup G] [AddGroup H] (x : AddFirstFiber G H) : AddFiberKernel G H := ⟨x.1,(AddMonoidHom.fiberEquivKerOfSurjective x.1.1.property x.1.2.1) x.2⟩
noncomputable abbrev AddSecondCoordinate {H G : Type} [AddGroup G] [AddGroup H] (x : AddSecondFiber G H) : AddFiberKernel G H := ⟨x.1,(AddMonoidHom.fiberEquivKerOfSurjective x.1.1.property x.1.2.2) x.2⟩
noncomputable abbrev AddKernelIdentity {H G : Type} [AddGroup G] [AddGroup H] (x : AddFiberKernel G H) : Prop := x.2 = 0
/-- Finite group of field automorphisms. -/
noncomputable abbrev FiniteFieldActionData (F : Type) [Field F] : Type 1 :=
  Σ G : GrpCat.{0}, {a : MulSemiringAction G F // letI := a; Finite G ∧ FaithfulSMul G F}
/-- Polynomial over the fixed field. -/
noncomputable abbrev FixedFieldPolynomial (F : Type) [Field F] : Type 1 :=
  Σ d : FiniteFieldActionData F, letI := d.2.val; Polynomial (FixedPoints.subfield d.1 F)
noncomputable abbrev FixedFieldPolynomialBaseOf {F : Type} [Field F] (d : FiniteFieldActionData F) (x : FixedFieldPolynomial F) : Prop := x.1 = d
/-- Element of the automorphism group. -/
noncomputable abbrev FixedGroupMember (F : Type) [Field F] : Type 1 :=
  Σ d : FiniteFieldActionData F, letI := d.2.val; ↥d.1
noncomputable abbrev FixedGroupMemberBaseOf {F : Type} [Field F] (d : FiniteFieldActionData F) (x : FixedGroupMember F) : Prop := x.1 = d
/-- Automorphism over the fixed field. -/
noncomputable abbrev OverFixedAutomorphism (F : Type) [Field F] : Type 1 :=
  Σ d : FiniteFieldActionData F, letI := d.2.val; F ≃ₐ[FixedPoints.subfield d.1 F] F
noncomputable abbrev OverFixedAutomorphismBaseOf {F : Type} [Field F] (d : FiniteFieldActionData F) (x : OverFixedAutomorphism F) : Prop := x.1 = d
/-- Endomorphism over the fixed field. -/
noncomputable abbrev OverFixedEndomorphism (F : Type) [Field F] : Type 1 :=
  Σ d : FiniteFieldActionData F, letI := d.2.val; F →ₐ[FixedPoints.subfield d.1 F] F
noncomputable abbrev OverFixedEndomorphismBaseOf {F : Type} [Field F] (d : FiniteFieldActionData F) (x : OverFixedEndomorphism F) : Prop := x.1 = d
noncomputable abbrev FiniteActionFixedField {F : Type} [Field F] (x : FiniteFieldActionData F) : Set F := letI := x.2.val; ↑(FixedPoints.subfield x.1 F)
noncomputable abbrev FiniteActionMinpoly {F : Type} [Field F] (v : F) (x : FiniteFieldActionData F) : FixedFieldPolynomial F := letI := x.2.val; letI := x.2.property.1; letI := Fintype.ofFinite x.1; ⟨x,FixedPoints.minpoly x.1 F v⟩
noncomputable abbrev FixedFieldMonic {F : Type} [Field F] (x : FixedFieldPolynomial F) : Prop := letI := x.1.2.val; x.2.Monic
noncomputable abbrev OverFixedAutomorphismOfMember {F : Type} [Field F] (x : FixedGroupMember F) : OverFixedAutomorphism F := letI := x.1.2.val; letI := x.1.2.property.1; letI := x.1.2.property.2; ⟨x.1,(FixedPoints.toAlgAutMulEquiv x.1.1 F) x.2⟩
noncomputable abbrev OverFixedAutomorphismMember {F : Type} [Field F] (x : OverFixedAutomorphism F) : FixedGroupMember F := letI := x.1.2.val; letI := x.1.2.property.1; letI := x.1.2.property.2; ⟨x.1,(FixedPoints.toAlgAutMulEquiv x.1.1 F).symm x.2⟩
noncomputable abbrev OverFixedEndomorphismOfMember {F : Type} [Field F] (x : FixedGroupMember F) : OverFixedEndomorphism F := letI := x.1.2.val; letI := x.1.2.property.1; letI := x.1.2.property.2; ⟨x.1,(FixedPoints.toAlgHomEquiv x.1.1 F) x.2⟩
noncomputable abbrev OverFixedEndomorphismMember {F : Type} [Field F] (x : OverFixedEndomorphism F) : FixedGroupMember F := letI := x.1.2.val; letI := x.1.2.property.1; letI := x.1.2.property.2; ⟨x.1,(FixedPoints.toAlgHomEquiv x.1.1 F).symm x.2⟩
noncomputable abbrev WordToFreeAdd {X : Type} (w : JCGroupWordOf X) : FreeAddGroup X := FreeAddGroup.mk w
noncomputable abbrev FreeAddToWord {X : Type} (x : FreeAddGroup X) : JCGroupWordOf X := letI := Classical.decEq X; FreeAddGroup.toWord x
noncomputable abbrev FreeAddSumZero {X : Type} (x : FreeAddGroup X) : Prop := x = 0
noncomputable abbrev SignedWordEmpty {X : Type} (x : JCGroupWordOf X) : Prop := x = []
noncomputable abbrev FreeGroupRelabel {Y X : Type} (e : ChoiceOfBijection X Y) (x : FreeGroup X) : FreeGroup Y := (FreeGroup.freeGroupCongr e) x
noncomputable abbrev FreeGroupUnlabel {Y X : Type} (e : ChoiceOfBijection X Y) (y : FreeGroup Y) : FreeGroup X := (FreeGroup.freeGroupCongr e).symm y
noncomputable abbrev FreeAddGroupRelabel {Y X : Type} (e : ChoiceOfBijection X Y) (x : FreeAddGroup X) : FreeAddGroup Y := (FreeAddGroup.freeAddGroupCongr e) x
noncomputable abbrev FreeAddGroupUnlabel {Y X : Type} (e : ChoiceOfBijection X Y) (y : FreeAddGroup Y) : FreeAddGroup X := (FreeAddGroup.freeAddGroupCongr e).symm y
/-- Factor map pair. -/
noncomputable abbrev MulFactorMaps (M N : Type) [Monoid M] [Monoid N] : Type 1 :=
  Σ A B : MonCat.{0}, (M →* A) × (N →* B)
/-- Free product cocone. -/
noncomputable abbrev MulFactorCocone (M N : Type) [Monoid M] [Monoid N] : Type 1 :=
  Σ A : MonCat.{0}, (M →* A) × (N →* A)
/-- Free product homomorphism. -/
noncomputable abbrev MulUniversalHom (M N : Type) [Monoid M] [Monoid N] : Type 1 :=
  Σ A : MonCat.{0}, (Monoid.Coprod M N →* A)
noncomputable abbrev MulUniversalMap {N M : Type} [Monoid M] [Monoid N] (x : MulFactorCocone M N) : MulUniversalHom M N := ⟨x.1,Monoid.Coprod.liftEquiv x.2⟩
noncomputable abbrev MulUniversalRestrictions {N M : Type} [Monoid M] [Monoid N] (x : MulUniversalHom M N) : MulFactorCocone M N := ⟨x.1,Monoid.Coprod.liftEquiv.symm x.2⟩
noncomputable abbrev MulInducedFreeProduct {N M : Type} [Monoid M] [Monoid N] (x : MulFactorMaps M N) : MulUniversalHom M N := ⟨MonCat.of (Monoid.Coprod x.1 x.2.1),Monoid.Coprod.map x.2.2.1 x.2.2.2⟩
noncomputable abbrev MulIncludedFactors {N M : Type} [Monoid M] [Monoid N] (x : MulFactorMaps M N) : MulFactorCocone M N := ⟨MonCat.of (Monoid.Coprod x.1 x.2.1),Monoid.Coprod.inl.comp x.2.2.1,Monoid.Coprod.inr.comp x.2.2.2⟩
noncomputable abbrev MulTrivialPair {N M : Type} [Monoid M] [Monoid N] (x : MulFactorCocone M N) : Prop := x.2.1 = 1 ∧ x.2.2 = 1
/-- Additive factor map pair. -/
noncomputable abbrev AddFactorMaps (M N : Type) [AddMonoid M] [AddMonoid N] : Type 1 :=
  Σ A B : AddMonCat.{0}, (M →+ A) × (N →+ B)
/-- Additive free product cocone. -/
noncomputable abbrev AddFactorCocone (M N : Type) [AddMonoid M] [AddMonoid N] : Type 1 :=
  Σ A : AddMonCat.{0}, (M →+ A) × (N →+ A)
/-- Additive free product homomorphism. -/
noncomputable abbrev AddUniversalHom (M N : Type) [AddMonoid M] [AddMonoid N] : Type 1 :=
  Σ A : AddMonCat.{0}, (AddMonoid.Coprod M N →+ A)
noncomputable abbrev AddUniversalMap {N M : Type} [AddMonoid M] [AddMonoid N] (x : AddFactorCocone M N) : AddUniversalHom M N := ⟨x.1,AddMonoid.Coprod.liftEquiv x.2⟩
noncomputable abbrev AddUniversalRestrictions {N M : Type} [AddMonoid M] [AddMonoid N] (x : AddUniversalHom M N) : AddFactorCocone M N := ⟨x.1,AddMonoid.Coprod.liftEquiv.symm x.2⟩
noncomputable abbrev AddInducedFreeProduct {N M : Type} [AddMonoid M] [AddMonoid N] (x : AddFactorMaps M N) : AddUniversalHom M N := ⟨AddMonCat.of (AddMonoid.Coprod x.1 x.2.1),AddMonoid.Coprod.map x.2.2.1 x.2.2.2⟩
noncomputable abbrev AddIncludedFactors {N M : Type} [AddMonoid M] [AddMonoid N] (x : AddFactorMaps M N) : AddFactorCocone M N := ⟨AddMonCat.of (AddMonoid.Coprod x.1 x.2.1),AddMonoid.Coprod.inl.comp x.2.2.1,AddMonoid.Coprod.inr.comp x.2.2.2⟩
noncomputable abbrev AddTrivialPair {N M : Type} [AddMonoid M] [AddMonoid N] (x : AddFactorCocone M N) : Prop := x.2.1 = 0 ∧ x.2.2 = 0
/-- Finite Galois action. -/
noncomputable abbrev AbstractGaloisAction (K L : Type) [Field K] [Field L] [Algebra K L] : Type 1 :=
  Σ G : GrpCat.{0}, {a : MulSemiringAction G L // letI := a; Finite G ∧ SMulCommClass G K L ∧ IsGaloisGroup G K L}
/-- Subgroup of the acting group. -/
noncomputable abbrev GaloisSubgroup (K L : Type) [Field K] [Field L] [Algebra K L] : Type 1 :=
  Σ d : AbstractGaloisAction K L, Subgroup d.1
noncomputable abbrev GaloisSubgroupBaseOf {L K : Type} [Field K] [Field L] [Algebra K L] (d : AbstractGaloisAction K L) (x : GaloisSubgroup K L) : Prop := x.1 = d
/-- Intermediate field for the action. -/
noncomputable abbrev GaloisIntermediate (K L : Type) [Field K] [Field L] [Algebra K L] : Type 1 :=
  Σ _ : AbstractGaloisAction K L, IntermediateField K L
noncomputable abbrev GaloisIntermediateBaseOf {L K : Type} [Field K] [Field L] [Algebra K L] (d : AbstractGaloisAction K L) (x : GaloisIntermediate K L) : Prop := x.1 = d
/-- Invariant element. -/
noncomputable abbrev GaloisInvariant (K L : Type) [Field K] [Field L] [Algebra K L] : Type 1 :=
  Σ d : AbstractGaloisAction K L, letI := d.2.val; ↥(FixedPoints.subsemiring L d.1)
noncomputable abbrev GaloisInvariantBaseOf {L K : Type} [Field K] [Field L] [Algebra K L] (d : AbstractGaloisAction K L) (x : GaloisInvariant K L) : Prop := x.1 = d
noncomputable abbrev ActionFixing {L K : Type} [Field K] [Field L] [Algebra K L] (x : GaloisIntermediate K L) : GaloisSubgroup K L := letI := x.1.2.val; letI := x.1.2.property.1; letI := x.1.2.property.2.1; letI := x.1.2.property.2.2; ⟨x.1,((IsGaloisGroup.intermediateFieldEquivSubgroup x.1.1 K L) x.2).ofDual⟩
noncomputable abbrev ActionFixed {L K : Type} [Field K] [Field L] [Algebra K L] (x : GaloisSubgroup K L) : GaloisIntermediate K L := letI := x.1.2.val; letI := x.1.2.property.2.1; ⟨x.1,FixedPoints.intermediateField x.2⟩
noncomputable abbrev ActionBaseScalar {L K : Type} [Field K] [Field L] [Algebra K L] (x : GaloisInvariant K L) : K := letI := x.1.2.val; letI := x.1.2.property.2.2; (IsGaloisGroup.ringEquivFixedPoints x.1.1 K L).symm x.2
noncomputable abbrev ActionInvariantValue {L K : Type} [Field K] [Field L] [Algebra K L] (x : GaloisInvariant K L) : L := x.2.val
noncomputable abbrev FullGaloisSubgroup {L K : Type} [Field K] [Field L] [Algebra K L] (x : GaloisSubgroup K L) : Prop := x.2 = ⊤
noncomputable abbrev GaloisBaseField {L K : Type} [Field K] [Field L] [Algebra K L] (x : GaloisIntermediate K L) : Prop := x.2 = ⊥
noncomputable abbrev ActionLift {L K : Type} [Field K] [Field L] [Algebra K L] (x : AbstractGaloisAction K L) (v : K) : GaloisInvariant K L := letI := x.2.val; letI := x.2.property.2.2; ⟨x,IsGaloisGroup.ringEquivFixedPoints x.1 K L v⟩
/-- Element of the acting group. -/
noncomputable abbrev GaloisActingMember (K L : Type) [Field K] [Field L] [Algebra K L] : Type 1 :=
  Σ d : AbstractGaloisAction K L, ↥d.1
noncomputable abbrev GaloisActingMemberBaseOf {L K : Type} [Field K] [Field L] [Algebra K L] (d : AbstractGaloisAction K L) (x : GaloisActingMember K L) : Prop := x.1 = d
/-- Automorphism for the action. -/
noncomputable abbrev GaloisActionAutomorphism (K L : Type) [Field K] [Field L] [Algebra K L] : Type 1 :=
  Σ _ : AbstractGaloisAction K L, L ≃ₐ[K] L
noncomputable abbrev GaloisActionAutomorphismBaseOf {L K : Type} [Field K] [Field L] [Algebra K L] (d : AbstractGaloisAction K L) (x : GaloisActionAutomorphism K L) : Prop := x.1 = d
noncomputable abbrev ActingMemberAut {L K : Type} [Field K] [Field L] [Algebra K L] (x : GaloisActingMember K L) : GaloisActionAutomorphism K L := letI := x.1.2.val; letI := x.1.2.property.1; letI := x.1.2.property.2.2; ⟨x.1,(IsGaloisGroup.mulEquivAlgEquiv x.1.1 K L) x.2⟩
noncomputable abbrev ActingMemberOfAut {L K : Type} [Field K] [Field L] [Algebra K L] (x : GaloisActionAutomorphism K L) : GaloisActingMember K L := letI := x.1.2.val; letI := x.1.2.property.1; letI := x.1.2.property.2.2; ⟨x.1,(IsGaloisGroup.mulEquivAlgEquiv x.1.1 K L).symm x.2⟩
noncomputable abbrev ActingMemberTransport {L K : Type} [Field K] [Field L] [Algebra K L] (x : GaloisActingMember K L) (y : AbstractGaloisAction K L) : GaloisActingMember K L := letI := x.1.2.val; letI := x.1.2.property.1; letI := x.1.2.property.2.2; letI := y.2.val; letI := y.2.property.1; letI := y.2.property.2.2; ⟨y,IsGaloisGroup.mulEquivCongr x.1.1 y.1 K L x.2⟩
noncomputable abbrev ActingMemberApply {L K : Type} [Field K] [Field L] [Algebra K L] (x : GaloisActingMember K L) : L → L := letI := x.1.2.val; fun v => x.2 • v
/-- Sequence of subgroups. -/
noncomputable abbrev MulSubgroupSequence (G : Type) [Group G] : Type :=
  ℕ → Subgroup G
noncomputable abbrev MulAscendingSeries {G : Type} [Group G] (x : MulSubgroupSequence G) : Prop := Subgroup.IsAscendingCentralSeries x
noncomputable abbrev MulDescendingSeries {G : Type} [Group G] (x : MulSubgroupSequence G) : Prop := Subgroup.IsDescendingCentralSeries x
noncomputable abbrev MulUpperBound {G : Type} [Group G] (x : MulSubgroupSequence G) : Prop := ∀ n : ℕ, x n ≤ Subgroup.upperCentralSeries G n
noncomputable abbrev MulLowerBound {G : Type} [Group G] (x : MulSubgroupSequence G) : Prop := ∀ n : ℕ, Subgroup.lowerCentralSeries ⊤ n ≤ x n
noncomputable abbrev MulSeriesInitial {G : Type} [Group G] (s : MulSubgroupSequence G) : Set G := ↑(s 0)
/-- Sequence of additive subgroups. -/
noncomputable abbrev AddSubgroupSequence (G : Type) [AddGroup G] : Type :=
  ℕ → AddSubgroup G
noncomputable abbrev AddAscendingSeries {G : Type} [AddGroup G] (x : AddSubgroupSequence G) : Prop := AddSubgroup.IsAscendingCentralSeries x
noncomputable abbrev AddDescendingSeries {G : Type} [AddGroup G] (x : AddSubgroupSequence G) : Prop := AddSubgroup.IsDescendingCentralSeries x
noncomputable abbrev AddUpperBound {G : Type} [AddGroup G] (x : AddSubgroupSequence G) : Prop := ∀ n : ℕ, x n ≤ AddSubgroup.upperCentralSeries G n
noncomputable abbrev AddLowerBound {G : Type} [AddGroup G] (x : AddSubgroupSequence G) : Prop := ∀ n : ℕ, AddSubgroup.lowerCentralSeries ⊤ n ≤ x n
noncomputable abbrev AddSeriesInitial {G : Type} [AddGroup G] (s : AddSubgroupSequence G) : Set G := ↑(s 0)
/-- Extension isomorphism. -/
noncomputable abbrev FieldExtensionIso (K L : Type) [Field K] [Field L] [Algebra K L] : Type 1 :=
  Σ M : Type, Σ f : Field M, letI := f; Σ a : Algebra K M, letI := a; L ≃ₐ[K] M
/-- Point in the relative algebraic closure of the source. -/
noncomputable abbrev RelativeAlgebraicSource (K L : Type) [Field K] [Field L] [Algebra K L] : Type 1 :=
  Σ _ : FieldExtensionIso K L, ↥(algebraicClosure K L)
noncomputable abbrev RelativeAlgebraicSourceBaseOf {L K : Type} [Field K] [Field L] [Algebra K L] (d : FieldExtensionIso K L) (x : RelativeAlgebraicSource K L) : Prop := x.1 = d
noncomputable abbrev RelativeAlgebraicSourceZero {L K : Type} [Field K] [Field L] [Algebra K L] (x : RelativeAlgebraicSource K L) : Prop := x.2 = 0
/-- Point in the relative algebraic closure of the target. -/
noncomputable abbrev RelativeAlgebraicTarget (K L : Type) [Field K] [Field L] [Algebra K L] : Type 1 :=
  Σ d : FieldExtensionIso K L, letI := d.2.1; letI := d.2.2.1; ↥(algebraicClosure K d.1)
noncomputable abbrev RelativeAlgebraicTargetBaseOf {L K : Type} [Field K] [Field L] [Algebra K L] (d : FieldExtensionIso K L) (x : RelativeAlgebraicTarget K L) : Prop := x.1 = d
noncomputable abbrev RelativeAlgebraicTargetZero {L K : Type} [Field K] [Field L] [Algebra K L] (x : RelativeAlgebraicTarget K L) : Prop := letI := x.1.2.1; letI := x.1.2.2.1; x.2 = 0
noncomputable abbrev RelativeAlgebraicTransport {L K : Type} [Field K] [Field L] [Algebra K L] (x : RelativeAlgebraicSource K L) : RelativeAlgebraicTarget K L := letI := x.1.2.1; letI := x.1.2.2.1; ⟨x.1,(algebraicClosure.algEquivOfAlgEquiv x.1.2.2.2) x.2⟩
noncomputable abbrev RelativeAlgebraicInverse {L K : Type} [Field K] [Field L] [Algebra K L] (x : RelativeAlgebraicTarget K L) : RelativeAlgebraicSource K L := letI := x.1.2.1; letI := x.1.2.2.1; ⟨x.1,(AlgEquiv.algebraicClosure x.1.2.2.2).symm x.2⟩
/-- Point in the relative separable closure of the source. -/
noncomputable abbrev RelativeSeparableSource (K L : Type) [Field K] [Field L] [Algebra K L] : Type 1 :=
  Σ _ : FieldExtensionIso K L, ↥(separableClosure K L)
noncomputable abbrev RelativeSeparableSourceBaseOf {L K : Type} [Field K] [Field L] [Algebra K L] (d : FieldExtensionIso K L) (x : RelativeSeparableSource K L) : Prop := x.1 = d
noncomputable abbrev RelativeSeparableSourceZero {L K : Type} [Field K] [Field L] [Algebra K L] (x : RelativeSeparableSource K L) : Prop := x.2 = 0
/-- Point in the relative separable closure of the target. -/
noncomputable abbrev RelativeSeparableTarget (K L : Type) [Field K] [Field L] [Algebra K L] : Type 1 :=
  Σ d : FieldExtensionIso K L, letI := d.2.1; letI := d.2.2.1; ↥(separableClosure K d.1)
noncomputable abbrev RelativeSeparableTargetBaseOf {L K : Type} [Field K] [Field L] [Algebra K L] (d : FieldExtensionIso K L) (x : RelativeSeparableTarget K L) : Prop := x.1 = d
noncomputable abbrev RelativeSeparableTargetZero {L K : Type} [Field K] [Field L] [Algebra K L] (x : RelativeSeparableTarget K L) : Prop := letI := x.1.2.1; letI := x.1.2.2.1; x.2 = 0
noncomputable abbrev RelativeSeparableTransport {L K : Type} [Field K] [Field L] [Algebra K L] (x : RelativeSeparableSource K L) : RelativeSeparableTarget K L := letI := x.1.2.1; letI := x.1.2.2.1; ⟨x.1,(separableClosure.algEquivOfAlgEquiv x.1.2.2.2) x.2⟩
noncomputable abbrev RelativeSeparableInverse {L K : Type} [Field K] [Field L] [Algebra K L] (x : RelativeSeparableTarget K L) : RelativeSeparableSource K L := letI := x.1.2.1; letI := x.1.2.2.1; ⟨x.1,(AlgEquiv.separableClosure x.1.2.2.2).symm x.2⟩
/-- Point in the relative perfect closure of the source. -/
noncomputable abbrev RelativePerfectSource (K L : Type) [Field K] [Field L] [Algebra K L] : Type 1 :=
  Σ _ : FieldExtensionIso K L, ↥(perfectClosure K L)
noncomputable abbrev RelativePerfectSourceBaseOf {L K : Type} [Field K] [Field L] [Algebra K L] (d : FieldExtensionIso K L) (x : RelativePerfectSource K L) : Prop := x.1 = d
noncomputable abbrev RelativePerfectSourceZero {L K : Type} [Field K] [Field L] [Algebra K L] (x : RelativePerfectSource K L) : Prop := x.2 = 0
/-- Point in the relative perfect closure of the target. -/
noncomputable abbrev RelativePerfectTarget (K L : Type) [Field K] [Field L] [Algebra K L] : Type 1 :=
  Σ d : FieldExtensionIso K L, letI := d.2.1; letI := d.2.2.1; ↥(perfectClosure K d.1)
noncomputable abbrev RelativePerfectTargetBaseOf {L K : Type} [Field K] [Field L] [Algebra K L] (d : FieldExtensionIso K L) (x : RelativePerfectTarget K L) : Prop := x.1 = d
noncomputable abbrev RelativePerfectTargetZero {L K : Type} [Field K] [Field L] [Algebra K L] (x : RelativePerfectTarget K L) : Prop := letI := x.1.2.1; letI := x.1.2.2.1; x.2 = 0
noncomputable abbrev RelativePerfectTransport {L K : Type} [Field K] [Field L] [Algebra K L] (x : RelativePerfectSource K L) : RelativePerfectTarget K L := letI := x.1.2.1; letI := x.1.2.2.1; ⟨x.1,(perfectClosure.algEquivOfAlgEquiv x.1.2.2.2) x.2⟩
noncomputable abbrev RelativePerfectInverse {L K : Type} [Field K] [Field L] [Algebra K L] (x : RelativePerfectTarget K L) : RelativePerfectSource K L := letI := x.1.2.1; letI := x.1.2.2.1; ⟨x.1,(AlgEquiv.perfectClosure x.1.2.2.2).symm x.2⟩
/-- Algebraic closure pair. -/
noncomputable abbrev AlgebraicClosurePair (K : Type) [Field K] : Type 1 :=
  (Σ L : Type, Σ f : Field L, letI := f; {a : Algebra K L // letI := a; IsAlgClosure K L}) × (Σ L : Type, Σ f : Field L, letI := f; {a : Algebra K L // letI := a; IsAlgClosure K L})
/-- Element of the first algebraic closure. -/
noncomputable abbrev AlgebraicFirstClosurePoint (K : Type) [Field K] : Type 1 :=
  Σ d : AlgebraicClosurePair K, d.1.1
noncomputable abbrev AlgebraicFirstClosurePointBaseOf {K : Type} [Field K] (d : AlgebraicClosurePair K) (x : AlgebraicFirstClosurePoint K) : Prop := x.1 = d
noncomputable abbrev AlgebraicFirstClosurePointZero {K : Type} [Field K] (x : AlgebraicFirstClosurePoint K) : Prop := letI := x.1.1.2.1; x.2 = 0
/-- Element of the second algebraic closure. -/
noncomputable abbrev AlgebraicSecondClosurePoint (K : Type) [Field K] : Type 1 :=
  Σ d : AlgebraicClosurePair K, d.2.1
noncomputable abbrev AlgebraicSecondClosurePointBaseOf {K : Type} [Field K] (d : AlgebraicClosurePair K) (x : AlgebraicSecondClosurePoint K) : Prop := x.1 = d
noncomputable abbrev AlgebraicSecondClosurePointZero {K : Type} [Field K] (x : AlgebraicSecondClosurePoint K) : Prop := letI := x.1.2.2.1; x.2 = 0
noncomputable abbrev AlgebraicComparisonImage {K : Type} [Field K] (x : AlgebraicFirstClosurePoint K) : AlgebraicSecondClosurePoint K := letI := x.1.1.2.1; letI := x.1.1.2.2.val; letI := x.1.1.2.2.property; letI := x.1.2.2.1; letI := x.1.2.2.2.val; letI := x.1.2.2.2.property; ⟨x.1,(IsAlgClosure.equiv K x.1.1.1 x.1.2.1) x.2⟩
noncomputable abbrev AlgebraicComparisonPreimage {K : Type} [Field K] (x : AlgebraicSecondClosurePoint K) : AlgebraicFirstClosurePoint K := letI := x.1.1.2.1; letI := x.1.1.2.2.val; letI := x.1.1.2.2.property; letI := x.1.2.2.1; letI := x.1.2.2.2.val; letI := x.1.2.2.2.property; ⟨x.1,(IsAlgClosure.equiv K x.1.1.1 x.1.2.1).symm x.2⟩
/-- Separable closure pair. -/
noncomputable abbrev SeparableClosurePair (K : Type) [Field K] : Type 1 :=
  (Σ L : Type, Σ f : Field L, letI := f; {a : Algebra K L // letI := a; IsSepClosure K L}) × (Σ L : Type, Σ f : Field L, letI := f; {a : Algebra K L // letI := a; IsSepClosure K L})
/-- Element of the first separable closure. -/
noncomputable abbrev SeparableFirstClosurePoint (K : Type) [Field K] : Type 1 :=
  Σ d : SeparableClosurePair K, d.1.1
noncomputable abbrev SeparableFirstClosurePointBaseOf {K : Type} [Field K] (d : SeparableClosurePair K) (x : SeparableFirstClosurePoint K) : Prop := x.1 = d
noncomputable abbrev SeparableFirstClosurePointZero {K : Type} [Field K] (x : SeparableFirstClosurePoint K) : Prop := letI := x.1.1.2.1; x.2 = 0
/-- Element of the second separable closure. -/
noncomputable abbrev SeparableSecondClosurePoint (K : Type) [Field K] : Type 1 :=
  Σ d : SeparableClosurePair K, d.2.1
noncomputable abbrev SeparableSecondClosurePointBaseOf {K : Type} [Field K] (d : SeparableClosurePair K) (x : SeparableSecondClosurePoint K) : Prop := x.1 = d
noncomputable abbrev SeparableSecondClosurePointZero {K : Type} [Field K] (x : SeparableSecondClosurePoint K) : Prop := letI := x.1.2.2.1; x.2 = 0
noncomputable abbrev SeparableComparisonImage {K : Type} [Field K] (x : SeparableFirstClosurePoint K) : SeparableSecondClosurePoint K := letI := x.1.1.2.1; letI := x.1.1.2.2.val; letI := x.1.1.2.2.property; letI := x.1.2.2.1; letI := x.1.2.2.2.val; letI := x.1.2.2.2.property; ⟨x.1,(IsSepClosure.equiv K x.1.1.1 x.1.2.1) x.2⟩
noncomputable abbrev SeparableComparisonPreimage {K : Type} [Field K] (x : SeparableSecondClosurePoint K) : SeparableFirstClosurePoint K := letI := x.1.1.2.1; letI := x.1.1.2.2.val; letI := x.1.1.2.2.property; letI := x.1.2.2.1; letI := x.1.2.2.2.val; letI := x.1.2.2.2.property; ⟨x.1,(IsSepClosure.equiv K x.1.1.1 x.1.2.1).symm x.2⟩
/-- Perfect closure pair. -/
noncomputable abbrev PerfectClosurePair (R : Type) [CommRing R] : Type 1 :=
  Σ p : ℕ, {_q : (Σ M : CommRingCat.{0}, {i : R →+* M // ExpChar M p ∧ PerfectRing M p ∧ IsPRadical i p}) × (Σ M : CommRingCat.{0}, {i : R →+* M // ExpChar M p ∧ PerfectRing M p ∧ IsPRadical i p}) // ExpChar R p}
/-- Element of the first perfect closure. -/
noncomputable abbrev PerfectFirstPoint (R : Type) [CommRing R] : Type 1 :=
  Σ d : PerfectClosurePair R, ↥d.2.val.1.1
noncomputable abbrev PerfectFirstPointBaseOf {R : Type} [CommRing R] (d : PerfectClosurePair R) (x : PerfectFirstPoint R) : Prop := x.1 = d
/-- Element of the second perfect closure. -/
noncomputable abbrev PerfectSecondPoint (R : Type) [CommRing R] : Type 1 :=
  Σ d : PerfectClosurePair R, ↥d.2.val.2.1
noncomputable abbrev PerfectSecondPointBaseOf {R : Type} [CommRing R] (d : PerfectClosurePair R) (x : PerfectSecondPoint R) : Prop := x.1 = d
/-- Base map into the second perfect closure. -/
noncomputable abbrev PerfectBaseHom (R : Type) [CommRing R] : Type 1 :=
  Σ d : PerfectClosurePair R, R →+* d.2.val.2.1
noncomputable abbrev PerfectBaseHomBaseOf {R : Type} [CommRing R] (d : PerfectClosurePair R) (x : PerfectBaseHom R) : Prop := x.1 = d
/-- Map between the perfect closures. -/
noncomputable abbrev PerfectHom (R : Type) [CommRing R] : Type 1 :=
  Σ d : PerfectClosurePair R, d.2.val.1.1 →+* d.2.val.2.1
noncomputable abbrev PerfectHomBaseOf {R : Type} [CommRing R] (d : PerfectClosurePair R) (x : PerfectHom R) : Prop := x.1 = d
noncomputable abbrev PerfectImage {R : Type} [CommRing R] (x : PerfectFirstPoint R) : PerfectSecondPoint R := letI := x.1.2.property; letI := x.1.2.val.1.2.property.1; letI := x.1.2.val.1.2.property.2.1; letI := x.1.2.val.1.2.property.2.2; letI := x.1.2.val.2.2.property.1; letI := x.1.2.val.2.2.property.2.1; letI := x.1.2.val.2.2.property.2.2; ⟨x.1,(IsPerfectClosure.equiv x.1.2.val.1.2.val x.1.2.val.2.2.val x.1.1) x.2⟩
noncomputable abbrev PerfectPreimage {R : Type} [CommRing R] (x : PerfectSecondPoint R) : PerfectFirstPoint R := letI := x.1.2.property; letI := x.1.2.val.1.2.property.1; letI := x.1.2.val.1.2.property.2.1; letI := x.1.2.val.1.2.property.2.2; letI := x.1.2.val.2.2.property.1; letI := x.1.2.val.2.2.property.2.1; letI := x.1.2.val.2.2.property.2.2; ⟨x.1,(IsPerfectClosure.equiv x.1.2.val.1.2.val x.1.2.val.2.2.val x.1.1).symm x.2⟩
noncomputable abbrev PerfectLift {R : Type} [CommRing R] (x : PerfectBaseHom R) : PerfectHom R := letI := x.1.2.property; letI := x.1.2.val.1.2.property.1; letI := x.1.2.val.1.2.property.2.1; letI := x.1.2.val.1.2.property.2.2; letI := x.1.2.val.2.2.property.1; letI := x.1.2.val.2.2.property.2.1; letI := x.1.2.val.2.2.property.2.2; ⟨x.1,PerfectRing.lift x.1.2.val.1.2.val x.2 x.1.1⟩
noncomputable abbrev PerfectRestrict {R : Type} [CommRing R] (x : PerfectHom R) : PerfectBaseHom R := letI := x.1.2.property; letI := x.1.2.val.1.2.property.1; letI := x.1.2.val.1.2.property.2.1; letI := x.1.2.val.1.2.property.2.2; letI := x.1.2.val.2.2.property.1; letI := x.1.2.val.2.2.property.2.1; letI := x.1.2.val.2.2.property.2.2; ⟨x.1,(PerfectRing.liftEquiv x.1.2.val.2.1 x.1.2.val.1.2.val x.1.1).symm x.2⟩
noncomputable abbrev PerfectFirstZero {R : Type} [CommRing R] (x : PerfectFirstPoint R) : Prop := x.2 = 0
noncomputable abbrev PerfectSecondZero {R : Type} [CommRing R] (x : PerfectSecondPoint R) : Prop := x.2 = 0
/-- Normal intermediate field. -/
noncomputable abbrev NormalIntermediateField (K L : Type) [Field K] [Field L] [Algebra K L] : Type :=
  {E : IntermediateField K L // Normal K E}
/-- Ambient automorphism relative. -/
noncomputable abbrev NormalAmbientAut (K L : Type) [Field K] [Field L] [Algebra K L] : Type :=
  Σ _ : NormalIntermediateField K L, L ≃ₐ[K] L
noncomputable abbrev NormalAmbientAutBaseOf {L K : Type} [Field K] [Field L] [Algebra K L] (d : NormalIntermediateField K L) (x : NormalAmbientAut K L) : Prop := x.1 = d
/-- Ambient endomorphism relative. -/
noncomputable abbrev NormalAmbientEnd (K L : Type) [Field K] [Field L] [Algebra K L] : Type :=
  Σ _ : NormalIntermediateField K L, L →ₐ[K] L
noncomputable abbrev NormalAmbientEndBaseOf {L K : Type} [Field K] [Field L] [Algebra K L] (d : NormalIntermediateField K L) (x : NormalAmbientEnd K L) : Prop := x.1 = d
/-- Automorphism of the normal extension. -/
noncomputable abbrev NormalRestrictedAut (K L : Type) [Field K] [Field L] [Algebra K L] : Type :=
  Σ d : NormalIntermediateField K L, d.val ≃ₐ[K] d.val
noncomputable abbrev NormalRestrictedAutBaseOf {L K : Type} [Field K] [Field L] [Algebra K L] (d : NormalIntermediateField K L) (x : NormalRestrictedAut K L) : Prop := x.1 = d
/-- Endomorphism of the normal extension. -/
noncomputable abbrev NormalRestrictedEnd (K L : Type) [Field K] [Field L] [Algebra K L] : Type :=
  Σ d : NormalIntermediateField K L, d.val →ₐ[K] d.val
noncomputable abbrev NormalRestrictedEndBaseOf {L K : Type} [Field K] [Field L] [Algebra K L] (d : NormalIntermediateField K L) (x : NormalRestrictedEnd K L) : Prop := x.1 = d
noncomputable abbrev NormalRestrictAut {L K : Type} [Field K] [Field L] [Algebra K L] (x : NormalAmbientAut K L) : NormalRestrictedAut K L := letI := x.1.property; ⟨x.1,AlgEquiv.restrictNormal x.2 x.1.val⟩
noncomputable abbrev NormalRestrictEnd {L K : Type} [Field K] [Field L] [Algebra K L] (x : NormalAmbientEnd K L) : NormalRestrictedEnd K L := letI := x.1.property; ⟨x.1,AlgHom.restrictNormal x.2 x.1.val⟩
noncomputable abbrev NormalRestrictAutOfEnd {L K : Type} [Field K] [Field L] [Algebra K L] (x : NormalAmbientEnd K L) : NormalRestrictedAut K L := letI := x.1.property; ⟨x.1,AlgHom.restrictNormal' x.2 x.1.val⟩
noncomputable abbrev NormalAutForget {L K : Type} [Field K] [Field L] [Algebra K L] (x : NormalAmbientAut K L) : NormalAmbientEnd K L := letI := x.1.property; ⟨x.1,x.2.toAlgHom⟩
noncomputable abbrev RestrictedAutForget {L K : Type} [Field K] [Field L] [Algebra K L] (x : NormalRestrictedAut K L) : NormalRestrictedEnd K L := letI := x.1.property; ⟨x.1,x.2.toAlgHom⟩
noncomputable abbrev NormalRestrictHomImage {L K : Type} [Field K] [Field L] [Algebra K L] (x : NormalAmbientAut K L) : NormalRestrictedAut K L := letI := x.1.property; ⟨x.1,AlgEquiv.restrictNormalHom x.1.val x.2⟩
noncomputable abbrev NormalActTrivial {L K : Type} [Field K] [Field L] [Algebra K L] (x : NormalAmbientAut K L) : Prop := ∀ z : x.1.val, x.2 (z : L) = z
noncomputable abbrev NormalIsIdentity {L K : Type} [Field K] [Field L] [Algebra K L] (x : NormalRestrictedAut K L) : Prop := x.2 = 1
/-- Member of the fixing subgroup. -/
noncomputable abbrev FixingMember (F E : Type) [Field F] [Field E] [Algebra F E] : Type :=
  Σ d : ChoiceOfIntermediateField F E, ↥(IntermediateField.fixingSubgroup d)
noncomputable abbrev FixingMemberBaseOf {E F : Type} [Field F] [Field E] [Algebra F E] (d : ChoiceOfIntermediateField F E) (x : FixingMember F E) : Prop := x.1 = d
/-- Automorphism over the intermediate field. -/
noncomputable abbrev FixingRelativeAut (F E : Type) [Field F] [Field E] [Algebra F E] : Type :=
  Σ d : ChoiceOfIntermediateField F E, E ≃ₐ[d] E
noncomputable abbrev FixingRelativeAutBaseOf {E F : Type} [Field F] [Field E] [Algebra F E] (d : ChoiceOfIntermediateField F E) (x : FixingRelativeAut F E) : Prop := x.1 = d
noncomputable abbrev FixingToRelative {E F : Type} [Field F] [Field E] [Algebra F E] (x : FixingMember F E) : FixingRelativeAut F E := ⟨x.1,(IntermediateField.fixingSubgroupEquiv x.1) x.2⟩
noncomputable abbrev FixingToMember {E F : Type} [Field F] [Field E] [Algebra F E] (x : FixingRelativeAut F E) : FixingMember F E := ⟨x.1,(IntermediateField.fixingSubgroupEquiv x.1).symm x.2⟩
noncomputable abbrev FixingMemberIdentity {E F : Type} [Field F] [Field E] [Algebra F E] (x : FixingMember F E) : Prop := x.2 = 1
noncomputable abbrev FixingRelativeIdentity {E F : Type} [Field F] [Field E] [Algebra F E] (x : FixingRelativeAut F E) : Prop := x.2 = 1
/-- Member of a Galois subgroup. -/
noncomputable abbrev SubgroupActingMember (F E : Type) [Field F] [Field E] [Algebra F E] : Type :=
  Σ d : Subgroup (E ≃ₐ[F] E), ↥d
/-- Automorphism over a subgroup fixed field. -/
noncomputable abbrev SubgroupRelativeAut (F E : Type) [Field F] [Field E] [Algebra F E] : Type :=
  Σ d : Subgroup (E ≃ₐ[F] E), E ≃ₐ[IntermediateField.fixedField d] E
noncomputable abbrev SubgroupToRelative {E F : Type} [Field F] [Field E] [Algebra F E] [Module.Finite F E] (x : SubgroupActingMember F E) : SubgroupRelativeAut F E := ⟨x.1,(IntermediateField.subgroupEquivAlgEquiv x.1) x.2⟩
noncomputable abbrev SubgroupToMember {E F : Type} [Field F] [Field E] [Algebra F E] [Module.Finite F E] (x : SubgroupRelativeAut F E) : SubgroupActingMember F E := ⟨x.1,(IntermediateField.subgroupEquivAlgEquiv x.1).symm x.2⟩
noncomputable abbrev SubgroupMemberIdentity {E F : Type} [Field F] [Field E] [Algebra F E] (x : SubgroupActingMember F E) : Prop := x.2 = 1
noncomputable abbrev SubgroupRelativeIdentity {E F : Type} [Field F] [Field E] [Algebra F E] (x : SubgroupRelativeAut F E) : Prop := x.2 = 1
/-- Character descent datum. -/
noncomputable abbrev MulDescentDatum (G A : Type) [Group G] [CommGroup A] : Type :=
  Σ H : {H : Subgroup G // H.Normal}, ↥(MonoidHom.domRestrictHom H.val A).ker
/-- Quotient character. -/
noncomputable abbrev MulQuotientCharacter (G A : Type) [Group G] [CommGroup A] : Type :=
  Σ H : {H : Subgroup G // H.Normal}, letI := H.property; (G ⧸ H.val →* A)
noncomputable abbrev MulDescend {A G : Type} [Group G] [CommGroup A] (x : MulDescentDatum G A) : MulQuotientCharacter G A := letI := x.1.property; ⟨x.1,(MonoidHom.domRestrictHomKerEquiv A x.1.val) x.2⟩
noncomputable abbrev MulPullCharacter {A G : Type} [Group G] [CommGroup A] (x : MulQuotientCharacter G A) : MulDescentDatum G A := letI := x.1.property; ⟨x.1,(MonoidHom.domRestrictHomKerEquiv A x.1.val).symm x.2⟩
noncomputable abbrev MulTrivialDescentDatum {A G : Type} [Group G] [CommGroup A] (x : MulDescentDatum G A) : Prop := letI := x.1.property; x.2 = 1
noncomputable abbrev MulTrivialDescentCharacter {A G : Type} [Group G] [CommGroup A] (x : MulQuotientCharacter G A) : Prop := letI := x.1.property; x.2 = 1
/-- Additive character descent datum. -/
noncomputable abbrev AddDescentDatum (G A : Type) [AddGroup G] [AddCommGroup A] : Type :=
  Σ H : {H : AddSubgroup G // H.Normal}, ↥(AddMonoidHom.domRestrictHom H.val A).ker
/-- Additive quotient character. -/
noncomputable abbrev AddQuotientCharacter (G A : Type) [AddGroup G] [AddCommGroup A] : Type :=
  Σ H : {H : AddSubgroup G // H.Normal}, letI := H.property; (G ⧸ H.val →+ A)
noncomputable abbrev AddDescend {A G : Type} [AddGroup G] [AddCommGroup A] (x : AddDescentDatum G A) : AddQuotientCharacter G A := letI := x.1.property; ⟨x.1,(AddMonoidHom.domRestrictHomKerEquiv A x.1.val) x.2⟩
noncomputable abbrev AddPullCharacter {A G : Type} [AddGroup G] [AddCommGroup A] (x : AddQuotientCharacter G A) : AddDescentDatum G A := letI := x.1.property; ⟨x.1,(AddMonoidHom.domRestrictHomKerEquiv A x.1.val).symm x.2⟩
noncomputable abbrev AddTrivialDescentDatum {A G : Type} [AddGroup G] [AddCommGroup A] (x : AddDescentDatum G A) : Prop := letI := x.1.property; x.2 = 0
noncomputable abbrev AddTrivialDescentCharacter {A G : Type} [AddGroup G] [AddCommGroup A] (x : AddQuotientCharacter G A) : Prop := letI := x.1.property; x.2 = 0
/-- Finite commuting homomorphism system. -/
noncomputable abbrev MulCommutingFamily (M : Type) [Monoid M] : Type 1 :=
  Σ ι : FintypeCat.{0}, Σ N : ι → MonCat.{0}, {f : ∀ i : ι, N i →* M // Pairwise fun i j => ∀ x y, Commute (f i x) (f j y)}
/-- Input tuple. -/
noncomputable abbrev MulFamilyPoint (M : Type) [Monoid M] : Type 1 :=
  Σ d : MulCommutingFamily M, ∀ i : d.1, d.2.1 i
noncomputable abbrev MulFamilyPointBaseOf {M : Type} [Monoid M] (d : MulCommutingFamily M) (x : MulFamilyPoint M) : Prop := x.1 = d
/-- Coordinate input. -/
noncomputable abbrev MulFamilyCoordinate (M : Type) [Monoid M] : Type 1 :=
  Σ d : MulCommutingFamily M, Σ i : d.1, d.2.1 i
noncomputable abbrev MulFamilyCoordinateBaseOf {M : Type} [Monoid M] (d : MulCommutingFamily M) (x : MulFamilyCoordinate M) : Prop := x.1 = d
noncomputable abbrev MulSingleInput {M : Type} [Monoid M] (x : MulFamilyCoordinate M) : MulFamilyPoint M := letI := Classical.decEq x.1.1; ⟨x.1,Pi.mulSingle x.2.1 x.2.2⟩
noncomputable abbrev MulCoordinateImage {M : Type} [Monoid M] (x : MulFamilyCoordinate M) : M := x.1.2.2.val x.2.1 x.2.2
noncomputable abbrev MulCombinedFamilyImage {M : Type} [Monoid M] (x : MulFamilyPoint M) : M := letI := Fintype.ofFinite x.1.1; MonoidHom.noncommPiCoprod x.1.2.2.val x.1.2.2.property x.2
noncomputable abbrev MulFamilyNeutral {M : Type} [Monoid M] (x : MulFamilyPoint M) : Prop := x.2 = 1
/-- Finite commuting additive homomorphism system. -/
noncomputable abbrev AddCommutingFamily (M : Type) [AddMonoid M] : Type 1 :=
  Σ ι : FintypeCat.{0}, Σ N : ι → AddMonCat.{0}, {f : ∀ i : ι, N i →+ M // Pairwise fun i j => ∀ x y, AddCommute (f i x) (f j y)}
/-- Additive input tuple. -/
noncomputable abbrev AddFamilyPoint (M : Type) [AddMonoid M] : Type 1 :=
  Σ d : AddCommutingFamily M, ∀ i : d.1, d.2.1 i
noncomputable abbrev AddFamilyPointBaseOf {M : Type} [AddMonoid M] (d : AddCommutingFamily M) (x : AddFamilyPoint M) : Prop := x.1 = d
/-- Additive coordinate input. -/
noncomputable abbrev AddFamilyCoordinate (M : Type) [AddMonoid M] : Type 1 :=
  Σ d : AddCommutingFamily M, Σ i : d.1, d.2.1 i
noncomputable abbrev AddFamilyCoordinateBaseOf {M : Type} [AddMonoid M] (d : AddCommutingFamily M) (x : AddFamilyCoordinate M) : Prop := x.1 = d
noncomputable abbrev AddSingleInput {M : Type} [AddMonoid M] (x : AddFamilyCoordinate M) : AddFamilyPoint M := letI := Classical.decEq x.1.1; ⟨x.1,Pi.single x.2.1 x.2.2⟩
noncomputable abbrev AddCoordinateImage {M : Type} [AddMonoid M] (x : AddFamilyCoordinate M) : M := x.1.2.2.val x.2.1 x.2.2
noncomputable abbrev AddCombinedFamilyImage {M : Type} [AddMonoid M] (x : AddFamilyPoint M) : M := letI := Fintype.ofFinite x.1.1; AddMonoidHom.noncommPiCoprod x.1.2.2.val x.1.2.2.property x.2
noncomputable abbrev AddFamilyNeutral {M : Type} [AddMonoid M] (x : AddFamilyPoint M) : Prop := x.2 = 0
/-- Subgroup of the product. -/
noncomputable abbrev MulProductSubgroup (G H : Type) [Group G] [Group H] : Type :=
  Subgroup (G × H)
noncomputable abbrev MulGoursatFirst {H G : Type} [Group G] [Group H] (x : MulProductSubgroup G H) : Set G := ↑(x.goursatFst)
noncomputable abbrev MulGoursatSecond {H G : Type} [Group G] [Group H] (x : MulProductSubgroup G H) : Set H := ↑(x.goursatSnd)
noncomputable abbrev MulSubdirect {H G : Type} [Group G] [Group H] (x : MulProductSubgroup G H) : Prop := Function.Surjective (Prod.fst ∘ x.subtype) ∧ Function.Surjective (Prod.snd ∘ x.subtype)
/-- Additive subgroup of the product. -/
noncomputable abbrev AddProductSubgroup (G H : Type) [AddGroup G] [AddGroup H] : Type :=
  AddSubgroup (G × H)
noncomputable abbrev AddGoursatFirst {H G : Type} [AddGroup G] [AddGroup H] (x : AddProductSubgroup G H) : Set G := ↑(x.goursatFst)
noncomputable abbrev AddGoursatSecond {H G : Type} [AddGroup G] [AddGroup H] (x : AddProductSubgroup G H) : Set H := ↑(x.goursatSnd)
noncomputable abbrev AddSubdirect {H G : Type} [AddGroup G] [AddGroup H] (x : AddProductSubgroup G H) : Prop := Function.Surjective (Prod.fst ∘ x.subtype) ∧ Function.Surjective (Prod.snd ∘ x.subtype)
/-- Choice of subgroup of finite index. -/
noncomputable abbrev MulTransferSubgroup (G : Type) [Group G] : Type :=
  {H : Subgroup G // H.FiniteIndex}
/-- Element of the focal quotient. -/
noncomputable abbrev MulTransferPoint (G : Type) [Group G] : Type :=
  Σ d : MulTransferSubgroup G, d.val ⧸ d.val.focalSubgroupOf
noncomputable abbrev MulTransferPointBaseOf {G : Type} [Group G] (d : MulTransferSubgroup G) (x : MulTransferPoint G) : Prop := x.1 = d
noncomputable abbrev MulFocalTransfer {G : Type} [Group G] (d : MulTransferSubgroup G) (x : G) : MulTransferPoint G := letI := d.property; ⟨d,Subgroup.transferFocal d.val x⟩
noncomputable abbrev MulFocalTrivial {G : Type} [Group G] (x : MulTransferPoint G) : Prop := x.2 = 1
noncomputable abbrev MulFocalInverse {G : Type} [Group G] (x : MulTransferPoint G) : MulTransferPoint G := ⟨x.1,x.2⁻¹⟩
/-- Choice of additive subgroup of finite index. -/
noncomputable abbrev AddTransferSubgroup (G : Type) [AddGroup G] : Type :=
  {H : AddSubgroup G // H.FiniteIndex}
/-- Element of the additive focal quotient. -/
noncomputable abbrev AddTransferPoint (G : Type) [AddGroup G] : Type :=
  Σ d : AddTransferSubgroup G, d.val ⧸ d.val.focalAddSubgroupOf
noncomputable abbrev AddTransferPointBaseOf {G : Type} [AddGroup G] (d : AddTransferSubgroup G) (x : AddTransferPoint G) : Prop := x.1 = d
noncomputable abbrev AddFocalTransfer {G : Type} [AddGroup G] (d : AddTransferSubgroup G) (x : G) : AddTransferPoint G := letI := d.property; ⟨d,AddSubgroup.transferFocal d.val x⟩
noncomputable abbrev AddFocalTrivial {G : Type} [AddGroup G] (x : AddTransferPoint G) : Prop := x.2 = 0
noncomputable abbrev AddFocalInverse {G : Type} [AddGroup G] (x : AddTransferPoint G) : AddTransferPoint G := ⟨x.1,-x.2⟩
/-- Finite system of commuting subgroups. -/
noncomputable abbrev MulCommutingSubgroups (M : Type) [Group M] : Type 1 :=
  Σ ι : FintypeCat.{0}, {H : ι → Subgroup M // Pairwise fun i j => ∀ x y : M, x ∈ H i → y ∈ H j → Commute x y}
/-- Subgroup tuple. -/
noncomputable abbrev MulSubgroupTuple (M : Type) [Group M] : Type 1 :=
  Σ d : MulCommutingSubgroups M, ∀ i : d.1, d.2.val i
noncomputable abbrev MulSubgroupTupleBaseOf {M : Type} [Group M] (d : MulCommutingSubgroups M) (x : MulSubgroupTuple M) : Prop := x.1 = d
/-- Subgroup coordinate. -/
noncomputable abbrev MulSubgroupCoordinate (M : Type) [Group M] : Type 1 :=
  Σ d : MulCommutingSubgroups M, Σ i : d.1, d.2.val i
noncomputable abbrev MulSubgroupCoordinateBaseOf {M : Type} [Group M] (d : MulCommutingSubgroups M) (x : MulSubgroupCoordinate M) : Prop := x.1 = d
noncomputable abbrev MulSingleSubgroupInput {M : Type} [Group M] (x : MulSubgroupCoordinate M) : MulSubgroupTuple M := letI := Classical.decEq x.1.1; ⟨x.1,Pi.mulSingle x.2.1 x.2.2⟩
noncomputable abbrev MulSubgroupCoordinateImage {M : Type} [Group M] (x : MulSubgroupCoordinate M) : M := x.2.2.val
noncomputable abbrev MulCombinedSubgroupImage {M : Type} [Group M] (x : MulSubgroupTuple M) : M := letI := Fintype.ofFinite x.1.1; Subgroup.noncommPiCoprod x.1.2.property x.2
noncomputable abbrev MulSubgroupNeutral {M : Type} [Group M] (x : MulSubgroupTuple M) : Prop := x.2 = 1
/-- Finite system of commuting additive subgroups. -/
noncomputable abbrev AddCommutingSubgroups (M : Type) [AddGroup M] : Type 1 :=
  Σ ι : FintypeCat.{0}, {H : ι → AddSubgroup M // Pairwise fun i j => ∀ x y : M, x ∈ H i → y ∈ H j → AddCommute x y}
/-- Additive subgroup tuple. -/
noncomputable abbrev AddSubgroupTuple (M : Type) [AddGroup M] : Type 1 :=
  Σ d : AddCommutingSubgroups M, ∀ i : d.1, d.2.val i
noncomputable abbrev AddSubgroupTupleBaseOf {M : Type} [AddGroup M] (d : AddCommutingSubgroups M) (x : AddSubgroupTuple M) : Prop := x.1 = d
/-- Additive subgroup coordinate. -/
noncomputable abbrev AddSubgroupCoordinate (M : Type) [AddGroup M] : Type 1 :=
  Σ d : AddCommutingSubgroups M, Σ i : d.1, d.2.val i
noncomputable abbrev AddSubgroupCoordinateBaseOf {M : Type} [AddGroup M] (d : AddCommutingSubgroups M) (x : AddSubgroupCoordinate M) : Prop := x.1 = d
noncomputable abbrev AddSingleSubgroupInput {M : Type} [AddGroup M] (x : AddSubgroupCoordinate M) : AddSubgroupTuple M := letI := Classical.decEq x.1.1; ⟨x.1,Pi.single x.2.1 x.2.2⟩
noncomputable abbrev AddSubgroupCoordinateImage {M : Type} [AddGroup M] (x : AddSubgroupCoordinate M) : M := x.2.2.val
noncomputable abbrev AddCombinedSubgroupImage {M : Type} [AddGroup M] (x : AddSubgroupTuple M) : M := letI := Fintype.ofFinite x.1.1; AddSubgroup.noncommPiCoprod x.1.2.property x.2
noncomputable abbrev AddSubgroupNeutral {M : Type} [AddGroup M] (x : AddSubgroupTuple M) : Prop := x.2 = 0
/-- Compatible pair of subquotients. -/
noncomputable abbrev MulSubquotientPair (G : Type) [Group G] : Type :=
  {d : (Subgroup G × Subgroup G) × (Subgroup G × Subgroup G) // d.1.1 ≤ d.2.1 ∧ d.1.2 ≤ d.2.2 ∧ (d.1.1.subgroupOf d.1.2).Normal ∧ (d.2.1.subgroupOf d.2.2).Normal}
/-- Element of the first subquotient. -/
noncomputable abbrev MulSubquotientPoint (G : Type) [Group G] : Type :=
  Σ d : MulSubquotientPair G, letI := d.property.2.2.1; d.val.1.2 ⧸ d.val.1.1.subgroupOf d.val.1.2
noncomputable abbrev MulSubquotientPointBaseOf {G : Type} [Group G] (d : MulSubquotientPair G) (x : MulSubquotientPoint G) : Prop := x.1 = d
/-- Element of the second subquotient. -/
noncomputable abbrev MulSubquotientTarget (G : Type) [Group G] : Type :=
  Σ d : MulSubquotientPair G, letI := d.property.2.2.2; d.val.2.2 ⧸ d.val.2.1.subgroupOf d.val.2.2
noncomputable abbrev MulSubquotientTargetBaseOf {G : Type} [Group G] (d : MulSubquotientPair G) (x : MulSubquotientTarget G) : Prop := x.1 = d
/-- Element of the first subquotient numerator. -/
noncomputable abbrev MulSubquotientRepresentative (G : Type) [Group G] : Type :=
  Σ d : MulSubquotientPair G, ↥d.val.1.2
noncomputable abbrev MulSubquotientRepresentativeBaseOf {G : Type} [Group G] (d : MulSubquotientPair G) (x : MulSubquotientRepresentative G) : Prop := x.1 = d
noncomputable abbrev MulSubquotientImage {G : Type} [Group G] (x : MulSubquotientPoint G) : MulSubquotientTarget G := letI := x.1.property.2.2.1; letI := x.1.property.2.2.2; ⟨x.1,QuotientGroup.quotientMapSubgroupOfOfLe x.1.property.1 x.1.property.2.1 x.2⟩
noncomputable abbrev MulSubquotientSourceClass {G : Type} [Group G] (x : MulSubquotientRepresentative G) : MulSubquotientPoint G := letI := x.1.property.2.2.1; letI := x.1.property.2.2.2; ⟨x.1,↑x.2⟩
noncomputable abbrev MulSubquotientTargetClass {G : Type} [Group G] (x : MulSubquotientRepresentative G) : MulSubquotientTarget G := letI := x.1.property.2.2.1; letI := x.1.property.2.2.2; ⟨x.1,↑(Subgroup.inclusion x.1.property.2.1 x.2)⟩
noncomputable abbrev MulFirstSubquotientTrivial {G : Type} [Group G] (x : MulSubquotientPoint G) : Prop := letI := x.1.property.2.2.1; x.2 = 1
noncomputable abbrev MulSecondSubquotientTrivial {G : Type} [Group G] (x : MulSubquotientTarget G) : Prop := letI := x.1.property.2.2.2; x.2 = 1
/-- Compatible pair of additive subquotients. -/
noncomputable abbrev AddSubquotientPair (G : Type) [AddGroup G] : Type :=
  {d : (AddSubgroup G × AddSubgroup G) × (AddSubgroup G × AddSubgroup G) // d.1.1 ≤ d.2.1 ∧ d.1.2 ≤ d.2.2 ∧ (d.1.1.addSubgroupOf d.1.2).Normal ∧ (d.2.1.addSubgroupOf d.2.2).Normal}
/-- Element of the first additive subquotient. -/
noncomputable abbrev AddSubquotientPoint (G : Type) [AddGroup G] : Type :=
  Σ d : AddSubquotientPair G, letI := d.property.2.2.1; d.val.1.2 ⧸ d.val.1.1.addSubgroupOf d.val.1.2
noncomputable abbrev AddSubquotientPointBaseOf {G : Type} [AddGroup G] (d : AddSubquotientPair G) (x : AddSubquotientPoint G) : Prop := x.1 = d
/-- Element of the second additive subquotient. -/
noncomputable abbrev AddSubquotientTarget (G : Type) [AddGroup G] : Type :=
  Σ d : AddSubquotientPair G, letI := d.property.2.2.2; d.val.2.2 ⧸ d.val.2.1.addSubgroupOf d.val.2.2
noncomputable abbrev AddSubquotientTargetBaseOf {G : Type} [AddGroup G] (d : AddSubquotientPair G) (x : AddSubquotientTarget G) : Prop := x.1 = d
/-- Element of the first additive subquotient numerator. -/
noncomputable abbrev AddSubquotientRepresentative (G : Type) [AddGroup G] : Type :=
  Σ d : AddSubquotientPair G, ↥d.val.1.2
noncomputable abbrev AddSubquotientRepresentativeBaseOf {G : Type} [AddGroup G] (d : AddSubquotientPair G) (x : AddSubquotientRepresentative G) : Prop := x.1 = d
noncomputable abbrev AddSubquotientImage {G : Type} [AddGroup G] (x : AddSubquotientPoint G) : AddSubquotientTarget G := letI := x.1.property.2.2.1; letI := x.1.property.2.2.2; ⟨x.1,QuotientAddGroup.quotientMapAddSubgroupOfOfLe x.1.property.1 x.1.property.2.1 x.2⟩
noncomputable abbrev AddSubquotientSourceClass {G : Type} [AddGroup G] (x : AddSubquotientRepresentative G) : AddSubquotientPoint G := letI := x.1.property.2.2.1; letI := x.1.property.2.2.2; ⟨x.1,↑x.2⟩
noncomputable abbrev AddSubquotientTargetClass {G : Type} [AddGroup G] (x : AddSubquotientRepresentative G) : AddSubquotientTarget G := letI := x.1.property.2.2.1; letI := x.1.property.2.2.2; ⟨x.1,↑(AddSubgroup.inclusion x.1.property.2.1 x.2)⟩
noncomputable abbrev AddFirstSubquotientTrivial {G : Type} [AddGroup G] (x : AddSubquotientPoint G) : Prop := letI := x.1.property.2.2.1; x.2 = 0
noncomputable abbrev AddSecondSubquotientTrivial {G : Type} [AddGroup G] (x : AddSubquotientTarget G) : Prop := letI := x.1.property.2.2.2; x.2 = 0
/-- Subgroup character. -/
noncomputable abbrev MulLocalCharacter (G A : Type) [Group G] [CommGroup A] : Type :=
  Σ H : {H : Subgroup G // H.FiniteIndex}, (H.val →* A)
/-- Ambient character. -/
noncomputable abbrev MulTransferredCharacter (G A : Type) [Group G] [CommGroup A] : Type :=
  Σ _ : {H : Subgroup G // H.FiniteIndex}, (G →* A)
noncomputable abbrev MulTransferCharacter {A G : Type} [Group G] [CommGroup A] (x : MulLocalCharacter G A) : MulTransferredCharacter G A := letI := x.1.property; ⟨x.1,MonoidHom.transfer x.2⟩
noncomputable abbrev MulTransferValue {A G : Type} [Group G] [CommGroup A] (x : MulTransferredCharacter G A) (g : G) : A := x.2 g
noncomputable abbrev MulTrivialCommutators {A G : Type} [Group G] [CommGroup A] (x : MulTransferredCharacter G A) : Prop := ∀ g k : G, x.2 (g * k * g⁻¹ * k⁻¹) = 1
/-- Additive subgroup character. -/
noncomputable abbrev AddLocalCharacter (G A : Type) [AddGroup G] [AddCommGroup A] : Type :=
  Σ H : {H : AddSubgroup G // H.FiniteIndex}, (H.val →+ A)
/-- Additive ambient character. -/
noncomputable abbrev AddTransferredCharacter (G A : Type) [AddGroup G] [AddCommGroup A] : Type :=
  Σ _ : {H : AddSubgroup G // H.FiniteIndex}, (G →+ A)
noncomputable abbrev AddTransferCharacter {A G : Type} [AddGroup G] [AddCommGroup A] (x : AddLocalCharacter G A) : AddTransferredCharacter G A := letI := x.1.property; ⟨x.1,AddMonoidHom.transfer x.2⟩
noncomputable abbrev AddTransferValue {A G : Type} [AddGroup G] [AddCommGroup A] (x : AddTransferredCharacter G A) (g : G) : A := x.2 g
noncomputable abbrev AddTrivialCommutators {A G : Type} [AddGroup G] [AddCommGroup A] (x : AddTransferredCharacter G A) : Prop := ∀ g k : G, x.2 (g + k + -g + -k) = 0
/-- Character target. -/
noncomputable abbrev CharacterTargetData (G : Type) [CommGroup G] [Finite G] : Type 1 :=
  {M : CommMonCat.{0} // HasEnoughRootsOfUnity M (Monoid.exponent G)}
/-- Double character. -/
noncomputable abbrev DoubleCharacter (G : Type) [CommGroup G] [Finite G] : Type 1 :=
  Σ d : CharacterTargetData G, (G →* d.valˣ) →* d.valˣ
noncomputable abbrev DoubleCharacterBaseOf {G : Type} [CommGroup G] [Finite G] (d : CharacterTargetData G) (x : DoubleCharacter G) : Prop := x.1 = d
/-- Subgroup of characters. -/
noncomputable abbrev CharacterSubgroup (G : Type) [CommGroup G] [Finite G] : Type 1 :=
  Σ d : CharacterTargetData G, Subgroup (G →* d.valˣ)
noncomputable abbrev CharacterSubgroupBaseOf {G : Type} [CommGroup G] [Finite G] (d : CharacterTargetData G) (x : CharacterSubgroup G) : Prop := x.1 = d
/-- Subgroup of the original group. -/
noncomputable abbrev PrimalSubgroup (G : Type) [CommGroup G] [Finite G] : Type 1 :=
  Σ _ : CharacterTargetData G, Subgroup G
noncomputable abbrev PrimalSubgroupBaseOf {G : Type} [CommGroup G] [Finite G] (d : CharacterTargetData G) (x : PrimalSubgroup G) : Prop := x.1 = d
noncomputable abbrev DoubleCharacterPoint {G : Type} [CommGroup G] [Finite G] (x : DoubleCharacter G) : G := letI := x.1.property; (CommGroup.monoidHomMonoidHomEquiv G x.1.val) x.2
noncomputable abbrev DoubleCharacterEvaluation {G : Type} [CommGroup G] [Finite G] (d : CharacterTargetData G) (g : G) : DoubleCharacter G := letI := d.property; ⟨d,(CommGroup.monoidHomMonoidHomEquiv G d.val).symm g⟩
noncomputable abbrev FiniteCharacterAnnihilator {G : Type} [CommGroup G] [Finite G] (x : PrimalSubgroup G) : CharacterSubgroup G := letI := x.1.property; ⟨x.1,((CommGroup.subgroupOrderIsoSubgroupMonoidHom G x.1.val) x.2).ofDual⟩
noncomputable abbrev FiniteGroupAnnihilator {G : Type} [CommGroup G] [Finite G] (x : CharacterSubgroup G) : PrimalSubgroup G := letI := x.1.property; ⟨x.1,(CommGroup.subgroupOrderIsoSubgroupMonoidHom G x.1.val).symm (OrderDual.toDual x.2)⟩
noncomputable abbrev DoubleCharacterTrivial {G : Type} [CommGroup G] [Finite G] (x : DoubleCharacter G) : Prop := x.2 = 1
/-- Cyclic coordinate. -/
noncomputable abbrev MulCyclicCoordinate (G : Type) [Group G] [IsCyclic G] : Type :=
  Multiplicative (ZMod (Nat.card G))
/-- Generator choice. -/
noncomputable abbrev MulGeneratorData (G : Type) [Group G] [IsCyclic G] : Type :=
  {g : G // ∀ x, x ∈ Subgroup.zpowers g}
/-- Based cyclic coordinate. -/
noncomputable abbrev MulBasedCoordinate (G : Type) [Group G] [IsCyclic G] : Type :=
  MulGeneratorData G × MulCyclicCoordinate G
noncomputable abbrev MulChosenIndex {G : Type} [Group G] [IsCyclic G] (x : G) : MulCyclicCoordinate G := (zmodCyclicMulEquiv (inferInstance : IsCyclic G)).symm x
noncomputable abbrev MulFromIndex {G : Type} [Group G] [IsCyclic G] (x : MulCyclicCoordinate G) : G := (zmodCyclicMulEquiv (inferInstance : IsCyclic G)) x
noncomputable abbrev MulBasedIndex {G : Type} [Group G] [IsCyclic G] (x : G) (d : MulGeneratorData G) : MulBasedCoordinate G := ⟨d,(zmodMulEquivOfGenerator d.property rfl).symm x⟩
noncomputable abbrev MulFromBased {G : Type} [Group G] [IsCyclic G] (x : MulBasedCoordinate G) : G := zmodMulEquivOfGenerator x.1.property rfl x.2
noncomputable abbrev MulNeutralCoordinate {G : Type} [Group G] [IsCyclic G] (x : MulCyclicCoordinate G) : Prop := x = 1
/-- Additive cyclic coordinate. -/
noncomputable abbrev AddCyclicCoordinate (G : Type) [AddGroup G] [IsAddCyclic G] : Type :=
  ZMod (Nat.card G)
/-- Additive generator choice. -/
noncomputable abbrev AddGeneratorData (G : Type) [AddGroup G] [IsAddCyclic G] : Type :=
  {g : G // ∀ x, x ∈ AddSubgroup.zmultiples g}
/-- Additive based cyclic coordinate. -/
noncomputable abbrev AddBasedCoordinate (G : Type) [AddGroup G] [IsAddCyclic G] : Type :=
  AddGeneratorData G × AddCyclicCoordinate G
noncomputable abbrev AddChosenIndex {G : Type} [AddGroup G] [IsAddCyclic G] (x : G) : AddCyclicCoordinate G := (zmodAddCyclicAddEquiv (inferInstance : IsAddCyclic G)).symm x
noncomputable abbrev AddFromIndex {G : Type} [AddGroup G] [IsAddCyclic G] (x : AddCyclicCoordinate G) : G := (zmodAddCyclicAddEquiv (inferInstance : IsAddCyclic G)) x
noncomputable abbrev AddBasedIndex {G : Type} [AddGroup G] [IsAddCyclic G] (x : G) (d : AddGeneratorData G) : AddBasedCoordinate G := ⟨d,(zmodAddEquivOfGenerator d.property rfl).symm x⟩
noncomputable abbrev AddFromBased {G : Type} [AddGroup G] [IsAddCyclic G] (x : AddBasedCoordinate G) : G := zmodAddEquivOfGenerator x.1.property rfl x.2
noncomputable abbrev AddNeutralCoordinate {G : Type} [AddGroup G] [IsAddCyclic G] (x : AddCyclicCoordinate G) : Prop := x = 0
/-- Finite set of fractions. -/
noncomputable abbrev LocalizedFiniteSet (R : Type) [CommRing R] : Type :=
  Σ M : Submonoid R, Finset (Localization M)
/-- Member of the fraction set. -/
noncomputable abbrev LocalizedSetEntry (R : Type) [CommRing R] : Type :=
  Σ d : LocalizedFiniteSet R, ↥d.2
noncomputable abbrev LocalizedSetEntryBaseOf {R : Type} [CommRing R] (d : LocalizedFiniteSet R) (x : LocalizedSetEntry R) : Prop := x.1 = d
noncomputable abbrev FractionSetMonoid {R : Type} [CommRing R] (s : LocalizedFiniteSet R) : Set R := s.1
noncomputable abbrev FractionSetDenominator {R : Type} [CommRing R] (s : LocalizedFiniteSet R) : R := IsLocalization.commonDenomOfFinset s.1 s.2
noncomputable abbrev FractionSetNumerators {R : Type} [CommRing R] (s : LocalizedFiniteSet R) : Set R := letI := Classical.decEq R; ↑(IsLocalization.finsetIntegerMultiple s.1 s.2)
noncomputable abbrev FractionClearedNum {R : Type} [CommRing R] (x : LocalizedSetEntry R) : R := IsLocalization.integerMultiple x.1.1 x.1.2 id x.2
noncomputable abbrev LocalizedClearedNum {R : Type} [CommRing R] (x : LocalizedSetEntry R) : QALocalizedOf R := ⟨x.1.1,algebraMap R (Localization x.1.1) (IsLocalization.integerMultiple x.1.1 x.1.2 id x.2)⟩
noncomputable abbrev LocalizedScaledEntry {R : Type} [CommRing R] (x : LocalizedSetEntry R) : QALocalizedOf R := ⟨x.1.1,IsLocalization.commonDenom x.1.1 x.1.2 id • x.2.val⟩
noncomputable abbrev IndividualDenominator {R : Type} [CommRing R] (x : QALocalizedOf R) : R := (IsLocalization.sec x.1 x.2).2.val
noncomputable abbrev IndividualDenominatorMonoid {R : Type} [CommRing R] (x : QALocalizedOf R) : Set R := x.1
noncomputable abbrev FractionSetNonempty {R : Type} [CommRing R] (x : LocalizedFiniteSet R) : Prop := x.2.Nonempty
/-- Domain embedding. -/
noncomputable abbrev DomainEmbedding (R : Type) [CommRing R] [IsDomain R] : Type 1 :=
  Σ S : CommRingCat.{0}, {f : R →+* S // IsDomain S ∧ Function.Injective f}
noncomputable abbrev DomainEmbeddingSurj {R : Type} [CommRing R] [IsDomain R] (f : DomainEmbedding R) : Prop := Function.Surjective f.2.val
/-- Domain isomorphism. -/
noncomputable abbrev DomainComparison (R : Type) [CommRing R] [IsDomain R] : Type 1 :=
  Σ S : CommRingCat.{0}, {_f : R ≃+* S // IsDomain S}
/-- Fraction in the target. -/
noncomputable abbrev DomainTargetFraction (R : Type) [CommRing R] [IsDomain R] : Type 1 :=
  Σ f : DomainEmbedding R, FractionRing f.1
noncomputable abbrev EmbeddedFractionImage {R : Type} [CommRing R] [IsDomain R] (f : DomainEmbedding R) (x : FractionElementData R) : DomainTargetFraction R := letI := f.2.property.1; ⟨f,IsFractionRing.map f.2.property.2 x⟩
noncomputable abbrev LiftFractionMap {R : Type} [CommRing R] [IsDomain R] (f : DomainEmbedding R) (x : FractionElementData R) : DomainTargetFraction R := letI := f.2.property.1; ⟨f,IsFractionRing.lift (g := (algebraMap f.1 (FractionRing f.1)).comp f.2.val) ((IsFractionRing.injective f.1 (FractionRing f.1)).comp f.2.property.2) x⟩
noncomputable abbrev IsoFractionMap {R : Type} [CommRing R] [IsDomain R] (f : DomainComparison R) (x : FractionElementData R) : DomainTargetFraction R := letI := f.2.property; ⟨⟨f.1,f.2.val.toRingHom,f.2.property,f.2.val.injective⟩,(IsFractionRing.ringEquivOfRingEquiv f.2.val : FractionRing R ≃+* FractionRing f.1) x⟩
noncomputable abbrev SemilinearFractionImage {R : Type} [CommRing R] [IsDomain R] (f : DomainComparison R) (x : FractionElementData R) : DomainTargetFraction R := letI := f.2.property; letI : RingHomInvPair (f.2.val : R →+* f.1) f.2.val.symm := RingHomInvPair.of_ringEquiv f.2.val; letI : RingHomInvPair (f.2.val.symm : f.1 →+* R) f.2.val := RingHomInvPair.of_ringEquiv f.2.val.symm; ⟨⟨f.1,f.2.val.toRingHom,f.2.property,f.2.val.injective⟩,(IsFractionRing.semilinearEquivOfRingEquiv (FractionRing R) (FractionRing f.1) f.2.val).toEquiv x⟩
noncomputable abbrev IsoToDomainEmbedding {R : Type} [CommRing R] [IsDomain R] (f : DomainComparison R) : DomainEmbedding R := ⟨f.1,f.2.val.toRingHom,f.2.property,f.2.val.injective⟩
/-- Scalar preserving automorphism. -/
noncomputable abbrev ScalarDomainAuto (R : Type) [CommRing R] [IsDomain R] : Type 1 :=
  Σ K : Type, Σ f : Field K, letI := f; Σ a : Algebra K R, letI := a; R ≃ₐ[K] R
/-- Ring automorphism. -/
noncomputable abbrev DomainRingAuto (R : Type) [CommRing R] [IsDomain R] : Type :=
  R ≃+* R
noncomputable abbrev ScalarDomainForget {R : Type} [CommRing R] [IsDomain R] (f : ScalarDomainAuto R) : DomainRingAuto R := letI := f.2.1; letI := f.2.2.1; f.2.2.2.toRingEquiv
noncomputable abbrev RingAutoFractionAction {R : Type} [CommRing R] [IsDomain R] (x : FractionElementData R) (f : DomainRingAuto R) : FractionElementData R := (IsFractionRing.ringEquivOfRingEquivHom R (FractionRing R) f) x
noncomputable abbrev ScalarFractionAction {R : Type} [CommRing R] [IsDomain R] (f : ScalarDomainAuto R) (x : FractionElementData R) : FractionElementData R := letI := f.2.1; letI := f.2.2.1; (IsFractionRing.fieldEquivOfAlgEquivHom f.1 (FractionRing R) f.2.2.2) x
noncomputable abbrev ScalarInverseFractionAction {R : Type} [CommRing R] [IsDomain R] (f : ScalarDomainAuto R) (x : FractionElementData R) : FractionElementData R := letI := f.2.1; letI := f.2.2.1; (IsFractionRing.fieldEquivOfAlgEquiv f.1 (FractionRing R) (FractionRing R) f.2.2.2).symm x
noncomputable abbrev DomainRingIdentity {R : Type} [CommRing R] [IsDomain R] (x : DomainRingAuto R) : Prop := x = 1
/-- Element of the localization at unity. -/
noncomputable abbrev LocalizationAtUnity (R : Type) [CommRing R] : Type :=
  Localization.Away (1 : R)
noncomputable abbrev LocalizationAtUnityImage {R : Type} [CommRing R] (r : R) : LocalizationAtUnity R := (IsLocalization.atOne R (Localization.Away (1 : R))) r
noncomputable abbrev UnityRepresentative {R : Type} [CommRing R] (u : LocalizationAtUnity R) : R := (IsLocalization.atOne R (Localization.Away (1 : R))).symm u
noncomputable abbrev UnityFractionZero {R : Type} [CommRing R] (x : LocalizationAtUnity R) : Prop := x = 0
noncomputable abbrev LeftAwayMap {R : Type} [CommRing R] (x : AwayClassData R) (a : R) : AwayClassData R := ⟨a * x.1, IsLocalization.Away.awayToAwayLeft x.1 a x.2⟩
/-- Marked fraction in a localization system. -/
noncomputable abbrev PrincipalFamilyPoint (R : Type) [CommRing R] : Type :=
  Σ s : Set R, Σ p : (i : s) → Set (Localization.Away i.val), Σ t : s, ↥(p t)
noncomputable abbrev MarkedFractionParameter {R : Type} [CommRing R] (x : PrincipalFamilyPoint R) : R := x.2.2.1.val
noncomputable abbrev MarkedFractionNumerator {R : Type} [CommRing R] (x : PrincipalFamilyPoint R) : R := (IsLocalization.Away.sec x.2.2.1.val x.2.2.2.val).1
noncomputable abbrev MarkedWeightedNumerator {R : Type} [CommRing R] (x : PrincipalFamilyPoint R) : R := IsLocalization.Away.mulNumerator x.1 (Rₜ := fun t => Localization.Away t.val) x.2.1 x.2.2
/-- Localization comparison. -/
noncomputable abbrev LocalizationComparison (R : Type) [CommRing R] : Type 1 :=
  Σ A S : CommRingCat.{0}, Σ a : Algebra A R, letI := a; Σ b : Algebra A S, letI := b; (R ≃ₐ[A] S) × Submonoid R
/-- Element of the source localization. -/
noncomputable abbrev ComparisonSourcePoint (R : Type) [CommRing R] : Type 1 :=
  Σ d : LocalizationComparison R, letI := d.2.2.1; letI := d.2.2.2.1; Localization d.2.2.2.2.2
noncomputable abbrev ComparisonSourcePointBaseOf {R : Type} [CommRing R] (d : LocalizationComparison R) (x : ComparisonSourcePoint R) : Prop := x.1 = d
noncomputable abbrev ComparisonSourcePointZero {R : Type} [CommRing R] (x : ComparisonSourcePoint R) : Prop := let d := x.1; letI := d.2.2.1; letI := d.2.2.2.1; x.2 = 0
/-- Element of the target localization. -/
noncomputable abbrev ComparisonTargetPoint (R : Type) [CommRing R] : Type 1 :=
  Σ d : LocalizationComparison R, letI := d.2.2.1; letI := d.2.2.2.1; Localization (Submonoid.map d.2.2.2.2.1 d.2.2.2.2.2)
noncomputable abbrev ComparisonTargetPointBaseOf {R : Type} [CommRing R] (d : LocalizationComparison R) (x : ComparisonTargetPoint R) : Prop := x.1 = d
noncomputable abbrev ComparisonTargetPointZero {R : Type} [CommRing R] (x : ComparisonTargetPoint R) : Prop := let d := x.1; letI := d.2.2.1; letI := d.2.2.2.1; x.2 = 0
noncomputable abbrev ComparisonAlgImage {R : Type} [CommRing R] (x : ComparisonSourcePoint R) : ComparisonTargetPoint R := let d := x.1; letI := d.2.2.1; letI := d.2.2.2.1; ⟨d,(IsLocalization.algEquivOfAlgEquiv (Localization d.2.2.2.2.2) (Localization (Submonoid.map d.2.2.2.2.1 d.2.2.2.2.2)) d.2.2.2.2.1 (M := d.2.2.2.2.2) (T := (Submonoid.map d.2.2.2.2.1 d.2.2.2.2.2)) rfl) x.2⟩
noncomputable abbrev ComparisonRingImage {R : Type} [CommRing R] (x : ComparisonSourcePoint R) : ComparisonTargetPoint R := let d := x.1; letI := d.2.2.1; letI := d.2.2.2.1; ⟨d,(IsLocalization.ringEquivOfRingEquiv (Localization d.2.2.2.2.2) (Localization (Submonoid.map d.2.2.2.2.1 d.2.2.2.2.2)) d.2.2.2.2.1.toRingEquiv (M := d.2.2.2.2.2) (T := (Submonoid.map d.2.2.2.2.1 d.2.2.2.2.2)) rfl) x.2⟩
noncomputable abbrev ComparisonAlgPreimage {R : Type} [CommRing R] (x : ComparisonTargetPoint R) : ComparisonSourcePoint R := let d := x.1; letI := d.2.2.1; letI := d.2.2.2.1; ⟨d,(IsLocalization.algEquivOfAlgEquiv (Localization d.2.2.2.2.2) (Localization (Submonoid.map d.2.2.2.2.1 d.2.2.2.2.2)) d.2.2.2.2.1 (M := d.2.2.2.2.2) (T := (Submonoid.map d.2.2.2.2.1 d.2.2.2.2.2)) rfl).symm x.2⟩
/-- Localization problem. -/
noncomputable abbrev GeneralLocalizationProblem (R : Type) [CommRing R] : Type 1 :=
  Σ A S : CommRingCat.{0}, Σ a : Algebra A R, letI := a; Σ b : Algebra A S, letI := b; Σ m : Submonoid R, {f : R →ₐ[A] S // ∀ y : m, IsUnit (f y)}
/-- Localized element of the localization problem. -/
noncomputable abbrev GeneralLiftSource (R : Type) [CommRing R] : Type 1 :=
  Σ d : GeneralLocalizationProblem R, Localization d.2.2.2.2.1
noncomputable abbrev GeneralLiftSourceBaseOf {R : Type} [CommRing R] (d : GeneralLocalizationProblem R) (x : GeneralLiftSource R) : Prop := x.1 = d
noncomputable abbrev GeneralLiftSourceZero {R : Type} [CommRing R] (x : GeneralLiftSource R) : Prop := x.2 = 0
/-- Target element of the localization problem. -/
noncomputable abbrev GeneralLiftTarget (R : Type) [CommRing R] : Type 1 :=
  Σ d : GeneralLocalizationProblem R, ↥d.2.1
noncomputable abbrev GeneralLiftTargetBaseOf {R : Type} [CommRing R] (d : GeneralLocalizationProblem R) (x : GeneralLiftTarget R) : Prop := x.1 = d
noncomputable abbrev GeneralLiftTargetZero {R : Type} [CommRing R] (x : GeneralLiftTarget R) : Prop := x.2 = 0
noncomputable abbrev GeneralLiftValue {R : Type} [CommRing R] (x : GeneralLiftSource R) : GeneralLiftTarget R := let d := x.1; letI := d.2.2.1; letI := d.2.2.2.1; ⟨d,(IsLocalization.liftAlgHom (f := d.2.2.2.2.2.val) (S := Localization d.2.2.2.2.1) d.2.2.2.2.2.property) x.2⟩
noncomputable abbrev GeneralLiftInput {R : Type} [CommRing R] (d : GeneralLocalizationProblem R) (r : R) : GeneralLiftSource R := ⟨d,algebraMap R (Localization d.2.2.2.2.1) r⟩
noncomputable abbrev GeneralLiftOutput {R : Type} [CommRing R] (d : GeneralLocalizationProblem R) (r : R) : GeneralLiftTarget R := letI := d.2.2.1; letI := d.2.2.2.1; ⟨d,d.2.2.2.2.2.val r⟩
/-- Principal localization problem. -/
noncomputable abbrev PrincipalLocalizationProblem (R : Type) [CommRing R] : Type 1 :=
  Σ A S : CommRingCat.{0}, Σ a : Algebra A R, letI := a; Σ b : Algebra A S, letI := b; Σ m : R, {f : R →ₐ[A] S // IsUnit (f m)}
/-- Localized element of the principal localization problem. -/
noncomputable abbrev PrincipalLiftSource (R : Type) [CommRing R] : Type 1 :=
  Σ d : PrincipalLocalizationProblem R, Localization.Away d.2.2.2.2.1
noncomputable abbrev PrincipalLiftSourceBaseOf {R : Type} [CommRing R] (d : PrincipalLocalizationProblem R) (x : PrincipalLiftSource R) : Prop := x.1 = d
noncomputable abbrev PrincipalLiftSourceZero {R : Type} [CommRing R] (x : PrincipalLiftSource R) : Prop := x.2 = 0
/-- Target element of the principal localization problem. -/
noncomputable abbrev PrincipalLiftTarget (R : Type) [CommRing R] : Type 1 :=
  Σ d : PrincipalLocalizationProblem R, ↥d.2.1
noncomputable abbrev PrincipalLiftTargetBaseOf {R : Type} [CommRing R] (d : PrincipalLocalizationProblem R) (x : PrincipalLiftTarget R) : Prop := x.1 = d
noncomputable abbrev PrincipalLiftTargetZero {R : Type} [CommRing R] (x : PrincipalLiftTarget R) : Prop := x.2 = 0
noncomputable abbrev PrincipalLiftValue {R : Type} [CommRing R] (x : PrincipalLiftSource R) : PrincipalLiftTarget R := let d := x.1; letI := d.2.2.1; letI := d.2.2.2.1; ⟨d,(IsLocalization.Away.liftAlgHom d.2.2.2.2.1 (f := d.2.2.2.2.2.val) (S := Localization.Away d.2.2.2.2.1) d.2.2.2.2.2.property) x.2⟩
noncomputable abbrev PrincipalLiftInput {R : Type} [CommRing R] (d : PrincipalLocalizationProblem R) (r : R) : PrincipalLiftSource R := ⟨d,algebraMap R (Localization.Away d.2.2.2.2.1) r⟩
noncomputable abbrev PrincipalLiftOutput {R : Type} [CommRing R] (d : PrincipalLocalizationProblem R) (r : R) : PrincipalLiftTarget R := letI := d.2.2.1; letI := d.2.2.2.1; ⟨d,d.2.2.2.2.2.val r⟩
/-- Weierstrass division problem. -/
noncomputable abbrev WeierstrassProblem (R : Type) [CommRing R] : Type :=
  Σ I : Ideal R, {d : PowerSeries R × PowerSeries R // IsAdicComplete I R ∧ d.1.IsWeierstrassDivisorAt I}
noncomputable abbrev WeierstrassQuotient {R : Type} [CommRing R] (d : WeierstrassProblem R) : PowerSeries R := letI := d.2.property.1; d.2.property.2.div d.2.val.2
noncomputable abbrev WeierstrassRemainder {R : Type} [CommRing R] (d : WeierstrassProblem R) : Polynomial R := letI := d.2.property.1; d.2.property.2.mod d.2.val.2
noncomputable abbrev WeierstrassDividend {R : Type} [CommRing R] (d : WeierstrassProblem R) : PowerSeries R := d.2.val.2
noncomputable abbrev WeierstrassDivisorSeries {R : Type} [CommRing R] (d : WeierstrassProblem R) : PowerSeries R := d.2.val.1
noncomputable abbrev WeierstrassRemainderSeries {R : Type} [CommRing R] (d : WeierstrassProblem R) : PowerSeries R := letI := d.2.property.1; ↑(d.2.property.2.mod d.2.val.2)
noncomputable abbrev ZeroFormalPowerSeries {R : Type} [Ring R] (x : PowerSeries R) : Prop := x = 0
/-- Residue class modulo the divisor. -/
noncomputable abbrev WeierstrassResidueClass (R : Type) [CommRing R] : Type :=
  Σ d : WeierstrassProblem R, PowerSeries R ⧸ Ideal.span {d.2.val.1}
noncomputable abbrev WeierstrassClassBaseOf {R : Type} [CommRing R] (d : WeierstrassProblem R) (x : WeierstrassResidueClass R) : Prop := x.1 = d
noncomputable abbrev WeierstrassDividendClass {R : Type} [CommRing R] (d : WeierstrassProblem R) : WeierstrassResidueClass R := ⟨d,Ideal.Quotient.mk _ d.2.val.2⟩
noncomputable abbrev WeierstrassResiduePolynomial {R : Type} [CommRing R] (x : WeierstrassResidueClass R) : Polynomial R := letI := x.1.2.property.1; x.1.2.property.2.mod' x.2
/-- Weierstrass factorization. -/
noncomputable abbrev WeierstrassFactorization (R : Type) [CommRing R] : Type :=
  Σ I : Ideal R, {d : PowerSeries R × Polynomial R × PowerSeries R // IsAdicComplete I R ∧ d.1.IsWeierstrassFactorizationAt d.2.1 d.2.2 I}
/-- Element of the weierstrass polynomial quotient. -/
noncomputable abbrev WeierstrassPolynomialPoint (R : Type) [CommRing R] : Type :=
  Σ d : WeierstrassFactorization R, letI := d.2.property.1; Polynomial R ⧸ Ideal.span {d.2.val.2.1}
noncomputable abbrev WeierstrassPolynomialPointBaseOf {R : Type} [CommRing R] (d : WeierstrassFactorization R) (x : WeierstrassPolynomialPoint R) : Prop := x.1 = d
noncomputable abbrev WeierstrassPolynomialPointZero {R : Type} [CommRing R] (x : WeierstrassPolynomialPoint R) : Prop := let d := x.1; letI := d.2.property.1; x.2 = 0
/-- Element of the weierstrass series quotient. -/
noncomputable abbrev WeierstrassSeriesPoint (R : Type) [CommRing R] : Type :=
  Σ d : WeierstrassFactorization R, letI := d.2.property.1; PowerSeries R ⧸ Ideal.span {d.2.val.1}
noncomputable abbrev WeierstrassSeriesPointBaseOf {R : Type} [CommRing R] (d : WeierstrassFactorization R) (x : WeierstrassSeriesPoint R) : Prop := x.1 = d
noncomputable abbrev WeierstrassSeriesPointZero {R : Type} [CommRing R] (x : WeierstrassSeriesPoint R) : Prop := let d := x.1; letI := d.2.property.1; x.2 = 0
noncomputable abbrev WeierstrassToSeries {R : Type} [CommRing R] (x : WeierstrassPolynomialPoint R) : WeierstrassSeriesPoint R := let d := x.1; letI := d.2.property.1; ⟨d,(d.2.property.2.algEquivQuotient) x.2⟩
noncomputable abbrev WeierstrassToPolynomial {R : Type} [CommRing R] (x : WeierstrassSeriesPoint R) : WeierstrassPolynomialPoint R := let d := x.1; letI := d.2.property.1; ⟨d,(d.2.property.2.algEquivQuotient).symm x.2⟩
/-- Local preparation problem. -/
noncomputable abbrev PreparationDatum (R : Type) [CommRing R] [IsLocalRing R] : Type :=
  {g : PowerSeries R // IsAdicComplete (IsLocalRing.maximalIdeal R) R ∧ g.map (IsLocalRing.residue R) ≠ 0}
/-- Element of the prepared polynomial quotient. -/
noncomputable abbrev PreparedPolynomialPoint (R : Type) [CommRing R] [IsLocalRing R] : Type :=
  Σ d : PreparationDatum R, letI := d.property.1; Polynomial R ⧸ Ideal.span {(d.val.weierstrassDistinguished d.property.2)}
noncomputable abbrev PreparedPolynomialPointBaseOf {R : Type} [CommRing R] [IsLocalRing R] (d : PreparationDatum R) (x : PreparedPolynomialPoint R) : Prop := x.1 = d
noncomputable abbrev PreparedPolynomialPointZero {R : Type} [CommRing R] [IsLocalRing R] (x : PreparedPolynomialPoint R) : Prop := let d := x.1; letI := d.property.1; x.2 = 0
/-- Element of the prepared series quotient. -/
noncomputable abbrev PreparedSeriesPoint (R : Type) [CommRing R] [IsLocalRing R] : Type :=
  Σ d : PreparationDatum R, letI := d.property.1; PowerSeries R ⧸ Ideal.span {d.val}
noncomputable abbrev PreparedSeriesPointBaseOf {R : Type} [CommRing R] [IsLocalRing R] (d : PreparationDatum R) (x : PreparedSeriesPoint R) : Prop := x.1 = d
noncomputable abbrev PreparedSeriesPointZero {R : Type} [CommRing R] [IsLocalRing R] (x : PreparedSeriesPoint R) : Prop := let d := x.1; letI := d.property.1; x.2 = 0
noncomputable abbrev PreparedToSeries {R : Type} [CommRing R] [IsLocalRing R] (x : PreparedPolynomialPoint R) : PreparedSeriesPoint R := let d := x.1; letI := d.property.1; ⟨d,(d.val.algEquivQuotientWeierstrassDistinguished d.property.2) x.2⟩
noncomputable abbrev PreparedToPolynomial {R : Type} [CommRing R] [IsLocalRing R] (x : PreparedSeriesPoint R) : PreparedPolynomialPoint R := let d := x.1; letI := d.property.1; ⟨d,(d.val.algEquivQuotientWeierstrassDistinguished d.property.2).symm x.2⟩
/-- Admissible power series substitution. -/
noncomputable abbrev FormalSubstitution (R : Type) [CommRing R] : Type 1 :=
  Σ S : CommRingCat.{0}, Σ _ : Algebra R S, Σ σ τ : Type, {f : σ → MvPowerSeries τ S // MvPowerSeries.HasSubst f}
/-- Source variable. -/
noncomputable abbrev FormalCoordinate (R : Type) [CommRing R] : Type 1 :=
  Σ d : FormalSubstitution R, d.2.2.1
noncomputable abbrev FormalCoordinateBaseOf {R : Type} [CommRing R] (d : FormalSubstitution R) (x : FormalCoordinate R) : Prop := x.1 = d
/-- Source series. -/
noncomputable abbrev FormalSourceSeries (R : Type) [CommRing R] : Type 1 :=
  Σ d : FormalSubstitution R, MvPowerSeries d.2.2.1 R
noncomputable abbrev FormalSourceSeriesBaseOf {R : Type} [CommRing R] (d : FormalSubstitution R) (x : FormalSourceSeries R) : Prop := x.1 = d
/-- Target series. -/
noncomputable abbrev FormalTargetSeries (R : Type) [CommRing R] : Type 1 :=
  Σ d : FormalSubstitution R, MvPowerSeries d.2.2.2.1 d.1
noncomputable abbrev FormalTargetSeriesBaseOf {R : Type} [CommRing R] (d : FormalSubstitution R) (x : FormalTargetSeries R) : Prop := x.1 = d
noncomputable abbrev SubstitutionIndeterminate {R : Type} [CommRing R] (x : FormalCoordinate R) : FormalSourceSeries R := ⟨x.1,MvPowerSeries.X x.2⟩
noncomputable abbrev SubstitutionAssignedSeries {R : Type} [CommRing R] (x : FormalCoordinate R) : FormalTargetSeries R := ⟨x.1,x.1.2.2.2.2.val x.2⟩
noncomputable abbrev SubstitutionResult {R : Type} [CommRing R] (x : FormalSourceSeries R) : FormalTargetSeries R := letI := x.1.2.1; ⟨x.1,MvPowerSeries.subst x.1.2.2.2.2.val x.2⟩
noncomputable abbrev SubstitutionHomImage {R : Type} [CommRing R] (x : FormalSourceSeries R) : FormalTargetSeries R := letI := x.1.2.1; ⟨x.1,MvPowerSeries.substAlgHom x.1.2.2.2.2.property x.2⟩
noncomputable abbrev NilpotentConstantTerm {R : Type} [CommRing R] (x : FormalTargetSeries R) : Prop := IsNilpotent (MvPowerSeries.constantCoeff x.2)
/-- Complete evaluation algebra. -/
noncomputable abbrev EvaluationAlgebra (R : Type) [CommRing R] : Type 1 :=
  Σ S : CommRingCat.{0}, Σ a : Algebra R S, letI := a; Σ ρ : UniformSpace R, letI := ρ; {u : UniformSpace S // letI := u; IsUniformAddGroup R ∧ IsTopologicalSemiring R ∧ IsUniformAddGroup S ∧ T2Space S ∧ CompleteSpace S ∧ IsTopologicalRing S ∧ IsLinearTopology S S ∧ ContinuousSMul R S}
/-- Admissible univariate evaluation. -/
noncomputable abbrev UnivariateEvaluation (R : Type) [CommRing R] : Type 1 :=
  Σ d : EvaluationAlgebra R, letI := d.2.2.2.val; {a : d.1 // PowerSeries.HasEval a} × PowerSeries R
noncomputable abbrev UnivariateEvaluationBaseOf {R : Type} [CommRing R] (d : EvaluationAlgebra R) (x : UnivariateEvaluation R) : Prop := x.1 = d
/-- Element of the evaluation algebra. -/
noncomputable abbrev EvaluationValue (R : Type) [CommRing R] : Type 1 :=
  Σ d : EvaluationAlgebra R, ↥d.1
noncomputable abbrev EvaluationValueBaseOf {R : Type} [CommRing R] (d : EvaluationAlgebra R) (x : EvaluationValue R) : Prop := x.1 = d
noncomputable abbrev EvaluationValueZero {R : Type} [CommRing R] (x : EvaluationValue R) : Prop := x.2 = 0
noncomputable abbrev UnivariateDirectEvaluationValue {R : Type} [CommRing R] (x : UnivariateEvaluation R) : EvaluationValue R := letI := x.1.2.1; letI := x.1.2.2.1; letI := x.1.2.2.2.val; letI := x.1.2.2.2.property.1; letI := x.1.2.2.2.property.2.1; letI := x.1.2.2.2.property.2.2.1; letI := x.1.2.2.2.property.2.2.2.1; letI := x.1.2.2.2.property.2.2.2.2.1; letI := x.1.2.2.2.property.2.2.2.2.2.1; letI := x.1.2.2.2.property.2.2.2.2.2.2.1; letI := x.1.2.2.2.property.2.2.2.2.2.2.2; ⟨x.1,PowerSeries.eval₂ (algebraMap R x.1.1) x.2.1.val x.2.2⟩
noncomputable abbrev UnivariateAlgebraEvaluationValue {R : Type} [CommRing R] (x : UnivariateEvaluation R) : EvaluationValue R := letI := x.1.2.1; letI := x.1.2.2.1; letI := x.1.2.2.2.val; letI := x.1.2.2.2.property.1; letI := x.1.2.2.2.property.2.1; letI := x.1.2.2.2.property.2.2.1; letI := x.1.2.2.2.property.2.2.2.1; letI := x.1.2.2.2.property.2.2.2.2.1; letI := x.1.2.2.2.property.2.2.2.2.2.1; letI := x.1.2.2.2.property.2.2.2.2.2.2.1; letI := x.1.2.2.2.property.2.2.2.2.2.2.2; ⟨x.1,PowerSeries.aeval (R := R) x.2.1.property x.2.2⟩
noncomputable abbrev UnivariateRingEvaluationValue {R : Type} [CommRing R] (x : UnivariateEvaluation R) : EvaluationValue R := letI := x.1.2.1; letI := x.1.2.2.1; letI := x.1.2.2.2.val; letI := x.1.2.2.2.property.1; letI := x.1.2.2.2.property.2.1; letI := x.1.2.2.2.property.2.2.1; letI := x.1.2.2.2.property.2.2.2.1; letI := x.1.2.2.2.property.2.2.2.2.1; letI := x.1.2.2.2.property.2.2.2.2.2.1; letI := x.1.2.2.2.property.2.2.2.2.2.2.1; letI := x.1.2.2.2.property.2.2.2.2.2.2.2; ⟨x.1,PowerSeries.eval₂Hom (continuous_algebraMap R x.1.1) x.2.1.property x.2.2⟩
noncomputable abbrev UnivariateInputZero {R : Type} [CommRing R] (x : UnivariateEvaluation R) : Prop := x.2.2 = 0
/-- Admissible multivariate evaluation. -/
noncomputable abbrev MultivariateEvaluation (R : Type) [CommRing R] : Type 1 :=
  Σ d : EvaluationAlgebra R, letI := d.2.2.2.val; Σ σ : Type, {a : σ → d.1 // MvPowerSeries.HasEval a} × MvPowerSeries σ R
noncomputable abbrev MultivariateEvaluationBaseOf {R : Type} [CommRing R] (d : EvaluationAlgebra R) (x : MultivariateEvaluation R) : Prop := x.1 = d
noncomputable abbrev MultivariateDirectEvaluationValue {R : Type} [CommRing R] (x : MultivariateEvaluation R) : EvaluationValue R := letI := x.1.2.1; letI := x.1.2.2.1; letI := x.1.2.2.2.val; letI := x.1.2.2.2.property.1; letI := x.1.2.2.2.property.2.1; letI := x.1.2.2.2.property.2.2.1; letI := x.1.2.2.2.property.2.2.2.1; letI := x.1.2.2.2.property.2.2.2.2.1; letI := x.1.2.2.2.property.2.2.2.2.2.1; letI := x.1.2.2.2.property.2.2.2.2.2.2.1; letI := x.1.2.2.2.property.2.2.2.2.2.2.2; ⟨x.1,MvPowerSeries.eval₂ (algebraMap R x.1.1) x.2.2.1.val x.2.2.2⟩
noncomputable abbrev MultivariateAlgebraEvaluationValue {R : Type} [CommRing R] (x : MultivariateEvaluation R) : EvaluationValue R := letI := x.1.2.1; letI := x.1.2.2.1; letI := x.1.2.2.2.val; letI := x.1.2.2.2.property.1; letI := x.1.2.2.2.property.2.1; letI := x.1.2.2.2.property.2.2.1; letI := x.1.2.2.2.property.2.2.2.1; letI := x.1.2.2.2.property.2.2.2.2.1; letI := x.1.2.2.2.property.2.2.2.2.2.1; letI := x.1.2.2.2.property.2.2.2.2.2.2.1; letI := x.1.2.2.2.property.2.2.2.2.2.2.2; ⟨x.1,MvPowerSeries.aeval (R := R) x.2.2.1.property x.2.2.2⟩
noncomputable abbrev MultivariateRingEvaluationValue {R : Type} [CommRing R] (x : MultivariateEvaluation R) : EvaluationValue R := letI := x.1.2.1; letI := x.1.2.2.1; letI := x.1.2.2.2.val; letI := x.1.2.2.2.property.1; letI := x.1.2.2.2.property.2.1; letI := x.1.2.2.2.property.2.2.1; letI := x.1.2.2.2.property.2.2.2.1; letI := x.1.2.2.2.property.2.2.2.2.1; letI := x.1.2.2.2.property.2.2.2.2.2.1; letI := x.1.2.2.2.property.2.2.2.2.2.2.1; letI := x.1.2.2.2.property.2.2.2.2.2.2.2; ⟨x.1,MvPowerSeries.eval₂Hom (continuous_algebraMap R x.1.1) x.2.2.1.property x.2.2.2⟩
noncomputable abbrev MultivariateInputZero {R : Type} [CommRing R] (x : MultivariateEvaluation R) : Prop := x.2.2.2 = 0
/-- Binomial exponent. -/
noncomputable abbrev BinomialExponentData (R : Type) [CommRing R] : Type :=
  BinomialRing R × R
noncomputable abbrev FormalBinomialSeries {R : Type} [CommRing R] (d : BinomialExponentData R) : PowerSeries R := letI := d.1; PowerSeries.binomialSeries R d.2
/-- Choice of nonzero power series. -/
noncomputable abbrev NonzeroSeriesChoice (K : Type) [Field K] : Type :=
  {f : PowerSeries K // f ≠ 0}
noncomputable abbrev FirstUnitSeriesCoefficient {K : Type} [Field K] (x : NonzeroSeriesChoice K) : K := (PowerSeries.firstUnitCoeff x.property).val
noncomputable abbrev FirstUnitSeriesNormalized {K : Type} [Field K] (x : NonzeroSeriesChoice K) : Prop := (PowerSeries.firstUnitCoeff x.property).val = 1
/-- Subfield pair of finite relative degree. -/
noncomputable abbrev FiniteRelativeDegreePair (K : Type) [Field K] : Type :=
  Σ A : Subfield K, {B : Subfield K // FiniteDimensional ↥(A ⊓ B) (Subfield.extendScalars (inf_le_right : A ⊓ B ≤ B))}
noncomputable abbrev PairRelativeDegree {K : Type} [Field K] (x : FiniteRelativeDegreePair K) : ℝ := (Subfield.relfinrank x.1 x.2.val : ℝ)
noncomputable abbrev PairDecreasing {K : Type} [Field K] (x : FiniteRelativeDegreePair K) : Prop := x.2.val ≤ x.1
/-- Pair of pointed fibers. -/
noncomputable abbrev MulPointedFiberPair (M : Type) [Group M] : Type 1 :=
  Σ H : GrpCat.{0}, (M →* H) × M × M
/-- Point in the first fiber. -/
noncomputable abbrev MulGroupFirstFiber (M : Type) [Group M] : Type 1 :=
  Σ d : MulPointedFiberPair M, ↥(d.2.1 ⁻¹' {d.2.1 d.2.2.1})
noncomputable abbrev MulGroupFirstFiberBaseOf {M : Type} [Group M] (d : MulPointedFiberPair M) (x : MulGroupFirstFiber M) : Prop := x.1 = d
/-- Point in the second fiber. -/
noncomputable abbrev MulGroupSecondFiber (M : Type) [Group M] : Type 1 :=
  Σ d : MulPointedFiberPair M, ↥(d.2.1 ⁻¹' {d.2.1 d.2.2.2})
noncomputable abbrev MulGroupSecondFiberBaseOf {M : Type} [Group M] (d : MulPointedFiberPair M) (x : MulGroupSecondFiber M) : Prop := x.1 = d
/-- Point in the common kernel. -/
noncomputable abbrev MulGroupFiberKernel (M : Type) [Group M] : Type 1 :=
  Σ d : MulPointedFiberPair M, ↥(d.2.1.ker)
noncomputable abbrev MulGroupFiberKernelBaseOf {M : Type} [Group M] (d : MulPointedFiberPair M) (x : MulGroupFiberKernel M) : Prop := x.1 = d
noncomputable abbrev MulFiberForward {M : Type} [Group M] (x : MulGroupFirstFiber M) : MulGroupSecondFiber M := let d := x.1; ⟨d,(d.2.1.fiberEquiv d.2.2.1 d.2.2.2) x.2⟩
noncomputable abbrev MulFiberBackward {M : Type} [Group M] (x : MulGroupSecondFiber M) : MulGroupFirstFiber M := let d := x.1; ⟨d,(d.2.1.fiberEquiv d.2.2.1 d.2.2.2).symm x.2⟩
noncomputable abbrev MulFiberCoordinate {M : Type} [Group M] (x : MulGroupFirstFiber M) : MulGroupFiberKernel M := let d := x.1; ⟨d,(d.2.1.fiberEquivKer d.2.2.1) x.2⟩
noncomputable abbrev MulFiberReconstruct {M : Type} [Group M] (x : MulGroupFiberKernel M) : MulGroupFirstFiber M := let d := x.1; ⟨d,(d.2.1.fiberEquivKer d.2.2.1).symm x.2⟩
noncomputable abbrev MulAtFirst {M : Type} [Group M] (x : MulGroupFirstFiber M) : Prop := x.2.val = x.1.2.2.1
noncomputable abbrev MulAtSecond {M : Type} [Group M] (x : MulGroupSecondFiber M) : Prop := x.2.val = x.1.2.2.2
/-- Pair of pointed additive fibers. -/
noncomputable abbrev AddPointedFiberPair (M : Type) [AddGroup M] : Type 1 :=
  Σ H : AddGrpCat.{0}, (M →+ H) × M × M
/-- Point in the first additive fiber. -/
noncomputable abbrev AddGroupFirstFiber (M : Type) [AddGroup M] : Type 1 :=
  Σ d : AddPointedFiberPair M, ↥(d.2.1 ⁻¹' {d.2.1 d.2.2.1})
noncomputable abbrev AddGroupFirstFiberBaseOf {M : Type} [AddGroup M] (d : AddPointedFiberPair M) (x : AddGroupFirstFiber M) : Prop := x.1 = d
/-- Point in the second additive fiber. -/
noncomputable abbrev AddGroupSecondFiber (M : Type) [AddGroup M] : Type 1 :=
  Σ d : AddPointedFiberPair M, ↥(d.2.1 ⁻¹' {d.2.1 d.2.2.2})
noncomputable abbrev AddGroupSecondFiberBaseOf {M : Type} [AddGroup M] (d : AddPointedFiberPair M) (x : AddGroupSecondFiber M) : Prop := x.1 = d
/-- Point in the common additive kernel. -/
noncomputable abbrev AddGroupFiberKernel (M : Type) [AddGroup M] : Type 1 :=
  Σ d : AddPointedFiberPair M, ↥(d.2.1.ker)
noncomputable abbrev AddGroupFiberKernelBaseOf {M : Type} [AddGroup M] (d : AddPointedFiberPair M) (x : AddGroupFiberKernel M) : Prop := x.1 = d
noncomputable abbrev AddFiberForward {M : Type} [AddGroup M] (x : AddGroupFirstFiber M) : AddGroupSecondFiber M := let d := x.1; ⟨d,(d.2.1.fiberEquiv d.2.2.1 d.2.2.2) x.2⟩
noncomputable abbrev AddFiberBackward {M : Type} [AddGroup M] (x : AddGroupSecondFiber M) : AddGroupFirstFiber M := let d := x.1; ⟨d,(d.2.1.fiberEquiv d.2.2.1 d.2.2.2).symm x.2⟩
noncomputable abbrev AddFiberCoordinate {M : Type} [AddGroup M] (x : AddGroupFirstFiber M) : AddGroupFiberKernel M := let d := x.1; ⟨d,(d.2.1.fiberEquivKer d.2.2.1) x.2⟩
noncomputable abbrev AddFiberReconstruct {M : Type} [AddGroup M] (x : AddGroupFiberKernel M) : AddGroupFirstFiber M := let d := x.1; ⟨d,(d.2.1.fiberEquivKer d.2.2.1).symm x.2⟩
noncomputable abbrev AddAtFirst {M : Type} [AddGroup M] (x : AddGroupFirstFiber M) : Prop := x.2.val = x.1.2.2.1
noncomputable abbrev AddAtSecond {M : Type} [AddGroup M] (x : AddGroupSecondFiber M) : Prop := x.2.val = x.1.2.2.2
/-- Field isomorphism. -/
noncomputable abbrev ClosureFieldIsomorphism (K L : Type) [Field K] [Field L] : Type :=
  K ≃+* L
/-- Compatible isomorphism of algebraic closures. -/
noncomputable abbrev CompatibleClosureMap (K L : Type) [Field K] [Field L] : Type :=
  Σ f : K ≃+* L, {e : AlgebraicClosure K ≃+* AlgebraicClosure L // e.toRingHom.comp (algebraMap K (AlgebraicClosure K)) = (algebraMap L (AlgebraicClosure L)).comp f.toRingHom}
noncomputable abbrev CompatibleClosureOf {L K : Type} [Field K] [Field L] (d : ClosureFieldIsomorphism K L) (x : CompatibleClosureMap K L) : Prop := x.1 = d
noncomputable abbrev ExtendedClosureChoice {L K : Type} [Field K] [Field L] (f : ClosureFieldIsomorphism K L) : CompatibleClosureMap K L := ⟨f, IsAlgClosure.equivOfEquivAux _ _ f⟩
noncomputable abbrev ExtendedClosureImage {L K : Type} [Field K] [Field L] (f : ClosureFieldIsomorphism K L) (x : AlgebraicClosure K) : AlgebraicClosure L := (IsAlgClosure.equivOfEquiv (AlgebraicClosure K) (AlgebraicClosure L) f) x
noncomputable abbrev ExtendedClosurePreimage {L K : Type} [Field K] [Field L] (f : ClosureFieldIsomorphism K L) (x : AlgebraicClosure L) : AlgebraicClosure K := (IsAlgClosure.equivOfEquiv (AlgebraicClosure K) (AlgebraicClosure L) f).symm x
noncomputable abbrev ChosenClosureImage {L K : Type} [Field K] [Field L] (f : CompatibleClosureMap K L) (x : AlgebraicClosure K) : AlgebraicClosure L := f.2.val x
noncomputable abbrev ChosenClosurePreimage {L K : Type} [Field K] [Field L] (f : CompatibleClosureMap K L) (x : AlgebraicClosure L) : AlgebraicClosure K := f.2.val.symm x
/-- Algebraic extension structure. -/
noncomputable abbrev AlgebraicExtensionStructure (K L : Type) [Field K] [Field L] : Type :=
  {s : Algebra K L // letI := s; Algebra.IsAlgebraic K L}
noncomputable abbrev ExtensionClosureComparison {L K : Type} [Field K] [Field L] (f : AlgebraicExtensionStructure K L) (x : AlgebraicClosure L) : AlgebraicClosure K := letI := f.val; letI := f.property; (IsAlgClosure.equivOfAlgebraic K L (AlgebraicClosure L) (AlgebraicClosure K)) x
noncomputable abbrev InverseExtensionClosureComparison {L K : Type} [Field K] [Field L] (f : AlgebraicExtensionStructure K L) (x : AlgebraicClosure K) : AlgebraicClosure L := letI := f.val; letI := f.property; (IsAlgClosure.equivOfAlgebraic K L (AlgebraicClosure L) (AlgebraicClosure K)).symm x
noncomputable abbrev CompatibleClosureSurjective {L K : Type} [Field K] [Field L] (x : CompatibleClosureMap K L) : Prop := Function.Surjective x.1
/-- Isomorphism of intermediate fields in the normal extension. -/
noncomputable abbrev NormalLiftInput (K L : Type) [Field K] [Field L] [Algebra K L] : Type :=
  Σ A : IntermediateField K L, Σ B : IntermediateField K L, {_f : A ≃ₐ[K] B // Normal K L}
noncomputable abbrev NormalLiftValue {L K : Type} [Field K] [Field L] [Algebra K L] (d : NormalLiftInput K L) (x : L) : L := letI := d.2.2.property; (d.2.2.val.liftNormal L) x
noncomputable abbrev NormalLiftInverse {L K : Type} [Field K] [Field L] [Algebra K L] (d : NormalLiftInput K L) (x : L) : L := letI := d.2.2.property; (d.2.2.val.liftNormal L).symm x
/-- Automorphism of a compositum of normal fields. -/
noncomputable abbrev CompositumAutomorphism (K L : Type) [Field K] [Field L] [Algebra K L] : Type :=
  Σ A : IntermediateField K L, Σ B : IntermediateField K L, {_f : ↥(A ⊔ B) ≃ₐ[K] ↥(A ⊔ B) // Normal K A ∧ Normal K B}
/-- Pair of normal factor automorphisms. -/
noncomputable abbrev NormalFactorAutomorphisms (K L : Type) [Field K] [Field L] [Algebra K L] : Type :=
  Σ A : IntermediateField K L, Σ B : IntermediateField K L, {_f : (A ≃ₐ[K] A) × (B ≃ₐ[K] B) // Normal K A ∧ Normal K B}
noncomputable abbrev CompositumTrivial {L K : Type} [Field K] [Field L] [Algebra K L] (x : CompositumAutomorphism K L) : Prop := x.2.2.val = 1
noncomputable abbrev NormalFactorsTrivial {L K : Type} [Field K] [Field L] [Algebra K L] (x : NormalFactorAutomorphisms K L) : Prop := x.2.2.val = 1
noncomputable abbrev NormalFactorRestrictions {L K : Type} [Field K] [Field L] [Algebra K L] (d : CompositumAutomorphism K L) : NormalFactorAutomorphisms K L := letI := d.2.2.property.1; letI := d.2.2.property.2; ⟨d.1,d.2.1,(IntermediateField.restrictNormalHomSupProd d.1 d.2.1) d.2.2.val,d.2.2.property⟩
/-- Unit of the center. -/
noncomputable abbrev MulUnitOfCenter (M : Type) [Monoid M] : Type :=
  Units (Submonoid.center M)
/-- Central element of the unit group. -/
noncomputable abbrev MulCentralInUnits (M : Type) [Monoid M] : Type :=
  ↥(Submonoid.center (Units M))
noncomputable abbrev MulCenterUnitImage {M : Type} [Monoid M] (x : MulUnitOfCenter M) : MulCentralInUnits M := (unitsCenterToCenterUnits M) x
noncomputable abbrev MulCenterUnitNeutral {M : Type} [Monoid M] (x : MulUnitOfCenter M) : Prop := x = 1
noncomputable abbrev MulUnitCenterNeutral {M : Type} [Monoid M] (x : MulCentralInUnits M) : Prop := x = 1
/-- Inverse datum for a submonoid. -/
noncomputable abbrev MulSubmonoidInversePoint (M : Type) [CommMonoid M] : Type :=
  Σ S : Submonoid M, ↥(S.leftInv)
noncomputable abbrev MulSubmonoidSource {M : Type} [CommMonoid M] (x : MulSubmonoidInversePoint M) : M := x.2.val
noncomputable abbrev MulSubmonoidInverse {M : Type} [CommMonoid M] (x : MulSubmonoidInversePoint M) : M := (x.1.fromCommLeftInv x.2).val
/-- Additive unit of the center. -/
noncomputable abbrev AddUnitOfCenter (M : Type) [AddMonoid M] : Type :=
  AddUnits (AddSubmonoid.center M)
/-- Central element of the additive unit group. -/
noncomputable abbrev AddCentralInUnits (M : Type) [AddMonoid M] : Type :=
  ↥(AddSubmonoid.center (AddUnits M))
noncomputable abbrev AddCenterUnitImage {M : Type} [AddMonoid M] (x : AddUnitOfCenter M) : AddCentralInUnits M := (addUnitsCenterToCenterAddUnits M) x
noncomputable abbrev AddCenterUnitNeutral {M : Type} [AddMonoid M] (x : AddUnitOfCenter M) : Prop := x = 0
noncomputable abbrev AddUnitCenterNeutral {M : Type} [AddMonoid M] (x : AddCentralInUnits M) : Prop := x = 0
/-- Additive inverse datum for a submonoid. -/
noncomputable abbrev AddSubmonoidInversePoint (M : Type) [AddCommMonoid M] : Type :=
  Σ S : AddSubmonoid M, ↥(S.leftNeg)
noncomputable abbrev AddSubmonoidSource {M : Type} [AddCommMonoid M] (x : AddSubmonoidInversePoint M) : M := x.2.val
noncomputable abbrev AddSubmonoidInverse {M : Type} [AddCommMonoid M] (x : AddSubmonoidInversePoint M) : M := (x.1.fromCommLeftNeg x.2).val
/-- Marked action. -/
noncomputable abbrev MulOrbitMarkings (G : Type) [Group G] : Type 1 :=
  Σ X : Type, Σ s : MulAction G X, letI := s; {φ : Quotient (MulAction.orbitRel G X) → X // Function.LeftInverse Quotient.mk'' φ}
/-- Marked action point. -/
noncomputable abbrev MulChosenOrbitPoint (G : Type) [Group G] : Type 1 :=
  Σ d : MulOrbitMarkings G, d.1
noncomputable abbrev MulChosenOrbitPointBaseOf {G : Type} [Group G] (d : MulOrbitMarkings G) (x : MulChosenOrbitPoint G) : Prop := x.1 = d
/-- Marked orbit coordinate. -/
noncomputable abbrev MulChosenOrbitCoordinate (G : Type) [Group G] : Type 1 :=
  Σ d : MulOrbitMarkings G, letI := d.2.1; Σ ω : Quotient (MulAction.orbitRel G d.1), G ⧸ MulAction.stabilizer G (d.2.2.val ω)
noncomputable abbrev MulChosenOrbitCoordinateBaseOf {G : Type} [Group G] (d : MulOrbitMarkings G) (x : MulChosenOrbitCoordinate G) : Prop := x.1 = d
noncomputable abbrev MulMarkedOrbitCoordinate {G : Type} [Group G] (x : MulChosenOrbitPoint G) : MulChosenOrbitCoordinate G := let d := x.1; letI := d.2.1; ⟨d,(MulAction.selfEquivSigmaOrbitsQuotientStabilizer' G d.1 d.2.2.property) x.2⟩
noncomputable abbrev MulMarkedOrbitPoint {G : Type} [Group G] (x : MulChosenOrbitCoordinate G) : MulChosenOrbitPoint G := let d := x.1; letI := d.2.1; ⟨d,(MulAction.selfEquivSigmaOrbitsQuotientStabilizer' G d.1 d.2.2.property).symm x.2⟩
noncomputable abbrev MulPointRepresentative {G : Type} [Group G] (x : MulChosenOrbitPoint G) : Prop := let d := x.1; letI := d.2.1; x.2 = d.2.2.val (Quotient.mk'' x.2)
/-- Marked additive action. -/
noncomputable abbrev AddOrbitMarkings (G : Type) [AddGroup G] : Type 1 :=
  Σ X : Type, Σ s : AddAction G X, letI := s; {φ : Quotient (AddAction.orbitRel G X) → X // Function.LeftInverse Quotient.mk'' φ}
/-- Marked additive action point. -/
noncomputable abbrev AddChosenOrbitPoint (G : Type) [AddGroup G] : Type 1 :=
  Σ d : AddOrbitMarkings G, d.1
noncomputable abbrev AddChosenOrbitPointBaseOf {G : Type} [AddGroup G] (d : AddOrbitMarkings G) (x : AddChosenOrbitPoint G) : Prop := x.1 = d
/-- Marked additive orbit coordinate. -/
noncomputable abbrev AddChosenOrbitCoordinate (G : Type) [AddGroup G] : Type 1 :=
  Σ d : AddOrbitMarkings G, letI := d.2.1; Σ ω : Quotient (AddAction.orbitRel G d.1), G ⧸ AddAction.stabilizer G (d.2.2.val ω)
noncomputable abbrev AddChosenOrbitCoordinateBaseOf {G : Type} [AddGroup G] (d : AddOrbitMarkings G) (x : AddChosenOrbitCoordinate G) : Prop := x.1 = d
noncomputable abbrev AddMarkedOrbitCoordinate {G : Type} [AddGroup G] (x : AddChosenOrbitPoint G) : AddChosenOrbitCoordinate G := let d := x.1; letI := d.2.1; ⟨d,(AddAction.selfEquivSigmaOrbitsQuotientStabilizer' G d.1 d.2.2.property) x.2⟩
noncomputable abbrev AddMarkedOrbitPoint {G : Type} [AddGroup G] (x : AddChosenOrbitCoordinate G) : AddChosenOrbitPoint G := let d := x.1; letI := d.2.1; ⟨d,(AddAction.selfEquivSigmaOrbitsQuotientStabilizer' G d.1 d.2.2.property).symm x.2⟩
noncomputable abbrev AddPointRepresentative {G : Type} [AddGroup G] (x : AddChosenOrbitPoint G) : Prop := let d := x.1; letI := d.2.1; x.2 = d.2.2.val (Quotient.mk'' x.2)
/-- Stage of the upper central series. -/
noncomputable abbrev MulCentralSeriesStage (G : Type) [Group G] : Type :=
  Σ i : ℕ, {H : Subgroup G // H = Subgroup.upperCentralSeries G i}
noncomputable abbrev MulCentralSeriesTerm {G : Type} [Group G] (d : MulCentralSeriesStage G) : Set G := (Subgroup.upperCentralSeriesAux G d.1).1
noncomputable abbrev MulCentralSeriesSuccessor {G : Type} [Group G] (d : MulCentralSeriesStage G) : MulCentralSeriesStage G := ⟨d.1+1,Subgroup.upperCentralSeries G (d.1+1),rfl⟩
noncomputable abbrev MulCentralSeriesTerminal {G : Type} [Group G] (x : MulCentralSeriesStage G) : Prop := x.2.val = ⊤
/-- Stage of the additive upper central series. -/
noncomputable abbrev AddCentralSeriesStage (G : Type) [AddGroup G] : Type :=
  Σ i : ℕ, {H : AddSubgroup G // H = AddSubgroup.upperCentralSeries G i}
noncomputable abbrev AddCentralSeriesTerm {G : Type} [AddGroup G] (d : AddCentralSeriesStage G) : Set G := (AddSubgroup.upperCentralSeriesAux G d.1).1
noncomputable abbrev AddCentralSeriesSuccessor {G : Type} [AddGroup G] (d : AddCentralSeriesStage G) : AddCentralSeriesStage G := ⟨d.1+1,AddSubgroup.upperCentralSeries G (d.1+1),rfl⟩
noncomputable abbrev AddCentralSeriesTerminal {G : Type} [AddGroup G] (x : AddCentralSeriesStage G) : Prop := x.2.val = ⊤
/-- Input for transfer to the center. -/
noncomputable abbrev CenterTransferInput (G : Type) [Group G] : Type :=
  {_x : G // (Subgroup.center G).FiniteIndex}
noncomputable abbrev TransferToGroupCenter {G : Type} [Group G] (x : CenterTransferInput G) : G := letI := x.property; (MonoidHom.transferCenterPow G x.val).val
/-- Permutation of a finite ordinal. -/
noncomputable abbrev IndexedPermutation : Type :=
  Σ n : ℕ, Equiv.Perm (Fin n)
/-- Doubly marked permutation. -/
noncomputable abbrev PermutationIndexPair : Type :=
  Σ n : ℕ, Equiv.Perm (Fin n) × (Σ _ : Fin n, Fin n)
noncomputable abbrev MarkedPairAction (x : PermutationIndexPair) : PermutationIndexPair := ⟨x.1,x.2.1,Equiv.Perm.signBijAux x.2.1 x.2.2⟩
noncomputable abbrev MarkedPairDescending (x : PermutationIndexPair) : Prop := x.2.2 ∈ Equiv.Perm.finPairsLT x.1
noncomputable abbrev PermutationPositiveSign (x : IndexedPermutation) : Prop := x.2 ∈ Equiv.Perm.ofSign 1
/-- Alternating permutation of a finite ordinal. -/
noncomputable abbrev FiniteAlternatingElement : Type :=
  Σ n : ℕ, alternatingGroup (Fin n)
noncomputable abbrev AlternatingUnderlyingPerm (x : FiniteAlternatingElement) : IndexedPermutation := ⟨x.1,x.2.val⟩
noncomputable abbrev AlternatingDoubleTransposition (x : FiniteAlternatingElement) : Prop := x.2.val.cycleType = {2,2}
noncomputable abbrev AlternatingKleinMember (x : FiniteAlternatingElement) : Prop := x.2 ∈ alternatingGroup.kleinFour (Fin x.1)
/-- Permutation extension datum. -/
noncomputable abbrev EmbeddedPermutationChoice : Type 1 :=
  Σ X : Type, Σ Y : Type, (X ↪ Y) × Equiv.Perm X
/-- Permutation on a specified set. -/
noncomputable abbrev EmbeddedPermutationValue : Type 1 :=
  Σ Y : Type, Equiv.Perm Y
noncomputable abbrev ViaEmbeddingValue (x : EmbeddedPermutationChoice) : EmbeddedPermutationValue := ⟨x.2.1,Equiv.Perm.viaEmbeddingHom x.2.2.1 x.2.2.2⟩
noncomputable abbrev SourcePermTrivial (x : EmbeddedPermutationChoice) : Prop := x.2.2.2 = 1
noncomputable abbrev TargetPermTrivial (x : EmbeddedPermutationValue) : Prop := x.2 = 1
/-- Ore product datum. -/
noncomputable abbrev MulOreProductInput (R : Type) [Monoid R] : Type :=
  Σ S : Submonoid R, OreLocalization.OreSet S × (R × R × S × S)
/-- Ore product computation. -/
noncomputable abbrev MulOreProductComputation (R : Type) [Monoid R] : Type :=
  Σ d : MulOreProductInput R, R × d.1
noncomputable abbrev MulOreProductCalculation {R : Type} [Monoid R] (d : MulOreProductInput R) : MulOreProductComputation R := letI := d.2.1; let z := d.2.2; let w := OreLocalization.oreDivMulChar' z.1 z.2.1 z.2.2.1 z.2.2.2; ⟨d,w.1,w.2.1⟩
noncomputable abbrev MulOreProductBaseOf {R : Type} [Monoid R] (d : MulOreProductInput R) (x : MulOreProductComputation R) : Prop := x.1 = d
noncomputable abbrev MulOreProductCorrect {R : Type} [Monoid R] (x : MulOreProductComputation R) : Prop := let d := x.1; letI := d.2.1; let z := d.2.2; OreLocalization.oreDiv z.1 z.2.2.1 * OreLocalization.oreDiv z.2.1 z.2.2.2 = OreLocalization.oreDiv (x.2.1 * z.2.1) (x.2.2 * z.2.2.1)
noncomputable abbrev MulOreProductCrossing {R : Type} [Monoid R] (d : MulOreProductInput R) : MulOreProductComputation R := letI := d.2.1; let z := d.2.2; let w := OreLocalization.oreCondition z.1 z.2.2.2; ⟨d,w.1,w.2.1⟩
/-- Ore action datum. -/
noncomputable abbrev MulOreActionInput (R : Type) [Monoid R] : Type 1 :=
  Σ S : Submonoid R, OreLocalization.OreSet S × (Σ X : Type, MulAction R X × R × X × S × S)
/-- Ore action computation. -/
noncomputable abbrev MulOreActionComputation (R : Type) [Monoid R] : Type 1 :=
  Σ d : MulOreActionInput R, R × d.1
noncomputable abbrev MulOreActionCalculation {R : Type} [Monoid R] (d : MulOreActionInput R) : MulOreActionComputation R := letI := d.2.1; letI := d.2.2.2.1; let z := d.2.2.2.2; let w := OreLocalization.oreDivSMulChar' z.1 z.2.1 z.2.2.1 z.2.2.2; ⟨d,w.1,w.2.1⟩
noncomputable abbrev MulOreActionBaseOf {R : Type} [Monoid R] (d : MulOreActionInput R) (x : MulOreActionComputation R) : Prop := x.1 = d
noncomputable abbrev MulOreActionCorrect {R : Type} [Monoid R] (x : MulOreActionComputation R) : Prop := let d := x.1; letI := d.2.1; letI := d.2.2.2.1; let z := d.2.2.2.2; OreLocalization.oreDiv z.1 z.2.2.1 • OreLocalization.oreDiv z.2.1 z.2.2.2 = OreLocalization.oreDiv (x.2.1 • z.2.1) (x.2.2 * z.2.2.1)
/-- Ore sum datum. -/
noncomputable abbrev AddOreProductInput (R : Type) [AddMonoid R] : Type :=
  Σ S : AddSubmonoid R, AddOreLocalization.AddOreSet S × (R × R × S × S)
/-- Ore sum computation. -/
noncomputable abbrev AddOreProductComputation (R : Type) [AddMonoid R] : Type :=
  Σ d : AddOreProductInput R, R × d.1
noncomputable abbrev AddOreProductCalculation {R : Type} [AddMonoid R] (d : AddOreProductInput R) : AddOreProductComputation R := letI := d.2.1; let z := d.2.2; let w := AddOreLocalization.oreSubAddChar' z.1 z.2.1 z.2.2.1 z.2.2.2; ⟨d,w.1,w.2.1⟩
noncomputable abbrev AddOreProductBaseOf {R : Type} [AddMonoid R] (d : AddOreProductInput R) (x : AddOreProductComputation R) : Prop := x.1 = d
noncomputable abbrev AddOreProductCorrect {R : Type} [AddMonoid R] (x : AddOreProductComputation R) : Prop := let d := x.1; letI := d.2.1; let z := d.2.2; AddOreLocalization.oreSub z.1 z.2.2.1 + AddOreLocalization.oreSub z.2.1 z.2.2.2 = AddOreLocalization.oreSub (x.2.1 + z.2.1) (x.2.2 + z.2.2.1)
noncomputable abbrev AddOreProductCrossing {R : Type} [AddMonoid R] (d : AddOreProductInput R) : AddOreProductComputation R := letI := d.2.1; let z := d.2.2; let w := AddOreLocalization.addOreCondition z.1 z.2.2.2; ⟨d,w.1,w.2.1⟩
/-- Additive ore action datum. -/
noncomputable abbrev AddOreActionInput (R : Type) [AddMonoid R] : Type 1 :=
  Σ S : AddSubmonoid R, AddOreLocalization.AddOreSet S × (Σ X : Type, AddAction R X × R × X × S × S)
/-- Additive ore action computation. -/
noncomputable abbrev AddOreActionComputation (R : Type) [AddMonoid R] : Type 1 :=
  Σ d : AddOreActionInput R, R × d.1
noncomputable abbrev AddOreActionCalculation {R : Type} [AddMonoid R] (d : AddOreActionInput R) : AddOreActionComputation R := letI := d.2.1; letI := d.2.2.2.1; let z := d.2.2.2.2; let w := AddOreLocalization.oreSubVAddChar' z.1 z.2.1 z.2.2.1 z.2.2.2; ⟨d,w.1,w.2.1⟩
noncomputable abbrev AddOreActionBaseOf {R : Type} [AddMonoid R] (d : AddOreActionInput R) (x : AddOreActionComputation R) : Prop := x.1 = d
noncomputable abbrev AddOreActionCorrect {R : Type} [AddMonoid R] (x : AddOreActionComputation R) : Prop := let d := x.1; letI := d.2.1; letI := d.2.2.2.1; let z := d.2.2.2.2; AddOreLocalization.oreSub z.1 z.2.2.1 +ᵥ AddOreLocalization.oreSub z.2.1 z.2.2.2 = AddOreLocalization.oreSub (x.2.1 +ᵥ z.2.1) (x.2.2 + z.2.2.1)
/-- Test tuple for a product of subgroups. -/
noncomputable abbrev MultiplicativeSubgroupTuple : Type 1 :=
  Σ ι : Type, Σ G : ι → GrpCat.{0}, Set ι × (∀ i, Subgroup (G i)) × (∀ i, G i)
noncomputable abbrev MultiplicativeSubgroupDouble (x : MultiplicativeSubgroupTuple) : MultiplicativeSubgroupTuple := ⟨x.1,x.2.1,x.2.2.1,x.2.2.2.1,x.2.2.2.2 * x.2.2.2.2⟩
noncomputable abbrev MultiplicativeSubgroupAdmissible (x : MultiplicativeSubgroupTuple) : Prop := x.2.2.2.2 ∈ Subgroup.pi x.2.2.1 x.2.2.2.1
/-- Test tuple for a product of additive subgroups. -/
noncomputable abbrev AdditiveSubgroupTuple : Type 1 :=
  Σ ι : Type, Σ G : ι → AddGrpCat.{0}, Set ι × (∀ i, AddSubgroup (G i)) × (∀ i, G i)
noncomputable abbrev AdditiveSubgroupDouble (x : AdditiveSubgroupTuple) : AdditiveSubgroupTuple := ⟨x.1,x.2.1,x.2.2.1,x.2.2.2.1,x.2.2.2.2 + x.2.2.2.2⟩
noncomputable abbrev AdditiveSubgroupAdmissible (x : AdditiveSubgroupTuple) : Prop := x.2.2.2.2 ∈ AddSubgroup.pi x.2.2.1 x.2.2.2.1
/-- Test tuple for a product of submonoids. -/
noncomputable abbrev MultiplicativeSubmonoidTuple : Type 1 :=
  Σ ι : Type, Σ G : ι → MonCat.{0}, Set ι × (∀ i, Submonoid (G i)) × (∀ i, G i)
noncomputable abbrev MultiplicativeSubmonoidDouble (x : MultiplicativeSubmonoidTuple) : MultiplicativeSubmonoidTuple := ⟨x.1,x.2.1,x.2.2.1,x.2.2.2.1,x.2.2.2.2 * x.2.2.2.2⟩
noncomputable abbrev MultiplicativeSubmonoidAdmissible (x : MultiplicativeSubmonoidTuple) : Prop := x.2.2.2.2 ∈ Submonoid.pi x.2.2.1 x.2.2.2.1
/-- Test tuple for a product of additive submonoids. -/
noncomputable abbrev AdditiveSubmonoidTuple : Type 1 :=
  Σ ι : Type, Σ G : ι → AddMonCat.{0}, Set ι × (∀ i, AddSubmonoid (G i)) × (∀ i, G i)
noncomputable abbrev AdditiveSubmonoidDouble (x : AdditiveSubmonoidTuple) : AdditiveSubmonoidTuple := ⟨x.1,x.2.1,x.2.2.1,x.2.2.2.1,x.2.2.2.2 + x.2.2.2.2⟩
noncomputable abbrev AdditiveSubmonoidAdmissible (x : AdditiveSubmonoidTuple) : Prop := x.2.2.2.2 ∈ AddSubmonoid.pi x.2.2.1 x.2.2.2.1
/-- Valuation pair. -/
noncomputable abbrev ComparisonValuations (R A : Type) [CommRing R] [Ring A] [Algebra R A] : Type 1 :=
  Σ Γ : Type, Σ Δ : Type, Σ g : LinearOrderedCommMonoidWithZero Γ, Σ d : LinearOrderedCommGroupWithZero Δ, letI := g; letI := d; Valuation R Γ × Valuation A Δ
noncomputable abbrev ComparisonValuationCompatible {A R : Type} [CommRing R] [Ring A] [Algebra R A] (x : ComparisonValuations R A) : Prop := letI := x.2.2.1; letI := x.2.2.2.1; let v := x.2.2.2.2.1; let w := x.2.2.2.2.2; letI := ValuativeRel.ofValuation (w.comap (algebraMap R A)); Valuation.Compatible v
noncomputable abbrev ComparisonValuationExtension {A R : Type} [CommRing R] [Ring A] [Algebra R A] (x : ComparisonValuations R A) : Prop := letI := x.2.2.1; letI := x.2.2.2.1; let v := x.2.2.2.2.1; let w := x.2.2.2.2.2; Valuation.HasExtension v w
noncomputable abbrev ComparisonValuationTrivial {A R : Type} [CommRing R] [Ring A] [Algebra R A] (x : ComparisonValuations R A) : Prop := letI := x.2.2.2.1; let w := x.2.2.2.2.2; Valuation.IsTrivialOn R w
noncomputable abbrev ComparisonScalarBall {A R : Type} [CommRing R] [Ring A] [Algebra R A] (x : ComparisonValuations R A) : Set R := letI := x.2.2.2.1; let w := x.2.2.2.2.2; {a | w (algebraMap R A a) ≤ 1}
/-- Choice of finite free lie algebra. -/
noncomputable abbrev FiniteLieCarrier (R : Type) [CommRing R] : Type 1 :=
  Σ L : Type, Σ r : LieRing L, letI := r; {a : LieAlgebra R L // letI := a; Module.Free R L ∧ Module.Finite R L}
/-- Bilinear form on a finite free lie algebra. -/
noncomputable abbrev FiniteLiePairing (R : Type) [CommRing R] : Type 1 :=
  Σ d : FiniteLieCarrier R, letI := d.2.1; letI := d.2.2.val; LinearMap.BilinForm R d.1
noncomputable abbrev FiniteLieKilling {R : Type} [CommRing R] (d : FiniteLieCarrier R) : FiniteLiePairing R := letI := d.2.1; letI := d.2.2.val; ⟨d,killingForm R d.1⟩
noncomputable abbrev FiniteLiePairingBaseOf {R : Type} [CommRing R] (d : FiniteLieCarrier R) (x : FiniteLiePairing R) : Prop := x.1 = d
noncomputable abbrev FiniteLieInvariant {R : Type} [CommRing R] (x : FiniteLiePairing R) : Prop := let d := x.1; letI := d.2.1; letI := d.2.2.val; x.2.lieInvariant d.1
noncomputable abbrev FiniteLieSymmetric {R : Type} [CommRing R] (x : FiniteLiePairing R) : Prop := let d := x.1; letI := d.2.1; letI := d.2.2.val; LinearMap.IsSymm x.2
/-- Finite free lie representation. -/
noncomputable abbrev FiniteLieRepresentation (R L : Type) [CommRing R] [LieRing L] [LieAlgebra R L] : Type 1 :=
  Σ M : ModuleCat.{0} R, {a : LieRingModule L M // letI := a; LieModule R L M ∧ Module.Free R M ∧ Module.Finite R M}
/-- Scalar pairing on a lie algebra. -/
noncomputable abbrev LieScalarPairing (R L : Type) [CommRing R] [LieRing L] [LieAlgebra R L] : Type :=
  LinearMap.BilinForm R L
noncomputable abbrev FiniteLieTracePairing {L R : Type} [CommRing R] [LieRing L] [LieAlgebra R L] (d : FiniteLieRepresentation R L) : LieScalarPairing R L := letI := d.2.val; letI := d.2.property.1; LieModule.traceForm R L d.1
noncomputable abbrev ScalarLieInvariant {L R : Type} [CommRing R] [LieRing L] [LieAlgebra R L] (x : LieScalarPairing R L) : Prop := x.lieInvariant L
noncomputable abbrev ScalarLieSymmetric {L R : Type} [CommRing R] [LieRing L] [LieAlgebra R L] (x : LieScalarPairing R L) : Prop := LinearMap.IsSymm x
/-- Submodule localization datum. -/
noncomputable abbrev SubmoduleFractionSystem (R : Type) [CommRing R] : Type 1 :=
  Σ M : ModuleCat.{0} R, Submonoid R × Submodule R M
/-- Base ring submodule. -/
noncomputable abbrev BaseLocalizedSubmodule (R : Type) [CommRing R] : Type 1 :=
  Σ d : SubmoduleFractionSystem R, Submodule R (LocalizedModule d.2.1 d.1)
/-- Localized ring submodule. -/
noncomputable abbrev ScalarLocalizedSubmodule (R : Type) [CommRing R] : Type 1 :=
  Σ d : SubmoduleFractionSystem R, Submodule (Localization d.2.1) (LocalizedModule d.2.1 d.1)
noncomputable abbrev SubmoduleFractionBase {R : Type} [CommRing R] (d : SubmoduleFractionSystem R) : BaseLocalizedSubmodule R := ⟨d,Submodule.localized₀ d.2.1 (LocalizedModule.mkLinearMap d.2.1 d.1) d.2.2⟩
noncomputable abbrev SubmoduleFractionExtended {R : Type} [CommRing R] (d : SubmoduleFractionSystem R) : ScalarLocalizedSubmodule R := ⟨d,Submodule.localized' (Localization d.2.1) d.2.1 (LocalizedModule.mkLinearMap d.2.1 d.1) d.2.2⟩
noncomputable abbrev SubmoduleFractionRestriction {R : Type} [CommRing R] (x : ScalarLocalizedSubmodule R) : BaseLocalizedSubmodule R := ⟨x.1,x.2.restrictScalars R⟩
noncomputable abbrev BaseLocalizedSubmoduleBaseOf {R : Type} [CommRing R] (d : SubmoduleFractionSystem R) (x : BaseLocalizedSubmodule R) : Prop := x.1 = d
noncomputable abbrev ScalarLocalizedSubmoduleBaseOf {R : Type} [CommRing R] (d : SubmoduleFractionSystem R) (x : ScalarLocalizedSubmodule R) : Prop := x.1 = d
noncomputable abbrev SubmoduleFractionOriginalTrivial {R : Type} [CommRing R] (x : BaseLocalizedSubmodule R) : Prop := x.2 = ⊥
noncomputable abbrev SubmoduleFractionExtendedTrivial {R : Type} [CommRing R] (x : ScalarLocalizedSubmodule R) : Prop := x.2 = ⊥
/-- Scalar marked linear map. -/
noncomputable abbrev MarkedModuleHom (R : Type) [CommRing R] : Type 1 :=
  Σ M : ModuleCat.{0} R, Σ N : ModuleCat.{0} R, (M →ₗ[R] N) × R
noncomputable abbrev MarkedHomIsLocalization {R : Type} [CommRing R] (x : MarkedModuleHom R) : Prop := IsLocalizedModule.Away x.2.2.2 x.2.2.1
noncomputable abbrev MarkedHomLocalizedPowers {R : Type} [CommRing R] (x : MarkedModuleHom R) : Prop := ∀ y : x.2.1, ∃ d : x.1 × ↥(Submonoid.powers x.2.2.2), d.2 • y = x.2.2.1 d.1
/-- Inertia datum. -/
noncomputable abbrev IdealActionInput (G R : Type) [Group G] [Ring R] : Type :=
  MulAction G R × Ideal R
noncomputable abbrev IdealInertiaElements {R G : Type} [Group G] [Ring R] (d : IdealActionInput G R) : Set G := letI := d.1; (d.2.inertia G : Set G)
noncomputable abbrev IdealActionTrivial {R G : Type} [Group G] [Ring R] (x : IdealActionInput G R) : Prop := letI := x.1; ∀ (g : G) (r : R), g • r - r ∈ x.2
/-- Coalgebra submodule. -/
noncomputable abbrev CoalgebraSubspace (R : Type) [CommRing R] : Type 1 :=
  Σ C : ModuleCat.{0} R, Coalgebra R C × Submodule R C
noncomputable abbrev SubspaceCoideal {R : Type} [CommRing R] (x : CoalgebraSubspace R) : Prop := letI := x.2.1; x.2.2.IsCoideal
/-- Coalgebra submodule vector. -/
noncomputable abbrev CoalgebraSubspacePoint (R : Type) [CommRing R] : Type 1 :=
  Σ d : CoalgebraSubspace R, ↥d.2.2
noncomputable abbrev CoalgebraSubspaceVectorOf {R : Type} [CommRing R] (d : CoalgebraSubspace R) (x : CoalgebraSubspacePoint R) : Prop := x.1 = d
noncomputable abbrev SubspaceCounit {R : Type} [CommRing R] (x : CoalgebraSubspacePoint R) : R := letI := x.1.2.1; Coalgebra.counit (R := R) x.2.val
/-- Vector in the projection kernel. -/
noncomputable abbrev LieProjectionKernelVector (R L : Type) [CommRing R] [LieRing L] [LieAlgebra R L] : Type 1 :=
  Σ e : LieExtensionData R L, letI := e.lieK; letI := e.algK; ↥(e.seq.proj.ker)
noncomputable abbrev LieProjectionKernelVectorBaseOf {L R : Type} [CommRing R] [LieRing L] [LieAlgebra R L] (d : LieExtensionData R L) (x : LieProjectionKernelVector R L) : Prop := x.1 = d
noncomputable abbrev LieProjectionKernelVectorZero {L R : Type} [CommRing R] [LieRing L] [LieAlgebra R L] (x : LieProjectionKernelVector R L) : Prop := let e := x.1; letI := e.lieK; letI := e.algK; x.2 = 0
/-- Vector in the inclusion range. -/
noncomputable abbrev LieInclusionRangeVector (R L : Type) [CommRing R] [LieRing L] [LieAlgebra R L] : Type 1 :=
  Σ e : LieExtensionData R L, letI := e.lieK; letI := e.algK; ↥(e.seq.incl.range)
noncomputable abbrev LieInclusionRangeVectorBaseOf {L R : Type} [CommRing R] [LieRing L] [LieAlgebra R L] (d : LieExtensionData R L) (x : LieInclusionRangeVector R L) : Prop := x.1 = d
noncomputable abbrev LieInclusionRangeVectorZero {L R : Type} [CommRing R] [LieRing L] [LieAlgebra R L] (x : LieInclusionRangeVector R L) : Prop := let e := x.1; letI := e.lieK; letI := e.algK; x.2 = 0
noncomputable abbrev LieKernelToRange {L R : Type} [CommRing R] [LieRing L] [LieAlgebra R L] (x : LieProjectionKernelVector R L) : LieInclusionRangeVector R L := let e := x.1; letI := e.lieK; letI := e.algK; letI : LieAlgebra.IsExtension e.seq.incl e.seq.proj := e.seq.IsExtension; ⟨e,(LieAlgebra.IsExtension.kerEquivRange e.seq.incl e.seq.proj) x.2⟩
noncomputable abbrev LieRangeToKernel {L R : Type} [CommRing R] [LieRing L] [LieAlgebra R L] (x : LieInclusionRangeVector R L) : LieProjectionKernelVector R L := let e := x.1; letI := e.lieK; letI := e.algK; letI : LieAlgebra.IsExtension e.seq.incl e.seq.proj := e.seq.IsExtension; ⟨e,(LieAlgebra.IsExtension.kerEquivRange e.seq.incl e.seq.proj).symm x.2⟩
noncomputable abbrev LieExtensionExact {L R : Type} [CommRing R] [LieRing L] [LieAlgebra R L] (x : LieExtensionData R L) : Prop := let e := x; letI := e.lieK; letI := e.algK; LieAlgebra.IsExtension e.seq.incl e.seq.proj
/-- Indexed lie ideal. -/
noncomputable abbrev IndexedLieIdeal (R L : Type) [CommRing R] [LieRing L] [LieAlgebra R L] : Type :=
  LieIdeal R L × ℕ
noncomputable abbrev IndexedDerivedTerm {L R : Type} [CommRing R] [LieRing L] [LieAlgebra R L] (d : IndexedLieIdeal R L) : Set L := (LieAlgebra.derivedSeriesOfIdeal R L d.2 d.1 : Set L)
noncomputable abbrev IndexedLieLowerTerm {L R : Type} [CommRing R] [LieRing L] [LieAlgebra R L] (d : IndexedLieIdeal R L) : Set L := (d.1.lcs L d.2 : Set L)
noncomputable abbrev IndexedLieNext {L R : Type} [CommRing R] [LieRing L] [LieAlgebra R L] (d : IndexedLieIdeal R L) : IndexedLieIdeal R L := (d.1,d.2+1)
noncomputable abbrev IndexedLieInitial {L R : Type} [CommRing R] [LieRing L] [LieAlgebra R L] (x : IndexedLieIdeal R L) : Prop := x.2 = 0
/-- Nonzero solvable lie ideal. -/
noncomputable abbrev SolvableLieChoice (R L : Type) [CommRing R] [LieRing L] [LieAlgebra R L] : Type :=
  {I : LieIdeal R L // I ≠ ⊥ ∧ LieAlgebra.IsSolvable I}
noncomputable abbrev SolvableLieLast {L R : Type} [CommRing R] [LieRing L] [LieAlgebra R L] (x : SolvableLieChoice R L) : ChoiceOfLieSubalgebra R L := (LieAlgebra.derivedAbelianOfIdeal x.val).toLieSubalgebra
noncomputable abbrev LieSubalgebraAdjoint {L R : Type} [CommRing R] [LieRing L] [LieAlgebra R L] (x : ChoiceOfLieSubalgebra R L) : Set L := (x.toLieSubmodule : Set L)
noncomputable abbrev LieSubalgebraAbelian {L R : Type} [CommRing R] [LieRing L] [LieAlgebra R L] (x : ChoiceOfLieSubalgebra R L) : Prop := IsLieAbelian x
/-- Subfield action datum. -/
noncomputable abbrev ActionSubfieldPair (M K : Type) [Monoid M] [Field K] : Type :=
  MulSemiringAction M K × Subfield K
noncomputable abbrev ActionSubfieldInvariant {K M : Type} [Monoid M] [Field K] (x : ActionSubfieldPair M K) : Prop := letI := x.1; IsInvariantSubfield M x.2
noncomputable abbrev ActionSubfieldCore {K M : Type} [Monoid M] [Field K] (d : ActionSubfieldPair M K) : Set K := letI := d.1; {x | ∀ m : M, m • x ∈ d.2}
noncomputable abbrev ActionSubfieldSet {K M : Type} [Monoid M] [Field K] (d : ActionSubfieldPair M K) : Set K := d.2
noncomputable abbrev KrullBasicSubgroup {L K : Type} [Field K] [Field L] [Algebra K L] (x : ExtensionAutomorphismSubgroup K L) : Prop := x ∈ fixedByFinite K L
noncomputable abbrev KrullFullSubgroup {L K : Type} [Field K] [Field L] [Algebra K L] (x : ExtensionAutomorphismSubgroup K L) : Prop := x = ⊤
/-- Union stabilizer datum. -/
noncomputable abbrev MulStabilizerSetup (G : Type) [Group G] : Type 1 :=
  Σ X : Type, Σ s : MulAction G X, letI := s; Set X × Set X
/-- Element of the union stabilizer. -/
noncomputable abbrev MulUnionStabilizer (G : Type) [Group G] : Type 1 :=
  Σ d : MulStabilizerSetup G, letI := d.2.1; ↥(fixingSubgroup G (d.2.2.1 ∪ d.2.2.2))
noncomputable abbrev MulUnionStabilizerBaseOf {G : Type} [Group G] (d : MulStabilizerSetup G) (x : MulUnionStabilizer G) : Prop := x.1 = d
noncomputable abbrev MulUnionStabilizerNeutral {G : Type} [Group G] (x : MulUnionStabilizer G) : Prop := letI := x.1.2.1; x.2 = 1
/-- Element of the iterated stabilizer. -/
noncomputable abbrev MulIteratedStabilizer (G : Type) [Group G] : Type 1 :=
  Σ d : MulStabilizerSetup G, letI := d.2.1; ↥(fixingSubgroup (fixingSubgroup G d.2.2.1) (Subtype.val ⁻¹' d.2.2.2 : Set (SubMulAction.ofFixingSubgroup G d.2.2.1)))
noncomputable abbrev MulIteratedStabilizerBaseOf {G : Type} [Group G] (d : MulStabilizerSetup G) (x : MulIteratedStabilizer G) : Prop := x.1 = d
noncomputable abbrev MulIteratedStabilizerNeutral {G : Type} [Group G] (x : MulIteratedStabilizer G) : Prop := letI := x.1.2.1; x.2 = 1
noncomputable abbrev MulStabilizerSetupImage {G : Type} [Group G] (x : MulUnionStabilizer G) : MulIteratedStabilizer G := let d := x.1; letI := d.2.1; ⟨d,(SubMulAction.fixingSubgroup_union_to_fixingSubgroup_of_fixingSubgroup (M := G) (s := d.2.2.1) (t := d.2.2.2)) x.2⟩
/-- Point stabilizer datum. -/
noncomputable abbrev MulPointSetup (G : Type) [Group G] : Type 1 :=
  Σ X : Type, Σ s : MulAction G X, letI := s; Σ a : X, Set (SubMulAction.ofStabilizer G a)
/-- Element of the stabilizer of the augmented set. -/
noncomputable abbrev MulInsertedStabilizer (G : Type) [Group G] : Type 1 :=
  Σ d : MulPointSetup G, letI := d.2.1; ↥(fixingSubgroup G (insert d.2.2.1 (Subtype.val '' d.2.2.2)))
noncomputable abbrev MulInsertedStabilizerBaseOf {G : Type} [Group G] (d : MulPointSetup G) (x : MulInsertedStabilizer G) : Prop := x.1 = d
noncomputable abbrev MulInsertedStabilizerNeutral {G : Type} [Group G] (x : MulInsertedStabilizer G) : Prop := letI := x.1.2.1; x.2 = 1
/-- Element of the restricted stabilizer. -/
noncomputable abbrev MulRestrictedStabilizer (G : Type) [Group G] : Type 1 :=
  Σ d : MulPointSetup G, letI := d.2.1; ↥(fixingSubgroup (MulAction.stabilizer G d.2.2.1) d.2.2.2)
noncomputable abbrev MulRestrictedStabilizerBaseOf {G : Type} [Group G] (d : MulPointSetup G) (x : MulRestrictedStabilizer G) : Prop := x.1 = d
noncomputable abbrev MulRestrictedStabilizerNeutral {G : Type} [Group G] (x : MulRestrictedStabilizer G) : Prop := letI := x.1.2.1; x.2 = 1
noncomputable abbrev MulPointSetupImage {G : Type} [Group G] (x : MulInsertedStabilizer G) : MulRestrictedStabilizer G := let d := x.1; letI := d.2.1; ⟨d,(SubMulAction.fixingSubgroupInsertEquiv d.2.2.1 d.2.2.2) x.2⟩
noncomputable abbrev MulPointSetupInverse {G : Type} [Group G] (x : MulRestrictedStabilizer G) : MulInsertedStabilizer G := let d := x.1; letI := d.2.1; ⟨d,(SubMulAction.fixingSubgroupInsertEquiv d.2.2.1 d.2.2.2).symm x.2⟩
/-- Additive union stabilizer datum. -/
noncomputable abbrev AddStabilizerSetup (G : Type) [AddGroup G] : Type 1 :=
  Σ X : Type, Σ s : AddAction G X, letI := s; Set X × Set X
/-- Element of the additive union stabilizer. -/
noncomputable abbrev AddUnionStabilizer (G : Type) [AddGroup G] : Type 1 :=
  Σ d : AddStabilizerSetup G, letI := d.2.1; ↥(fixingAddSubgroup G (d.2.2.1 ∪ d.2.2.2))
noncomputable abbrev AddUnionStabilizerBaseOf {G : Type} [AddGroup G] (d : AddStabilizerSetup G) (x : AddUnionStabilizer G) : Prop := x.1 = d
noncomputable abbrev AddUnionStabilizerNeutral {G : Type} [AddGroup G] (x : AddUnionStabilizer G) : Prop := letI := x.1.2.1; x.2 = 0
/-- Element of the iterated additive stabilizer. -/
noncomputable abbrev AddIteratedStabilizer (G : Type) [AddGroup G] : Type 1 :=
  Σ d : AddStabilizerSetup G, letI := d.2.1; ↥(fixingAddSubgroup (fixingAddSubgroup G d.2.2.1) (Subtype.val ⁻¹' d.2.2.2 : Set (SubAddAction.ofFixingAddSubgroup G d.2.2.1)))
noncomputable abbrev AddIteratedStabilizerBaseOf {G : Type} [AddGroup G] (d : AddStabilizerSetup G) (x : AddIteratedStabilizer G) : Prop := x.1 = d
noncomputable abbrev AddIteratedStabilizerNeutral {G : Type} [AddGroup G] (x : AddIteratedStabilizer G) : Prop := letI := x.1.2.1; x.2 = 0
noncomputable abbrev AddStabilizerSetupImage {G : Type} [AddGroup G] (x : AddUnionStabilizer G) : AddIteratedStabilizer G := let d := x.1; letI := d.2.1; ⟨d,(SubAddAction.fixingAddSubgroup_union_to_fixingAddSubgroup_of_fixingAddSubgroup (M := G) (s := d.2.2.1) (t := d.2.2.2)) x.2⟩
/-- Choice of unital subalgebra. -/
noncomputable abbrev ChosenUnitalSubalgebra (R A : Type) [CommRing R] [Ring A] [Algebra R A] : Type :=
  Subalgebra R A
noncomputable abbrev UnitalGeneratedSubalgebra {A R : Type} [CommRing R] [Ring A] [Algebra R A] (s : Set A) : ChosenUnitalSubalgebra R A := Algebra.adjoin R s
noncomputable abbrev NonunitalGeneratedElements {A R : Type} [CommRing R] [Ring A] [Algebra R A] (s : Set A) : Set A := (NonUnitalAlgebra.adjoin R s : Set A)
noncomputable abbrev ChosenSubalgebraTop {A R : Type} [CommRing R] [Ring A] [Algebra R A] (x : ChosenUnitalSubalgebra R A) : Prop := x = ⊤
noncomputable abbrev UnitalStarClosure {A R : Type} [CommRing R] [StarRing R] [Ring A] [StarRing A] [Algebra R A] [JAStarAlgebra R A] (s : ChosenUnitalSubalgebra R A) : Set A := (s.starClosure : Set A)
noncomputable abbrev UnitalStarGenerated {A R : Type} [CommRing R] [StarRing R] [Ring A] [StarRing A] [Algebra R A] [JAStarAlgebra R A] (s : Set A) : Set A := (StarAlgebra.adjoin R s : Set A)
/-- Frobenius descent datum. -/
noncomputable abbrev BoundedFrobeniusData (K L : Type) [Field K] [Field L] [Algebra K L] : Type :=
  {d : ℕ × ℕ // ExpChar K d.1 ∧ ∃ h : IsPurelyInseparable.HasExponent K L, @IsPurelyInseparable.exponent K L _ _ _ h ≤ d.2}
noncomputable abbrev BoundedFrobeniusValue {L K : Type} [Field K] [Field L] [Algebra K L] (d : BoundedFrobeniusData K L) (x : L) : K := letI := d.property.1; letI := d.property.2.choose; IsPurelyInseparable.iterateFrobenius K L d.val.1 d.property.2.choose_spec x
noncomputable abbrev BoundedFrobeniusSemilinear {L K : Type} [Field K] [Field L] [Algebra K L] (d : BoundedFrobeniusData K L) (x : L) : K := letI := d.property.1; letI := d.property.2.choose; IsPurelyInseparable.iterateFrobeniusₛₗ K K L d.val.1 d.property.2.choose_spec x
noncomputable abbrev DescentIsMinimal {L K : Type} [Field K] [Field L] [Algebra K L] (x : BoundedFrobeniusData K L) : Prop := letI := x.property.2.choose; x.val.2 = IsPurelyInseparable.exponent K L
noncomputable abbrev DescentMinimalDatum {L K : Type} [Field K] [Field L] [Algebra K L] (d : BoundedFrobeniusData K L) : BoundedFrobeniusData K L := letI := d.property.1; letI := d.property.2.choose; ⟨(d.val.1, IsPurelyInseparable.exponent K L), d.property.1, d.property.2.choose, le_rfl⟩
/-- Perfect closure datum. -/
noncomputable abbrev ExponentialCharacteristicScalar (R A : Type) [CommRing R] [CommRing A] [Algebra R A] : Type :=
  {p : ℕ // ExpChar A p}
noncomputable abbrev RelativePerfectClosureSet {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (d : ExponentialCharacteristicScalar R A) : Set A := letI := d.property; (Subalgebra.perfectClosure R A d.val : Set A)
/-- Oriented subgroup element. -/
noncomputable abbrev HnnOrientedPoint (G : Type) [Group G] : Type :=
  Σ d : HnnDatum G, Σ u : ℤˣ, ↥(HNNExtension.toSubgroup d.A d.B u)
noncomputable abbrev HnnOrientedPointBaseOf {G : Type} [Group G] (d : HnnDatum G) (x : HnnOrientedPoint G) : Prop := x.1 = d
noncomputable abbrev HnnChangeSide {G : Type} [Group G] (x : HnnOrientedPoint G) : HnnOrientedPoint G := ⟨x.1,-x.2.1,(HNNExtension.toSubgroupEquiv x.1.iso x.2.1) x.2.2⟩
noncomputable abbrev HnnGroupValue {G : Type} [Group G] (x : HnnOrientedPoint G) : G := x.2.2.val
noncomputable abbrev HnnOrientationPositive {G : Type} [Group G] (x : HnnOrientedPoint G) : Prop := x.2.1 = 1
noncomputable abbrev HnnOrientationNegative {G : Type} [Group G] (x : HnnOrientedPoint G) : Prop := x.2.1 = -1
/-- Embedding of a normal intermediate field. -/
noncomputable abbrev NormalSubfieldEmbedding (K L : Type) [Field K] [Field L] [Algebra K L] : Type :=
  Σ E : {E : IntermediateField K L // Normal K E}, E.val →ₐ[K] L
/-- Automorphism of a normal intermediate field. -/
noncomputable abbrev NormalSubfieldAutomorphism (K L : Type) [Field K] [Field L] [Algebra K L] : Type :=
  Σ E : {E : IntermediateField K L // Normal K E}, E.val ≃ₐ[K] E.val
noncomputable abbrev NormalSubfieldAutomorphismOf {L K : Type} [Field K] [Field L] [Algebra K L] (x : NormalSubfieldEmbedding K L) : NormalSubfieldAutomorphism K L := letI := x.1.property; ⟨x.1,(Normal.algHomEquivAut K L x.1.val) x.2⟩
noncomputable abbrev NormalSubfieldEmbeddingOf {L K : Type} [Field K] [Field L] [Algebra K L] (x : NormalSubfieldAutomorphism K L) : NormalSubfieldEmbedding K L := letI := x.1.property; ⟨x.1,(Normal.algHomEquivAut K L x.1.val).symm x.2⟩
/-- Galois restriction datum. -/
noncomputable abbrev GaloisRestrictionSystem (K L : Type) [Field K] [Field L] [Algebra K L] : Type :=
  Σ E : IntermediateField K L, {_f : L ≃ₐ[K] L // IsGalois K L ∧ FiniteDimensional K L ∧ IsGalois K E}
noncomputable abbrev GaloisTowerRestriction {L K : Type} [Field K] [Field L] [Algebra K L] (x : GaloisRestrictionSystem K L) : NormalSubfieldAutomorphism K L := letI := x.2.property.1; letI := x.2.property.2.1; letI := x.2.property.2.2; ⟨⟨x.1,inferInstance⟩,(IsGaloisGroup.restrictHom (L ≃ₐ[K] L) (x.1 ≃ₐ[K] x.1) K x.1 L) x.2.val⟩
noncomputable abbrev GaloisRestrictionTrivial {L K : Type} [Field K] [Field L] [Algebra K L] (x : GaloisRestrictionSystem K L) : Prop := x.2.val = 1
noncomputable abbrev NormalAutomorphismTrivial {L K : Type} [Field K] [Field L] [Algebra K L] (x : NormalSubfieldAutomorphism K L) : Prop := x.2 = 1
/-- Splitting subextension datum. -/
noncomputable abbrev EmbeddingSplittingData (F L : Type) [Field F] [Field L] [Algebra F L] : Type 1 :=
  Σ K : Type, Σ f : Field K, letI := f; Σ a : Algebra F K, letI := a; {E : IntermediateField F L // Algebra.IsAlgebraic F K ∧ ∀ x : K, ((minpoly F x).map (algebraMap F E)).Splits}
/-- Ambient embedding. -/
noncomputable abbrev AmbientSplittingEmbedding (F L : Type) [Field F] [Field L] [Algebra F L] : Type 1 :=
  Σ d : EmbeddingSplittingData F L, letI := d.2.1; letI := d.2.2.1; d.1 →ₐ[F] L
noncomputable abbrev AmbientSplittingEmbeddingBaseOf {L F : Type} [Field F] [Field L] [Algebra F L] (d : EmbeddingSplittingData F L) (x : AmbientSplittingEmbedding F L) : Prop := x.1 = d
/-- Intermediate embedding. -/
noncomputable abbrev FactoredSplittingEmbedding (F L : Type) [Field F] [Field L] [Algebra F L] : Type 1 :=
  Σ d : EmbeddingSplittingData F L, letI := d.2.1; letI := d.2.2.1; d.1 →ₐ[F] d.2.2.2.val
noncomputable abbrev FactoredSplittingEmbeddingBaseOf {L F : Type} [Field F] [Field L] [Algebra F L] (d : EmbeddingSplittingData F L) (x : FactoredSplittingEmbedding F L) : Prop := x.1 = d
/-- Normal closure embedding. -/
noncomputable abbrev ClosureSplittingEmbedding (F L : Type) [Field F] [Field L] [Algebra F L] : Type 1 :=
  Σ d : EmbeddingSplittingData F L, letI := d.2.1; letI := d.2.2.1; d.1 →ₐ[F] (IntermediateField.normalClosure F d.1 L)
noncomputable abbrev ClosureSplittingEmbeddingBaseOf {L F : Type} [Field F] [Field L] [Algebra F L] (d : EmbeddingSplittingData F L) (x : ClosureSplittingEmbedding F L) : Prop := x.1 = d
noncomputable abbrev IntermediateEmbeddingFactor {L F : Type} [Field F] [Field L] [Algebra F L] (x : AmbientSplittingEmbedding F L) : FactoredSplittingEmbedding F L := let d := x.1; letI := d.2.1; letI := d.2.2.1; letI := d.2.2.2.property.1; ⟨d,(IntermediateField.algHomEquivAlgHomOfSplits (F := F) (K := d.1) L d.2.2.2.val d.2.2.2.property.2).symm x.2⟩
noncomputable abbrev SplittingAmbientComposite {L F : Type} [Field F] [Field L] [Algebra F L] (x : FactoredSplittingEmbedding F L) : AmbientSplittingEmbedding F L := let d := x.1; letI := d.2.1; letI := d.2.2.1; letI := d.2.2.2.property.1; ⟨d,(IntermediateField.algHomEquivAlgHomOfSplits (F := F) (K := d.1) L d.2.2.2.val d.2.2.2.property.2) x.2⟩
noncomputable abbrev NormalClosureFactor {L F : Type} [Field F] [Field L] [Algebra F L] (x : AmbientSplittingEmbedding F L) : ClosureSplittingEmbedding F L := let d := x.1; letI := d.2.1; letI := d.2.2.1; letI := d.2.2.2.property.1; ⟨d,(normalClosure.algHomEquiv F d.1 L).symm x.2⟩
noncomputable abbrev ClosureAmbientComposite {L F : Type} [Field F] [Field L] [Algebra F L] (x : ClosureSplittingEmbedding F L) : AmbientSplittingEmbedding F L := let d := x.1; letI := d.2.1; letI := d.2.2.1; letI := d.2.2.2.property.1; ⟨d,(normalClosure.algHomEquiv F d.1 L) x.2⟩
noncomputable abbrev SplittingEmbeddingSurjective {L F : Type} [Field F] [Field L] [Algebra F L] (x : AmbientSplittingEmbedding F L) : Prop := let d := x.1; letI := d.2.1; letI := d.2.2.1; Function.Surjective x.2
/-- Nested field datum. -/
noncomputable abbrev NestedScalarFields (K L : Type) [Field K] [Field L] [Algebra K L] : Type 1 :=
  Σ E : IntermediateField K L, Σ F : IntermediateField K E, Σ S : CommRingCat.{0}, Σ b : Algebra S F, letI := b; {a : Algebra S L // letI := a; IsScalarTower S F L}
/-- Element of the smaller field. -/
noncomputable abbrev NestedSourceElement (K L : Type) [Field K] [Field L] [Algebra K L] : Type 1 :=
  Σ d : NestedScalarFields K L, ↥d.2.1
noncomputable abbrev NestedSourceElementBaseOf {L K : Type} [Field K] [Field L] [Algebra K L] (d : NestedScalarFields K L) (x : NestedSourceElement K L) : Prop := x.1 = d
noncomputable abbrev NestedSourceElementZero {L K : Type} [Field K] [Field L] [Algebra K L] (x : NestedSourceElement K L) : Prop := x.2 = 0
/-- Element of the image field. -/
noncomputable abbrev NestedImageElement (K L : Type) [Field K] [Field L] [Algebra K L] : Type 1 :=
  Σ d : NestedScalarFields K L, ↥(d.2.1.extendRight L)
noncomputable abbrev NestedImageElementBaseOf {L K : Type} [Field K] [Field L] [Algebra K L] (d : NestedScalarFields K L) (x : NestedImageElement K L) : Prop := x.1 = d
noncomputable abbrev NestedImageElementZero {L K : Type} [Field K] [Field L] [Algebra K L] (x : NestedImageElement K L) : Prop := x.2 = 0
noncomputable abbrev NestedFieldForward {L K : Type} [Field K] [Field L] [Algebra K L] (x : NestedSourceElement K L) : NestedImageElement K L := let d := x.1; ⟨d,(d.2.1.extendRightEquiv L) x.2⟩
noncomputable abbrev NestedFieldInverse {L K : Type} [Field K] [Field L] [Algebra K L] (x : NestedImageElement K L) : NestedSourceElement K L := let d := x.1; letI := d.2.2.2.1; letI := d.2.2.2.2.val; letI := d.2.2.2.2.property; ⟨d,(d.2.1.extendRightEquiv' L d.2.2.1).symm x.2⟩
/-- Automorphism fixing a second intermediate field. -/
noncomputable abbrev TwoTowerAutomorphism (K L : Type) [Field K] [Field L] [Algebra K L] : Type :=
  Σ _F : {F : IntermediateField K L // Normal K F}, Σ E : IntermediateField K L, L ≃ₐ[E] L
/-- Restriction to a normal factor. -/
noncomputable abbrev TwoTowerRestriction (K L : Type) [Field K] [Field L] [Algebra K L] : Type :=
  Σ F : {F : IntermediateField K L // Normal K F}, Σ _E : IntermediateField K L, F.val ≃ₐ[K] F.val
noncomputable abbrev TwoTowerRestrict {L K : Type} [Field K] [Field L] [Algebra K L] (x : TwoTowerAutomorphism K L) : TwoTowerRestriction K L := letI := x.1.property; ⟨x.1,x.2.1,(IntermediateField.restrictRestrictAlgEquivMapHom K x.1.val x.2.1 L) x.2.2⟩
noncomputable abbrev TwoTowerTrivial {L K : Type} [Field K] [Field L] [Algebra K L] (x : TwoTowerAutomorphism K L) : Prop := x.2.2 = 1
noncomputable abbrev TwoTowerRestrictedTrivial {L K : Type} [Field K] [Field L] [Algebra K L] (x : TwoTowerRestriction K L) : Prop := x.2.2 = 1
/-- Pair of normal closures. -/
noncomputable abbrev NormalClosurePair (F L : Type) [Field F] [Field L] [Algebra F L] : Type 1 :=
  {_d : (Σ M : Type, Σ f : Field M, letI := f; {a : Algebra F M // letI := a; IsNormalClosure F L M}) × (Σ M : Type, Σ f : Field M, letI := f; {a : Algebra F M // letI := a; IsNormalClosure F L M}) // Algebra.IsAlgebraic F L}
/-- Element of the first normal closure. -/
noncomputable abbrev FirstNormalClosureVector (F L : Type) [Field F] [Field L] [Algebra F L] : Type 1 :=
  Σ d : NormalClosurePair F L, d.val.1.1
noncomputable abbrev FirstNormalClosureVectorBaseOf {L F : Type} [Field F] [Field L] [Algebra F L] (d : NormalClosurePair F L) (x : FirstNormalClosureVector F L) : Prop := x.1 = d
noncomputable abbrev FirstNormalClosureVectorZero {L F : Type} [Field F] [Field L] [Algebra F L] (x : FirstNormalClosureVector F L) : Prop := letI := x.1.val.1.2.1; x.2 = 0
/-- Element of the second normal closure. -/
noncomputable abbrev SecondNormalClosureVector (F L : Type) [Field F] [Field L] [Algebra F L] : Type 1 :=
  Σ d : NormalClosurePair F L, d.val.2.1
noncomputable abbrev SecondNormalClosureVectorBaseOf {L F : Type} [Field F] [Field L] [Algebra F L] (d : NormalClosurePair F L) (x : SecondNormalClosureVector F L) : Prop := x.1 = d
noncomputable abbrev SecondNormalClosureVectorZero {L F : Type} [Field F] [Field L] [Algebra F L] (x : SecondNormalClosureVector F L) : Prop := letI := x.1.val.2.2.1; x.2 = 0
noncomputable abbrev NormalClosureForward {L F : Type} [Field F] [Field L] [Algebra F L] (x : FirstNormalClosureVector F L) : SecondNormalClosureVector F L := let d := x.1; let X := d.val.1; let Y := d.val.2; letI := X.2.1; letI := X.2.2.val; letI := X.2.2.property; letI := Y.2.1; letI := Y.2.2.val; letI := Y.2.2.property; ⟨d,(IsNormalClosure.equiv (F := F) (K := L) (L := X.1) (L' := Y.1)) x.2⟩
noncomputable abbrev NormalClosureBackward {L F : Type} [Field F] [Field L] [Algebra F L] (x : SecondNormalClosureVector F L) : FirstNormalClosureVector F L := let d := x.1; let X := d.val.1; let Y := d.val.2; letI := X.2.1; letI := X.2.2.val; letI := X.2.2.property; letI := Y.2.1; letI := Y.2.2.val; letI := Y.2.2.property; ⟨d,(IsNormalClosure.equiv (F := F) (K := L) (L := X.1) (L' := Y.1)).symm x.2⟩
/-- Simple extension datum. -/
noncomputable abbrev AdjoinedElementData (F L : Type) [Field F] [Field L] [Algebra F L] : Type :=
  Σ K : IntermediateField F L, {a : K // IsIntegral F a}
/-- Root of the minimal polynomial. -/
noncomputable abbrev AdjoinedRoot (F L : Type) [Field F] [Field L] [Algebra F L] : Type :=
  Σ d : AdjoinedElementData F L, {y : L // y ∈ (minpoly F d.2.val).aroots L}
noncomputable abbrev AdjoinedRootBaseOf {L F : Type} [Field F] [Field L] [Algebra F L] (d : AdjoinedElementData F L) (x : AdjoinedRoot F L) : Prop := x.1 = d
/-- Simple extension embedding. -/
noncomputable abbrev AdjoinedEmbedding (F L : Type) [Field F] [Field L] [Algebra F L] : Type :=
  Σ d : AdjoinedElementData F L, ↥(IntermediateField.adjoin F ({d.2.val} : Set d.1)) →ₐ[F] L
noncomputable abbrev AdjoinedEmbeddingBaseOf {L F : Type} [Field F] [Field L] [Algebra F L] (d : AdjoinedElementData F L) (x : AdjoinedEmbedding F L) : Prop := x.1 = d
/-- Element of the simple extension. -/
noncomputable abbrev AdjoinedSourceElement (F L : Type) [Field F] [Field L] [Algebra F L] : Type :=
  Σ d : AdjoinedElementData F L, ↥(IntermediateField.adjoin F ({d.2.val} : Set d.1))
noncomputable abbrev AdjoinedSourceElementBaseOf {L F : Type} [Field F] [Field L] [Algebra F L] (d : AdjoinedElementData F L) (x : AdjoinedSourceElement F L) : Prop := x.1 = d
/-- Element of the ambient simple extension. -/
noncomputable abbrev AdjoinedImageElement (F L : Type) [Field F] [Field L] [Algebra F L] : Type :=
  Σ d : AdjoinedElementData F L, ↥(IntermediateField.adjoin F ({algebraMap d.1 L d.2.val} : Set L))
noncomputable abbrev AdjoinedImageElementBaseOf {L F : Type} [Field F] [Field L] [Algebra F L] (d : AdjoinedElementData F L) (x : AdjoinedImageElement F L) : Prop := x.1 = d
noncomputable abbrev SimpleRootEmbedding {L F : Type} [Field F] [Field L] [Algebra F L] (x : AdjoinedRoot F L) : AdjoinedEmbedding F L := ⟨x.1,(IntermediateField.algHomAdjoinIntegralEquiv F (K := L) x.1.2.property).symm x.2⟩
noncomputable abbrev SimpleEmbeddingRoot {L F : Type} [Field F] [Field L] [Algebra F L] (x : AdjoinedEmbedding F L) : AdjoinedRoot F L := ⟨x.1,(IntermediateField.algHomAdjoinIntegralEquiv F (K := L) x.1.2.property) x.2⟩
noncomputable abbrev SimpleAmbientImage {L F : Type} [Field F] [Field L] [Algebra F L] (x : AdjoinedSourceElement F L) : AdjoinedImageElement F L := ⟨x.1,(IntermediateField.RingHom.adjoinAlgebraMap (A := F) (C := L) x.1.2.val) x.2⟩
noncomputable abbrev SimpleElementSourceZero {L F : Type} [Field F] [Field L] [Algebra F L] (x : AdjoinedSourceElement F L) : Prop := x.2 = 0
noncomputable abbrev SimpleElementImageZero {L F : Type} [Field F] [Field L] [Algebra F L] (x : AdjoinedImageElement F L) : Prop := x.2 = 0
/-- Choice of monic polynomial. -/
noncomputable abbrev SplitMonicChoice (K L : Type) [Field K] [Field L] [Algebra K L] : Type :=
  {f : AlgebraicClosure.Monics K // (f.val.map (algebraMap K L)).Splits}
/-- Root index. -/
noncomputable abbrev SplitPolynomialIndex (K L : Type) [Field K] [Field L] [Algebra K L] : Type :=
  Σ d : SplitMonicChoice K L, Fin d.val.val.natDegree
noncomputable abbrev SplitPolynomialIndexBaseOf {L K : Type} [Field K] [Field L] [Algebra K L] (d : SplitMonicChoice K L) (x : SplitPolynomialIndex K L) : Prop := x.1 = d
/-- Root occurrence. -/
noncomputable abbrev SplitRootOccurrence (K L : Type) [Field K] [Field L] [Algebra K L] : Type :=
  Σ d : SplitMonicChoice K L, letI := Classical.decEq L; ↥((d.val.val.map (algebraMap K L)).roots.toEnumFinset)
noncomputable abbrev SplitRootOccurrenceBaseOf {L K : Type} [Field K] [Field L] [Algebra K L] (d : SplitMonicChoice K L) (x : SplitRootOccurrence K L) : Prop := x.1 = d
noncomputable abbrev SplitEnumerate {L K : Type} [Field K] [Field L] [Algebra K L] (x : SplitPolynomialIndex K L) : SplitRootOccurrence K L := letI := Classical.decEq L; ⟨x.1,(AlgebraicClosure.finEquivRoots (i := algebraMap K L) (f := x.1.val) x.1.property) x.2⟩
noncomputable abbrev SplitEnumerateInverse {L K : Type} [Field K] [Field L] [Algebra K L] (x : SplitRootOccurrence K L) : SplitPolynomialIndex K L := letI := Classical.decEq L; ⟨x.1,(AlgebraicClosure.finEquivRoots (i := algebraMap K L) (f := x.1.val) x.1.property).symm x.2⟩
noncomputable abbrev SplitIndexFirst {L K : Type} [Field K] [Field L] [Algebra K L] (x : SplitPolynomialIndex K L) : Prop := x.2.val = 0
noncomputable abbrev SplitRootFirst {L K : Type} [Field K] [Field L] [Algebra K L] (x : SplitRootOccurrence K L) : Prop := letI := Classical.decEq L; ((AlgebraicClosure.finEquivRoots (i := algebraMap K L) (f := x.1.val) x.1.property).symm x.2).val = 0
/-- Index of the noetherian basis. -/
noncomputable abbrev NoetherianIndex (F L : Type) [Field F] [Field L] [Algebra F L] [Module.Finite F L] : Type :=
  ↥(IsNoetherian.finsetBasisIndex F L)
noncomputable abbrev NoetherianBasisVector {L F : Type} [Field F] [Field L] [Algebra F L] [Module.Finite F L] (i : NoetherianIndex F L) : L := IsNoetherian.finsetBasis F L i
/-- Marked self embedding. -/
noncomputable abbrev MarkedEndEmbedding (F L : Type) [Field F] [Field L] [Algebra F L] [Module.Finite F L] : Type :=
  (L →ₐ[F] L) × ↥(Set.range (Module.finBasis F L : _ → L))
noncomputable abbrev EmbeddingMinpolyRoot {L F : Type} [Field F] [Field L] [Algebra F L] [Module.Finite F L] (d : MarkedEndEmbedding F L) : L := (minpoly.rootsOfMinPolyPiType F L L d.1 d.2).val
noncomputable abbrev EmbeddingMarkedVector {L F : Type} [Field F] [Field L] [Algebra F L] [Module.Finite F L] (d : MarkedEndEmbedding F L) : L := d.2.val
noncomputable abbrev MarkedEmbeddingIdentity {L F : Type} [Field F] [Field L] [Algebra F L] [Module.Finite F L] (x : MarkedEndEmbedding F L) : Prop := x.1 = AlgHom.id F L
/-- Marked basis for frobenius iteration. -/
noncomputable abbrev SeparableBasisIndex (F L : Type) [Field F] [Field L] [Algebra F L] : Type 1 :=
  Σ ι : Type, {d : Module.Basis ι F L × ι × ℕ × ℕ // Algebra.IsSeparable F L ∧ ExpChar F d.2.2.1}
noncomputable abbrev PoweredBasisPoint {L F : Type} [Field F] [Field L] [Algebra F L] (d : SeparableBasisIndex F L) : L := letI := d.2.property.1; letI := d.2.property.2; (Module.Basis.mapPowExpCharPowOfIsSeparable d.2.val.2.2.1 d.2.val.2.2.2 d.2.val.1) d.2.val.2.1
/-- Polynomial specialization datum. -/
noncomputable abbrev MarkedPolynomialSpecialization (F L : Type) [Field F] [Field L] [Algebra F L] : Type 1 :=
  Σ ι : Type, MvPolynomial ι F × (ι → L) × ι
/-- Partial specialization. -/
noncomputable abbrev SingleVariableSpecialization (F L : Type) [Field F] [Field L] [Algebra F L] : Type 1 :=
  Σ d : MarkedPolynomialSpecialization F L, Polynomial (Algebra.adjoin F (d.2.2.1 '' {d.2.2.2}ᶜ))
noncomputable abbrev SpecializationDataOf {L F : Type} [Field F] [Field L] [Algebra F L] (d : MarkedPolynomialSpecialization F L) (x : SingleVariableSpecialization F L) : Prop := x.1 = d
noncomputable abbrev UnivariateAtOthers {L F : Type} [Field F] [Field L] [Algebra F L] (d : MarkedPolynomialSpecialization F L) : SingleVariableSpecialization F L := ⟨d,MvPolynomial.toPolynomialAdjoinImageCompl d.2.1 d.2.2.1 d.2.2.2⟩
noncomputable abbrev SpecializedPointVanishing {L F : Type} [Field F] [Field L] [Algebra F L] (x : MarkedPolynomialSpecialization F L) : Prop := MvPolynomial.aeval x.2.2.1 x.2.1 = 0
noncomputable abbrev SpecializedRemainingZero {L F : Type} [Field F] [Field L] [Algebra F L] (x : SingleVariableSpecialization F L) : Prop := x.2.aeval (x.1.2.2.1 x.1.2.2.2) = 0
/-- Kummer datum. -/
noncomputable abbrev KummerBinomial (K L : Type) [Field K] [Field L] [Algebra K L] : Type :=
  {d : ℕ × K // NeZero d.1 ∧ (primitiveRoots d.1 K).Nonempty ∧ Irreducible (Polynomial.X ^ d.1 - Polynomial.C d.2) ∧ Polynomial.IsSplittingField K L (Polynomial.X ^ d.1 - Polynomial.C d.2)}
/-- Kummer automorphism. -/
noncomputable abbrev KummerAutomorphism (K L : Type) [Field K] [Field L] [Algebra K L] : Type :=
  Σ _d : KummerBinomial K L, (L ≃ₐ[K] L)
noncomputable abbrev KummerAutomorphismBaseOf {L K : Type} [Field K] [Field L] [Algebra K L] (d : KummerBinomial K L) (x : KummerAutomorphism K L) : Prop := x.1 = d
noncomputable abbrev KummerAutomorphismNeutral {L K : Type} [Field K] [Field L] [Algebra K L] (x : KummerAutomorphism K L) : Prop := x.2 = 1
/-- Kummer root of unity. -/
noncomputable abbrev KummerUnityRoot (K L : Type) [Field K] [Field L] [Algebra K L] : Type :=
  Σ d : KummerBinomial K L, ↥(rootsOfUnity d.val.1 K)
noncomputable abbrev KummerUnityRootBaseOf {L K : Type} [Field K] [Field L] [Algebra K L] (d : KummerBinomial K L) (x : KummerUnityRoot K L) : Prop := x.1 = d
noncomputable abbrev KummerUnityRootNeutral {L K : Type} [Field K] [Field L] [Algebra K L] (x : KummerUnityRoot K L) : Prop := x.2 = 1
noncomputable abbrev KummerAutomorphismRoot {L K : Type} [Field K] [Field L] [Algebra K L] (x : KummerAutomorphism K L) : KummerUnityRoot K L := let d := x.1; letI := d.property.1; letI := d.property.2.2.2; ⟨d,(autEquivRootsOfUnity d.property.2.1 d.property.2.2.1 L) x.2⟩
noncomputable abbrev KummerRootAutomorphism {L K : Type} [Field K] [Field L] [Algebra K L] (x : KummerUnityRoot K L) : KummerAutomorphism K L := let d := x.1; letI := d.property.1; letI := d.property.2.2.2; ⟨d,(autEquivRootsOfUnity d.property.2.1 d.property.2.2.1 L).symm x.2⟩
/-- Stage of a splitting tower. -/
noncomputable abbrev SplittingTowerStage (K : Type) [Field K] : Type :=
  {d : Polynomial K × ℕ // d.1 ≠ 0 ∧ d.2 ≤ d.1.natDegree}
/-- Element of a splitting tower stage. -/
noncomputable abbrev SplittingTowerPoint (K : Type) [Field K] : Type :=
  Σ d : SplittingTowerStage K, (Polynomial.SplittingFieldAuxAux d.val.2 d.val.1).1
noncomputable abbrev SplittingTowerPointBaseOf {K : Type} [Field K] (d : SplittingTowerStage K) (x : SplittingTowerPoint K) : Prop := x.1 = d
noncomputable abbrev SplittingStageScalar {K : Type} [Field K] (d : SplittingTowerStage K) (x : K) : SplittingTowerPoint K := letI := (Polynomial.SplittingFieldAuxAux d.val.2 d.val.1).2.1; letI := (Polynomial.SplittingFieldAuxAux d.val.2 d.val.1).2.2; ⟨d,algebraMap K (Polynomial.SplittingFieldAuxAux d.val.2 d.val.1).1 x⟩
noncomputable abbrev SplittingStageZero {K : Type} [Field K] (x : SplittingTowerPoint K) : Prop := let d := x.1; letI := (Polynomial.SplittingFieldAuxAux d.val.2 d.val.1).2.1; x.2 = 0
noncomputable abbrev SplittingTowerFinal {K : Type} [Field K] (x : SplittingTowerStage K) : Prop := x.val.1.natDegree = x.val.2
noncomputable abbrev SplittingStageSplits {K : Type} [Field K] (x : SplittingTowerStage K) : Prop := let d := x; letI := (Polynomial.SplittingFieldAuxAux d.val.2 d.val.1).2.1; letI := (Polynomial.SplittingFieldAuxAux d.val.2 d.val.1).2.2; (d.val.1.map (algebraMap K (Polynomial.SplittingFieldAuxAux d.val.2 d.val.1).1)).Splits
/-- Graded system of additive submonoids. -/
noncomputable abbrev GradedAdditivePieces (R : Type) [Ring R] : Type :=
  {A : ℕ → AddSubmonoid R // SetLike.GradedMonoid A}
/-- Graded sum vector. -/
noncomputable abbrev GradedSumPoint (R : Type) [Ring R] : Type :=
  Σ d : GradedAdditivePieces R, DirectSum ℕ (fun i : ℕ => ↥(d.val i))
noncomputable abbrev GradedSumPointBaseOf {R : Type} [Ring R] (d : GradedAdditivePieces R) (x : GradedSumPoint R) : Prop := x.1 = d
/-- Degree zero coefficient. -/
noncomputable abbrev GradedZeroPoint (R : Type) [Ring R] : Type :=
  Σ d : GradedAdditivePieces R, ↥(d.val 0)
noncomputable abbrev GradedZeroPointBaseOf {R : Type} [Ring R] (d : GradedAdditivePieces R) (x : GradedZeroPoint R) : Prop := x.1 = d
noncomputable abbrev GradedSumConstant {R : Type} [Ring R] (x : GradedZeroPoint R) : GradedSumPoint R := let d := x.1; letI : SetLike.GradedMonoid d.val := d.property; ⟨d,(DirectSum.ofZeroRingHom (fun i : ℕ => ↥(d.val i))) x.2⟩
noncomputable abbrev GradedConvolutionSquare {R : Type} [Ring R] (x : GradedSumPoint R) : GradedSumPoint R := let d := x.1; letI : SetLike.GradedMonoid d.val := d.property; ⟨d,(DirectSum.mulHom (fun i : ℕ => ↥(d.val i))) x.2 x.2⟩
noncomputable abbrev GradedSumCoefficients {R : Type} [Ring R] (x : GradedSumPoint R) : R := let d := x.1; letI : SetLike.GradedMonoid d.val := d.property; (DirectSum.coeRingHom d.val) x.2
noncomputable abbrev GradedZeroValue {R : Type} [Ring R] (x : GradedZeroPoint R) : R := x.2.val
noncomputable abbrev GradedVectorZero {R : Type} [Ring R] (x : GradedSumPoint R) : Prop := x.2 = 0
/-- Compatible system of coefficient maps. -/
noncomputable abbrev GradedComponentMaps (R : Type) [Ring R] : Type :=
  Σ d : GradedAdditivePieces R, letI : SetLike.GradedMonoid d.val := d.property; {f : ∀ {i : ℕ}, ↥(d.val i) →+ R // f (GradedMonoid.GOne.one (A := fun i : ℕ => ↥(d.val i))) = 1 ∧ ∀ {i j : ℕ} (a : d.val i) (b : d.val j), f (GradedMonoid.GMul.mul (A := fun i : ℕ => ↥(d.val i)) a b) = f a * f b}
noncomputable abbrev GradedComponentMapsBaseOf {R : Type} [Ring R] (d : GradedAdditivePieces R) (x : GradedComponentMaps R) : Prop := x.1 = d
/-- Sum ring homomorphism. -/
noncomputable abbrev GradedSumHom (R : Type) [Ring R] : Type :=
  Σ d : GradedAdditivePieces R, letI : SetLike.GradedMonoid d.val := d.property; DirectSum ℕ (fun i : ℕ => ↥(d.val i)) →+* R
noncomputable abbrev GradedSumHomBaseOf {R : Type} [Ring R] (d : GradedAdditivePieces R) (x : GradedSumHom R) : Prop := x.1 = d
noncomputable abbrev GradedMapsLift {R : Type} [Ring R] (x : GradedComponentMaps R) : GradedSumHom R := let d := x.1; letI : SetLike.GradedMonoid d.val := d.property; ⟨d,DirectSum.toSemiring (A := (fun i : ℕ => ↥(d.val i))) (fun _ => x.2.val) x.2.property.1 x.2.property.2⟩
noncomputable abbrev GradedMapsRestrict {R : Type} [Ring R] (x : GradedSumHom R) : GradedComponentMaps R := let d := x.1; letI : SetLike.GradedMonoid d.val := d.property; ⟨d,(DirectSum.liftRingHom (A := (fun i : ℕ => ↥(d.val i))) (R := R)).symm x.2⟩
/-- Finitely colored system of modules. -/
noncomputable abbrev FiberModuleSystem (R : Type) [Ring R] : Type 1 :=
  Σ I : Type, Σ n : ℕ, (I → Fin n) × (I → ModuleCat.{0} R)
/-- Unpartitioned sum vector. -/
noncomputable abbrev UnpartitionedSum (R : Type) [Ring R] : Type 1 :=
  Σ d : FiberModuleSystem R, DirectSum d.1 (fun i => (d.2.2.2 i).carrier)
noncomputable abbrev UnpartitionedSumBaseOf {R : Type} [Ring R] (d : FiberModuleSystem R) (x : UnpartitionedSum R) : Prop := x.1 = d
/-- Color block tuple. -/
noncomputable abbrev FiberwiseModuleProduct (R : Type) [Ring R] : Type 1 :=
  Σ d : FiberModuleSystem R, ∀ j : Fin d.2.1, (fun j : Fin d.2.1 => DirectSum {i // d.2.2.1 i = j} (fun i => (d.2.2.2 i.val).carrier)) j
noncomputable abbrev FiberwiseModuleProductBaseOf {R : Type} [Ring R] (d : FiberModuleSystem R) (x : FiberwiseModuleProduct R) : Prop := x.1 = d
noncomputable abbrev ModuleSumByColor {R : Type} [Ring R] (x : UnpartitionedSum R) : FiberwiseModuleProduct R := let d := x.1; ⟨d,((DirectSum.sigmaFiberAddEquiv (β := fun i => (d.2.2.2 i).carrier) d.2.2.1).trans (DirectSum.addEquivProd (fun j : Fin d.2.1 => DirectSum {i // d.2.2.1 i = j} (fun i => (d.2.2.2 i.val).carrier)))) x.2⟩
noncomputable abbrev ModuleSumRecombine {R : Type} [Ring R] (x : FiberwiseModuleProduct R) : UnpartitionedSum R := let d := x.1; ⟨d,((DirectSum.sigmaFiberAddEquiv (β := fun i => (d.2.2.2 i).carrier) d.2.2.1).trans (DirectSum.addEquivProd (fun j : Fin d.2.1 => DirectSum {i // d.2.2.1 i = j} (fun i => (d.2.2.2 i.val).carrier)))).symm x.2⟩
noncomputable abbrev OriginalModuleSumZero {R : Type} [Ring R] (x : UnpartitionedSum R) : Prop := x.2 = 0
noncomputable abbrev FiberwiseModuleProductZero {R : Type} [Ring R] (x : FiberwiseModuleProduct R) : Prop := x.2 = 0
/-- Nested system of summands. -/
noncomputable abbrev NestedSumSupports (R : Type) [Ring R] : Type 1 :=
  Σ I : Type, (I → ModuleCat.{0} R) × {p : Set I × Set I // p.1 ⊆ p.2}
/-- Inner sum vector. -/
noncomputable abbrev RestrictedSum (R : Type) [Ring R] : Type 1 :=
  Σ d : NestedSumSupports R, DirectSum d.2.2.val.1 (fun i => (d.2.1 i.val).carrier)
noncomputable abbrev RestrictedSumBaseOf {R : Type} [Ring R] (d : NestedSumSupports R) (x : RestrictedSum R) : Prop := x.1 = d
/-- Outer sum vector. -/
noncomputable abbrev ExpandedSum (R : Type) [Ring R] : Type 1 :=
  Σ d : NestedSumSupports R, DirectSum d.2.2.val.2 (fun i => (d.2.1 i.val).carrier)
noncomputable abbrev ExpandedSumBaseOf {R : Type} [Ring R] (d : NestedSumSupports R) (x : ExpandedSum R) : Prop := x.1 = d
/-- Inner sum of additive maps. -/
noncomputable abbrev RestrictedSumMap (R : Type) [Ring R] : Type 1 :=
  Σ d : NestedSumSupports R, DirectSum d.2.2.val.1 (fun i => R →+ (d.2.1 i.val).carrier)
noncomputable abbrev RestrictedSumMapBaseOf {R : Type} [Ring R] (d : NestedSumSupports R) (x : RestrictedSumMap R) : Prop := x.1 = d
/-- Outer sum of additive maps. -/
noncomputable abbrev ExpandedSumMap (R : Type) [Ring R] : Type 1 :=
  Σ d : NestedSumSupports R, DirectSum d.2.2.val.2 (fun i => R →+ (d.2.1 i.val).carrier)
noncomputable abbrev ExpandedSumMapBaseOf {R : Type} [Ring R] (d : NestedSumSupports R) (x : ExpandedSumMap R) : Prop := x.1 = d
noncomputable abbrev ModuleSumExtend {R : Type} [Ring R] (x : RestrictedSum R) : ExpandedSum R := let d := x.1; letI := Classical.typeDecidableEq d.1; ⟨d,(DirectSum.lsetToSet (R := R) (M := fun i => (d.2.1 i).carrier) d.2.2.val.1 d.2.2.val.2 d.2.2.property) x.2⟩
noncomputable abbrev AdditiveSumExtend {R : Type} [Ring R] (x : RestrictedSumMap R) : ExpandedSumMap R := let d := x.1; letI := Classical.typeDecidableEq d.1; ⟨d,(DirectSum.setToSet (fun i => R →+ (d.2.1 i).carrier) d.2.2.val.1 d.2.2.val.2 d.2.2.property) x.2⟩
noncomputable abbrev InnerSumJointValue {R : Type} [Ring R] (r : R) (x : RestrictedSumMap R) : RestrictedSum R := let d := x.1; letI := Classical.typeDecidableEq d.1; ⟨d,(DirectSum.fromAddMonoid (β := fun i : d.2.2.val.1 => (d.2.1 i.val).carrier) (γ := R) x.2) r⟩
noncomputable abbrev InnerSumVectorZero {R : Type} [Ring R] (x : RestrictedSum R) : Prop := x.2 = 0
noncomputable abbrev OuterSumJointValue {R : Type} [Ring R] (r : R) (x : ExpandedSumMap R) : ExpandedSum R := let d := x.1; letI := Classical.typeDecidableEq d.1; ⟨d,(DirectSum.fromAddMonoid (β := fun i : d.2.2.val.2 => (d.2.1 i.val).carrier) (γ := R) x.2) r⟩
noncomputable abbrev OuterSumVectorZero {R : Type} [Ring R] (x : ExpandedSum R) : Prop := x.2 = 0
/-- Graded system of submodules. -/
noncomputable abbrev GradedSubspaceSystem (R A : Type) [CommRing R] [Ring A] [Algebra R A] : Type :=
  {V : ℕ → Submodule R A // SetLike.GradedMonoid V}
/-- Compatible system of linear maps. -/
noncomputable abbrev GradedLinearFamily (R A : Type) [CommRing R] [Ring A] [Algebra R A] : Type :=
  Σ d : GradedSubspaceSystem R A, letI : SetLike.GradedMonoid d.val := d.property; {f : ∀ i : ℕ, ↥(d.val i) →ₗ[R] A // f _ (GradedMonoid.GOne.one (A := fun i : ℕ => ↥(d.val i))) = 1 ∧ ∀ {i j : ℕ} (a : d.val i) (b : d.val j), f _ (GradedMonoid.GMul.mul (A := fun i : ℕ => ↥(d.val i)) a b) = f i a * f j b}
noncomputable abbrev GradedLinearFamilyBaseOf {A R : Type} [CommRing R] [Ring A] [Algebra R A] (d : GradedSubspaceSystem R A) (x : GradedLinearFamily R A) : Prop := x.1 = d
/-- Sum algebra homomorphism. -/
noncomputable abbrev GradedSumAlgHom (R A : Type) [CommRing R] [Ring A] [Algebra R A] : Type :=
  Σ d : GradedSubspaceSystem R A, letI : SetLike.GradedMonoid d.val := d.property; DirectSum ℕ (fun i : ℕ => ↥(d.val i)) →ₐ[R] A
noncomputable abbrev GradedSumAlgHomBaseOf {A R : Type} [CommRing R] [Ring A] [Algebra R A] (d : GradedSubspaceSystem R A) (x : GradedSumAlgHom R A) : Prop := x.1 = d
noncomputable abbrev GradedLinearLift {A R : Type} [CommRing R] [Ring A] [Algebra R A] (x : GradedLinearFamily R A) : GradedSumAlgHom R A := let d := x.1; letI : SetLike.GradedMonoid d.val := d.property; ⟨d,DirectSum.toAlgebra R (fun i : ℕ => ↥(d.val i)) x.2.val x.2.property.1 x.2.property.2⟩
noncomputable abbrev GradedLinearInclusions {A R : Type} [CommRing R] [Ring A] [Algebra R A] (d : GradedSubspaceSystem R A) : GradedLinearFamily R A := letI : SetLike.GradedMonoid d.val := d.property; ⟨d,⟨fun i => (d.val i).subtype,rfl,fun _ _ => rfl⟩⟩
noncomputable abbrev GradedAlgebraSum {A R : Type} [CommRing R] [Ring A] [Algebra R A] (d : GradedSubspaceSystem R A) : GradedSumAlgHom R A := letI : SetLike.GradedMonoid d.val := d.property; ⟨d,DirectSum.coeAlgHom d.val⟩
noncomputable abbrev GradedSumInjective {A R : Type} [CommRing R] [Ring A] [Algebra R A] (x : GradedSumAlgHom R A) : Prop := let d := x.1; letI : SetLike.GradedMonoid d.val := d.property; Function.Injective x.2
/-- Marked ideal decomposition. -/
noncomputable abbrev MarkedIdealDecomposition (R : Type) [Ring R] : Type 1 :=
  Σ I : Type, letI := Classical.decEq I; {V : I → Ideal R // DirectSum.IsInternal V} × I
noncomputable abbrev MarkedIdealIdempotent {R : Type} [Ring R] (d : MarkedIdealDecomposition R) : R := letI := Classical.decEq d.1; letI := d.2.1.property.chooseDecomposition; DirectSum.idempotent d.2.1.val d.2.2
noncomputable abbrev MarkedIdealComponent {R : Type} [Ring R] (d : MarkedIdealDecomposition R) (x : R) : R := letI := Classical.decEq d.1; letI := d.2.1.property.chooseDecomposition; (DirectSum.decompose d.2.1.val x d.2.2).val
noncomputable abbrev MarkedIdealTrivial {R : Type} [Ring R] (x : MarkedIdealDecomposition R) : Prop := x.2.1.val x.2.2 = ⊥
/-- Based module decomposition. -/
noncomputable abbrev BasedModuleDecomposition (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] : Type 1 :=
  Σ I : Type, letI := Classical.decEq I; Σ V : {A : I → Submodule R M // DirectSum.IsInternal A}, Σ J : I → Type, ∀ i : I, Module.Basis (J i) R (V.val i)
/-- Summand basis index. -/
noncomputable abbrev DecompositionBasisIndex (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] : Type 1 :=
  Σ d : BasedModuleDecomposition R M, Sigma d.2.2.1
noncomputable abbrev DecompositionBasisIndexBaseOf {M R : Type} [CommRing R] [AddCommGroup M] [Module R M] (d : BasedModuleDecomposition R M) (x : DecompositionBasisIndex R M) : Prop := x.1 = d
noncomputable abbrev DecompositionCollectedVector {M R : Type} [CommRing R] [AddCommGroup M] [Module R M] (x : DecompositionBasisIndex R M) : M := let d := x.1; letI := Classical.decEq d.1; d.2.1.property.collectedBasis d.2.2.2 x.2
noncomputable abbrev DecompositionLocalVector {M R : Type} [CommRing R] [AddCommGroup M] [Module R M] (x : DecompositionBasisIndex R M) : M := (x.1.2.2.2 x.2.1 x.2.2).val
/-- Singleton sum vector. -/
noncomputable abbrev SingletonSumVector (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] : Type :=
  DirectSum Unit (fun _ => M)
noncomputable abbrev SingletonSumComponent {M R : Type} [CommRing R] [AddCommGroup M] [Module R M] (x : SingletonSumVector R M) : M := DirectSum.lid R M Unit x
noncomputable abbrev SingletonSumZero {M R : Type} [CommRing R] [AddCommGroup M] [Module R M] (x : SingletonSumVector R M) : Prop := x = 0
/-- Pair of nested lie ideals. -/
noncomputable abbrev NestedLieIdeals (R L : Type) [CommRing R] [LieRing L] [LieAlgebra R L] : Type :=
  {d : LieIdeal R L × LieIdeal R L // d.1 ≤ d.2}
/-- Homomorphism between the lie ideals. -/
noncomputable abbrev LieIdealFlagInclusion (R L : Type) [CommRing R] [LieRing L] [LieAlgebra R L] : Type :=
  Σ d : NestedLieIdeals R L, ↥d.val.1 →ₗ⁅R⁆ ↥d.val.2
noncomputable abbrev LieIdealFlagInclusionBaseOf {L R : Type} [CommRing R] [LieRing L] [LieAlgebra R L] (d : NestedLieIdeals R L) (x : LieIdealFlagInclusion R L) : Prop := x.1 = d
noncomputable abbrev LieIdealFlagNatural {L R : Type} [CommRing R] [LieRing L] [LieAlgebra R L] (d : NestedLieIdeals R L) : LieIdealFlagInclusion R L := ⟨d,LieIdeal.inclusion d.property⟩
noncomputable abbrev LieIdealFlagInjective {L R : Type} [CommRing R] [LieRing L] [LieAlgebra R L] (x : LieIdealFlagInclusion R L) : Prop := Function.Injective x.2
/-- Homomorphism to the image. -/
noncomputable abbrev LieFlagRangeMap (R L : Type) [CommRing R] [LieRing L] [LieAlgebra R L] : Type :=
  Σ x : LieIdealFlagInclusion R L, ↥x.1.val.1 →ₗ⁅R⁆ ↥x.2.range
noncomputable abbrev LieFlagRangeMapBaseOf {L R : Type} [CommRing R] [LieRing L] [LieAlgebra R L] (d : LieIdealFlagInclusion R L) (x : LieFlagRangeMap R L) : Prop := x.1 = d
noncomputable abbrev LieFlagCorestrict {L R : Type} [CommRing R] [LieRing L] [LieAlgebra R L] (x : LieIdealFlagInclusion R L) : LieFlagRangeMap R L := ⟨x,x.2.rangeRestrict⟩
noncomputable abbrev LieFlagOnto {L R : Type} [CommRing R] [LieRing L] [LieAlgebra R L] (x : LieFlagRangeMap R L) : Prop := Function.Surjective x.2
/-- Pair of nested lie subalgebras. -/
noncomputable abbrev NestedLieSubalgebras (R L : Type) [CommRing R] [LieRing L] [LieAlgebra R L] : Type :=
  {d : LieSubalgebra R L × LieSubalgebra R L // d.1 ≤ d.2}
/-- Homomorphism between the lie subalgebras. -/
noncomputable abbrev LieSubalgebraFlagInclusion (R L : Type) [CommRing R] [LieRing L] [LieAlgebra R L] : Type :=
  Σ d : NestedLieSubalgebras R L, ↥d.val.1 →ₗ⁅R⁆ ↥d.val.2
noncomputable abbrev LieSubalgebraFlagInclusionBaseOf {L R : Type} [CommRing R] [LieRing L] [LieAlgebra R L] (d : NestedLieSubalgebras R L) (x : LieSubalgebraFlagInclusion R L) : Prop := x.1 = d
noncomputable abbrev LieSubalgebraFlagNatural {L R : Type} [CommRing R] [LieRing L] [LieAlgebra R L] (d : NestedLieSubalgebras R L) : LieSubalgebraFlagInclusion R L := ⟨d,LieSubalgebra.inclusion d.property⟩
noncomputable abbrev LieSubalgebraFlagInjective {L R : Type} [CommRing R] [LieRing L] [LieAlgebra R L] (x : LieSubalgebraFlagInclusion R L) : Prop := Function.Injective x.2
noncomputable abbrev LieAutoInverseEnd {L R : Type} [CommRing R] [LieRing L] [LieAlgebra R L] (e : ChosenLieAuto R L) : ChosenLieEnd R L := LieHom.inverse e.toLieHom e.symm e.symm_apply_apply e.apply_symm_apply
/-- Marked system of commuting lie subalgebras. -/
noncomputable abbrev MarkedCommutingSystem (R L : Type) [CommRing R] [LieRing L] [LieAlgebra R L] : Type 1 :=
  Σ I : Type, I × {S : I → LieSubalgebra R L // Pairwise fun i j => ∀ (x : S i) (y : S j), ⁅x.val, y.val⁆ = 0}
/-- Marked summand vector. -/
noncomputable abbrev MarkedLieVector (R L : Type) [CommRing R] [LieRing L] [LieAlgebra R L] : Type 1 :=
  Σ d : MarkedCommutingSystem R L, ↥(d.2.2.val d.2.1)
noncomputable abbrev MarkedLieVectorBaseOf {L R : Type} [CommRing R] [LieRing L] [LieAlgebra R L] (d : MarkedCommutingSystem R L) (x : MarkedLieVector R L) : Prop := x.1 = d
/-- Lie sum vector. -/
noncomputable abbrev CommutingLieVector (R L : Type) [CommRing R] [LieRing L] [LieAlgebra R L] : Type 1 :=
  Σ d : MarkedCommutingSystem R L, DirectSum d.1 (fun i => ↥(d.2.2.val i))
noncomputable abbrev CommutingLieVectorBaseOf {L R : Type} [CommRing R] [LieRing L] [LieAlgebra R L] (d : MarkedCommutingSystem R L) (x : CommutingLieVector R L) : Prop := x.1 = d
noncomputable abbrev MarkedLieSingle {L R : Type} [CommRing R] [LieRing L] [LieAlgebra R L] (x : MarkedLieVector R L) : CommutingLieVector R L := let d := x.1; letI := Classical.decEq d.1; ⟨d,(DirectSum.lieAlgebraOf R d.1 (fun i => ↥(d.2.2.val i)) d.2.1) x.2⟩
noncomputable abbrev MarkedLieProjection {L R : Type} [CommRing R] [LieRing L] [LieAlgebra R L] (x : CommutingLieVector R L) : MarkedLieVector R L := let d := x.1; ⟨d,(DirectSum.lieAlgebraComponent R d.1 (fun i => ↥(d.2.2.val i)) d.2.1) x.2⟩
noncomputable abbrev CommutingLieAssembly {L R : Type} [CommRing R] [LieRing L] [LieAlgebra R L] (x : CommutingLieVector R L) : L := let d := x.1; letI := Classical.decEq d.1; (DirectSum.toLieAlgebra (R := R) (L := (fun i => ↥(d.2.2.val i))) L (fun i => (d.2.2.val i).incl) d.2.2.property) x.2
noncomputable abbrev MarkedLieAmbient {L R : Type} [CommRing R] [LieRing L] [LieAlgebra R L] (x : MarkedLieVector R L) : L := x.2.val
noncomputable abbrev LieSumZero {L R : Type} [CommRing R] [LieRing L] [LieAlgebra R L] (x : CommutingLieVector R L) : Prop := x.2 = 0
/-- Representation of a nilpotent lie algebra. -/
noncomputable abbrev NilpotentAlgebraRepresentation (R L : Type) [CommRing R] [LieRing L] [LieAlgebra R L] : Type 1 :=
  {_M : LieRepresentationObject R L // LieRing.IsNilpotent L}
noncomputable abbrev LieActionNilpotent {L R : Type} [CommRing R] [LieRing L] [LieAlgebra R L] (x : NilpotentAlgebraRepresentation R L) : Prop := let d := x.val; letI := d.2.val; letI := d.2.property; letI := x.property; LieModule.IsNilpotent L d.1
noncomputable abbrev LiePartFull {L R : Type} [CommRing R] [LieRing L] [LieAlgebra R L] (x : LieRepresentationPart R L) : Prop := let d := x.1; letI := d.2.val; letI := d.2.property; x.2 = ⊤
noncomputable abbrev NilAlgebraAllFitting {L R : Type} [CommRing R] [LieRing L] [LieAlgebra R L] (x : NilpotentAlgebraRepresentation R L) : LieRepresentationPart R L := let d := x.val; letI := d.2.val; letI := d.2.property; letI := x.property; ⟨d,LieModule.posFittingComp R L d.1⟩
noncomputable abbrev NilAlgebraOneFitting {L R : Type} [CommRing R] [LieRing L] [LieAlgebra R L] (x : NilpotentAlgebraRepresentation R L) (y : L) : LieRepresentationPart R L := let d := x.val; letI := d.2.val; letI := d.2.property; letI := x.property; ⟨d,LieModule.posFittingCompOf R d.1 y⟩
noncomputable abbrev NilAlgebraOneGeneralizedZero {L R : Type} [CommRing R] [LieRing L] [LieAlgebra R L] (x : NilpotentAlgebraRepresentation R L) (y : L) : LieRepresentationPart R L := let d := x.val; letI := d.2.val; letI := d.2.property; letI := x.property; ⟨d,LieModule.genWeightSpaceOf d.1 (0 : R) y⟩
noncomputable abbrev NilAlgebraZeroWeight {L R : Type} [CommRing R] [LieRing L] [LieAlgebra R L] (x : NilpotentAlgebraRepresentation R L) : LieRepresentationPart R L := let d := x.val; letI := d.2.val; letI := d.2.property; letI := x.property; ⟨d,LieModule.weightSpace d.1 (0 : L → R)⟩
/-- Nonzero nilpotent lie module. -/
noncomputable abbrev NonzeroNilpotentModule (R L : Type) [CommRing R] [LieRing L] [LieAlgebra R L] : Type 1 :=
  {d : LieRepresentationObject R L // letI := d.2.val; letI := d.2.property; Nontrivial d.1 ∧ LieModule.IsNilpotent L d.1}
noncomputable abbrev LieModuleFinalTerm {L R : Type} [CommRing R] [LieRing L] [LieAlgebra R L] (x : NonzeroNilpotentModule R L) : LieRepresentationPart R L := let d := x.val; letI := d.2.val; letI := d.2.property; ⟨d,LieModule.lowerCentralSeriesLast R L d.1⟩
noncomputable abbrev LiePartUcsLimit {L R : Type} [CommRing R] [LieRing L] [LieAlgebra R L] (x : LieRepresentationPart R L) : Prop := let d := x.1; letI := d.2.val; letI := d.2.property; LieSubmodule.IsUcsLimit x.2
noncomputable abbrev LiePartSelfNormalizer {L R : Type} [CommRing R] [LieRing L] [LieAlgebra R L] (x : LieRepresentationPart R L) : Prop := let d := x.1; letI := d.2.val; letI := d.2.property; x.2.normalizer = x.2
/-- Restricted lie submodule. -/
noncomputable abbrev RestrictedLieSubmodule (R L : Type) [CommRing R] [LieRing L] [LieAlgebra R L] : Type 1 :=
  Σ d : LieRepresentationObject R L, letI := d.2.val; letI := d.2.property; Σ H : LieSubalgebra R L, LieSubmodule R H d.1
noncomputable abbrev LieRestrictedBaseOf {L R : Type} [CommRing R] [LieRing L] [LieAlgebra R L] (d : LieRepresentationObject R L) (x : RestrictedLieSubmodule R L) : Prop := x.1 = d
noncomputable abbrev LieModuleRestriction {L R : Type} [CommRing R] [LieRing L] [LieAlgebra R L] (x : LieRepresentationPart R L) (H : ChoiceOfLieSubalgebra R L) : RestrictedLieSubmodule R L := let d := x.1; letI := d.2.val; letI := d.2.property; ⟨d,H,x.2.restr H⟩
noncomputable abbrev LieRestrictedAnnihilated {L R : Type} [CommRing R] [LieRing L] [LieAlgebra R L] (x : RestrictedLieSubmodule R L) : Prop := let d := x.1; letI := d.2.val; letI := d.2.property; ∀ v : d.1, v ∈ x.2.2 → ∀ y : x.2.1, ⁅y,v⁆ = 0
/-- Cartan subalgebra with noetherian ambient module. -/
noncomputable abbrev CartanFiniteAmbient (R L : Type) [CommRing R] [LieRing L] [LieAlgebra R L] : Type :=
  {H : LieSubalgebra R L // H.IsCartanSubalgebra ∧ IsNoetherian R L}
/-- Adjoint weight. -/
noncomputable abbrev CartanWeight (R L : Type) [CommRing R] [LieRing L] [LieAlgebra R L] : Type :=
  Σ d : CartanFiniteAmbient R L, letI := d.property.1; LieModule.Weight R d.val L
noncomputable abbrev CartanWeightBaseOf {L R : Type} [CommRing R] [LieRing L] [LieAlgebra R L] (d : CartanFiniteAmbient R L) (x : CartanWeight R L) : Prop := x.1 = d
noncomputable abbrev CartanZeroRoot {L R : Type} [CommRing R] [LieRing L] [LieAlgebra R L] (d : CartanFiniteAmbient R L) : ChoiceOfLieSubalgebra R L := letI := d.property.1; LieAlgebra.zeroRootSubalgebra R L d.val
noncomputable abbrev CartanUnderlying {L R : Type} [CommRing R] [LieRing L] [LieAlgebra R L] (d : CartanFiniteAmbient R L) : ChoiceOfLieSubalgebra R L := d.val
noncomputable abbrev CartanWeightSpace {L R : Type} [CommRing R] [LieRing L] [LieAlgebra R L] (x : CartanWeight R L) : Set L := let d := x.1; letI := d.property.1; (LieAlgebra.rootSpace d.val x.2 : Set L)
noncomputable abbrev CartanCorootSpace {L R : Type} [CommRing R] [LieRing L] [LieAlgebra R L] (x : CartanWeight R L) : Set L := let d := x.1; letI := d.property.1; letI := d.property.2; Subtype.val '' (LieAlgebra.corootSpace (H := d.val) x.2 : Set d.val)
noncomputable abbrev CartanWeightZero {L R : Type} [CommRing R] [LieRing L] [LieAlgebra R L] (x : CartanWeight R L) : Prop := letI := x.1.property.1; x.2.IsZero
/-- Split cartan subalgebra in a finite dimensional killing algebra. -/
noncomputable abbrev SplitCartanPair (K L : Type) [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] : Type :=
  {H : LieSubalgebra K L // FiniteDimensional K L ∧ LieAlgebra.IsKilling K L ∧ H.IsCartanSubalgebra ∧ LieModule.IsTriangularizable K H L}
/-- Ideal of the ambient lie algebra. -/
noncomputable abbrev SplitCartanIdeal (K L : Type) [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] : Type :=
  Σ _d : SplitCartanPair K L, LieIdeal K L
noncomputable abbrev SplitCartanIdealBaseOf {L K : Type} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] (d : SplitCartanPair K L) (x : SplitCartanIdeal K L) : Prop := x.1 = d
/-- Invariant root submodule. -/
noncomputable abbrev SplitRootPart (K L : Type) [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] : Type :=
  Σ d : SplitCartanPair K L, letI := d.property.1; letI := d.property.2.1; letI := d.property.2.2.1; letI := d.property.2.2.2; (LieAlgebra.IsKilling.rootSystem d.val).invtRootSubmodule
noncomputable abbrev SplitRootPartBaseOf {L K : Type} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] (d : SplitCartanPair K L) (x : SplitRootPart K L) : Prop := x.1 = d
/-- Dual subspace. -/
noncomputable abbrev CartanDualPart (K L : Type) [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] : Type :=
  Σ d : SplitCartanPair K L, Submodule K (Module.Dual K d.val)
noncomputable abbrev CartanDualPartBaseOf {L K : Type} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] (d : SplitCartanPair K L) (x : CartanDualPart K L) : Prop := x.1 = d
/-- Ideal correspondence. -/
noncomputable abbrev RootOrderEquivalence (K L : Type) [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] : Type :=
  Σ d : SplitCartanPair K L, letI := d.property.1; letI := d.property.2.1; letI := d.property.2.2.1; letI := d.property.2.2.2; LieIdeal K L ≃o (LieAlgebra.IsKilling.rootSystem d.val).invtRootSubmodule
noncomputable abbrev RootOrderEquivalenceBaseOf {L K : Type} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] (d : SplitCartanPair K L) (x : RootOrderEquivalence K L) : Prop := x.1 = d
noncomputable abbrev CartanIdealToRoots {L K : Type} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] (x : SplitCartanIdeal K L) : SplitRootPart K L := let d := x.1; letI := d.property.1; letI := d.property.2.1; letI := d.property.2.2.1; letI := d.property.2.2.2; ⟨d,LieIdeal.toInvtRootSubmodule (H := d.val) x.2⟩
noncomputable abbrev CartanRootsToIdeal {L K : Type} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] (x : SplitRootPart K L) : SplitCartanIdeal K L := let d := x.1; letI := d.property.1; letI := d.property.2.1; letI := d.property.2.2.1; letI := d.property.2.2.2; ⟨d,LieAlgebra.IsKilling.invtSubmoduleToLieIdeal (H := d.val) x.2.val ((LieAlgebra.IsKilling.rootSystem d.val).mem_invtRootSubmodule_iff.mp x.2.property)⟩
noncomputable abbrev CartanIdealRootSpan {L K : Type} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] (x : SplitCartanIdeal K L) : CartanDualPart K L := let d := x.1; letI := d.property.1; letI := d.property.2.1; letI := d.property.2.2.1; letI := d.property.2.2.2; ⟨d,LieIdeal.rootSpan (H := d.val) x.2⟩
noncomputable abbrev RootPartUnderlying {L K : Type} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] (x : SplitRootPart K L) : CartanDualPart K L := let d := x.1; letI := d.property.1; letI := d.property.2.1; letI := d.property.2.2.1; letI := d.property.2.2.2; ⟨d,x.2.val⟩
noncomputable abbrev RootIdealCanonical {L K : Type} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] (d : SplitCartanPair K L) : RootOrderEquivalence K L := letI := d.property.1; letI := d.property.2.1; letI := d.property.2.2.1; letI := d.property.2.2.2; ⟨d,(LieAlgebra.IsKilling.lieIdealOrderIso d.val)⟩
noncomputable abbrev RootOrderMonotone {L K : Type} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] (x : RootOrderEquivalence K L) : Prop := let d := x.1; letI := d.property.1; letI := d.property.2.1; letI := d.property.2.2.1; letI := d.property.2.2.2; Monotone x.2
/-- Nonzero adjoint weight. -/
noncomputable abbrev SplitCartanRoot (K L : Type) [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] : Type :=
  Σ d : SplitCartanPair K L, letI := d.property.2.2.1; {α : LieModule.Weight K d.val L // α.IsNonZero}
noncomputable abbrev SplitCartanRootBaseOf {L K : Type} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] (d : SplitCartanPair K L) (x : SplitCartanRoot K L) : Prop := x.1 = d
noncomputable abbrev SplitWeightKernel {L K : Type} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] (x : SplitCartanRoot K L) : Set L := let d := x.1; letI := d.property.1; letI := d.property.2.1; letI := d.property.2.2.1; letI := d.property.2.2.2; Subtype.val '' (x.2.val.ker : Set d.val)
noncomputable abbrev SplitRootAlgebra {L K : Type} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] (x : SplitCartanRoot K L) : Set L := let d := x.1; letI := d.property.1; letI := d.property.2.1; letI := d.property.2.2.1; letI := d.property.2.2.2; (LieAlgebra.IsKilling.sl2SubalgebraOfRoot x.2.property : Set L)
noncomputable abbrev SplitRootModule {L K : Type} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] (x : SplitCartanRoot K L) : Set L := let d := x.1; letI := d.property.1; letI := d.property.2.1; letI := d.property.2.2.1; letI := d.property.2.2.2; (LieAlgebra.IsKilling.sl2SubmoduleOfRoot x.2.property : Set L)
noncomputable abbrev SplitWeightDual {L K : Type} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] (x : SplitCartanRoot K L) : L := let d := x.1; letI := d.property.1; letI := d.property.2.1; letI := d.property.2.2.1; letI := d.property.2.2.2; ((LieAlgebra.IsKilling.cartanEquivDual d.val).symm x.2.val).val
/-- Lie ideal with finite dimensional ambient algebra. -/
noncomputable abbrev FiniteLieIdeal (K L : Type) [Field K] [LieRing L] [LieAlgebra K L] : Type :=
  {_I : LieIdeal K L // FiniteDimensional K L}
noncomputable abbrev IdealKillingOrthogonal {L K : Type} [Field K] [LieRing L] [LieAlgebra K L] (x : FiniteLieIdeal K L) : FiniteLieIdeal K L := ⟨LieIdeal.killingCompl K L x.val,x.property⟩
/-- Invariant bilinear form with finite dimensional ambient algebra. -/
noncomputable abbrev FiniteInvariantLieForm (K L : Type) [Field K] [LieRing L] [LieAlgebra K L] : Type :=
  {B : LinearMap.BilinForm K L // B.lieInvariant L ∧ FiniteDimensional K L}
noncomputable abbrev LieIdealRightComplement {L K : Type} [Field K] [LieRing L] [LieAlgebra K L] (x : FiniteLieIdeal K L) (B : FiniteInvariantLieForm K L) : FiniteLieIdeal K L := ⟨LieAlgebra.InvariantForm.orthogonal B.val B.property.1 x.val,x.property⟩
noncomputable abbrev LieFormIsKilling {L K : Type} [Field K] [LieRing L] [LieAlgebra K L] (x : FiniteInvariantLieForm K L) : Prop := x.val = killingForm K L
/-- Solvable lie ideal. -/
noncomputable abbrev SolvableLieIdealChoice (K L : Type) [Field K] [LieRing L] [LieAlgebra K L] : Type :=
  {I : LieIdeal K L // LieAlgebra.IsSolvable I}
noncomputable abbrev SolvableLieIdealLength {L K : Type} [Field K] [LieRing L] [LieAlgebra K L] (x : SolvableLieIdealChoice K L) : ℝ := LieAlgebra.derivedLengthOfIdeal K L x.val
noncomputable abbrev SolvableIdealZero {L K : Type} [Field K] [LieRing L] [LieAlgebra K L] (x : SolvableLieIdealChoice K L) : Prop := x.val = ⊥
/-- Isomorphism between commutative monoids. -/
noncomputable abbrev MulMonoidIdentification : Type 1 :=
  Σ X : Type, Σ Y : Type, Σ a : CommMonoid X, Σ b : CommMonoid Y, letI := a; letI := b; X ≃* Y
/-- Homomorphism from the source monoid. -/
noncomputable abbrev MulSourceOutgoing (A : Type) [CommMonoid A] : Type 1 :=
  Σ d : MulMonoidIdentification, letI := d.2.2.1; letI := d.2.2.2.1; d.1 →* A
noncomputable abbrev MulSourceOutgoingBaseOf {A : Type} [CommMonoid A] (d : MulMonoidIdentification) (x : MulSourceOutgoing A) : Prop := x.1 = d
/-- Homomorphism from the target monoid. -/
noncomputable abbrev MulTargetOutgoing (A : Type) [CommMonoid A] : Type 1 :=
  Σ d : MulMonoidIdentification, letI := d.2.2.1; letI := d.2.2.2.1; d.2.1 →* A
noncomputable abbrev MulTargetOutgoingBaseOf {A : Type} [CommMonoid A] (d : MulMonoidIdentification) (x : MulTargetOutgoing A) : Prop := x.1 = d
noncomputable abbrev MulOutgoingHomForward {A : Type} [CommMonoid A] (x : MulSourceOutgoing A) : MulTargetOutgoing A := let d := x.1; letI := d.2.2.1; letI := d.2.2.2.1; ⟨d,(MulEquiv.monoidHomCongrLeft (N := A) d.2.2.2.2) x.2⟩
noncomputable abbrev MulOutgoingHomBack {A : Type} [CommMonoid A] (x : MulTargetOutgoing A) : MulSourceOutgoing A := let d := x.1; letI := d.2.2.1; letI := d.2.2.2.1; ⟨d,(MulEquiv.monoidHomCongrLeftEquiv (N := A) (MulEquiv.symmEquiv d.1 d.2.1 d.2.2.2.2)) x.2⟩
noncomputable abbrev MulOutgoingTransportInjective {A : Type} [CommMonoid A] (x : MulTargetOutgoing A) : Prop := let d := x.1; letI := d.2.2.1; letI := d.2.2.2.1; Function.Injective x.2
/-- Homomorphism into the source monoid. -/
noncomputable abbrev MulSourceIncoming (A : Type) [CommMonoid A] : Type 1 :=
  Σ d : MulMonoidIdentification, letI := d.2.2.1; letI := d.2.2.2.1; A →* d.1
noncomputable abbrev MulSourceIncomingBaseOf {A : Type} [CommMonoid A] (d : MulMonoidIdentification) (x : MulSourceIncoming A) : Prop := x.1 = d
/-- Homomorphism into the target monoid. -/
noncomputable abbrev MulTargetIncoming (A : Type) [CommMonoid A] : Type 1 :=
  Σ d : MulMonoidIdentification, letI := d.2.2.1; letI := d.2.2.2.1; A →* d.2.1
noncomputable abbrev MulTargetIncomingBaseOf {A : Type} [CommMonoid A] (d : MulMonoidIdentification) (x : MulTargetIncoming A) : Prop := x.1 = d
noncomputable abbrev MulIncomingHomForward {A : Type} [CommMonoid A] (x : MulSourceIncoming A) : MulTargetIncoming A := let d := x.1; letI := d.2.2.1; letI := d.2.2.2.1; ⟨d,(MulEquiv.monoidHomCongrRight (M := A) d.2.2.2.2) x.2⟩
noncomputable abbrev MulIncomingHomBack {A : Type} [CommMonoid A] (x : MulTargetIncoming A) : MulSourceIncoming A := let d := x.1; letI := d.2.2.1; letI := d.2.2.2.1; ⟨d,(MulEquiv.monoidHomCongrRightEquiv (M := A) (MulEquiv.symmEquiv d.1 d.2.1 d.2.2.2.2)) x.2⟩
noncomputable abbrev MulIncomingTransportInjective {A : Type} [CommMonoid A] (x : MulTargetIncoming A) : Prop := let d := x.1; letI := d.2.2.1; letI := d.2.2.2.1; Function.Injective x.2
/-- Isomorphism between additive commutative monoids. -/
noncomputable abbrev AddMonoidIdentification : Type 1 :=
  Σ X : Type, Σ Y : Type, Σ a : AddCommMonoid X, Σ b : AddCommMonoid Y, letI := a; letI := b; X ≃+ Y
/-- Homomorphism from the source monoid. -/
noncomputable abbrev AddSourceOutgoing (A : Type) [AddCommMonoid A] : Type 1 :=
  Σ d : AddMonoidIdentification, letI := d.2.2.1; letI := d.2.2.2.1; d.1 →+ A
noncomputable abbrev AddSourceOutgoingBaseOf {A : Type} [AddCommMonoid A] (d : AddMonoidIdentification) (x : AddSourceOutgoing A) : Prop := x.1 = d
/-- Homomorphism from the target monoid. -/
noncomputable abbrev AddTargetOutgoing (A : Type) [AddCommMonoid A] : Type 1 :=
  Σ d : AddMonoidIdentification, letI := d.2.2.1; letI := d.2.2.2.1; d.2.1 →+ A
noncomputable abbrev AddTargetOutgoingBaseOf {A : Type} [AddCommMonoid A] (d : AddMonoidIdentification) (x : AddTargetOutgoing A) : Prop := x.1 = d
noncomputable abbrev AddOutgoingHomForward {A : Type} [AddCommMonoid A] (x : AddSourceOutgoing A) : AddTargetOutgoing A := let d := x.1; letI := d.2.2.1; letI := d.2.2.2.1; ⟨d,(AddEquiv.addMonoidHomCongrLeft (N := A) d.2.2.2.2) x.2⟩
noncomputable abbrev AddOutgoingHomBack {A : Type} [AddCommMonoid A] (x : AddTargetOutgoing A) : AddSourceOutgoing A := let d := x.1; letI := d.2.2.1; letI := d.2.2.2.1; ⟨d,(AddEquiv.addMonoidHomCongrLeftEquiv (N := A) (AddEquiv.symmEquiv d.1 d.2.1 d.2.2.2.2)) x.2⟩
noncomputable abbrev AddOutgoingTransportInjective {A : Type} [AddCommMonoid A] (x : AddTargetOutgoing A) : Prop := let d := x.1; letI := d.2.2.1; letI := d.2.2.2.1; Function.Injective x.2
/-- Homomorphism into the source monoid. -/
noncomputable abbrev AddSourceIncoming (A : Type) [AddCommMonoid A] : Type 1 :=
  Σ d : AddMonoidIdentification, letI := d.2.2.1; letI := d.2.2.2.1; A →+ d.1
noncomputable abbrev AddSourceIncomingBaseOf {A : Type} [AddCommMonoid A] (d : AddMonoidIdentification) (x : AddSourceIncoming A) : Prop := x.1 = d
/-- Homomorphism into the target monoid. -/
noncomputable abbrev AddTargetIncoming (A : Type) [AddCommMonoid A] : Type 1 :=
  Σ d : AddMonoidIdentification, letI := d.2.2.1; letI := d.2.2.2.1; A →+ d.2.1
noncomputable abbrev AddTargetIncomingBaseOf {A : Type} [AddCommMonoid A] (d : AddMonoidIdentification) (x : AddTargetIncoming A) : Prop := x.1 = d
noncomputable abbrev AddIncomingHomForward {A : Type} [AddCommMonoid A] (x : AddSourceIncoming A) : AddTargetIncoming A := let d := x.1; letI := d.2.2.1; letI := d.2.2.2.1; ⟨d,(AddEquiv.addMonoidHomCongrRight (M := A) d.2.2.2.2) x.2⟩
noncomputable abbrev AddIncomingHomBack {A : Type} [AddCommMonoid A] (x : AddTargetIncoming A) : AddSourceIncoming A := let d := x.1; letI := d.2.2.1; letI := d.2.2.2.1; ⟨d,(AddEquiv.addMonoidHomCongrRightEquiv (M := A) (AddEquiv.symmEquiv d.1 d.2.1 d.2.2.2.2)) x.2⟩
noncomputable abbrev AddIncomingTransportInjective {A : Type} [AddCommMonoid A] (x : AddTargetIncoming A) : Prop := let d := x.1; letI := d.2.2.1; letI := d.2.2.2.1; Function.Injective x.2
/-- Choice of unital ring map. -/
noncomputable abbrev BundledRingMap (X Y : Type) [Ring X] [Ring Y] : Type :=
  X →+* Y
/-- Natural scalar algebra map. -/
noncomputable abbrev NatScalarRingMapData (X Y : Type) [Ring X] [Ring Y] : Type :=
  X →ₐ[ℕ] Y
noncomputable abbrev NatScalarRingMap {Y X : Type} [Ring X] [Ring Y] (f : BundledRingMap X Y) : NatScalarRingMapData X Y := (RingHom.equivNatAlgHom X Y) f
noncomputable abbrev NatScalarRingMapForget {Y X : Type} [Ring X] [Ring Y] (f : NatScalarRingMapData X Y) : BundledRingMap X Y := (RingHom.equivNatAlgHom X Y).symm f
noncomputable abbrev NatScalarRingMapInjective {Y X : Type} [Ring X] [Ring Y] (x : NatScalarRingMapData X Y) : Prop := Function.Injective x
/-- Natural scalar algebra isomorphism. -/
noncomputable abbrev NatScalarRingIsoData (X Y : Type) [Ring X] [Ring Y] : Type :=
  X ≃ₐ[ℕ] Y
noncomputable abbrev NatScalarRingIso {Y X : Type} [Ring X] [Ring Y] (f : ChosenRingEquiv X Y) : NatScalarRingIsoData X Y := (RingEquiv.equivNatAlgEquiv X Y) f
noncomputable abbrev NatScalarRingIsoForget {Y X : Type} [Ring X] [Ring Y] (f : NatScalarRingIsoData X Y) : ChosenRingEquiv X Y := (RingEquiv.equivNatAlgEquiv X Y).symm f
noncomputable abbrev NatScalarRingIsoInjective {Y X : Type} [Ring X] [Ring Y] (x : NatScalarRingIsoData X Y) : Prop := Function.Injective x
/-- Integer scalar algebra map. -/
noncomputable abbrev IntScalarRingMapData (X Y : Type) [Ring X] [Ring Y] : Type :=
  X →ₐ[ℤ] Y
noncomputable abbrev IntScalarRingMap {Y X : Type} [Ring X] [Ring Y] (f : BundledRingMap X Y) : IntScalarRingMapData X Y := (RingHom.equivIntAlgHom X Y) f
noncomputable abbrev IntScalarRingMapForget {Y X : Type} [Ring X] [Ring Y] (f : IntScalarRingMapData X Y) : BundledRingMap X Y := (RingHom.equivIntAlgHom X Y).symm f
noncomputable abbrev IntScalarRingMapInjective {Y X : Type} [Ring X] [Ring Y] (x : IntScalarRingMapData X Y) : Prop := Function.Injective x
/-- Integer scalar algebra isomorphism. -/
noncomputable abbrev IntScalarRingIsoData (X Y : Type) [Ring X] [Ring Y] : Type :=
  X ≃ₐ[ℤ] Y
noncomputable abbrev IntScalarRingIso {Y X : Type} [Ring X] [Ring Y] (f : ChosenRingEquiv X Y) : IntScalarRingIsoData X Y := (RingEquiv.equivIntAlgEquiv X Y) f
noncomputable abbrev IntScalarRingIsoForget {Y X : Type} [Ring X] [Ring Y] (f : IntScalarRingIsoData X Y) : ChosenRingEquiv X Y := (RingEquiv.equivIntAlgEquiv X Y).symm f
noncomputable abbrev IntScalarRingIsoInjective {Y X : Type} [Ring X] [Ring Y] (x : IntScalarRingIsoData X Y) : Prop := Function.Injective x
/-- Choice of field homomorphism. -/
noncomputable abbrev BundledCharZeroFieldMap (X Y : Type) [Field X] [Field Y] : Type :=
  X →+* Y
/-- Choice of field isomorphism. -/
noncomputable abbrev BundledCharZeroFieldIso (X Y : Type) [Field X] [Field Y] : Type :=
  X ≃+* Y
/-- Rational algebra map. -/
noncomputable abbrev RatScalarRingMapData (X Y : Type) [Field X] [CharZero X] [Field Y] [CharZero Y] : Type :=
  X →ₐ[ℚ] Y
noncomputable abbrev RatScalarRingMap {Y X : Type} [Field X] [CharZero X] [Field Y] [CharZero Y] (f : BundledCharZeroFieldMap X Y) : RatScalarRingMapData X Y := (RingHom.equivRatAlgHom X Y) f
noncomputable abbrev RatScalarRingMapForget {Y X : Type} [Field X] [CharZero X] [Field Y] [CharZero Y] (f : RatScalarRingMapData X Y) : BundledCharZeroFieldMap X Y := (RingHom.equivRatAlgHom X Y).symm f
noncomputable abbrev RatScalarRingMapInjective {Y X : Type} [Field X] [CharZero X] [Field Y] [CharZero Y] (x : RatScalarRingMapData X Y) : Prop := Function.Injective x
/-- Rational algebra isomorphism. -/
noncomputable abbrev RatScalarRingIsoData (X Y : Type) [Field X] [CharZero X] [Field Y] [CharZero Y] : Type :=
  X ≃ₐ[ℚ] Y
noncomputable abbrev RatScalarRingIso {Y X : Type} [Field X] [CharZero X] [Field Y] [CharZero Y] (f : BundledCharZeroFieldIso X Y) : RatScalarRingIsoData X Y := (RingEquiv.equivRatAlgEquiv X Y) f
noncomputable abbrev RatScalarRingIsoForget {Y X : Type} [Field X] [CharZero X] [Field Y] [CharZero Y] (f : RatScalarRingIsoData X Y) : BundledCharZeroFieldIso X Y := (RingEquiv.equivRatAlgEquiv X Y).symm f
noncomputable abbrev RatScalarRingIsoInjective {Y X : Type} [Field X] [CharZero X] [Field Y] [CharZero Y] (x : RatScalarRingIsoData X Y) : Prop := Function.Injective x
/-- Object of the category of integer algebras. -/
noncomputable abbrev IntegerAlgebraObject : Type 1 :=
  AlgCat.{0} ℤ
noncomputable abbrev RingAsIntegralAlgebra (x : LZRingCatOf) : IntegerAlgebraObject := AlgCat.intEquivalence.inverse.obj x
noncomputable abbrev IntegralAlgebraAsRing (x : IntegerAlgebraObject) : LZRingCatOf := AlgCat.intEquivalence.functor.obj x
noncomputable abbrev PlainGroupInAdditiveNotation (x : LZGrpCatOf) : JFAddGrpCatOf := groupAddGroupEquivalence.functor.obj x
noncomputable abbrev PlainGroupInMultiplicativeNotation (x : JFAddGrpCatOf) : LZGrpCatOf := groupAddGroupEquivalence.inverse.obj x
noncomputable abbrev CommutativeGroupInAdditiveNotation (x : JFCommGrpCatOf) : LZAddCommGrpCatOf := commGroupAddCommGroupEquivalence.functor.obj x
noncomputable abbrev CommutativeGroupInMultiplicativeNotation (x : LZAddCommGrpCatOf) : JFCommGrpCatOf := commGroupAddCommGroupEquivalence.inverse.obj x
noncomputable abbrev ModuleArrowDomain {R : Type} [Ring R] [TopologicalSpace R] (f : CategoricalTopModule R) : JFTopModuleCatOf R := f.1
noncomputable abbrev ModuleArrowTarget {R : Type} [Ring R] [TopologicalSpace R] (f : CategoricalTopModule R) : JFTopModuleCatOf R := f.2.1
noncomputable abbrev TopModuleAsModule {R : Type} [Ring R] [TopologicalSpace R] (x : JFTopModuleCatOf R) : JFModuleCatOf R := x.toModuleCat
/-- Marked system of outgoing linear maps. -/
noncomputable abbrev InductionMapSystem (R : Type) [Ring R] [TopologicalSpace R] : Type 1 :=
  Σ I : Type, Σ X : I → JFTopModuleCatOf R, Σ M : JFModuleCatOf R, I × (∀ i, Quiver.Hom M (X i).toModuleCat)
noncomputable abbrev InductionObject {R : Type} [Ring R] [TopologicalSpace R] (d : InductionMapSystem R) : JFTopModuleCatOf R := TopModuleCat.induced (X := d.2.1) (M := d.2.2.1) d.2.2.2.2
noncomputable abbrev InductionArrow {R : Type} [Ring R] [TopologicalSpace R] (d : InductionMapSystem R) : CategoricalTopModule R := ⟨TopModuleCat.induced (X := d.2.1) (M := d.2.2.1) d.2.2.2.2,d.2.1 d.2.2.2.1,TopModuleCat.fromInduced (X := d.2.1) (M := d.2.2.1) d.2.2.2.2 d.2.2.2.1⟩
noncomputable abbrev InductionAdjoint {R : Type} [Ring R] [TopologicalSpace R] (x : JFModuleCatOf R) : JFTopModuleCatOf R := (TopModuleCat.withModuleTopology R).obj x
noncomputable abbrev InductionComparison {R : Type} [Ring R] [TopologicalSpace R] (x : JFTopModuleCatOf R) : CategoricalTopModule R := ⟨(TopModuleCat.withModuleTopology R).obj x.toModuleCat,x,(TopModuleCat.withModuleTopologyAdj R).counit.app x⟩
/-- Marked system of incoming linear maps. -/
noncomputable abbrev CoinductionMapSystem (R : Type) [Ring R] [TopologicalSpace R] : Type 1 :=
  Σ I : Type, Σ X : I → JFTopModuleCatOf R, Σ M : JFModuleCatOf R, I × (∀ i, Quiver.Hom (X i).toModuleCat M)
noncomputable abbrev CoinductionObject {R : Type} [Ring R] [TopologicalSpace R] (d : CoinductionMapSystem R) : JFTopModuleCatOf R := TopModuleCat.coinduced (X := d.2.1) (M := d.2.2.1) d.2.2.2.2
noncomputable abbrev CoinductionArrow {R : Type} [Ring R] [TopologicalSpace R] (d : CoinductionMapSystem R) : CategoricalTopModule R := ⟨d.2.1 d.2.2.2.1,TopModuleCat.coinduced (X := d.2.1) (M := d.2.2.1) d.2.2.2.2,TopModuleCat.toCoinduced (X := d.2.1) (M := d.2.2.1) d.2.2.2.2 d.2.2.2.1⟩
noncomputable abbrev CoinductionAdjoint {R : Type} [Ring R] [TopologicalSpace R] (x : JFModuleCatOf R) : JFTopModuleCatOf R := (TopModuleCat.indiscrete R).obj x
noncomputable abbrev CoinductionComparison {R : Type} [Ring R] [TopologicalSpace R] (x : JFTopModuleCatOf R) : CategoricalTopModule R := ⟨x,(TopModuleCat.indiscrete R).obj x.toModuleCat,(TopModuleCat.indiscreteAdj R).unit.app x⟩
/-- Module localization arrow. -/
noncomputable abbrev ModuleFractionArrow (R : Type) [CommRing R] : Type 1 :=
  Σ _S : Submonoid R, Σ M N : ModuleCat.{0} R, Quiver.Hom M N
/-- Original source vector. -/
noncomputable abbrev ModuleFractionSource (R : Type) [CommRing R] : Type 1 :=
  Σ d : ModuleFractionArrow R, ↥(d.2.1)
noncomputable abbrev ModuleFractionSourceBaseOf {R : Type} [CommRing R] (d : ModuleFractionArrow R) (x : ModuleFractionSource R) : Prop := x.1 = d
/-- Original target vector. -/
noncomputable abbrev ModuleFractionTarget (R : Type) [CommRing R] : Type 1 :=
  Σ d : ModuleFractionArrow R, ↥(d.2.2.1)
noncomputable abbrev ModuleFractionTargetBaseOf {R : Type} [CommRing R] (d : ModuleFractionArrow R) (x : ModuleFractionTarget R) : Prop := x.1 = d
/-- Localized source vector. -/
noncomputable abbrev LocalizedArrowSource (R : Type) [CommRing R] : Type 1 :=
  Σ d : ModuleFractionArrow R, ↥((ModuleCat.localizedModuleFunctor d.1).obj d.2.1)
noncomputable abbrev LocalizedArrowSourceBaseOf {R : Type} [CommRing R] (d : ModuleFractionArrow R) (x : LocalizedArrowSource R) : Prop := x.1 = d
/-- Localized target vector. -/
noncomputable abbrev LocalizedArrowTarget (R : Type) [CommRing R] : Type 1 :=
  Σ d : ModuleFractionArrow R, ↥(d.2.2.1.localizedModule d.1)
noncomputable abbrev LocalizedArrowTargetBaseOf {R : Type} [CommRing R] (d : ModuleFractionArrow R) (x : LocalizedArrowTarget R) : Prop := x.1 = d
noncomputable abbrev OriginalArrowValue {R : Type} [CommRing R] (x : ModuleFractionSource R) : ModuleFractionTarget R := let d := x.1; ⟨d,d.2.2.2.hom x.2⟩
noncomputable abbrev LocalizedSourceValue {R : Type} [CommRing R] (x : ModuleFractionSource R) : LocalizedArrowSource R := let d := x.1; ⟨d,d.2.1.localizedModuleMkLinearMap d.1 x.2⟩
noncomputable abbrev LocalizedTargetValue {R : Type} [CommRing R] (x : ModuleFractionTarget R) : LocalizedArrowTarget R := let d := x.1; ⟨d,d.2.2.1.localizedModuleMkLinearMap d.1 x.2⟩
noncomputable abbrev LocalizedArrowValue {R : Type} [CommRing R] (x : LocalizedArrowSource R) : LocalizedArrowTarget R := let d := x.1; ⟨d,(ModuleCat.localizedModuleMap d.1 d.2.2.2).hom x.2⟩
noncomputable abbrev LocalizedSourceZero {R : Type} [CommRing R] (x : LocalizedArrowSource R) : Prop := x.2 = 0
noncomputable abbrev LocalizedTargetZero {R : Type} [CommRing R] (x : LocalizedArrowTarget R) : Prop := x.2 = 0
/-- Comonoid in the module category. -/
noncomputable abbrev ModuleComonoid (R : Type) [CommRing R] : Type 1 :=
  CategoryTheory.Comon (ModuleCat.{0} R)
noncomputable abbrev ModuleComonoidFromCoalgebra {R : Type} [CommRing R] (x : JFCoalgCatOf R) : ModuleComonoid R := CoalgCat.toComonObj x
noncomputable abbrev ModuleComonoidToCoalgebra {R : Type} [CommRing R] (x : ModuleComonoid R) : JFCoalgCatOf R := CoalgCat.ofComonObj x.X
/-- Isomorphism in the coalgebra category. -/
noncomputable abbrev CoalgCategoryIso (R : Type) [CommRing R] : Type 1 :=
  Σ X Y : CoalgCat.{0} R, CategoryTheory.Iso X Y
/-- Isomorphism of module comonoids. -/
noncomputable abbrev ComonoidCategoryIso (R : Type) [CommRing R] : Type 1 :=
  Σ X Y : ModuleComonoid R, CategoryTheory.Iso X Y
noncomputable abbrev BundledCoalgEquiv {R : Type} [CommRing R] (x : ChosenCoalgebraIso R) : CoalgCategoryIso R := ⟨x.1,x.2.1,CoalgEquiv.toCoalgIso x.2.2⟩
noncomputable abbrev ModuleComonoidMapIso {R : Type} [CommRing R] (x : CoalgCategoryIso R) : ComonoidCategoryIso R := let F := CoalgCat.toComon R; ⟨F.obj x.1,F.obj x.2.1,F.mapIso x.2.2⟩
noncomputable abbrev ModuleCoalgebraMapIso {R : Type} [CommRing R] (x : ComonoidCategoryIso R) : CoalgCategoryIso R := let F := CoalgCat.ofComon R; ⟨F.obj x.1,F.obj x.2.1,F.mapIso x.2.2⟩
noncomputable abbrev CoalgebraUnitIso {R : Type} [CommRing R] (x : JFCoalgCatOf R) : CoalgCategoryIso R := ⟨x,_,(CoalgCat.comonEquivalence R).unitIso.app x⟩
noncomputable abbrev CoalgebraIsoCodomain {R : Type} [CommRing R] (x : CoalgCategoryIso R) : JFCoalgCatOf R := x.2.1
noncomputable abbrev CoalgIsoBijection {R : Type} [CommRing R] (x : CoalgCategoryIso R) : Prop := Function.Bijective x.2.2.hom.1
/-- Cogroup in commutative algebras. -/
noncomputable abbrev AlgebraCogroupObject (R : Type) [CommRing R] : Type 1 :=
  Opposite (CategoryTheory.Grp (Opposite (CommAlgCat.{0} R)))
noncomputable abbrev AssociatedCogroup {R : Type} [CommRing R] (x : JFCommHopfAlgCatOf R) : AlgebraCogroupObject R := (commHopfAlgCatEquivCogrpCommAlgCat R).functor.obj x
noncomputable abbrev ReconstructedCogroup {R : Type} [CommRing R] (x : AlgebraCogroupObject R) : JFCommHopfAlgCatOf R := (commHopfAlgCatEquivCogrpCommAlgCat R).inverse.obj x
/-- Categorical isomorphism of commutative hopf algebras. -/
noncomputable abbrev AlgebraCogroupIso (R : Type) [CommRing R] : Type 1 :=
  Σ X Y : JFCommHopfAlgCatOf R, CategoryTheory.Iso X Y
noncomputable abbrev CategoricalCogroupComparison {R : Type} [CommRing R] (x : JFCommHopfAlgCatOf R) : AlgebraCogroupIso R := ⟨x,_, (commHopfAlgCatEquivCogrpCommAlgCat R).unitIso.app x⟩
noncomputable abbrev ComparisonCogroupObject {R : Type} [CommRing R] (x : AlgebraCogroupIso R) : JFCommHopfAlgCatOf R := x.2.1
/-- Comonoid in commutative algebras. -/
noncomputable abbrev AlgebraComonoidObject (R : Type) [CommRing R] : Type 1 :=
  Opposite (CategoryTheory.Mon (Opposite (CommAlgCat.{0} R)))
noncomputable abbrev AssociatedComonoid {R : Type} [CommRing R] (x : JFCommBialgCatOf R) : AlgebraComonoidObject R := (commBialgCatEquivComonCommAlgCat R).functor.obj x
noncomputable abbrev ReconstructedComonoid {R : Type} [CommRing R] (x : AlgebraComonoidObject R) : JFCommBialgCatOf R := (commBialgCatEquivComonCommAlgCat R).inverse.obj x
/-- Categorical isomorphism of commutative bialgebras. -/
noncomputable abbrev AlgebraComonoidIso (R : Type) [CommRing R] : Type 1 :=
  Σ X Y : JFCommBialgCatOf R, CategoryTheory.Iso X Y
noncomputable abbrev CategoricalComonoidComparison {R : Type} [CommRing R] (x : JFCommBialgCatOf R) : AlgebraComonoidIso R := ⟨x,_, (commBialgCatEquivComonCommAlgCat R).unitIso.app x⟩
noncomputable abbrev ComparisonComonoidObject {R : Type} [CommRing R] (x : AlgebraComonoidIso R) : JFCommBialgCatOf R := x.2.1
/-- Object of the category of commutative rings. -/
noncomputable abbrev AlgebraUnderObject (R : Type) [CommRing R] : Type 1 :=
  CategoryTheory.Under (CommRingCat.of R)
noncomputable abbrev AssociatedUnder {R : Type} [CommRing R] (x : JFCommAlgCatOf R) : AlgebraUnderObject R := (commAlgCatEquivUnder (CommRingCat.of R)).functor.obj x
noncomputable abbrev ReconstructedUnder {R : Type} [CommRing R] (x : AlgebraUnderObject R) : JFCommAlgCatOf R := (commAlgCatEquivUnder (CommRingCat.of R)).inverse.obj x
/-- Categorical isomorphism of commutative algebras. -/
noncomputable abbrev AlgebraUnderIso (R : Type) [CommRing R] : Type 1 :=
  Σ X Y : JFCommAlgCatOf R, CategoryTheory.Iso X Y
noncomputable abbrev CategoricalUnderComparison {R : Type} [CommRing R] (x : JFCommAlgCatOf R) : AlgebraUnderIso R := ⟨x,_, (commAlgCatEquivUnder (CommRingCat.of R)).unitIso.app x⟩
noncomputable abbrev ComparisonUnderObject {R : Type} [CommRing R] (x : AlgebraUnderIso R) : JFCommAlgCatOf R := x.2.1
/-- Monoid map into the monoid algebra. -/
noncomputable abbrev UniversalMonoidMap : Type 1 :=
  Σ R : CommRingCat.{0}, Σ M : CommMonCat.{0}, Quiver.Hom M ((CategoryTheory.forget₂ CommRingCat CommMonCat).obj ((CommRingCat.monoidAlgebra R).obj M).right)
noncomputable abbrev MonoidAlgebraUnit (M : JFCommMonCatOf) (R : LZCommRingCatOf) : UniversalMonoidMap := ⟨R,M,(CommRingCat.monoidAlgebraAdj R).unit.app M⟩
noncomputable abbrev IntegralMonoidAlgebraUnit (M : JFCommMonCatOf) : UniversalMonoidMap := ⟨CommRingCat.of ℤ,M,(CommRingCat.forget₂Adj CommRingCat.zIsInitial).unit.app M⟩
noncomputable abbrev CategoricalMonoidAlgebra (M : JFCommMonCatOf) (R : LZCommRingCatOf) : LZCommRingCatOf := ((CommRingCat.monoidAlgebra R).obj M).right
noncomputable abbrev MonoidAlgebraRecipient (x : UniversalMonoidMap) : LZCommRingCatOf := let R := x.1; let M := x.2.1; ((CommRingCat.monoidAlgebra R).obj M).right
noncomputable abbrev MonoidAlgebraSource (x : UniversalMonoidMap) : JFCommMonCatOf := x.2.1
/-- Linear equivalence between finitely generated modules. -/
noncomputable abbrev FiniteModuleEquivalence (R : Type) [CommRing R] : Type 1 :=
  Σ X Y : FGModuleCat.{0} R, X ≃ₗ[R] Y
noncomputable abbrev FiniteModuleInverse {R : Type} [CommRing R] (x : FiniteModuleEquivalence R) : FiniteModuleEquivalence R := ⟨x.2.1,x.1,LinearEquiv.symmEquiv x.2.2⟩
/-- Isomorphism in the category of finitely generated modules. -/
noncomputable abbrev CategoricalFGIso (R : Type) [CommRing R] : Type 1 :=
  Σ X Y : FGModuleCat.{0} R, CategoryTheory.Iso X Y
noncomputable abbrev AssociatedFGIso {R : Type} [CommRing R] (x : FiniteModuleEquivalence R) : CategoricalFGIso R := ⟨_,_,LinearEquiv.toFGModuleCatIso x.2.2⟩
noncomputable abbrev InverseFGIso {R : Type} [CommRing R] (x : CategoricalFGIso R) : CategoricalFGIso R := ⟨x.2.1,x.1,x.2.2.symm⟩
/-- Isomorphism in the category of semimodules. -/
noncomputable abbrev CategoricalSemiIso (R : Type) [CommRing R] : Type 1 :=
  Σ X Y : SemimoduleCat.{0} R, CategoryTheory.Iso X Y
noncomputable abbrev AssociatedSemiIso {R : Type} [CommRing R] (x : FiniteModuleEquivalence R) : CategoricalSemiIso R := ⟨_,_,LinearEquiv.toModuleIsoₛ x.2.2⟩
noncomputable abbrev InverseSemiIso {R : Type} [CommRing R] (x : CategoricalSemiIso R) : CategoricalSemiIso R := ⟨x.2.1,x.1,x.2.2.symm⟩
/-- Linear map from the source module. -/
noncomputable abbrev FGSourceLeftMap (R : Type) [CommRing R] : Type 1 :=
  Σ d : FiniteModuleEquivalence R, Σ Z : ModuleCat.{0} R, d.1 →ₗ[R] Z
noncomputable abbrev FGSourceLeftMapBaseOf {R : Type} [CommRing R] (d : FiniteModuleEquivalence R) (x : FGSourceLeftMap R) : Prop := x.1 = d
/-- Linear map from the target module. -/
noncomputable abbrev FGTargetLeftMap (R : Type) [CommRing R] : Type 1 :=
  Σ d : FiniteModuleEquivalence R, Σ Z : ModuleCat.{0} R, d.2.1 →ₗ[R] Z
noncomputable abbrev FGTargetLeftMapBaseOf {R : Type} [CommRing R] (d : FiniteModuleEquivalence R) (x : FGTargetLeftMap R) : Prop := x.1 = d
noncomputable abbrev FGForwardLeft {R : Type} [CommRing R] (x : FGSourceLeftMap R) : FGTargetLeftMap R := let d := x.1; ⟨d,x.2.1,(LinearEquiv.congrLeft (M := ↥x.2.1) R d.2.2) x.2.2⟩
noncomputable abbrev FGReverseLeft {R : Type} [CommRing R] (x : FGTargetLeftMap R) : FGSourceLeftMap R := let d := x.1; ⟨d,x.2.1,(LinearEquiv.congrLeft (M := ↥x.2.1) R d.2.2).symm x.2.2⟩
noncomputable abbrev FGLeftInjective {R : Type} [CommRing R] (x : FGSourceLeftMap R) : Prop := Function.Injective x.2.2
/-- Linear map into the source module. -/
noncomputable abbrev FGSourceRightMap (R : Type) [CommRing R] : Type 1 :=
  Σ d : FiniteModuleEquivalence R, Σ Z : ModuleCat.{0} R, Z →ₗ[R] d.1
noncomputable abbrev FGSourceRightMapBaseOf {R : Type} [CommRing R] (d : FiniteModuleEquivalence R) (x : FGSourceRightMap R) : Prop := x.1 = d
/-- Linear map into the target module. -/
noncomputable abbrev FGTargetRightMap (R : Type) [CommRing R] : Type 1 :=
  Σ d : FiniteModuleEquivalence R, Σ Z : ModuleCat.{0} R, Z →ₗ[R] d.2.1
noncomputable abbrev FGTargetRightMapBaseOf {R : Type} [CommRing R] (d : FiniteModuleEquivalence R) (x : FGTargetRightMap R) : Prop := x.1 = d
noncomputable abbrev FGForwardRight {R : Type} [CommRing R] (x : FGSourceRightMap R) : FGTargetRightMap R := let d := x.1; ⟨d,x.2.1,(LinearEquiv.congrRight (M := ↥x.2.1) d.2.2) x.2.2⟩
noncomputable abbrev FGReverseRight {R : Type} [CommRing R] (x : FGTargetRightMap R) : FGSourceRightMap R := let d := x.1; ⟨d,x.2.1,(LinearEquiv.congrRight (M := ↥x.2.1) d.2.2).symm x.2.2⟩
noncomputable abbrev FGRightInjective {R : Type} [CommRing R] (x : FGSourceRightMap R) : Prop := Function.Injective x.2.2
/-- a permutation of each fibre of a family of sets -/
abbrev FibrewiseBijection : Type _ := Σ A : Type, Σ B : A → Type, ∀ a, Equiv.Perm (B a)
/-- a permutation of the disjoint union of an indexed family -/
abbrev TotalBijection : Type _ := Σ A : Type, Σ B : A → Type, Equiv.Perm (Sigma B)
noncomputable abbrev JoinFibrePermutations (x : FibrewiseBijection) : TotalBijection := ⟨x.1,x.2.1,Equiv.Perm.sigmaCongrRight x.2.2⟩
noncomputable abbrev ImageFibrePermutations (x : FibrewiseBijection) : TotalBijection := ⟨x.1,x.2.1,Equiv.Perm.sigmaCongrRightHom x.2.1 x.2.2⟩
noncomputable abbrev InvertFibrePermutations (x : FibrewiseBijection) : FibrewiseBijection := ⟨x.1,x.2.1,x.2.2⁻¹⟩
noncomputable abbrev InvertTotalPermutation (x : TotalBijection) : TotalBijection := ⟨x.1,x.2.1,x.2.2⁻¹⟩
abbrev CurryFamilyBase : Type 1 := Σ A : Type, Σ B : A → Type, (a : A) → B a → Type

/-- a section of a family indexed by dependent pairs -/
abbrev CurryFamilySource : Type _ := Σ z : CurryFamilyBase, ((x : Sigma z.2.1) → z.2.2 x.1 x.2)
/-- a family of sections indexed by the base -/
abbrev CurryFamilyTarget : Type _ := Σ z : CurryFamilyBase, ((a : z.1) → (b : z.2.1 a) → z.2.2 a b)
noncomputable abbrev CurryFamilyEquiv : CurryFamilySource ≃ CurryFamilyTarget := Equiv.sigmaCongrRight fun z => Equiv.piCurry z.2.2
noncomputable abbrev CurryFamilyForward (x : CurryFamilySource) : CurryFamilyTarget := CurryFamilyEquiv x
noncomputable abbrev CurryFamilyBackward (x : CurryFamilyTarget) : CurryFamilySource := CurryFamilyEquiv.symm x
abbrev TagProofBase : Type 1 := Σ A : Type, A → Prop

/-- an element labelled by a proof that it satisfies a predicate -/
abbrev TagProofSource : Type _ := Σ z : TagProofBase, (Σ a, PLift (z.2 a))
/-- an element of the corresponding subtype -/
abbrev TagProofTarget : Type _ := Σ z : TagProofBase, Subtype z.2
noncomputable abbrev TagProofEquiv : TagProofSource ≃ TagProofTarget := Equiv.sigmaCongrRight fun z => Equiv.sigmaPLiftEquivSubtype z.2
noncomputable abbrev TagProofForward (x : TagProofSource) : TagProofTarget := TagProofEquiv x
noncomputable abbrev TagProofBackward (x : TagProofTarget) : TagProofSource := TagProofEquiv.symm x
abbrev UniverseTagBase : Type 1 := Σ A : Type, A → Prop

/-- an element with a predicate witness lifted into the next universe -/
abbrev UniverseTagSource : Type _ := Σ z : UniverseTagBase, (Σ a, ULift.{1} (PLift (z.2 a)))
/-- the corresponding element of the subtype -/
abbrev UniverseTagTarget : Type _ := Σ z : UniverseTagBase, Subtype z.2
noncomputable abbrev UniverseTagEquiv : UniverseTagSource ≃ UniverseTagTarget := Equiv.sigmaCongrRight fun z => Equiv.sigmaULiftPLiftEquivSubtype z.2
noncomputable abbrev UniverseTagForward (x : UniverseTagSource) : UniverseTagTarget := UniverseTagEquiv x
noncomputable abbrev UniverseTagBackward (x : UniverseTagTarget) : UniverseTagSource := UniverseTagEquiv.symm x
/-- a set equipped with a filter -/
abbrev FilterOnCarrier : Type _ := Σ X : Type, Filter X
/-- an outer filter and a family of filters on the target set -/
abbrev FilterFamilyInput : Type _ := Σ A B : Type, Filter A × (A → Filter B)
noncomputable abbrev BindFamily (x : FilterFamilyInput) : FilterOnCarrier := let f := x.2.2.1; let g := x.2.2.2; ⟨x.2.1, Filter.bind f g⟩
noncomputable abbrev JoinFamily (x : FilterFamilyInput) : FilterOnCarrier := let f := x.2.2.1; let g := x.2.2.2; ⟨x.2.1, Filter.join (Filter.map g f)⟩
/-- a filter on each of two given sets -/
abbrev FilterPairInput : Type _ := Σ A B : Type, Filter A × Filter B
noncomputable abbrev CurryPair (x : FilterPairInput) : FilterOnCarrier := let f := x.2.2.1; let g := x.2.2.2; ⟨x.1 × x.2.1, Filter.curry f g⟩
noncomputable abbrev SliceBindPair (x : FilterPairInput) : FilterOnCarrier := let f := x.2.2.1; let g := x.2.2.2; ⟨x.1 × x.2.1, Filter.bind f (fun a => Filter.map (Prod.mk a) g)⟩
noncomputable abbrev CoprodPair (x : FilterPairInput) : FilterOnCarrier := let f := x.2.2.1; let g := x.2.2.2; ⟨x.1 × x.2.1, Filter.coprod f g⟩
noncomputable abbrev UpperPair (x : FilterPairInput) : FilterOnCarrier := let f := x.2.2.1; let g := x.2.2.2; ⟨x.1 × x.2.1, Filter.comap Prod.fst f ⊔ Filter.comap Prod.snd g⟩
/-- a filter and a set transformation into a second carrier -/
abbrev SetFilterInput : Type _ := Σ A B : Type, Filter A × (Set A → Set B)
noncomputable abbrev SetLift (x : SetFilterInput) : FilterOnCarrier := let f := x.2.2.1; let g := x.2.2.2; ⟨x.2.1, Filter.lift' f g⟩
noncomputable abbrev PrincipalLift (x : SetFilterInput) : FilterOnCarrier := let f := x.2.2.1; let g := x.2.2.2; ⟨x.2.1, Filter.lift f (Filter.principal ∘ g)⟩
/-- two filters with a binary operation from their carriers to another set -/
abbrev BinaryFilterInput : Type _ := Σ A B C : Type, Filter A × Filter B × (A → B → C)
/-- a filter and a function defined on its carrier -/
abbrev UnaryFilterInput : Type _ := Σ A B : Type, Filter A × (A → B)
/-- a target set with the resulting filter -/
abbrev FilterImageResult : Type _ := Σ C : Type, Filter C
noncomputable abbrev BinaryImageFilter (x : BinaryFilterInput) : FilterImageResult := ⟨x.2.2.1, Filter.map₂ x.2.2.2.2.2 x.2.2.2.1 x.2.2.2.2.1⟩
noncomputable abbrev ProductImageFilter (x : BinaryFilterInput) : FilterImageResult := ⟨x.2.2.1, Filter.map (Function.uncurry x.2.2.2.2.2) (x.2.2.2.1 ×ˢ x.2.2.2.2.1)⟩
noncomputable abbrev UnaryImageFilter (x : UnaryFilterInput) : FilterImageResult := ⟨x.2.1, Filter.map x.2.2.2 x.2.2.1⟩
noncomputable abbrev AppliedPureFilter (x : UnaryFilterInput) : FilterImageResult := ⟨x.2.1, Filter.seq (pure x.2.2.2) x.2.2.1⟩
section SupportPresentations
open scoped Classical
abbrev FiniteSupportGraphBase : Type 1 := Type

/-- a finitely supported family of natural numbers -/
abbrev FiniteSupportGraphSource : Type _ := Σ z : FiniteSupportGraphBase, (Π₀ _ : z, ℕ)
/-- a finite support and a positive value at each point of the support -/
abbrev FiniteSupportGraphTarget : Type _ := Σ z : FiniteSupportGraphBase, (Σ s : Finset z, ∀ _i : s, {m : ℕ // m ≠ 0})
noncomputable abbrev FiniteSupportGraphEquiv : FiniteSupportGraphSource ≃ FiniteSupportGraphTarget := Equiv.sigmaCongrRight fun z => DFinsupp.sigmaFinsetFunEquiv (β := fun _ : z => ℕ)
noncomputable abbrev FiniteSupportGraphForward (x : FiniteSupportGraphSource) : FiniteSupportGraphTarget := FiniteSupportGraphEquiv x
noncomputable abbrev FiniteSupportGraphBackward (x : FiniteSupportGraphTarget) : FiniteSupportGraphSource := FiniteSupportGraphEquiv.symm x
abbrev GivenSupportGraphBase : Type 1 := Σ A : Type, Finset A

/-- a finitely supported family with a prescribed support -/
abbrev GivenSupportGraphSource : Type _ := Σ z : GivenSupportGraphBase, {f : Π₀ _ : z.1, ℕ // f.support = z.2}
/-- a nonzero natural number at each point of the prescribed support -/
abbrev GivenSupportGraphTarget : Type _ := Σ z : GivenSupportGraphBase, (∀ _i : z.2, {m : ℕ // m ≠ 0})
noncomputable abbrev GivenSupportGraphEquiv : GivenSupportGraphSource ≃ GivenSupportGraphTarget := Equiv.sigmaCongrRight fun z => DFinsupp.subtypeSupportEqEquiv (β := fun _ : z.1 => ℕ) z.2
noncomputable abbrev GivenSupportGraphForward (x : GivenSupportGraphSource) : GivenSupportGraphTarget := GivenSupportGraphEquiv x
noncomputable abbrev GivenSupportGraphBackward (x : GivenSupportGraphTarget) : GivenSupportGraphSource := GivenSupportGraphEquiv.symm x
abbrev ChangeSparseBaseBase : Type 1 := Σ A B : Type, A ≃ B

/-- a finitely supported labelling with a chosen change of indices -/
abbrev ChangeSparseBaseSource : Type _ := Σ z : ChangeSparseBaseBase, (Π₀ _ : z.1, ℕ)
/-- the labelling on the target of the bijection -/
abbrev ChangeSparseBaseTarget : Type _ := Σ z : ChangeSparseBaseBase, (Π₀ _ : z.2.1, ℕ)
noncomputable abbrev ChangeSparseBaseEquiv : ChangeSparseBaseSource ≃ ChangeSparseBaseTarget := Equiv.sigmaCongrRight fun z => DFinsupp.equivCongrLeft (β := fun _ : z.1 => ℕ) z.2.2
noncomputable abbrev ChangeSparseBaseForward (x : ChangeSparseBaseSource) : ChangeSparseBaseTarget := ChangeSparseBaseEquiv x
noncomputable abbrev ChangeSparseBaseBackward (x : ChangeSparseBaseTarget) : ChangeSparseBaseSource := ChangeSparseBaseEquiv.symm x
end SupportPresentations
end Leanify.Types
