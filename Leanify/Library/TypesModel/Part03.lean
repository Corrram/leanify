import Leanify.Library.TypesModel.Base
import Leanify.Library.TypesModel.Part02

namespace Leanify.Types
variable {α β : Type}

section
open scoped TensorProduct Classical
variable (K : Type) [Field K]
abbrev JBFsValueOf := Σ V : ModuleCat.{0} K, V
structure JBFsTensorOf where
  I : Type
  J : Type
  X : ModuleCat.{0} K
  Y : ModuleCat.{0} K
  f : I →₀ X
  g : J →₀ Y
  i : I
  j : J
structure JBFsActionOf where
  I : Type
  J : Type
  V : ModuleCat.{0} K
  a : I →₀ K
  v : J →₀ V
  i : I
  j : J
structure JBFsProductOf where
  I : Type
  J : Type
  a : I →₀ K
  b : J →₀ K
  i : I
  j : J
variable {K}
noncomputable abbrev JBFsLeftOf (p : JBFsTensorOf K) : JBFsValueOf K :=
  ⟨ModuleCat.of K (p.X ⊗[K] p.Y),TensorProduct.finsuppLeft K K p.X p.Y p.I (p.f ⊗ₜ[K] p.g p.j) p.i⟩
noncomputable abbrev JBFsRightOf (p : JBFsTensorOf K) : JBFsValueOf K :=
  ⟨ModuleCat.of K (p.X ⊗[K] p.Y),TensorProduct.finsuppRight K K p.X p.Y p.J (p.f p.i ⊗ₜ[K] p.g) p.j⟩
noncomputable abbrev JBFsBothOf (p : JBFsTensorOf K) : JBFsValueOf K :=
  ⟨ModuleCat.of K (p.X ⊗[K] p.Y),finsuppTensorFinsupp K K p.X p.Y p.I p.J (p.f ⊗ₜ[K] p.g) (p.i,p.j)⟩
noncomputable abbrev JBFsPureOf (p : JBFsTensorOf K) : JBFsValueOf K :=
  ⟨ModuleCat.of K (p.X ⊗[K] p.Y),p.f p.i ⊗ₜ[K] p.g p.j⟩
noncomputable abbrev JBFsScalarLeftOf (p : JBFsActionOf K) : JBFsValueOf K :=
  ⟨p.V,TensorProduct.finsuppScalarLeft K p.V p.I (p.a ⊗ₜ[K] p.v p.j) p.i⟩
noncomputable abbrev JBFsScalarRightOf (p : JBFsActionOf K) : JBFsValueOf K :=
  ⟨p.V,TensorProduct.finsuppScalarRight K K p.V p.I (p.v p.j ⊗ₜ[K] p.a) p.i⟩
noncomputable abbrev JBFsLidOf (p : JBFsActionOf K) : JBFsValueOf K :=
  ⟨p.V,finsuppTensorFinsuppLid K p.V p.I p.J (p.a ⊗ₜ[K] p.v) (p.i,p.j)⟩
noncomputable abbrev JBFsRidOf (p : JBFsActionOf K) : JBFsValueOf K :=
  ⟨p.V,finsuppTensorFinsuppRid K p.V p.J p.I (p.v ⊗ₜ[K] p.a) (p.j,p.i)⟩
noncomputable abbrev JBFsScaledOf (p : JBFsActionOf K) : JBFsValueOf K :=
  ⟨p.V,p.a p.i • p.v p.j⟩
noncomputable abbrev JBFsProductEntryOf (p : JBFsProductOf K) : K :=
  finsuppTensorFinsupp' K p.I p.J (p.a ⊗ₜ[K] p.b) (p.i,p.j)
abbrev JBFsEntryProductOf (p : JBFsProductOf K) : K := p.a p.i * p.b p.j
abbrev JBFsPureZeroOf (p : JBFsProductOf K) : Prop :=
  JBFsProductEntryOf p = 0 ↔ p.a p.i = 0 ∨ p.b p.j = 0
end
section
variable (R : Type) [CommRing R]
abbrev JBPidBasisOf := Σ M : ModuleCat.{0} R, Σ n : ℕ, Module.Basis (Fin n) R M
structure JBPidSubmoduleOf where
  p : JBPidBasisOf R
  N : Submodule R p.1
structure JBPidInclusionOf where
  p : JBPidSubmoduleOf R
  L : Submodule R p.p.1
  h : L ≤ p.N
structure JBPidSpanOf where
  M : ModuleCat.{0} R
  n : ℕ
  f : Fin n → M
  independent : LinearIndependent R f
  N : Submodule R M
  h : N ≤ Submodule.span R (Set.range f)
structure JBPidTorsionFreeOf where
  M : ModuleCat.{0} R
  tf : Module.IsTorsionFree R M
  fg : Module.Finite R M
structure JBPidGeneratingOf where
  M : ModuleCat.{0} R
  tf : Module.IsTorsionFree R M
  n : ℕ
  f : Fin n → M
  spanning : Submodule.span R (Set.range f) = ⊤
structure JBPidFullOf where
  p : JBPidSubmoduleOf R
  full : Module.finrank R p.N = Module.finrank R p.p.1
structure JBPidIdealOf where
  S : Type
  [ring : CommRing S]
  [domain : IsDomain S]
  [alg : Algebra R S]
  n : ℕ
  b : Module.Basis (Fin n) R S
  I : Ideal S
  ne : I ≠ ⊥
attribute [local instance] JBPidIdealOf.ring JBPidIdealOf.domain JBPidIdealOf.alg
variable {R}
abbrev JBPidIndependentOf (p : JBPidBasisOf R) : Prop := LinearIndependent R p.2.2
variable [IsDomain R] [IsPrincipalIdealRing R]
noncomputable abbrev JBPidSubBasisOf (p : JBPidSubmoduleOf R) : JBPidBasisOf R :=
  ⟨ModuleCat.of R p.N,Submodule.basisOfPid p.p.2.2 p.N⟩
noncomputable abbrev JBPidLowerBasisOf (p : JBPidInclusionOf R) : JBPidBasisOf R :=
  ⟨ModuleCat.of R p.L,Submodule.basisOfPidOfLE p.h (Submodule.basisOfPid p.p.p.2.2 p.p.N).2⟩
noncomputable abbrev JBPidSpanBasisOf (p : JBPidSpanOf R) : JBPidBasisOf R :=
  ⟨ModuleCat.of R p.N,Submodule.basisOfPidOfLESpan p.independent p.h⟩
noncomputable abbrev JBPidTorsionBasisOf (p : JBPidTorsionFreeOf R) : JBPidBasisOf R :=
  let := p.tf
  let := p.fg
  ⟨p.M,Module.basisOfFiniteTypeTorsionFree' (R := R) (M := p.M)⟩
noncomputable abbrev JBPidGeneratedBasisOf (p : JBPidGeneratingOf R) : JBPidBasisOf R :=
  let := p.tf
  ⟨p.M,Module.basisOfFiniteTypeTorsionFree p.spanning⟩
noncomputable abbrev JBPidSmithBasisOf (p : JBPidSubmoduleOf R) : JBPidBasisOf R :=
  let b := Submodule.smithNormalForm p.p.2.2 p.N
  ⟨ModuleCat.of R p.N,b.1,b.2.bN⟩
noncomputable abbrev JBPidUpperSmithOf (p : JBPidInclusionOf R) : JBPidBasisOf R :=
  let b := Submodule.smithNormalFormOfLE p.p.p.2.2 p.L p.p.N p.h
  ⟨ModuleCat.of R p.p.N,b.1,b.2.2.bM⟩
abbrev JBPidFullSmithOf (p : JBPidFullOf R) : Prop :=
  ∀ i, (Submodule.smithNormalFormBotBasis p.p.p.2.2 p.full i : p.p.p.1) =
    Submodule.smithNormalFormCoeffs p.p.p.2.2 p.full i • Submodule.smithNormalFormTopBasis p.p.p.2.2 p.full i
abbrev JBPidFullNonzeroOf (p : JBPidFullOf R) : Prop :=
  ∀ i, Submodule.smithNormalFormCoeffs p.p.p.2.2 p.full i ≠ 0
abbrev JBPidIdealSmithOf (p : JBPidIdealOf R) : Prop :=
  ∀ i, (Ideal.selfBasis p.b p.I p.ne i : p.S) =
    Ideal.smithCoeffs p.b p.I p.ne i • Ideal.ringBasis p.b p.I p.ne i
abbrev JBPidIdealNonzeroOf (p : JBPidIdealOf R) : Prop :=
  ∀ i, Ideal.smithCoeffs p.b p.I p.ne i ≠ 0
end
section
open scoped TensorProduct
variable (R : Type) [CommRing R]
abbrev JBTensorBilinearOf := Σ M N P : ModuleCat.{0} R, M →ₗ[R] N →ₗ[R] P
abbrev JBTensorLinearOf := Σ M N P : ModuleCat.{0} R, M ⊗[R] N →ₗ[R] P
abbrev JBTensorAdditiveOf := Σ M N P : ModuleCat.{0} R, M ⊗[R] N →+ P
abbrev JBTensorArrowsOf := ModulePairMap R × ModulePairMap R
abbrev JBTensorOperatorOf := ModulePairMap R × ModuleCat.{0} R
abbrev JBTensorMarkedOpOf := Σ p : JBTensorOperatorOf R, p.2
variable {R}
noncomputable abbrev JBTensorLiftOf (p : JBTensorBilinearOf R) : JBTensorLinearOf R :=
  ⟨p.1,p.2.1,p.2.2.1,TensorProduct.lift p.2.2.2⟩
noncomputable abbrev JBTensorUncurryOf (p : JBTensorBilinearOf R) : JBTensorLinearOf R :=
  ⟨p.1,p.2.1,p.2.2.1,TensorProduct.uncurry (.id R) p.1 p.2.1 p.2.2.1 p.2.2.2⟩
noncomputable abbrev JBTensorCurryOf (p : JBTensorLinearOf R) : JBTensorBilinearOf R :=
  ⟨p.1,p.2.1,p.2.2.1,TensorProduct.curry p.2.2.2⟩
noncomputable abbrev JBTensorLinearCurryOf (p : JBTensorLinearOf R) : JBTensorBilinearOf R :=
  ⟨p.1,p.2.1,p.2.2.1,TensorProduct.lcurry (.id R) p.1 p.2.1 p.2.2.1 p.2.2.2⟩
noncomputable abbrev JBTensorAddLiftOf (p : JBTensorBilinearOf R) : JBTensorAdditiveOf R :=
  ⟨p.1,p.2.1,p.2.2.1,TensorProduct.liftAddHom
    (LinearMap.toAddMonoidHom'.comp p.2.2.2.toAddMonoidHom)
      (fun r m n => by change p.2.2.2 (r • m) n = p.2.2.2 m (r • n); simp)⟩
abbrev JBTensorForgetScalarOf (p : JBTensorLinearOf R) : JBTensorAdditiveOf R :=
  ⟨p.1,p.2.1,p.2.2.1,p.2.2.2.toAddMonoidHom⟩
abbrev JBTensorLiftUniqueOf (p : JBTensorBilinearOf R) : Prop :=
  ∀ g : p.1 ⊗[R] p.2.1 →ₗ[R] p.2.2.1,
    (∀ m n, g (m ⊗ₜ[R] n) = p.2.2.2 m n) → g = TensorProduct.lift p.2.2.2
noncomputable abbrev JBTensorArrowMapOf (p : JBTensorArrowsOf R) : ModulePairMap R :=
  ⟨ModuleCat.of R (p.1.1 ⊗[R] p.2.1),ModuleCat.of R (p.1.2.1 ⊗[R] p.2.2.1),
    TensorProduct.mapBilinear (.id R) p.1.1 p.2.1 p.1.2.1 p.2.2.1 p.1.2.2 p.2.2.2⟩
noncomputable abbrev JBTensorHomPairOf (p : JBTensorArrowsOf R) : ModulePairMap R :=
  ⟨ModuleCat.of R (p.1.1 ⊗[R] p.2.1),ModuleCat.of R (p.1.2.1 ⊗[R] p.2.2.1),
    TensorProduct.homTensorHomMap (.id R) p.1.1 p.2.1 p.1.2.1 p.2.2.1 (p.1.2.2 ⊗ₜ[R] p.2.2.2)⟩
noncomputable abbrev JBTensorArrowLeftOf (p : JBTensorOperatorOf R) : ModulePairMap R :=
  ⟨ModuleCat.of R (p.2 ⊗[R] p.1.1),ModuleCat.of R (p.2 ⊗[R] p.1.2.1),
    LinearMap.lTensorHom p.2 p.1.2.2⟩
noncomputable abbrev JBTensorArrowRightOf (p : JBTensorOperatorOf R) : ModulePairMap R :=
  ⟨ModuleCat.of R (p.1.1 ⊗[R] p.2),ModuleCat.of R (p.1.2.1 ⊗[R] p.2),
    LinearMap.rTensorHom p.2 p.1.2.2⟩
abbrev JBTensorIdentityLeftOf (p : JBTensorOperatorOf R) : JBTensorArrowsOf R :=
  (⟨p.2,p.2,LinearMap.id⟩,p.1)
abbrev JBTensorIdentityRightOf (p : JBTensorOperatorOf R) : JBTensorArrowsOf R :=
  (p.1,⟨p.2,p.2,LinearMap.id⟩)
abbrev JBTensorMarkedLeftOf (p : JBTensorMarkedOpOf R) : Prop :=
  ∀ x, TensorProduct.lTensorHomToHomLTensor (.id R) p.1.1.1 p.1.2 p.1.1.2.1
    (p.2 ⊗ₜ[R] p.1.1.2.2) x = p.2 ⊗ₜ[R] p.1.1.2.2 x
abbrev JBTensorMarkedRightOf (p : JBTensorMarkedOpOf R) : Prop :=
  ∀ x, TensorProduct.rTensorHomToHomRTensor (.id R) p.1.1.1 p.1.1.2.1 p.1.2
    (p.1.1.2.2 ⊗ₜ[R] p.2) x = p.1.1.2.2 x ⊗ₜ[R] p.2
end
section
open scoped TensorProduct
variable (R : Type) [CommRing R]
abbrev JBRingModuleIsoOf := Σ M N : ModuleCat.{0} R, M ≃ₗ[R] N
structure JBExactTensorOf where
  M : ModuleCat.{0} R
  N : ModuleCat.{0} R
  P : ModuleCat.{0} R
  Q : ModuleCat.{0} R
  f : M →ₗ[R] N
  g : N →ₗ[R] P
  exactness : Function.Exact f g
  surjective : Function.Surjective g
structure JBExactSectionOf where
  p : JBExactTensorOf R
  h : p.P → p.N
  right : Function.RightInverse h p.g
variable {R}
abbrev JBRingModuleInverseOf (p : JBRingModuleIsoOf R) : ModulePairMap R :=
  ⟨p.2.1,p.1,p.2.2.symm.toLinearMap⟩
abbrev JBRingModuleForwardOf (p : JBRingModuleIsoOf R) : ModulePairMap R :=
  ⟨p.1,p.2.1,p.2.2.toLinearMap⟩
abbrev JBExactForgetOf (p : JBExactSectionOf R) : JBExactTensorOf R := p.p
noncomputable abbrev JBExactLeftOf (p : JBExactTensorOf R) : JBRingModuleIsoOf R :=
  ⟨ModuleCat.of R ((p.Q ⊗[R] p.N) ⧸ LinearMap.range (p.f.lTensor p.Q)),ModuleCat.of R (p.Q ⊗[R] p.P),
    lTensor.equiv p.Q p.exactness p.surjective⟩
noncomputable abbrev JBExactLeftInverseOf (p : JBExactTensorOf R) : ModulePairMap R :=
  ⟨ModuleCat.of R (p.Q ⊗[R] p.P),ModuleCat.of R ((p.Q ⊗[R] p.N) ⧸ LinearMap.range (p.f.lTensor p.Q)),
    lTensor.inverse p.Q p.exactness p.surjective⟩
noncomputable abbrev JBExactLeftSectionOf (d : JBExactSectionOf R) : JBRingModuleIsoOf R :=
  let p := d.p
  ⟨ModuleCat.of R ((p.Q ⊗[R] p.N) ⧸ LinearMap.range (p.f.lTensor p.Q)),ModuleCat.of R (p.Q ⊗[R] p.P),
    lTensor.linearEquiv_of_rightInverse p.Q p.exactness d.right⟩
noncomputable abbrev JBExactLeftSectionInverseOf (d : JBExactSectionOf R) : ModulePairMap R :=
  let p := d.p
  ⟨ModuleCat.of R (p.Q ⊗[R] p.P),ModuleCat.of R ((p.Q ⊗[R] p.N) ⧸ LinearMap.range (p.f.lTensor p.Q)),
    lTensor.inverse_of_rightInverse p.Q p.exactness d.right⟩
abbrev JBExactLeftPreservedOf (p : JBExactTensorOf R) : Prop :=
  Function.Exact (p.f.lTensor p.Q) (p.g.lTensor p.Q)
noncomputable abbrev JBExactRightOf (p : JBExactTensorOf R) : JBRingModuleIsoOf R :=
  ⟨ModuleCat.of R ((p.N ⊗[R] p.Q) ⧸ LinearMap.range (p.f.rTensor p.Q)),ModuleCat.of R (p.P ⊗[R] p.Q),
    rTensor.equiv p.Q p.exactness p.surjective⟩
noncomputable abbrev JBExactRightInverseOf (p : JBExactTensorOf R) : ModulePairMap R :=
  ⟨ModuleCat.of R (p.P ⊗[R] p.Q),ModuleCat.of R ((p.N ⊗[R] p.Q) ⧸ LinearMap.range (p.f.rTensor p.Q)),
    rTensor.inverse p.Q p.exactness p.surjective⟩
noncomputable abbrev JBExactRightSectionOf (d : JBExactSectionOf R) : JBRingModuleIsoOf R :=
  let p := d.p
  ⟨ModuleCat.of R ((p.N ⊗[R] p.Q) ⧸ LinearMap.range (p.f.rTensor p.Q)),ModuleCat.of R (p.P ⊗[R] p.Q),
    rTensor.linearEquiv_of_rightInverse p.Q p.exactness d.right⟩
noncomputable abbrev JBExactRightSectionInverseOf (d : JBExactSectionOf R) : ModulePairMap R :=
  let p := d.p
  ⟨ModuleCat.of R (p.P ⊗[R] p.Q),ModuleCat.of R ((p.N ⊗[R] p.Q) ⧸ LinearMap.range (p.f.rTensor p.Q)),
    rTensor.inverse_of_rightInverse p.Q p.exactness d.right⟩
abbrev JBExactRightPreservedOf (p : JBExactTensorOf R) : Prop :=
  Function.Exact (p.f.rTensor p.Q) (p.g.rTensor p.Q)
end
section
open scoped TensorProduct Pointwise
variable (R : Type) [CommRing R]
structure JBQPairOf where
  M : ModuleCat.{0} R
  N : ModuleCat.{0} R
  U : Submodule R M
  V : Submodule R N
abbrev JBQIdealOf := ModuleCat.{0} R × Ideal R
structure JBQExtensionOf where
  S : Type
  [ring : CommRing S]
  [alg : Algebra R S]
  M : ModuleCat.{0} R
  I : Ideal R
attribute [local instance] JBQExtensionOf.ring JBQExtensionOf.alg
variable {R}
noncomputable abbrev JBQDoubleOf (p : JBQPairOf R) : JBRingModuleIsoOf R :=
  ⟨ModuleCat.of R ((p.M ⧸ p.U) ⊗[R] (p.N ⧸ p.V)),
    ModuleCat.of R ((p.M ⊗[R] p.N) ⧸
      (LinearMap.range (TensorProduct.map p.U.subtype (LinearMap.id : p.N →ₗ[R] p.N)) ⊔
       LinearMap.range (TensorProduct.map (LinearMap.id : p.M →ₗ[R] p.M) p.V.subtype))),
    TensorProduct.quotientTensorQuotientEquiv p.U p.V⟩
noncomputable abbrev JBQLeftOf (p : JBQPairOf R) : JBRingModuleIsoOf R :=
  ⟨ModuleCat.of R ((p.M ⧸ p.U) ⊗[R] p.N),
    ModuleCat.of R ((p.M ⊗[R] p.N) ⧸ LinearMap.range (p.U.subtype.rTensor p.N)),
    TensorProduct.quotientTensorEquiv p.N p.U⟩
noncomputable abbrev JBQRightOf (p : JBQPairOf R) : JBRingModuleIsoOf R :=
  ⟨ModuleCat.of R (p.M ⊗[R] (p.N ⧸ p.V)),
    ModuleCat.of R ((p.M ⊗[R] p.N) ⧸ LinearMap.range (p.V.subtype.lTensor p.M)),
    TensorProduct.tensorQuotientEquiv p.M p.V⟩
noncomputable abbrev JBQInclOf (p : JBQPairOf R) : ModulePairMap R :=
  ⟨ModuleCat.of R (p.U ⊗[R] p.V),ModuleCat.of R (p.M ⊗[R] p.N),TensorProduct.mapIncl p.U p.V⟩
noncomputable abbrev JBQTensorSubtypesOf (p : JBQPairOf R) : ModulePairMap R :=
  ⟨ModuleCat.of R (p.U ⊗[R] p.V),ModuleCat.of R (p.M ⊗[R] p.N),TensorProduct.map p.U.subtype p.V.subtype⟩
noncomputable abbrev JBQScalarLeftOf (p : JBQIdealOf R) : JBRingModuleIsoOf R :=
  ⟨ModuleCat.of R ((R ⧸ p.2) ⊗[R] p.1),
    ModuleCat.of R (p.1 ⧸ (p.2 • (⊤ : Submodule R p.1))),
    TensorProduct.quotTensorEquivQuotSMul p.1 p.2⟩
noncomputable abbrev JBQScalarRightOf (p : JBQIdealOf R) : JBRingModuleIsoOf R :=
  ⟨ModuleCat.of R (p.1 ⊗[R] (R ⧸ p.2)),
    ModuleCat.of R (p.1 ⧸ (p.2 • (⊤ : Submodule R p.1))),
    TensorProduct.tensorQuotEquivQuotSMul p.1 p.2⟩
abbrev JBQBaseChangeOf (p : JBQExtensionOf R) : Prop :=
  Function.Bijective (TensorProduct.tensorQuotMapSMulEquivTensorQuot p.M p.S p.I)
abbrev JBQTensorChangeOf (p : JBQExtensionOf R) : Prop :=
  Function.Bijective (TensorProduct.AlgebraTensorModule.tensorQuotientEquiv
    (R := R) p.S R p.S (p.I • (⊤ : Submodule R p.M)))
end
section
open scoped TensorProduct
variable (R : Type) [CommRing R]
structure JBModuleTripleOf where
  M : ModuleCat.{0} R
  N : ModuleCat.{0} R
  P : ModuleCat.{0} R
structure JBModuleQuartetOf extends JBModuleTripleOf R where
  Q : ModuleCat.{0} R
structure JBModuleProductOf where
  V : ModuleCat.{0} R
  n : ℕ
  M : Fin n → ModuleCat.{0} R
abbrev JBModulePowerOf := ModuleCat.{0} R × ℕ
variable {R}
noncomputable abbrev JBModuleProdLeftOf (p : JBModuleTripleOf R) : JBRingModuleIsoOf R :=
  ⟨ModuleCat.of R ((p.M × p.N) ⊗[R] p.P),ModuleCat.of R ((p.M ⊗[R] p.P) × (p.N ⊗[R] p.P)),
    TensorProduct.prodLeft R R p.M p.N p.P⟩
noncomputable abbrev JBModuleProdRightOf (p : JBModuleTripleOf R) : JBRingModuleIsoOf R :=
  ⟨ModuleCat.of R (p.M ⊗[R] (p.N × p.P)),ModuleCat.of R ((p.M ⊗[R] p.N) × (p.M ⊗[R] p.P)),
    TensorProduct.prodRight R R p.M p.N p.P⟩
noncomputable abbrev JBModuleMiddleOf (p : JBModuleQuartetOf R) : JBRingModuleIsoOf R :=
  ⟨ModuleCat.of R ((p.M ⊗[R] p.N) ⊗[R] (p.P ⊗[R] p.Q)),
    ModuleCat.of R ((p.M ⊗[R] p.P) ⊗[R] (p.N ⊗[R] p.Q)),
    TensorProduct.tensorTensorTensorComm R p.M p.N p.P p.Q⟩
noncomputable abbrev JBModuleFourAssocOf (p : JBModuleQuartetOf R) : JBRingModuleIsoOf R :=
  ⟨ModuleCat.of R ((p.M ⊗[R] p.N) ⊗[R] (p.P ⊗[R] p.Q)),
    ModuleCat.of R ((p.M ⊗[R] (p.N ⊗[R] p.P)) ⊗[R] p.Q),
    TensorProduct.tensorTensorTensorAssoc R p.M p.N p.P p.Q⟩
noncomputable abbrev JBModulePiLeftOf (p : JBModuleProductOf R) : JBRingModuleIsoOf R :=
  ⟨ModuleCat.of R ((∀ i, p.M i) ⊗[R] p.V),ModuleCat.of R (∀ i, p.M i ⊗[R] p.V),
    TensorProduct.piLeft R p.V (fun i => p.M i)⟩
noncomputable abbrev JBModulePiRightOf (p : JBModuleProductOf R) : JBRingModuleIsoOf R :=
  ⟨ModuleCat.of R (p.V ⊗[R] (∀ i, p.M i)),ModuleCat.of R (∀ i, p.V ⊗[R] p.M i),
    TensorProduct.piRight R R p.V (fun i => p.M i)⟩
noncomputable abbrev JBModulePiMapOf (p : JBModuleProductOf R) : ModulePairMap R :=
  ⟨ModuleCat.of R (p.V ⊗[R] (∀ i, p.M i)),ModuleCat.of R (∀ i, p.V ⊗[R] p.M i),
    TensorProduct.piRightHom R R p.V (fun i => p.M i)⟩
noncomputable abbrev JBModuleScalarPiOf (p : JBModulePowerOf R) : JBRingModuleIsoOf R :=
  ⟨ModuleCat.of R (p.1 ⊗[R] (Fin p.2 → R)),ModuleCat.of R (Fin p.2 → p.1),
    TensorProduct.piScalarRight R R p.1 (Fin p.2)⟩
noncomputable abbrev JBModuleScalarPiMapOf (p : JBModulePowerOf R) : ModulePairMap R :=
  ⟨ModuleCat.of R (p.1 ⊗[R] (Fin p.2 → R)),ModuleCat.of R (Fin p.2 → p.1),
    TensorProduct.piScalarRightHom R R p.1 (Fin p.2)⟩
abbrev JBModulePiBijectiveOf (p : JBModuleProductOf R) : Prop :=
  Function.Bijective (TensorProduct.piRightHom R R p.V (fun i => p.M i))
end
section
open scoped TensorProduct
open TensorProduct.AlgebraTensorModule
variable (R : Type) [CommRing R]
structure JBTowerRingOf where
  A : Type
  [ring : CommRing A]
  [alg : Algebra R A]
attribute [local instance] JBTowerRingOf.ring JBTowerRingOf.alg
structure JBTowerModule (a : JBTowerRingOf R) where
  M : Type
  [group : AddCommGroup M]
  [base : Module R M]
  [ext : Module a.A M]
  [tower : IsScalarTower R a.A M]
attribute [local instance] JBTowerModule.group JBTowerModule.base JBTowerModule.ext JBTowerModule.tower
abbrev JBTowerIsoOf := Σ a : JBTowerRingOf R, Σ U V : ModuleCat.{0} a.A, U ≃ₗ[a.A] V
abbrev JBTowerMapOf := Σ a : JBTowerRingOf R, ModulePairMap a.A
structure JBTowerTripleOf where
  a : JBTowerRingOf R
  X : JBTowerModule R a
  Y : JBTowerModule R a
  Z : ModuleCat.{0} R
abbrev JBTowerBilinearOf := Σ p : JBTowerTripleOf R, p.X.M →ₗ[p.a.A] p.Z →ₗ[R] p.Y.M
abbrev JBTowerLinearOf := Σ p : JBTowerTripleOf R, p.X.M ⊗[R] p.Z →ₗ[p.a.A] p.Y.M
abbrev JBTowerArrowsOf := Σ p : JBTowerTripleOf R, Σ W : ModuleCat.{0} R,
  (p.X.M →ₗ[p.a.A] p.Y.M) × (p.Z →ₗ[R] W)
abbrev JBTowerBasePairOf := JBTowerRingOf R × ModuleCat.{0} R × ModuleCat.{0} R
abbrev JBTowerSubOf := JBTowerRingOf R × (Σ M : ModuleCat.{0} R, Submodule R M)
variable {R}
noncomputable abbrev JBTowerLiftOf (d : JBTowerBilinearOf R) : JBTowerLinearOf R :=
  ⟨d.1,TensorProduct.AlgebraTensorModule.lift d.2⟩
noncomputable abbrev JBTowerUncurryOf (d : JBTowerBilinearOf R) : JBTowerLinearOf R :=
  ⟨d.1,uncurry R d.1.a.A d.1.a.A d.1.X.M d.1.Z d.1.Y.M d.2⟩
noncomputable abbrev JBTowerCurryOf (d : JBTowerLinearOf R) : JBTowerBilinearOf R :=
  ⟨d.1,TensorProduct.AlgebraTensorModule.curry d.2⟩
noncomputable abbrev JBTowerLCurryOf (d : JBTowerLinearOf R) : JBTowerBilinearOf R :=
  ⟨d.1,lcurry R d.1.a.A d.1.a.A d.1.X.M d.1.Z d.1.Y.M d.2⟩
noncomputable abbrev JBTowerMapPairOf (d : JBTowerArrowsOf R) : JBTowerMapOf R :=
  let p := d.1
  ⟨p.a,ModuleCat.of p.a.A (p.X.M ⊗[R] p.Z),ModuleCat.of p.a.A (p.Y.M ⊗[R] d.2.1),
    mapBilinear R p.a.A p.a.A p.X.M p.Z p.Y.M d.2.1 d.2.2.1 d.2.2.2⟩
noncomputable abbrev JBTowerHomMapOf (d : JBTowerArrowsOf R) : JBTowerMapOf R :=
  let p := d.1
  ⟨p.a,ModuleCat.of p.a.A (p.X.M ⊗[R] p.Z),ModuleCat.of p.a.A (p.Y.M ⊗[R] d.2.1),
    homTensorHomMap R p.a.A p.a.A p.X.M p.Z p.Y.M d.2.1 (d.2.2.1 ⊗ₜ[R] d.2.2.2)⟩
noncomputable abbrev JBTowerAssocOf (p : JBTowerTripleOf R) : JBTowerIsoOf R :=
  ⟨p.a,ModuleCat.of p.a.A ((p.X.M ⊗[p.a.A] p.Y.M) ⊗[R] p.Z),
    ModuleCat.of p.a.A (p.X.M ⊗[p.a.A] (p.Y.M ⊗[R] p.Z)),
    assoc R p.a.A p.a.A p.X.M p.Y.M p.Z⟩
noncomputable abbrev JBTowerLeftOf (p : JBTowerTripleOf R) : JBTowerIsoOf R :=
  ⟨p.a,ModuleCat.of p.a.A (p.X.M ⊗[p.a.A] (p.Y.M ⊗[R] p.Z)),
    ModuleCat.of p.a.A (p.Y.M ⊗[p.a.A] (p.X.M ⊗[R] p.Z)),
    leftComm R p.a.A p.X.M p.Y.M p.Z⟩
noncomputable abbrev JBTowerRightOf (p : JBTowerTripleOf R) : JBTowerIsoOf R :=
  ⟨p.a,ModuleCat.of p.a.A ((p.X.M ⊗[p.a.A] p.Y.M) ⊗[R] p.Z),
    ModuleCat.of p.a.A ((p.X.M ⊗[R] p.Z) ⊗[p.a.A] p.Y.M),
    rightComm R p.a.A p.a.A p.X.M p.Y.M p.Z⟩
noncomputable abbrev JBTowerDistributeOf (p : JBTowerBasePairOf R) : JBTowerIsoOf R :=
  ⟨p.1,ModuleCat.of p.1.A (p.1.A ⊗[R] (p.2.1 ⊗[R] p.2.2)),
    ModuleCat.of p.1.A ((p.1.A ⊗[R] p.2.1) ⊗[p.1.A] (p.1.A ⊗[R] p.2.2)),
    distribBaseChange R p.1.A p.2.1 p.2.2⟩
noncomputable abbrev JBTowerCancelOf (p : JBTowerTripleOf R) : JBTowerIsoOf R :=
  ⟨p.a,ModuleCat.of p.a.A (p.X.M ⊗[p.a.A] (p.a.A ⊗[R] p.Z)),
    ModuleCat.of p.a.A (p.X.M ⊗[R] p.Z),
    cancelBaseChange R p.a.A p.a.A p.X.M p.Z⟩
noncomputable abbrev JBTowerSubmoduleMapOf (p : JBTowerSubOf R) : JBTowerMapOf R :=
  ⟨p.1,ModuleCat.of p.1.A (p.1.A ⊗[R] p.2.2),
    ModuleCat.of p.1.A (p.2.2.baseChange p.1.A),p.2.2.toBaseChange p.1.A⟩
abbrev JBTowerBijectiveOf (p : JBTowerIsoOf R) : Prop := Function.Bijective p.2.2.2
abbrev JBTowerSurjectiveOf (p : JBTowerMapOf R) : Prop := Function.Surjective p.2.2.2
end
section
open CategoryTheory AugmentedSimplexCategory
abbrev JBAugSimplicialDiagramOf (C : Type) [Leanify.Types.SmallCategory C] :=
  AugmentedSimplexCategoryᵒᵖ ⥤ C
abbrev JBAugCosimplicialDiagramOf (C : Type) [Leanify.Types.SmallCategory C] :=
  AugmentedSimplexCategory ⥤ C
variable {C : Type} [Leanify.Types.SmallCategory C]
noncomputable abbrev JBAugSimplicialRealizeOf (p : JBAugSimplicialDiagramOf C) : JEAugmentedSimplicialOf C :=
  (equivAugmentedSimplicialObject (C := C)).functor.obj p
noncomputable abbrev JBAugSimplicialDiagramifyOf (p : JEAugmentedSimplicialOf C) : JBAugSimplicialDiagramOf C :=
  (equivAugmentedSimplicialObject (C := C)).inverse.obj p
abbrev JBAugSimplicialIsoOf (p : JBAugSimplicialDiagramOf C) : Prop :=
  Nonempty (p ≅ JBAugSimplicialDiagramifyOf (JBAugSimplicialRealizeOf p))
abbrev JBAugSimplicialDropOf (p : JBAugSimplicialDiagramOf C) : Prop :=
  IsIso (((equivAugmentedSimplicialObjectFunctorCompDropIso (C := C)).app p).hom)
abbrev JBAugSimplicialPointOf (p : JBAugSimplicialDiagramOf C) : Prop :=
  IsIso (((equivAugmentedSimplicialObjectFunctorCompPointIso (C := C)).app p).hom)
abbrev JBAugSimplicialToArrowOf (p : JBAugSimplicialDiagramOf C) : Prop :=
  IsIso (((equivAugmentedSimplicialObjectFunctorCompToArrowIso (C := C)).app p).hom)
noncomputable abbrev JBAugCosimplicialRealizeOf (p : JBAugCosimplicialDiagramOf C) : JEAugmentedCosimplicialOf C :=
  (equivAugmentedCosimplicialObject (C := C)).functor.obj p
noncomputable abbrev JBAugCosimplicialDiagramifyOf (p : JEAugmentedCosimplicialOf C) : JBAugCosimplicialDiagramOf C :=
  (equivAugmentedCosimplicialObject (C := C)).inverse.obj p
abbrev JBAugCosimplicialIsoOf (p : JBAugCosimplicialDiagramOf C) : Prop :=
  Nonempty (p ≅ JBAugCosimplicialDiagramifyOf (JBAugCosimplicialRealizeOf p))
abbrev JBAugCosimplicialDropOf (p : JBAugCosimplicialDiagramOf C) : Prop :=
  IsIso (((equivAugmentedCosimplicialObjectFunctorCompDropIso (C := C)).app p).hom)
abbrev JBAugCosimplicialPointOf (p : JBAugCosimplicialDiagramOf C) : Prop :=
  IsIso (((equivAugmentedCosimplicialObjectFunctorCompPointIso (C := C)).app p).hom)
abbrev JBAugCosimplicialToArrowOf (p : JBAugCosimplicialDiagramOf C) : Prop :=
  IsIso (((equivAugmentedCosimplicialObjectFunctorCompToArrowIso (C := C)).app p).hom)
end
section
open CategoryTheory Opposite
abbrev JBOppSimplicialOf (C : Type) [Leanify.Types.SmallCategory C] := SimplicialObject Cᵒᵖ
abbrev JBOppCosimplicialOf (C : Type) [Leanify.Types.SmallCategory C] := CosimplicialObject Cᵒᵖ
abbrev JBOppAugmentedOf (C : Type) [Leanify.Types.SmallCategory C] := CosimplicialObject.Augmented Cᵒᵖ
variable {C : Type} [Leanify.Types.SmallCategory C]
noncomputable abbrev JBSimplicialDualOf (p : JESimplicialObjectOf C) : JBOppCosimplicialOf C :=
  (simplicialCosimplicialEquiv C).functor.obj (op p)
noncomputable abbrev JBCosimplicialDualOf (p : JECosimplicialObjectOf C) : JBOppSimplicialOf C :=
  (cosimplicialSimplicialEquiv C).functor.obj (op p)
noncomputable abbrev JBSimplicialRestoreOf (p : JBOppCosimplicialOf C) : JESimplicialObjectOf C :=
  ((simplicialCosimplicialEquiv C).inverse.obj p).unop
noncomputable abbrev JBCosimplicialRestoreOf (p : JBOppSimplicialOf C) : JECosimplicialObjectOf C :=
  ((cosimplicialSimplicialEquiv C).inverse.obj p).unop
noncomputable abbrev JBSimplicialAugDualOf (p : JEAugmentedSimplicialOf C) : JBOppAugmentedOf C :=
  SimplicialObject.Augmented.rightOp p
noncomputable abbrev JBSimplicialAugRestoreOf (p : JBOppAugmentedOf C) : JEAugmentedSimplicialOf C :=
  CosimplicialObject.Augmented.leftOp p
noncomputable abbrev JBSimplicialAugForwardOf (p : JEAugmentedSimplicialOf C) : JBOppAugmentedOf C :=
  (simplicialToCosimplicialAugmented C).obj (op p)
noncomputable abbrev JBSimplicialAugBackwardOf (p : JBOppAugmentedOf C) : JEAugmentedSimplicialOf C :=
  ((cosimplicialToSimplicialAugmented C).obj p).unop
abbrev JBSimplicialAugUnitOf (p : JEAugmentedSimplicialOf C) : Prop :=
  IsIso (SimplicialObject.Augmented.rightOpLeftOpIso p).hom
abbrev JBSimplicialAugCounitOf (p : JBOppAugmentedOf C) : Prop :=
  IsIso (CosimplicialObject.Augmented.leftOpRightOpIso p).hom
abbrev JBSimplicialAugRecoveryOf (p : JBOppAugmentedOf C) : Prop :=
  Nonempty ((simplicialCosimplicialAugmentedEquiv C).functor.obj
    ((simplicialCosimplicialAugmentedEquiv C).inverse.obj p) ≅ p)
abbrev JBSimplicialDualRecoveryOf (p : JBOppCosimplicialOf C) : Prop :=
  Nonempty (JBSimplicialDualOf (JBSimplicialRestoreOf p) ≅ p)
abbrev JBCosimplicialDualRecoveryOf (p : JBOppSimplicialOf C) : Prop :=
  Nonempty (JBCosimplicialDualOf (JBCosimplicialRestoreOf p) ≅ p)
end
section
open CategoryTheory HomotopicalAlgebra
abbrev JBModelArrowOf (C : Type) [Leanify.Types.SmallCategory C] [ModelCategory C] := Arrow C
structure JBModelLocalizationOf (C : Type) [Leanify.Types.SmallCategory C] [ModelCategory C] where
  D : Type
  [cat : Leanify.Types.SmallCategory D]
  L : C ⥤ D
  loc : L.IsLocalization (weakEquivalences C)
attribute [local instance] JBModelLocalizationOf.cat
variable {C : Type} [Leanify.Types.SmallCategory C] [ModelCategory C]
abbrev JBModelWeakOf (p : JBModelArrowOf C) : Prop := WeakEquivalence p.hom
noncomputable abbrev JBCofibrantArrowOf (p : JBModelArrowOf C) : JBModelArrowOf C :=
  Arrow.mk (CofibrantObject.HoCat.resolutionMap p.hom)
noncomputable abbrev JBCofibrantProjectionOf (X : C) : JBModelArrowOf C :=
  Arrow.mk (CofibrantObject.HoCat.pResolutionObj X)
abbrev JBCofibrantSubLocalizationOf (p : JBModelLocalizationOf C) : Prop :=
  ((CofibrantObject.localizerMorphism C).functor ⋙ p.L).IsLocalization (weakEquivalences (CofibrantObject C))
abbrev JBCofibrantCompLocalizationOf (p : JBModelLocalizationOf C) : Prop :=
  let := p.loc
  IsIso (CofibrantObject.HoCat.resolutionCompToLocalizationNatTrans p.L)
abbrev JBCofibrantFactorOf (p : JBModelLocalizationOf C) : Prop :=
  let := p.loc
  Nonempty (CofibrantObject.toHoCat ⋙ CofibrantObject.HoCat.toLocalization p.L ≅ CofibrantObject.ι ⋙ p.L)
noncomputable abbrev JBFibrantArrowOf (p : JBModelArrowOf C) : JBModelArrowOf C :=
  Arrow.mk (FibrantObject.HoCat.resolutionMap p.hom)
noncomputable abbrev JBFibrantProjectionOf (X : C) : JBModelArrowOf C :=
  Arrow.mk (FibrantObject.HoCat.iResolutionObj X)
abbrev JBFibrantSubLocalizationOf (p : JBModelLocalizationOf C) : Prop :=
  ((FibrantObject.localizerMorphism C).functor ⋙ p.L).IsLocalization (weakEquivalences (FibrantObject C))
abbrev JBFibrantCompLocalizationOf (p : JBModelLocalizationOf C) : Prop :=
  let := p.loc
  IsIso (FibrantObject.HoCat.resolutionCompToLocalizationNatTrans p.L)
abbrev JBFibrantFactorOf (p : JBModelLocalizationOf C) : Prop :=
  let := p.loc
  Nonempty (FibrantObject.toHoCat ⋙ FibrantObject.HoCat.toLocalization p.L ≅ FibrantObject.ι ⋙ p.L)
end
section
open CategoryTheory HomotopicalAlgebra
abbrev JBMCofOf (C : Type) [Leanify.Types.SmallCategory C] [ModelCategory C] := CofibrantObject C
abbrev JBBCofOf (C : Type) [Leanify.Types.SmallCategory C] [ModelCategory C] := BifibrantObject C
abbrev JBMCofArrOf (C : Type) [Leanify.Types.SmallCategory C] [ModelCategory C] := Arrow (CofibrantObject C)
abbrev JBMFibArrOf (C : Type) [Leanify.Types.SmallCategory C] [ModelCategory C] := Arrow (FibrantObject C)
abbrev JBMBifArrOf (C : Type) [Leanify.Types.SmallCategory C] [ModelCategory C] := Arrow (BifibrantObject C)
abbrev JBMCofHoArrOf (C : Type) [Leanify.Types.SmallCategory C] [ModelCategory C] := Arrow (CofibrantObject.HoCat C)
abbrev JBMBifHoArrOf (C : Type) [Leanify.Types.SmallCategory C] [ModelCategory C] := Arrow (BifibrantObject.HoCat C)
variable {C : Type} [Leanify.Types.SmallCategory C] [ModelCategory C]
abbrev JBMCofArrWeakOf (p : JBMCofArrOf C) : Prop := WeakEquivalence p.hom
abbrev JBMFibArrWeakOf (p : JBMFibArrOf C) : Prop := WeakEquivalence p.hom
abbrev JBMBifArrWeakOf (p : JBMBifArrOf C) : Prop := WeakEquivalence p.hom
abbrev JBMCofHoArrWeakOf (p : JBMCofHoArrOf C) : Prop := WeakEquivalence p.hom
abbrev JBMBifHoArrWeakOf (p : JBMBifHoArrOf C) : Prop := IsIso p.hom
noncomputable abbrev JBCofHomotopyComparisonOf (p : JBMCofOf C) : JBMCofHoArrOf C :=
  Arrow.mk (CofibrantObject.HoCat.ιCompResolutionNatTrans.app p)
noncomputable abbrev JBCofHomotopyQuotientOf (p : JBMCofArrOf C) : JBMCofHoArrOf C :=
  Arrow.mk ((CofibrantObject.toHoCatLocalizerMorphism C).functor.map p.hom)
noncomputable abbrev JBBifToCofOf (p : JBMBifArrOf C) : JBMCofArrOf C :=
  Arrow.mk ((BifibrantObject.ιCofibrantObjectLocalizerMorphism C).functor.map p.hom)
noncomputable abbrev JBBifToFibOf (p : JBMBifArrOf C) : JBMFibArrOf C :=
  Arrow.mk ((BifibrantObject.ιFibrantObjectLocalizerMorphism C).functor.map p.hom)
noncomputable abbrev JBBifCofResolutionOf (p : JBMBifArrOf C) : JBMCofHoArrOf C :=
  Arrow.mk ((CofibrantObject.HoCat.localizerMorphismResolution C).functor.map ((BifibrantObject.localizerMorphism C).functor.map p.hom))
noncomputable abbrev JBBifHomotopyQuotientOf (p : JBMBifArrOf C) : JBMBifHoArrOf C :=
  Arrow.mk (BifibrantObject.toHoCat.map p.hom)
noncomputable abbrev JBBifIdentityOf (p : JBBCofOf C) : JBMBifArrOf C :=
  Arrow.mk (𝟙 p)
end
section
open MeasureTheory Measure
structure JBMulHaarExtOf where
  A : Type
  [grpA : Group A]
  [topA : TopologicalSpace A]
  [tgA : IsTopologicalGroup A]
  [measA : MeasurableSpace A]
  [borelA : BorelSpace A]
  B : Type
  [grpB : Group B]
  [topB : TopologicalSpace B]
  [tgB : IsTopologicalGroup B]
  [measB : MeasurableSpace B]
  [borelB : BorelSpace B]
  C : Type
  [grpC : Group C]
  [topC : TopologicalSpace C]
  [tgC : IsTopologicalGroup C]
  [measC : MeasurableSpace C]
  [borelC : BorelSpace C]
  [lc : LocallyCompactSpace B]
  [sep : T2Space B]
  i : A →* B
  q : B →* C
  ses : TopologicalGroup.IsSES i q
  μ : Measure A
  ν : Measure C
  [ha : IsHaarMeasure μ]
  [hc : IsHaarMeasure ν]
attribute [local instance] JBMulHaarExtOf.grpA JBMulHaarExtOf.topA JBMulHaarExtOf.tgA JBMulHaarExtOf.measA JBMulHaarExtOf.borelA JBMulHaarExtOf.grpB JBMulHaarExtOf.topB JBMulHaarExtOf.tgB JBMulHaarExtOf.measB JBMulHaarExtOf.borelB JBMulHaarExtOf.grpC JBMulHaarExtOf.topC JBMulHaarExtOf.tgC JBMulHaarExtOf.measC JBMulHaarExtOf.borelC JBMulHaarExtOf.lc JBMulHaarExtOf.sep JBMulHaarExtOf.ha JBMulHaarExtOf.hc
abbrev JBMulHaarExtTestOf := Σ p : JBMulHaarExtOf, CompactlySupportedContinuousMap p.B ℝ
abbrev JBMulHaarExtRegularOf (p : JBMulHaarExtOf) : Prop := (p.ses.inducedMeasure p.μ p.ν).Regular
abbrev JBMulHaarExtHaarOf (p : JBMulHaarExtOf) : Prop := IsHaarMeasure (p.ses.inducedMeasure p.μ p.ν)
noncomputable abbrev JBMulHaarExtFiberOf (p : JBMulHaarExtTestOf) : ℝ :=
  ∫ a, p.1.ses.pullback p.2 1 a ∂p.1.μ
noncomputable abbrev JBMulHaarExtValueOf (p : JBMulHaarExtTestOf) : ℝ :=
  p.1.ses.pushforward p.1.μ p.2 (p.1.q 1)
noncomputable abbrev JBMulHaarExtIteratedOf (p : JBMulHaarExtTestOf) : ℝ :=
  p.1.ses.integrate p.1.μ p.1.ν p.2
noncomputable abbrev JBMulHaarExtIntegralOf (p : JBMulHaarExtTestOf) : ℝ :=
  ∫ b, p.2 b ∂(p.1.ses.inducedMeasure p.1.μ p.1.ν)
structure JBAddHaarExtOf where
  A : Type
  [grpA : AddGroup A]
  [topA : TopologicalSpace A]
  [tgA : IsTopologicalAddGroup A]
  [measA : MeasurableSpace A]
  [borelA : BorelSpace A]
  B : Type
  [grpB : AddGroup B]
  [topB : TopologicalSpace B]
  [tgB : IsTopologicalAddGroup B]
  [measB : MeasurableSpace B]
  [borelB : BorelSpace B]
  C : Type
  [grpC : AddGroup C]
  [topC : TopologicalSpace C]
  [tgC : IsTopologicalAddGroup C]
  [measC : MeasurableSpace C]
  [borelC : BorelSpace C]
  [lc : LocallyCompactSpace B]
  [sep : T2Space B]
  i : A →+ B
  q : B →+ C
  ses : TopologicalAddGroup.IsSES i q
  μ : Measure A
  ν : Measure C
  [ha : IsAddHaarMeasure μ]
  [hc : IsAddHaarMeasure ν]
attribute [local instance] JBAddHaarExtOf.grpA JBAddHaarExtOf.topA JBAddHaarExtOf.tgA JBAddHaarExtOf.measA JBAddHaarExtOf.borelA JBAddHaarExtOf.grpB JBAddHaarExtOf.topB JBAddHaarExtOf.tgB JBAddHaarExtOf.measB JBAddHaarExtOf.borelB JBAddHaarExtOf.grpC JBAddHaarExtOf.topC JBAddHaarExtOf.tgC JBAddHaarExtOf.measC JBAddHaarExtOf.borelC JBAddHaarExtOf.lc JBAddHaarExtOf.sep JBAddHaarExtOf.ha JBAddHaarExtOf.hc
abbrev JBAddHaarExtTestOf := Σ p : JBAddHaarExtOf, CompactlySupportedContinuousMap p.B ℝ
abbrev JBAddHaarExtRegularOf (p : JBAddHaarExtOf) : Prop := (p.ses.inducedMeasure p.μ p.ν).Regular
abbrev JBAddHaarExtHaarOf (p : JBAddHaarExtOf) : Prop := IsAddHaarMeasure (p.ses.inducedMeasure p.μ p.ν)
noncomputable abbrev JBAddHaarExtFiberOf (p : JBAddHaarExtTestOf) : ℝ :=
  ∫ a, p.1.ses.pullback p.2 0 a ∂p.1.μ
noncomputable abbrev JBAddHaarExtValueOf (p : JBAddHaarExtTestOf) : ℝ :=
  p.1.ses.pushforward p.1.μ p.2 (p.1.q 0)
noncomputable abbrev JBAddHaarExtIteratedOf (p : JBAddHaarExtTestOf) : ℝ :=
  p.1.ses.integrate p.1.μ p.1.ν p.2
noncomputable abbrev JBAddHaarExtIntegralOf (p : JBAddHaarExtTestOf) : ℝ :=
  ∫ b, p.2 b ∂(p.1.ses.inducedMeasure p.1.μ p.1.ν)
end
section
open MeasureTheory
abbrev JBRealLineLOneOf : Type := Lp ℂ 1 (volume : Measure ℝ)
abbrev JBComplexLineBoundedOf : Type := BoundedContinuousFunction ℝ ℂ
noncomputable abbrev JBLineFourierOf (f : JBRealLineLOneOf) : JBComplexLineBoundedOf :=
  Real.Lp.fourierTransform f
noncomputable abbrev JBLineFourierInvOf (f : JBRealLineLOneOf) : JBComplexLineBoundedOf :=
  Real.Lp.fourierTransformInv f
noncomputable abbrev JBLineFourierCLMOf (f : JBRealLineLOneOf) : JBComplexLineBoundedOf :=
  Real.Lp.fourierTransformCLM ℝ ℂ f
noncomputable abbrev JBLineFourierInvCLMOf (f : JBRealLineLOneOf) : JBComplexLineBoundedOf :=
  Real.Lp.fourierTransformInvCLM ℝ ℂ f
noncomputable abbrev JBLineReflectOf (f : JBComplexLineBoundedOf) : JBComplexLineBoundedOf :=
  f.compContinuous (-ContinuousMap.id ℝ)
abbrev JBLineFrequencyOf := ℝ → ℂ
noncomputable abbrev JBLineUnderlyingOf (f : JBComplexLineBoundedOf) : JBLineFrequencyOf := f
noncomputable abbrev JBLineScalarFormulaOf (f : JBRealLineLOneOf) : JBLineFrequencyOf :=
  Fourier.fourierIntegral Real.fourierChar volume (f : ℝ → ℂ)
noncomputable abbrev JBLineVectorFormulaOf (f : JBRealLineLOneOf) : JBLineFrequencyOf :=
  VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ ℝ) (f : ℝ → ℂ)
abbrev JBLineDecayOf (f : JBComplexLineBoundedOf) : Prop :=
  Filter.Tendsto (f : ℝ → ℂ) (Filter.cocompact ℝ) (nhds 0)
end
section
variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
abbrev JBMultiPairOf := Σ n : ℕ, ContinuousMultilinearMap ℝ (fun _ : Fin n => E) ℝ × ContinuousMultilinearMap ℝ (fun _ : Fin n => E) ℝ
abbrev JBMultiPlaneOf := Σ n : ℕ, ContinuousMultilinearMap ℝ (fun _ : Fin n => E) (ℝ × ℝ)
abbrev JBMultiFamilyOf := Σ n j : ℕ, Fin j → ContinuousMultilinearMap ℝ (fun _ : Fin n => E) ℝ
abbrev JBMultiCoordOf := Σ n j : ℕ, ContinuousMultilinearMap ℝ (fun _ : Fin n => E) (Fin j → ℝ)
abbrev JBAltPairOf := Σ n : ℕ, ContinuousAlternatingMap ℝ E ℝ (Fin n) × ContinuousAlternatingMap ℝ E ℝ (Fin n)
abbrev JBAltPlaneOf := Σ n : ℕ, ContinuousAlternatingMap ℝ E (ℝ × ℝ) (Fin n)
abbrev JBAltFamilyOf := Σ n j : ℕ, Fin j → ContinuousAlternatingMap ℝ E ℝ (Fin n)
abbrev JBAltCoordOf := Σ n j : ℕ, ContinuousAlternatingMap ℝ E (Fin j → ℝ) (Fin n)
variable {E}
noncomputable abbrev JBMultiJoinOf (p : JBMultiPairOf E) : JBMultiPlaneOf E :=
  ⟨p.1, (ContinuousMultilinearMap.prodL ℝ (fun _ : Fin p.1 => E) ℝ ℝ) p.2⟩
noncomputable abbrev JBMultiSeparateOf (p : JBMultiPlaneOf E) : JBMultiPairOf E :=
  ⟨p.1, (ContinuousMultilinearMap.prodL ℝ (fun _ : Fin p.1 => E) ℝ ℝ).symm p.2⟩
noncomputable abbrev JBMultiAssembleOf (p : JBMultiFamilyOf E) : JBMultiCoordOf E :=
  ⟨p.1,p.2.1, (ContinuousMultilinearMap.piₗᵢ ℝ (fun _ : Fin p.1 => E) (E' := fun _ : Fin p.2.1 => ℝ)) p.2.2⟩
noncomputable abbrev JBMultiSeparateCoordinatesOf (p : JBMultiCoordOf E) : JBMultiFamilyOf E :=
  ⟨p.1,p.2.1, (ContinuousMultilinearMap.piₗᵢ ℝ (fun _ : Fin p.1 => E) (E' := fun _ : Fin p.2.1 => ℝ)).symm p.2.2⟩
noncomputable abbrev JBMultiLinearAssemblyOf (p : JBMultiFamilyOf E) : JBMultiCoordOf E :=
  ⟨p.1,p.2.1, ContinuousMultilinearMap.piLinearEquiv (R' := ℝ) (M' := fun _ : Fin p.2.1 => ℝ) p.2.2⟩
noncomputable abbrev JBMultiProductMapOf (p : JBMultiPairOf E) : JBMultiPlaneOf E :=
  ⟨p.1,p.2.1.prod p.2.2⟩
abbrev JBMultiDiagonalOf (p : JBMultiPairOf E) : Prop := p.2.1 = p.2.2
abbrev JBMultiDiagonalImageOf (p : JBMultiPlaneOf E) : Prop := ∀ v, (p.2 v).1 = (p.2 v).2
noncomputable abbrev JBAltJoinOf (p : JBAltPairOf E) : JBAltPlaneOf E :=
  ⟨p.1, (ContinuousAlternatingMap.prodLIE (ι := Fin p.1) ℝ E ℝ ℝ) p.2⟩
noncomputable abbrev JBAltSeparateOf (p : JBAltPlaneOf E) : JBAltPairOf E :=
  ⟨p.1, (ContinuousAlternatingMap.prodLIE (ι := Fin p.1) ℝ E ℝ ℝ).symm p.2⟩
noncomputable abbrev JBAltAssembleOf (p : JBAltFamilyOf E) : JBAltCoordOf E :=
  ⟨p.1,p.2.1, (ContinuousAlternatingMap.piLIE (ι := Fin p.1) ℝ E (F := fun _ : Fin p.2.1 => ℝ)) p.2.2⟩
noncomputable abbrev JBAltSeparateCoordinatesOf (p : JBAltCoordOf E) : JBAltFamilyOf E :=
  ⟨p.1,p.2.1, (ContinuousAlternatingMap.piLIE (ι := Fin p.1) ℝ E (F := fun _ : Fin p.2.1 => ℝ)).symm p.2.2⟩
noncomputable abbrev JBAltLinearAssemblyOf (p : JBAltFamilyOf E) : JBAltCoordOf E :=
  ⟨p.1,p.2.1, ContinuousAlternatingMap.piLinearEquiv (R := ℝ) (M' := fun _ : Fin p.2.1 => ℝ) p.2.2⟩
noncomputable abbrev JBAltProductMapOf (p : JBAltPairOf E) : JBAltPlaneOf E :=
  ⟨p.1,p.2.1.prod p.2.2⟩
abbrev JBAltDiagonalOf (p : JBAltPairOf E) : Prop := p.2.1 = p.2.2
abbrev JBAltDiagonalImageOf (p : JBAltPlaneOf E) : Prop := ∀ v, (p.2 v).1 = (p.2 v).2
end
section
variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
abbrev JBAltNullOf := ContinuousAlternatingMap ℝ E E (Fin 0)
abbrev JBAltLineOf := Σ n : ℕ, E →L[ℝ] ContinuousAlternatingMap ℝ E E (Fin n)
abbrev JBAltOpOf := Σ n : ℕ, ContinuousAlternatingMap ℝ E (E →L[ℝ] E) (Fin n)
abbrev JBMultiLineOf := Σ n : ℕ, E →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin n => E) E
abbrev JBMultiOpOf := Σ n : ℕ, ContinuousMultilinearMap ℝ (fun _ : Fin n => E) (E →L[ℝ] E)
variable {E}
noncomputable abbrev JBAltNullConstOf (p : E) : JBAltNullOf E :=
  ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) p
noncomputable abbrev JBAltNullIsomOf (p : E) : JBAltNullOf E :=
  ContinuousAlternatingMap.constOfIsEmptyLIE (𝕜 := ℝ) (ι := Fin 0) (E := E) (F := E) p
noncomputable abbrev JBAltNullEvalOf (p : JBAltNullOf E) : E :=
  ContinuousAlternatingMap.apply ℝ E E (0 : Fin 0 → E) p
abbrev JBAltNullZeroOf (p : JBAltNullOf E) : Prop := p = 0
abbrev JBAltNullVanishOf (p : JBAltNullOf E) : Prop := ∀ v, p v = 0
noncomputable abbrev JBAltFlipOf (p : JBAltLineOf E) : JBAltOpOf E :=
  ⟨p.1,p.2.flipAlternating⟩
noncomputable abbrev JBAltLineForgetOf (p : JBAltLineOf E) : JBMultiLineOf E :=
  ⟨p.1,(ContinuousAlternatingMap.toContinuousMultilinearMapCLM ℝ).comp p.2⟩
noncomputable abbrev JBAltOpForgetOf (p : JBAltOpOf E) : JBMultiOpOf E :=
  ⟨p.1,ContinuousAlternatingMap.toContinuousMultilinearMapCLM ℝ p.2⟩
noncomputable abbrev JBMultiFlipOf (p : JBMultiLineOf E) : JBMultiOpOf E :=
  ⟨p.1,p.2.flipMultilinear⟩
noncomputable abbrev JBMultiFlipLinOf (p : JBMultiLineOf E) : JBMultiOpOf E :=
  ⟨p.1,ContinuousLinearMap.flipMultilinearEquivₗ ℝ (fun _ : Fin p.1 => E) E E p.2⟩
noncomputable abbrev JBMultiFlipContOf (p : JBMultiLineOf E) : JBMultiOpOf E :=
  ⟨p.1,ContinuousLinearMap.flipMultilinearEquiv ℝ (fun _ : Fin p.1 => E) E E p.2⟩
noncomputable abbrev JBMultiUnflipOf (p : JBMultiOpOf E) : JBMultiLineOf E :=
  ⟨p.1,(ContinuousLinearMap.flipMultilinearEquiv ℝ (fun _ : Fin p.1 => E) E E).symm p.2⟩
end
section
variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
abbrev JBAltVariationOf := JBAlternatingActionOf E × (E →L[ℝ] E)
variable {E}
noncomputable abbrev JBAltPullbackCLMOf (p : JBAlternatingActionOf E) : JBSelfAlternatingOf E :=
  ⟨p.1.1,ContinuousAlternatingMap.compContinuousLinearMapCLM p.2 p.1.2⟩
noncomputable abbrev JBAltConjCLMOf (p : JBAlternatingSymmetryOf E) : JBSelfAlternatingOf E :=
  ⟨p.1.1,p.2.continuousAlternatingMapCongr p.2 p.1.2⟩
noncomputable abbrev JBAltSeparateCLMOf (p : JBAlternatingSymmetryOf E) : JBSelfAlternatingOf E :=
  ⟨p.1.1,p.2.continuousAlternatingMapCongrRight (p.2.continuousAlternatingMapCongrLeft p.1.2)⟩
noncomputable abbrev JBAltVariationImageOf (p : JBAltVariationOf E) : JBSelfAlternatingOf E :=
  ⟨p.1.1.1,p.1.1.2.fderivCompContinuousLinearMap p.1.2 p.2⟩
noncomputable abbrev JBAltVariationLinearOf (p : JBAltVariationOf E) : JBSelfAlternatingOf E :=
  ⟨p.1.1.1,ContinuousAlternatingMap.fderivCompContinuousLinearMapCLM E p.1.2 p.1.1.2 p.2⟩
noncomputable abbrev JBAltVariationMultiOf (p : JBAltVariationOf E) : JBSelfMultilinearOf E :=
  ⟨p.1.1.1,p.1.1.2.toContinuousMultilinearMap.fderivCompContinuousLinearMap
    (fun _ => p.1.2) (fun _ => p.2)⟩
abbrev JBAltVariationSumOf (p : JBAltVariationOf E) : Prop :=
  ∀ v, (JBAltVariationImageOf p).2 v =
    ∑ i, p.1.1.2 fun j => Function.update (fun _ => p.1.2) i p.2 j (v j)
end
section
variable (K : Type) [Field K]
abbrev JBVFreeGeneratorsOf := Σ I : Type, Σ X : ModuleCat.{0} K, I → X
abbrev JBVFreeMapOf := Σ I : Type, Σ X : ModuleCat.{0} K, (I →₀ K) →ₗ[K] X
abbrev JBVFreeOntoOf := Σ I : Type, Σ X : ModuleCat.{0} K, {f : X →ₗ[K] (I →₀ K) // Function.Surjective f}
abbrev JBVMulCoeffsOf := Σ I : Type, Σ S : CommAlgCat.{0} K, Σ M : Submodule K S, Submodule K S × (I → M)
abbrev JBVMulSumOf := Σ I : Type, Σ S : CommAlgCat.{0} K, Σ N : Submodule K S, (I →₀ N) →ₗ[K] S
abbrev JBVSumSymOf := Σ I : Type, Σ X : ModuleCat.{0} K, Equiv.Perm I × (X ≃ₗ[K] X)
abbrev JBVSumAutoOf := Σ I : Type, Σ X : ModuleCat.{0} K, (I →₀ X) ≃ₗ[K] (I →₀ X)
variable {K}
noncomputable abbrev JBVFreeLiftOf (p : JBVFreeGeneratorsOf K) : JBVFreeMapOf K :=
  ⟨p.1,p.2.1,Finsupp.lift _ K _ p.2.2⟩
noncomputable abbrev JBVFreeLLiftOf (p : JBVFreeGeneratorsOf K) : JBVFreeMapOf K :=
  ⟨p.1,p.2.1,Finsupp.llift _ K K _ p.2.2⟩
noncomputable abbrev JBVFreeValuesOf (p : JBVFreeMapOf K) : JBVFreeGeneratorsOf K :=
  ⟨p.1,p.2.1,(Finsupp.lift _ K _).symm p.2.2⟩
noncomputable abbrev JBVFreeSectionOf (p : JBVFreeOntoOf K) : JBVFreeMapOf K :=
  ⟨p.1,p.2.1,LinearMap.splittingOfFinsuppSurjective p.2.2.val p.2.2.property⟩
abbrev JBVFreeInjectiveOf (p : JBVFreeMapOf K) : Prop := Function.Injective p.2.2
abbrev JBVFreeSplitsOf (p : JBVFreeOntoOf K) : Prop :=
  p.2.2.val.comp (JBVFreeSectionOf p).2.2 = LinearMap.id
noncomputable abbrev JBVMulLeftOf (p : JBVMulCoeffsOf K) : JBVMulSumOf K :=
  ⟨p.1,p.2.1,p.2.2.2.1,Submodule.mulLeftMap p.2.2.2.1 p.2.2.2.2⟩
noncomputable abbrev JBVMulRightOf (p : JBVMulCoeffsOf K) : JBVMulSumOf K :=
  ⟨p.1,p.2.1,p.2.2.2.1,Submodule.mulRightMap p.2.2.2.1 p.2.2.2.2⟩
noncomputable abbrev JBVMulSummationOf (p : JBVMulCoeffsOf K) : JBVMulSumOf K :=
  ⟨p.1,p.2.1,p.2.2.2.1,Finsupp.lsum K fun i => (p.2.2.2.2 i).val • p.2.2.2.1.subtype⟩
noncomputable abbrev JBVSumTransportOf (p : JBVSumSymOf K) : JBVSumAutoOf K :=
  ⟨p.1,p.2.1,Finsupp.lcongr p.2.2.1 p.2.2.2⟩
noncomputable abbrev JBVSumInverseOf (p : JBVSumAutoOf K) : JBVSumAutoOf K :=
  ⟨p.1,p.2.1,p.2.2.symm⟩
noncomputable abbrev JBVSumReverseOf (p : JBVSumSymOf K) : JBVSumSymOf K :=
  ⟨p.1,p.2.1,p.2.2.1.symm,p.2.2.2.symm⟩
end
section
variable (K : Type) [Field K]
abbrev JBVComplementOf := Σ X : ModuleCat.{0} K, Σ U : Submodule K X, {V // IsCompl U V}
abbrev JBVRetractionOf := Σ X : ModuleCat.{0} K, Σ U : Submodule K X, {f : X →ₗ[K] U // ∀ x : U, f x = x}
abbrev JBVRangeIdemOf := Σ X : ModuleCat.{0} K, Σ U : Submodule K X,
  {f : Module.End K X // IsIdempotentElem f ∧ LinearMap.range f = U}
abbrev JBVJoinOf := Σ p : JBVComplementOf K, Σ Y : ModuleCat.{0} K,
  (p.2.1 →ₗ[K] Y) × (p.2.2.val →ₗ[K] Y)
abbrev JBVJoinedOf := Σ p : JBVComplementOf K, Σ Y : ModuleCat.{0} K, p.1 →ₗ[K] Y
variable {K}
noncomputable abbrev JBVProjectOf (p : JBVComplementOf K) : JBVRetractionOf K :=
  ⟨p.1,p.2.1,p.2.1.isComplEquivProj p.2.2⟩
noncomputable abbrev JBVKernelComplementOf (p : JBVRetractionOf K) : JBVComplementOf K :=
  ⟨p.1,p.2.1,p.2.1.isComplEquivProj.symm p.2.2⟩
noncomputable abbrev JBVProjectEndOf (p : JBVRetractionOf K) : JBVRangeIdemOf K :=
  ⟨p.1,p.2.1,p.2.1.isIdempotentElemEquiv.symm p.2.2⟩
noncomputable abbrev JBVRestrictRangeOf (p : JBVRangeIdemOf K) : JBVRetractionOf K :=
  ⟨p.1,p.2.1,p.2.1.isIdempotentElemEquiv p.2.2⟩
abbrev JBVIdemProjectionOf (p : JBVRangeIdemOf K) : Prop := LinearMap.IsProj p.2.1 p.2.2.val
noncomputable abbrev JBVJoinMapOf (p : JBVJoinOf K) : JBVJoinedOf K :=
  ⟨p.1,p.2.1,LinearMap.ofIsCompl p.1.2.2.property p.2.2.1 p.2.2.2⟩
noncomputable abbrev JBVJoinOperatorOf (p : JBVJoinOf K) : JBVJoinedOf K :=
  ⟨p.1,p.2.1,LinearMap.ofIsComplProd p.1.2.2.property p.2.2⟩
noncomputable abbrev JBVJoinEquivOf (p : JBVJoinOf K) : JBVJoinedOf K :=
  ⟨p.1,p.2.1,LinearMap.ofIsComplProdEquiv p.1.2.2.property p.2.2⟩
noncomputable abbrev JBVJoinRestrictOf (p : JBVJoinedOf K) : JBVJoinOf K :=
  ⟨p.1,p.2.1,(LinearMap.ofIsComplProdEquiv p.1.2.2.property).symm p.2.2⟩
end
section
variable (K : Type) [Field K]
structure JBVDimTupleOf where
  X : ModuleCat.{0} K
  finite : Module.Finite K X
  n : ℕ
  f : Fin n → X
  ind : LinearIndependent K f
  card : Fintype.card (Fin n) = Module.finrank K X
structure JBVPositiveTupleOf where
  X : ModuleCat.{0} K
  n : ℕ
  f : Fin (n+1) → X
  ind : LinearIndependent K f
  card : Fintype.card (Fin (n+1)) = Module.finrank K X
structure JBVDimSetOf where
  X : ModuleCat.{0} K
  s : Finset X
  ne : s.Nonempty
  ind : LinearIndependent K ((↑) : s → X)
  card : s.card = Module.finrank K X
abbrev JBVSquareFamilyOf := Σ n : ℕ, {f : Fin n → Fin n → K // LinearIndependent K f}
structure JBVEqualEmbeddingOf where
  X : ModuleCat.{0} K
  Y : ModuleCat.{0} K
  fx : Module.Finite K X
  fy : Module.Finite K Y
  f : X →ₗ[K] Y
  inj : Function.Injective f
  dim : Module.finrank K X = Module.finrank K Y
abbrev JBVSpaceIsoOf := Σ X Y : ModuleCat.{0} K, X ≃ₗ[K] Y
variable {K}
noncomputable abbrev JBVDimBasisOf (p : JBVDimTupleOf K) : JBBasisSpaceOf K :=
  let := p.finite
  ⟨p.X,Fin p.n,basisOfLinearIndependentOfCardEqFinrank' p.f p.ind p.card⟩
noncomputable abbrev JBVPosBasisOf (p : JBVPositiveTupleOf K) : JBBasisSpaceOf K :=
  ⟨p.X,Fin (p.n+1),basisOfLinearIndependentOfCardEqFinrank p.ind p.card⟩
open scoped Classical in
noncomputable abbrev JBVSquareBasisOf (p : JBVSquareFamilyOf K) : JBBasisSpaceOf K :=
  ⟨ModuleCat.of K (Fin p.1 → K),Fin p.1,basisOfPiSpaceOfLinearIndependent p.2.property⟩
noncomputable abbrev JBVFinsetBasisOf (p : JBVDimSetOf K) : JBBasisSpaceOf K :=
  ⟨p.X,p.s,finsetBasisOfLinearIndependentOfCardEqFinrank p.ne p.ind p.card⟩
noncomputable abbrev JBVCoercedBasisOf (p : JBVDimSetOf K) : JBBasisSpaceOf K := by
  let s : Set p.X := p.s
  letI : Fintype s := inferInstanceAs (Fintype (↥p.s))
  letI : Nonempty s := ⟨⟨p.ne.choose,p.ne.choose_spec⟩⟩
  have hc : s.toFinset.card = Module.finrank K p.X := by
    rw [Set.toFinset_card]
    exact (Fintype.card_coe p.s).trans p.card
  exact ⟨p.X,s,setBasisOfLinearIndependentOfCardEqFinrank (s := s) p.ind hc⟩
noncomputable abbrev JBVEqualIsomOf (p : JBVEqualEmbeddingOf K) : JBVSpaceIsoOf K :=
  let := p.fx
  let := p.fy
  ⟨p.X,p.Y,p.f.linearEquivOfInjective p.inj p.dim⟩
abbrev JBVEqualOntoOf (p : JBVEqualEmbeddingOf K) : Prop := Function.Surjective p.f
abbrev JBVSpaceOntoOf (p : JBVSpaceIsoOf K) : Prop := Function.Surjective p.2.2
end
section
open scoped TensorProduct
variable (K : Type) [Field K]
abbrev JBVAlgElementOf := Σ S : CommAlgCat.{0} K, S
abbrev JBVSubTensorPairOf (K : Type) [Field K] := Σ S : CommAlgCat.{0} K, Submodule K S × Submodule K S
abbrev JBVSubPureTensorOf (K : Type) [Field K] := Σ S : CommAlgCat.{0} K, Σ M N : Submodule K S, M × N
abbrev JBVSubPointOf (K : Type) [Field K] := Σ S : CommAlgCat.{0} K, Σ M : Submodule K S, M
abbrev JBVSubLeftOf (K : Type) [Field K] := Σ S : CommAlgCat.{0} K, Σ M : Submodule K S, (⊥ : Subalgebra K S) ⊗[K] M
abbrev JBVSubRightOf (K : Type) [Field K] := Σ S : CommAlgCat.{0} K, Σ M : Submodule K S, M ⊗[K] (⊥ : Subalgebra K S)
variable {K} in
abbrev JBVSubMulSurjOf (p : JBVSubTensorPairOf K) : Prop :=
  Function.Surjective (Submodule.mulMap' p.2.1 p.2.2)
variable {K} in
noncomputable abbrev JBVSubMulImageOf (p : JBVSubPureTensorOf K) : JBVAlgElementOf K :=
  ⟨p.1,Submodule.mulMap p.2.1 p.2.2.1 (p.2.2.2.1 ⊗ₜ[K] p.2.2.2.2)⟩
variable {K} in
noncomputable abbrev JBVSubDirectMulOf (p : JBVSubPureTensorOf K) : JBVAlgElementOf K :=
  ⟨p.1,p.2.2.2.1.val * p.2.2.2.2.val⟩
variable {K} in
noncomputable abbrev JBVSubLeftInsertOf (p : JBVSubPointOf K) : JBVSubLeftOf K :=
  ⟨p.1,p.2.1,p.2.1.lTensorOne.symm p.2.2⟩
variable {K} in
noncomputable abbrev JBVSubLeftRemoveOf (p : JBVSubLeftOf K) : JBVSubPointOf K :=
  ⟨p.1,p.2.1,p.2.1.lTensorOne' p.2.2⟩
variable {K} in
noncomputable abbrev JBVSubRightInsertOf (p : JBVSubPointOf K) : JBVSubRightOf K :=
  ⟨p.1,p.2.1,p.2.1.rTensorOne.symm p.2.2⟩
variable {K} in
noncomputable abbrev JBVSubRightRemoveOf (p : JBVSubRightOf K) : JBVSubPointOf K :=
  ⟨p.1,p.2.1,p.2.1.rTensorOne' p.2.2⟩
abbrev JBVAlgTensorPairOf (K : Type) [Field K] := Σ S : CommAlgCat.{0} K, Subalgebra K S × Subalgebra K S
abbrev JBVAlgPureTensorOf (K : Type) [Field K] := Σ S : CommAlgCat.{0} K, Σ M N : Subalgebra K S, M × N
abbrev JBVAlgPointOf (K : Type) [Field K] := Σ S : CommAlgCat.{0} K, Σ M : Subalgebra K S, M
abbrev JBVAlgLeftOf (K : Type) [Field K] := Σ S : CommAlgCat.{0} K, Σ M : Subalgebra K S, (⊥ : Subalgebra K S) ⊗[K] M
abbrev JBVAlgRightOf (K : Type) [Field K] := Σ S : CommAlgCat.{0} K, Σ M : Subalgebra K S, M ⊗[K] (⊥ : Subalgebra K S)
variable {K} in
abbrev JBVAlgMulSurjOf (p : JBVAlgTensorPairOf K) : Prop :=
  Function.Surjective (Subalgebra.mulMap' p.2.1 p.2.2)
variable {K} in
noncomputable abbrev JBVAlgMulImageOf (p : JBVAlgPureTensorOf K) : JBVAlgElementOf K :=
  ⟨p.1,Subalgebra.mulMap p.2.1 p.2.2.1 (p.2.2.2.1 ⊗ₜ[K] p.2.2.2.2)⟩
variable {K} in
noncomputable abbrev JBVAlgDirectMulOf (p : JBVAlgPureTensorOf K) : JBVAlgElementOf K :=
  ⟨p.1,p.2.2.2.1.val * p.2.2.2.2.val⟩
variable {K} in
noncomputable abbrev JBVAlgLeftInsertOf (p : JBVAlgPointOf K) : JBVAlgLeftOf K :=
  ⟨p.1,p.2.1,p.2.1.lTensorBot.symm p.2.2⟩
variable {K} in
noncomputable abbrev JBVAlgLeftRemoveOf (p : JBVAlgLeftOf K) : JBVAlgPointOf K :=
  ⟨p.1,p.2.1,p.2.1.lTensorBot p.2.2⟩
variable {K} in
noncomputable abbrev JBVAlgRightInsertOf (p : JBVAlgPointOf K) : JBVAlgRightOf K :=
  ⟨p.1,p.2.1,p.2.1.rTensorBot.symm p.2.2⟩
variable {K} in
noncomputable abbrev JBVAlgRightRemoveOf (p : JBVAlgRightOf K) : JBVAlgPointOf K :=
  ⟨p.1,p.2.1,p.2.1.rTensorBot p.2.2⟩
abbrev JBVAlgTensorOf := Σ S T : CommAlgCat.{0} K, S ⊗[K] T
abbrev JBVAlgRangeTensorOf := Σ S T : CommAlgCat.{0} K,
  (Algebra.TensorProduct.includeLeft : S →ₐ[K] S ⊗[K] T).range ⊗[K]
    (Algebra.TensorProduct.includeRight : T →ₐ[K] S ⊗[K] T).range
variable {K}
noncomputable abbrev JBVAlgToRangeOf (p : JBVAlgTensorOf K) : JBVAlgRangeTensorOf K :=
  ⟨p.1,p.2.1,Algebra.TensorProduct.algEquivIncludeRange K p.1 p.2.1 p.2.2⟩
noncomputable abbrev JBVLinToRangeOf (p : JBVAlgTensorOf K) : JBVAlgRangeTensorOf K :=
  ⟨p.1,p.2.1,Algebra.TensorProduct.linearEquivIncludeRange K p.1 p.2.1 p.2.2⟩
end
section
open Matrix
variable (R : Type) [CommRing R]
abbrev JBVSLSizeOf := Σ n : ℕ, Matrix.SpecialLinearGroup (Fin n) R
abbrev JBVSLMapOf := JBVSLSizeOf R × (R →+* R)
abbrev JBVSLMatrixOf := Σ n : ℕ, Matrix (Fin n) (Fin n) R
abbrev JBVSLCoordOf := Σ n : ℕ, (Fin n → R) ≃ₗ[R] (Fin n → R)
abbrev JBVSLZOf := Σ n : ℕ, Subgroup.center (Matrix.SpecialLinearGroup (Fin n) R)
abbrev JBVSLRootOf := Σ n : ℕ, rootsOfUnity (max (Fintype.card (Fin n)) 1) R
abbrev JBVSLMarkedOf := Σ n : ℕ, Fin n × Subgroup.center (Matrix.SpecialLinearGroup (Fin n) R)
variable {R}
noncomputable abbrev JBVSLMatrixImageOf (p : JBVSLSizeOf R) : JBVSLMatrixOf R :=
  ⟨p.1,Matrix.SpecialLinearGroup.coeMonoidHom p.2⟩
noncomputable abbrev JBVSLMappedOf (p : JBVSLMapOf R) : JBVSLSizeOf R :=
  ⟨p.1.1,Matrix.SpecialLinearGroup.map p.2 p.1.2⟩
noncomputable abbrev JBVSLDirectMapOf (p : JBVSLMapOf R) : JBVSLMatrixOf R :=
  ⟨p.1.1,p.2.mapMatrix p.1.2.val⟩
noncomputable abbrev JBVSLActionOf (p : JBVSLSizeOf R) : JBVSLCoordOf R :=
  ⟨p.1,Matrix.SpecialLinearGroup.toLin' p.2⟩
abbrev JBVSLFaithOf (p : JBVSLCoordOf R) : Prop := Function.Injective p.2
abbrev JBVSLDetOf (p : JBVSLMatrixOf R) : Prop := p.2.det = 1
noncomputable abbrev JBVSLRootImageOf (p : JBVSLZOf R) : JBVSLRootOf R :=
  ⟨p.1,Matrix.SpecialLinearGroup.center_equiv_rootsOfUnity p.2⟩
noncomputable abbrev JBVSLCentralOf (p : JBVSLRootOf R) : JBVSLZOf R :=
  ⟨p.1,Matrix.SpecialLinearGroup.center_equiv_rootsOfUnity.symm p.2⟩
noncomputable abbrev JBVSLMarkedValueOf (p : JBVSLMarkedOf R) : R :=
  ((Matrix.SpecialLinearGroup.center_equiv_rootsOfUnity' p.2.1 p.2.2 : Rˣ) : R)
noncomputable abbrev JBVSLDiagValueOf (p : JBVSLMarkedOf R) : R :=
  p.2.2.val.val p.2.1 p.2.1
abbrev JBIntegralModularOf := Matrix.SpecialLinearGroup (Fin 2) ℤ
noncomputable abbrev JBModularRotateOf (p : JBIntegralModularOf) : JBIntegralModularOf :=
  ModularGroup.S * p
noncomputable abbrev JBModularRotateBackOf (p : JBIntegralModularOf) : JBIntegralModularOf :=
  ModularGroup.S⁻¹ * p
noncomputable abbrev JBModularShiftOf (p : JBIntegralModularOf) : JBIntegralModularOf :=
  ModularGroup.T * p
noncomputable abbrev JBModularShiftBackOf (p : JBIntegralModularOf) : JBIntegralModularOf :=
  ModularGroup.T⁻¹ * p
end
section
open scoped InnerProductSpace
variable (X : Type) [NormedAddCommGroup X] [InnerProductSpace ℝ X]
structure JBOrthoBlocksOf where
  n : ℕ
  V : Fin n → Submodule ℝ X
  finite : Module.Finite ℝ X
  orth : OrthogonalFamily ℝ (fun i => V i) fun i => (V i).subtypeₗᵢ
  internal : DirectSum.IsInternal V
abbrev JBRealPlaneBasisOf := OrthonormalBasis (Fin 2) ℝ X
abbrev JBRealPlaneIsometryOf := ℂ ≃ₗᵢ[ℝ] X
abbrev JBPlaneChangeOf := JBRealPlaneBasisOf X × (X ≃ₗᵢ[ℝ] X)
abbrev JBOrderedBlockBasisOf := Σ _p : JBOrthoBlocksOf X, OrthonormalBasis (Fin (Module.finrank ℝ X)) ℝ X
variable {X}
noncomputable abbrev JBSubordinateBasisOf (p : JBOrthoBlocksOf X) : JBOrderedBlockBasisOf X :=
  let := p.finite
  ⟨p,p.internal.subordinateOrthonormalBasis rfl p.orth⟩
noncomputable abbrev JBCollectedBasisOf (p : JBOrthoBlocksOf X) : JBOrderedBlockBasisOf X :=
  let := p.finite
  ⟨p,(p.internal.collectedOrthonormalBasis p.orth fun i => stdOrthonormalBasis ℝ (p.V i)).reindex
      (p.internal.sigmaOrthonormalBasisIndexEquiv rfl p.orth)⟩
abbrev JBBlockSubordinateOf (b : JBOrderedBlockBasisOf X) : Prop :=
  ∀ i, ∃ j, b.2 i ∈ b.1.V j
noncomputable abbrev JBPlaneIdentificationOf (p : JBRealPlaneBasisOf X) : JBRealPlaneIsometryOf X :=
  Complex.isometryOfOrthonormal p
noncomputable abbrev JBImagePlaneBasisOf (p : JBRealPlaneIsometryOf X) : JBRealPlaneBasisOf X :=
  Complex.orthonormalBasisOneI.map p
noncomputable abbrev JBPlaneChangedOf (p : JBPlaneChangeOf X) : JBRealPlaneBasisOf X :=
  p.1.map p.2
noncomputable abbrev JBPlaneCompositeOf (p : JBPlaneChangeOf X) : JBRealPlaneIsometryOf X :=
  (Complex.isometryOfOrthonormal p.1).trans p.2
abbrev JBPlaneSurjOf (p : JBRealPlaneIsometryOf X) : Prop := Function.Surjective p
end
section
variable (K : Type) [Field K]
noncomputable abbrev JBVBilinSpaceOf := Σ X : ModuleCat.{0} K, LinearMap.BilinForm K X
noncomputable abbrev JBVBilinActionOf := Σ X : ModuleCat.{0} K, LinearMap.BilinForm K X × Module.End K X × Module.End K X
noncomputable abbrev JBVBilinIsoOf := Σ X Y : ModuleCat.{0} K, LinearMap.BilinForm K X × (X ≃ₗ[K] Y)
noncomputable abbrev JBVBilinFactorsOf := Σ X : ModuleCat.{0} K, (X →ₗ[K] K) × (X →ₗ[K] K)
noncomputable abbrev JBVBilinPairOf := Σ X : ModuleCat.{0} K, (X →ₗ[K] K) × (X →ₗ[K] K) × Module.End K X × Module.End K X
variable {K}
noncomputable abbrev JBVBilinPullOf (p : JBVBilinActionOf K) : JBVBilinSpaceOf K :=
  ⟨p.1,p.2.1.comp p.2.2.1 p.2.2.2⟩
noncomputable abbrev JBVBilinPullLROf (p : JBVBilinActionOf K) : JBVBilinSpaceOf K :=
  ⟨p.1,(p.2.1.compLeft p.2.2.1).compRight p.2.2.2⟩
noncomputable abbrev JBVBilinPullRLOf (p : JBVBilinActionOf K) : JBVBilinSpaceOf K :=
  ⟨p.1,(p.2.1.compRight p.2.2.2).compLeft p.2.2.1⟩
noncomputable abbrev JBVBilinTransportOf (p : JBVBilinIsoOf K) : JBVBilinSpaceOf K :=
  ⟨p.2.1,LinearMap.BilinForm.congr p.2.2.2 p.2.2.1⟩
noncomputable abbrev JBVBilinViaInvOf (p : JBVBilinIsoOf K) : JBVBilinSpaceOf K :=
  ⟨p.2.1,p.2.2.1.comp p.2.2.2.symm.toLinearMap p.2.2.2.symm.toLinearMap⟩
noncomputable abbrev JBVBilinProductOf (p : JBVBilinFactorsOf K) : JBVBilinSpaceOf K :=
  ⟨p.1,LinearMap.BilinForm.linMulLin p.2.1 p.2.2⟩
noncomputable abbrev JBVBilinFactorActionOf (p : JBVBilinPairOf K) : JBVBilinActionOf K :=
  ⟨p.1,LinearMap.BilinForm.linMulLin p.2.1 p.2.2.1,p.2.2.2⟩
noncomputable abbrev JBVBilinPulledFactorsOf (p : JBVBilinPairOf K) : JBVBilinFactorsOf K :=
  ⟨p.1,p.2.1.comp p.2.2.2.1,p.2.2.1.comp p.2.2.2.2⟩
noncomputable abbrev JBVBilinDecompOf (p : JBVBilinSpaceOf K) : Prop :=
  ∃ f g : p.1 →ₗ[K] K, ∀ x y, p.2 x y = f x * g y
end
section
open MeasureTheory ProbabilityTheory
structure JBDiscreteFilterOf where
  S : MeasCat.{0}
  μ : Measure S
  F : Filtration ℕ (inferInstance : MeasurableSpace S)
abbrev JBProcessPropertyOf := Σ s : JBDiscreteFilterOf, (ℕ → s.S → ℝ) → Prop
abbrev JBStableProcessOf := {p : JBProcessPropertyOf // IsStable p.1.F p.2}
abbrev JBProcessTimeSeqOf := Σ s : JBDiscreteFilterOf, ℕ → s.S → WithTop ℕ
abbrev JBLocalWitnessOf := Σ p : JBProcessPropertyOf, {X : ℕ → p.1.S → ℝ // Locally p.2 p.1.F X p.1.μ}
structure JBStablePairOf where
  s : JBDiscreteFilterOf
  X : ℕ → s.S → ℝ
  p : (ℕ → s.S → ℝ) → Prop
  q : (ℕ → s.S → ℝ) → Prop
  hp : IsStable s.F p
  hq : IsStable s.F q
abbrev JBSeqPrelocalOf (p : JBProcessTimeSeqOf) : Prop := IsPreLocalizingSequence p.1.F p.2 p.1.μ
abbrev JBSeqLocalOf (p : JBProcessTimeSeqOf) : Prop := IsLocalizingSequence p.1.F p.2 p.1.μ
abbrev JBSeqTopOf (s : JBDiscreteFilterOf) : JBProcessTimeSeqOf := ⟨s,fun _ _ => ⊤⟩
noncomputable abbrev JBLocalChosenOf (p : JBLocalWitnessOf) : JBProcessTimeSeqOf :=
  ⟨p.1.1,p.2.property.localSeq⟩
abbrev JBProcessStableOf (p : JBProcessPropertyOf) : Prop := IsStable p.1.F p.2
abbrev JBLocalizedPropertyOf (p : JBStableProcessOf) : JBProcessPropertyOf :=
  ⟨p.val.1,fun X => Locally p.val.2 p.val.1.F X p.val.1.μ⟩
abbrev JBPairLocalAndOf (p : JBStablePairOf) : Prop :=
  Locally (fun X => p.p X ∧ p.q X) p.s.F p.X p.s.μ
abbrev JBPairLocalLeftOf (p : JBStablePairOf) : Prop := Locally p.p p.s.F p.X p.s.μ
abbrev JBPairLocalRightOf (p : JBStablePairOf) : Prop := Locally p.q p.s.F p.X p.s.μ
end
section
variable (X : Type) [MetricSpace X]
abbrev JBCountableSchemeOf (X : Type) [MetricSpace X] := List ℕ → Set X
abbrev JBSchemeBranchMapOf (X : Type) [MetricSpace X] := Σ s : Set (ℕ → ℕ), s → X
structure JBSchemeNestedOf where
  A : List ℕ → Set X
  nest : CantorScheme.ClosureAntitone A
structure JBSchemeSeparatedOf where
  A : List ℕ → Set X
  disj : CantorScheme.Disjoint A
  diam : CantorScheme.VanishingDiam A
structure JBSchemeFullOf where
  complete : CompleteSpace X
  A : List ℕ → Set X
  nest : CantorScheme.ClosureAntitone A
  diam : CantorScheme.VanishingDiam A
  ne : ∀ l, (A l).Nonempty
variable {X}
abbrev JBSchemeNestedDataOf (p : JBSchemeNestedOf X) : JBCountableSchemeOf X := p.A
abbrev JBSchemeSeparatedDataOf (p : JBSchemeSeparatedOf X) : JBCountableSchemeOf X := p.A
abbrev JBSchemeFullDataOf (p : JBSchemeFullOf X) : JBCountableSchemeOf X := p.A
abbrev JBSchemeShrinkingOf (p : JBCountableSchemeOf X) : Prop := CantorScheme.VanishingDiam p
abbrev JBSchemeSiblingOf (p : JBCountableSchemeOf X) : Prop := CantorScheme.Disjoint p
abbrev JBSchemeDescendingOf (p : JBCountableSchemeOf X) : Prop := CantorScheme.Antitone p
noncomputable abbrev JBSchemeInducedOf (p : JBCountableSchemeOf X) : JBSchemeBranchMapOf X :=
  CantorScheme.inducedMap p
abbrev JBSchemeBranchInjectiveOf (p : JBSchemeBranchMapOf X) : Prop := Function.Injective p.2
abbrev JBSchemeBranchContinuousOf (p : JBSchemeBranchMapOf X) : Prop := Continuous p.2
abbrev JBSchemeBranchTotalOf (p : JBSchemeBranchMapOf X) : Prop := p.1 = Set.univ
end
section
structure JBQuotientSourceOf where
  X : TopCat.{0}
  Y : TopCat.{0}
  f : C(X, Y)
  quotient : Topology.IsQuotientMap f
variable (T : Type) [TopologicalSpace T]
abbrev JBSummandMapsOf := Σ I : Type, Σ X : I → TopCat.{0}, ∀ i, C(X i,T)
abbrev JBSumMapOf := Σ I : Type, Σ X : I → TopCat.{0}, C((Σ i, X i),T)
abbrev JBConstantFibersOf := Σ q : JBQuotientSourceOf, {g : C(q.X,T) // Function.FactorsThrough g q.f}
abbrev JBQuotientMapTargetOf := Σ q : JBQuotientSourceOf, C(q.Y,T)
variable {T}
abbrev JBSummandAssemblyOf (p : JBSummandMapsOf T) : JBSumMapOf T :=
  ⟨p.1,p.2.1,ContinuousMap.sigma (X := fun i => p.2.1 i) p.2.2⟩
abbrev JBSummandCollectionOf (p : JBSumMapOf T) : JBSummandMapsOf T :=
  ⟨p.1,p.2.1,fun i => p.2.2.comp (ContinuousMap.sigmaMk (X := fun j : p.1 => p.2.1 j) i)⟩
abbrev JBSummandEquivOf (p : JBSummandMapsOf T) : JBSumMapOf T :=
  ⟨p.1,p.2.1,ContinuousMap.sigmaEquiv T (fun i => p.2.1 i) p.2.2⟩
abbrev JBSumOntoOf (p : JBSumMapOf T) : Prop := Function.Surjective p.2.2
abbrev JBJointOntoOf (p : JBSummandMapsOf T) : Prop := ∀ y, ∃ i x, p.2.2 i x = y
noncomputable abbrev JBQuotientDescentOf (p : JBConstantFibersOf T) : JBQuotientMapTargetOf T :=
  ⟨p.1,p.1.quotient.lift p.2.val p.2.property⟩
noncomputable abbrev JBQuotientDescentEquivOf (p : JBConstantFibersOf T) : JBQuotientMapTargetOf T :=
  ⟨p.1,p.1.quotient.liftEquiv p.2⟩
noncomputable abbrev JBQuotientUpOf (p : JBQuotientMapTargetOf T) : JBConstantFibersOf T :=
  ⟨p.1,p.1.quotient.liftEquiv.symm p.2⟩
end
section
open MeasureTheory Filter
section
variable (G : Type) [Group G]
structure JBMulMeasuredActionOf where
  X : MeasCat.{0}
  μ : Measure X
  action : MulAction G X
abbrev JBMulActionFilterOf := Σ s : JBMulMeasuredActionOf G, Filter (Set s.X)
structure JBMulActionNetOf where
  s : JBMulMeasuredActionOf G
  I : Type
  l : Filter I
  F : I → Set s.X
variable {G}
noncomputable abbrev JBMulMaxFoelnerOf (s : JBMulMeasuredActionOf G) : JBMulActionFilterOf G :=
  let := s.action
  ⟨s,maxFoelner G s.μ⟩
abbrev JBMulFilterFoelnerOf (p : JBMulActionFilterOf G) : Prop :=
  let := p.1.action
  IsFoelner G p.1.μ p.2 id
abbrev JBMulNetFoelnerOf (p : JBMulActionNetOf G) : Prop :=
  let := p.s.action
  IsFoelner G p.s.μ p.l p.F
abbrev JBMulNetConvergesOf (p : JBMulActionNetOf G) : Prop :=
  let := p.s.action
  Tendsto p.F p.l (maxFoelner G p.s.μ)
abbrev JBMulNetFilterOf (p : JBMulActionNetOf G) : JBMulActionFilterOf G :=
  ⟨p.s,Filter.map p.F p.l⟩
abbrev JBMulFilterRefinesOf (p : JBMulActionFilterOf G) : Prop :=
  let := p.1.action
  p.2 ≤ maxFoelner G p.1.μ
end
section
variable (G : Type) [AddGroup G]
structure JBAddMeasuredActionOf where
  X : MeasCat.{0}
  μ : Measure X
  action : AddAction G X
abbrev JBAddActionFilterOf := Σ s : JBAddMeasuredActionOf G, Filter (Set s.X)
structure JBAddActionNetOf where
  s : JBAddMeasuredActionOf G
  I : Type
  l : Filter I
  F : I → Set s.X
variable {G}
noncomputable abbrev JBAddMaxFoelnerOf (s : JBAddMeasuredActionOf G) : JBAddActionFilterOf G :=
  let := s.action
  ⟨s,maxAddFoelner G s.μ⟩
abbrev JBAddFilterFoelnerOf (p : JBAddActionFilterOf G) : Prop :=
  let := p.1.action
  IsAddFoelner G p.1.μ p.2 id
abbrev JBAddNetFoelnerOf (p : JBAddActionNetOf G) : Prop :=
  let := p.s.action
  IsAddFoelner G p.s.μ p.l p.F
abbrev JBAddNetConvergesOf (p : JBAddActionNetOf G) : Prop :=
  let := p.s.action
  Tendsto p.F p.l (maxAddFoelner G p.s.μ)
abbrev JBAddNetFilterOf (p : JBAddActionNetOf G) : JBAddActionFilterOf G :=
  ⟨p.s,Filter.map p.F p.l⟩
abbrev JBAddFilterRefinesOf (p : JBAddActionFilterOf G) : Prop :=
  let := p.1.action
  p.2 ≤ maxAddFoelner G p.1.μ
end
end
section
open MeasureTheory
section
variable (G : Type) [Group G]
structure JBMulDomainOf where
  X : MeasCat.{0}
  μ : Measure X
  countable : Countable G
  [act : MulAction G X]
  meas : MeasurableConstSMul G X
  inv : SMulInvariantMeasure G X μ
  s : Set X
  fund : IsFundamentalDomain G s μ
attribute [local instance] JBMulDomainOf.act
structure JBMulDomainTestOf where
  d : JBMulDomainOf G
  ν : Measure (Quotient (MulAction.orbitRel G d.X))
  valid : QuotientMeasureEqMeasurePreimage d.μ ν
  U : Set (Quotient (MulAction.orbitRel G d.X))
  hU : MeasurableSet U
variable {G}
noncomputable abbrev JBMulCovolumeOf (p : JBMulDomainOf G) : ENNReal :=
  covolume G p.X p.μ
noncomputable abbrev JBMulDomainMeasureOf (p : JBMulDomainOf G) : ENNReal :=
  p.μ p.s
abbrev JBMulDomainExistsOf (p : JBMulDomainOf G) : Prop :=
  HasFundamentalDomain G p.X p.μ
noncomputable abbrev JBMulQuotientMassOf (p : JBMulDomainTestOf G) : ENNReal :=
  p.ν p.U
noncomputable abbrev JBMulDomainSliceOf (p : JBMulDomainTestOf G) : ENNReal :=
  p.d.μ (((@Quotient.mk _ (MulAction.orbitRel G p.d.X)) ⁻¹' p.U) ∩ p.d.s)
end
section
variable (G : Type) [AddGroup G]
structure JBAddDomainOf where
  X : MeasCat.{0}
  μ : Measure X
  countable : Countable G
  [act : AddAction G X]
  meas : MeasurableConstVAdd G X
  inv : VAddInvariantMeasure G X μ
  s : Set X
  fund : IsAddFundamentalDomain G s μ
attribute [local instance] JBAddDomainOf.act
structure JBAddDomainTestOf where
  d : JBAddDomainOf G
  ν : Measure (Quotient (AddAction.orbitRel G d.X))
  valid : AddQuotientMeasureEqMeasurePreimage d.μ ν
  U : Set (Quotient (AddAction.orbitRel G d.X))
  hU : MeasurableSet U
variable {G}
noncomputable abbrev JBAddCovolumeOf (p : JBAddDomainOf G) : ENNReal :=
  addCovolume G p.X p.μ
noncomputable abbrev JBAddDomainMeasureOf (p : JBAddDomainOf G) : ENNReal :=
  p.μ p.s
abbrev JBAddDomainExistsOf (p : JBAddDomainOf G) : Prop :=
  HasAddFundamentalDomain G p.X p.μ
noncomputable abbrev JBAddQuotientMassOf (p : JBAddDomainTestOf G) : ENNReal :=
  p.ν p.U
noncomputable abbrev JBAddDomainSliceOf (p : JBAddDomainTestOf G) : ENNReal :=
  p.d.μ (((@Quotient.mk _ (AddAction.orbitRel G p.d.X)) ⁻¹' p.U) ∩ p.d.s)
end
end
section
open MeasureTheory
open scoped NNReal ENNReal CompactlySupported
structure JBRieszCompactOf where
  X : TopCat.{0}
  [sep : T2Space X]
  [lc : LocallyCompactSpace X]
  [meas : MeasurableSpace X]
  [borel : BorelSpace X]
  L : C_c(X, ℝ≥0) →ₗ[ℝ≥0] ℝ≥0
  K : TopologicalSpace.Compacts X
attribute [local instance] JBRieszCompactOf.sep JBRieszCompactOf.lc JBRieszCompactOf.meas JBRieszCompactOf.borel
noncomputable abbrev JBRieszCompactMeasureOf (p : JBRieszCompactOf) : ENNReal :=
  NNRealRMK.rieszMeasure p.L (p.K : Set p.X)
noncomputable abbrev JBRieszCompactContentOf (p : JBRieszCompactOf) : ENNReal :=
  rieszContent p.L p.K
noncomputable abbrev JBRieszCompactInfOf (p : JBRieszCompactOf) : ENNReal :=
  rieszContentAux p.L p.K
abbrev JBRieszRegularOf (p : JBRieszCompactOf) : Prop :=
  (rieszContent p.L).ContentRegular
structure JBPreVariationTestOf where
  X : MeasCat.{0}
  f : Set X → ENNReal
  sub : IsSigmaSubadditiveSetFun f
  empty : f ∅ = 0
  s : Set X
  meas : MeasurableSet s
noncomputable abbrev JBPreVariationMeasureOf (p : JBPreVariationTestOf) : ENNReal :=
  preVariation p.f p.sub p.empty p.s
noncomputable abbrev JBPreVariationSupOf (p : JBPreVariationTestOf) : ENNReal :=
  preVariationFun p.f p.s
noncomputable abbrev JBPreVariationVectorOf (p : JBPreVariationTestOf) : ENNReal :=
  ennrealPreVariation p.f p.sub p.empty p.s
end
section
open MeasureTheory ProbabilityTheory Finset
structure JBStepKernelsOf where
  X : ℕ → MeasCat.{0}
  κ : ∀ n : ℕ, Kernel (∀ i : Iic n, X i) (X (n+1))
  markov : ∀ n, IsMarkovKernel (κ n)
structure JBPathStartOf where
  s : JBStepKernelsOf
  m : Measure (s.X 0)
  prob : IsProbabilityMeasure m
structure JBPathHistoryOf where
  s : JBStepKernelsOf
  n : ℕ
  x : ∀ i : Iic n, s.X i
abbrev JBTrajectoryLawOf := Σ X : ℕ → MeasCat.{0}, Measure (∀ n, X n)
noncomputable abbrev JBTrajectoryOf (p : JBPathStartOf) : JBTrajectoryLawOf :=
  let := p.s.markov
  ⟨p.s.X,Kernel.trajMeasure (X := fun i => p.s.X i) p.m p.s.κ⟩
noncomputable abbrev JBTrajectoryKernelOf (p : JBPathHistoryOf) : JBTrajectoryLawOf :=
  let := p.s.markov
  ⟨p.s.X,Kernel.traj (X := fun i => p.s.X i) p.s.κ p.n p.x⟩
noncomputable abbrev JBTrajectoryExtensionOf (p : JBPathHistoryOf) : JBTrajectoryLawOf :=
  let := p.s.markov
  ⟨p.s.X,Kernel.trajFun (X := fun i => p.s.X i) p.s.κ p.n p.x⟩
abbrev JBTrajectoryProbOf (p : JBTrajectoryLawOf) : Prop := IsProbabilityMeasure p.2
abbrev JBHistoryConsistentOf (p : JBPathHistoryOf) : Prop :=
  let := p.s.markov
  IsProjectiveLimit (JBTrajectoryExtensionOf p).2
    (inducedFamily (X := fun i => p.s.X i) fun b => Kernel.partialTraj (X := fun i => p.s.X i) p.s.κ p.n b p.x)
abbrev JBHistoryNextOf (p : JBPathHistoryOf) : Prop :=
  ((JBTrajectoryKernelOf p).2.map fun y => y (p.n + 1)) = p.s.κ p.n p.x
end
section
open MeasureTheory ProbabilityTheory MeasurableSpace
open scoped ProbabilityTheory
structure JBFiniteJointKernelOf where
  A : MeasCat.{0}
  B : MeasCat.{0}
  Y : MeasCat.{0}
  gen : CountableOrCountablyGenerated A B
  std : StandardBorelSpace Y
  ne : Nonempty Y
  κ : Kernel A (B × Y)
  fin : IsFiniteKernel κ
abbrev JBGeneratedJointOf := {p : JBFiniteJointKernelOf // CountablyGenerated p.B}
abbrev JBJointFactorOf := Σ p : JBFiniteJointKernelOf, Kernel (p.A × p.B) p.Y
noncomputable abbrev JBChosenFactorOf (p : JBFiniteJointKernelOf) : JBJointFactorOf :=
  let := p.gen
  let := p.std
  let := p.ne
  let := p.fin
  ⟨p,p.κ.condKernel⟩
noncomputable abbrev JBBorelFactorOf (p : JBGeneratedJointOf) : JBJointFactorOf :=
  let := p.property
  let := p.val.std
  let := p.val.ne
  let := p.val.fin
  ⟨p.val,p.val.κ.condKernelBorel⟩
abbrev JBFactorMarkovOf (p : JBJointFactorOf) : Prop := IsMarkovKernel p.2
abbrev JBFactorReconstructsOf (p : JBJointFactorOf) : Prop := p.1.κ.fst ⊗ₖ p.2 = p.1.κ
structure JBRealJointOf where
  A : MeasCat.{0}
  B : MeasCat.{0}
  gen : CountablyGenerated B
  κ : Kernel A (B × ℝ)
  fin : IsFiniteKernel κ
abbrev JBRealFactorPairOf := Σ p : JBRealJointOf, Kernel (p.A × p.B) ℝ
noncomputable abbrev JBRealFactorOf (p : JBRealJointOf) : JBRealFactorPairOf :=
  let := p.gen
  let := p.fin
  ⟨p,p.κ.condKernelReal⟩
abbrev JBRealFactorReconstructsOf (p : JBRealFactorPairOf) : Prop := p.1.κ.fst ⊗ₖ p.2 = p.1.κ
structure JBRealCodedKernelOf where
  A : MeasCat.{0}
  Y : MeasCat.{0}
  [std : StandardBorelSpace Y]
  [ne : Nonempty Y]
  η : Kernel A ℝ
  prob : IsMarkovKernel η
  supp : ∀ a, η a (Set.range (embeddingReal Y))ᶜ = 0
attribute [local instance] JBRealCodedKernelOf.std JBRealCodedKernelOf.ne
abbrev JBDecodedPairOf := Σ p : JBRealCodedKernelOf, Kernel p.A p.Y
noncomputable abbrev JBDecodedKernelOf (p : JBRealCodedKernelOf) : JBDecodedPairOf :=
  ⟨p,Kernel.borelMarkovFromReal p.Y p.η⟩
abbrev JBDecodedMarkovOf (p : JBDecodedPairOf) : Prop := IsMarkovKernel p.2
abbrev JBDecodedComapOf (p : JBDecodedPairOf) : Prop :=
  ∀ a, p.2 a = (p.1.η a).comap (embeddingReal p.1.Y)
end
section
open RootPairing.GeckConstruction
attribute [local instance 100] LieRing.ofAssociativeRing
structure JBGeckBaseOf where
  R : Type
  [ring : CommRing R]
  [dom : IsDomain R]
  [zero : CharZero R]
  n : ℕ
  M : ModuleCat.{0} R
  N : ModuleCat.{0} R
  P : RootPairing (Fin n) R M N
  [cryst : P.IsCrystallographic]
  b : P.Base
attribute [local instance] JBGeckBaseOf.ring JBGeckBaseOf.dom JBGeckBaseOf.zero JBGeckBaseOf.cryst
abbrev JBGeckNodeOf := Σ p : JBGeckBaseOf, p.b.support
abbrev JBGeckMatrixOf := Σ p : JBGeckBaseOf,
  Matrix (p.b.support ⊕ Fin p.n) (p.b.support ⊕ Fin p.n) p.R
abbrev JBGeckVectorOf := Σ p : JBGeckBaseOf, (p.b.support ⊕ Fin p.n) → p.R
abbrev JBGeckSubmoduleOf := Σ p : JBGeckBaseOf,
  LieSubmodule p.R (lieAlgebra p.b) ((p.b.support ⊕ Fin p.n) → p.R)
noncomputable abbrev JBGeckHOf (p : JBGeckNodeOf) : JBGeckMatrixOf := ⟨p.1,h p.2⟩
noncomputable abbrev JBGeckEOf (p : JBGeckNodeOf) : JBGeckMatrixOf := ⟨p.1,e p.2⟩
noncomputable abbrev JBGeckFOf (p : JBGeckNodeOf) : JBGeckMatrixOf := ⟨p.1,f p.2⟩
noncomputable abbrev JBGeckHPrimeOf (p : JBGeckNodeOf) : JBGeckMatrixOf := ⟨p.1,(h' p.2).val.val⟩
abbrev JBGeckMemberOf (p : JBGeckMatrixOf) : Prop := p.2 ∈ lieAlgebra p.1.b
abbrev JBGeckCartanAbelianOf (p : JBGeckBaseOf) : Prop := IsLieAbelian (cartanSubalgebra' p.b)
noncomputable abbrev JBGeckUOf (p : JBGeckNodeOf) : JBGeckVectorOf := ⟨p.1,u p.2⟩
abbrev JBGeckLeftOf (p : JBGeckVectorOf) : Prop := ∀ j, p.2 (Sum.inr j) = 0
noncomputable abbrev JBGeckOmegaOf (p : JBGeckSubmoduleOf) : JBGeckSubmoduleOf :=
  ⟨p.1,ωConjLieSubmodule p.2⟩
abbrev JBGeckFullOf (p : JBGeckSubmoduleOf) : Prop := p.2 = ⊤
end
section
abbrev JBRealGLTwoOf := Matrix.GeneralLinearGroup (Fin 2) ℝ
abbrev JBMobiusPointOf := JBRealGLTwoOf × UpperHalfPlane
noncomputable abbrev JBGLTwoNegOf (g : JBRealGLTwoOf) : JBRealGLTwoOf := -g
abbrev JBGLTwoParabolicOf (g : JBRealGLTwoOf) : Prop := Matrix.GeneralLinearGroup.IsParabolic g
abbrev JBGLTwoHyperbolicOf (g : JBRealGLTwoOf) : Prop := Matrix.GeneralLinearGroup.IsHyperbolic g
abbrev JBGLTwoEllipticOf (g : JBRealGLTwoOf) : Prop := Matrix.GeneralLinearGroup.IsElliptic g
abbrev JBGLTwoZeroPolynomialOf (g : JBRealGLTwoOf) : Prop := g.fixpointPolynomial = 0
abbrev JBGLTwoScalarOf (g : JBRealGLTwoOf) : Prop :=
  g.val ∈ Set.range (Matrix.scalar (Fin 2))
noncomputable abbrev JBGLTwoShearOf (t : ℝ) : JBRealGLTwoOf := Matrix.GeneralLinearGroup.upperRightHom t
noncomputable abbrev JBGLTwoRightOf (g : JBRealGLTwoOf) : ℝ := g 0 1
noncomputable abbrev JBMobiusNegOf (p : JBMobiusPointOf) : JBMobiusPointOf := (-p.1,p.2)
noncomputable abbrev JBMobiusReflectOf (p : JBMobiusPointOf) : JBMobiusPointOf := (UpperHalfPlane.J * p.1,p.2)
noncomputable abbrev JBMobiusNumOf (p : JBMobiusPointOf) : ℝ := ‖UpperHalfPlane.num p.1 p.2‖
noncomputable abbrev JBMobiusDenOf (p : JBMobiusPointOf) : ℝ := ‖UpperHalfPlane.denom p.1 p.2‖
abbrev JBMobiusRegularOf (p : JBMobiusPointOf) : Prop := UpperHalfPlane.denom p.1 p.2 ≠ 0
noncomputable abbrev JBMobiusFormulaOf (p : JBMobiusPointOf) : ℝ :=
  (UpperHalfPlane.smulAux' p.1 p.2).im
noncomputable abbrev JBMobiusHeightOf (p : JBMobiusPointOf) : ℝ :=
  (p.1 • p.2).im
end
section
open scoped ENNReal NNReal
abbrev JBSplitSlotsOf := Σ k l : ℕ, {s : Finset (Fin (k+l)) // s.card = l}
abbrev JBMarkedSlotsOf := Σ n : ℕ, Finset (Fin n)
noncomputable abbrev JBSplitToMarkedOf (p : JBSplitSlotsOf) : JBMarkedSlotsOf :=
  FormalMultilinearSeries.changeOriginIndexEquiv p
noncomputable abbrev JBMarkedToSplitOf (p : JBMarkedSlotsOf) : JBSplitSlotsOf :=
  FormalMultilinearSeries.changeOriginIndexEquiv.symm p
variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
abbrev JBRScalarSeriesOf := FormalMultilinearSeries ℝ E ℝ
structure JBSeriesShiftOf where
  f : JBRScalarSeriesOf E
  x : E
  y : E
  bound : (‖x‖₊ + ‖y‖₊ : ℝ≥0∞) < f.radius
abbrev JBSeriesSlotOf := JBRScalarSeriesOf E × JBSplitSlotsOf
abbrev JBSeriesDegreeOf := JBRScalarSeriesOf E × ℕ
variable {E}
noncomputable abbrev JBShiftedSumOf (p : JBSeriesShiftOf E) : ℝ := (p.f.changeOrigin p.x).sum p.y
noncomputable abbrev JBCombinedSumOf (p : JBSeriesShiftOf E) : ℝ := p.f.sum (p.x + p.y)
noncomputable abbrev JBShiftedSeriesOf (p : JBSeriesShiftOf E) : JBRScalarSeriesOf E := p.f.changeOrigin p.x
abbrev JBSeriesPositiveOf (p : JBRScalarSeriesOf E) : Prop := 0 < p.radius
abbrev JBSeriesDerivRadiusOf (p : JBRScalarSeriesOf E) : Prop := p.radius ≤ p.derivSeries.radius
abbrev JBSeriesDegreeRadiusOf (p : JBSeriesDegreeOf E) : Prop := p.1.radius ≤ (p.1.changeOriginSeries p.2).radius
noncomputable abbrev JBSelectedTermNormOf (p : JBSeriesSlotOf E) : ℝ :=
  ‖p.1.changeOriginSeriesTerm p.2.1 p.2.2.1 p.2.2.2.val p.2.2.2.property‖
noncomputable abbrev JBOriginalTermNormOf (p : JBSeriesSlotOf E) : ℝ :=
  ‖p.1 (p.2.1 + p.2.2.1)‖
end
section
open FormalMultilinearSeries
structure JBTruncOrdersOf where
  m : ℕ
  M : ℕ
  N : ℕ
structure JBTruncListOf extends JBTruncOrdersOf where
  vals : Σ n, Fin n → ℕ
  valid : vals ∈ compPartialSumSource m M N
structure JBTruncCompOf extends JBTruncOrdersOf where
  parts : Σ n, Composition n
  valid : parts ∈ compPartialSumTargetSet m M N
noncomputable abbrev JBListCountOf (p : JBTruncOrdersOf) : ℝ := (compPartialSumSource p.m p.M p.N).card
noncomputable abbrev JBCompCountOf (p : JBTruncOrdersOf) : ℝ := (compPartialSumTarget p.m p.M p.N).card
abbrev JBTruncLengthOf (p : JBTruncListOf) : ℝ := p.vals.1
noncomputable abbrev JBConvertedLengthOf (p : JBTruncListOf) : ℝ := (compChangeOfVariables p.m p.M p.N p.vals p.valid).2.length
abbrev JBCompListedOf (p : JBTruncCompOf) : Prop := p.parts ∈ compPartialSumTarget p.m p.M p.N
variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
abbrev JBEndoSeriesOf := FormalMultilinearSeries ℝ E E
abbrev JBEndoTripleOf := JBEndoSeriesOf E × JBEndoSeriesOf E × JBEndoSeriesOf E
variable {E}
noncomputable abbrev JBCompOuterOf (p : JBEndoTripleOf E) : JBEndoSeriesOf E := (p.1.comp p.2.1).comp p.2.2
noncomputable abbrev JBCompInnerOf (p : JBEndoTripleOf E) : JBEndoSeriesOf E := p.1.comp (p.2.1.comp p.2.2)
abbrev JBSelfConstOf (p : JBEndoSeriesOf E) : Prop := (p.comp p) 0 = p 0
end
section
variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
abbrev JBAffSymOf := E ≃ᵃ[ℝ] E
abbrev JBAffUnitOf := (E →ᵃ[ℝ] E)ˣ
abbrev JBAffScalarOf := E →ᵃ[ℝ] ℝ
abbrev JBAffPullDataOf := JBAffSymOf E × JBAffScalarOf E
abbrev JBAffDilationOf (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] := X × ℝˣ
variable {E}
noncomputable abbrev JBAffSymUnitOf (p : JBAffSymOf E) : JBAffUnitOf E := AffineEquiv.equivUnitsAffineMap p
noncomputable abbrev JBAffUnitSymOf (p : JBAffUnitOf E) : JBAffSymOf E := AffineEquiv.equivUnitsAffineMap.symm p
noncomputable abbrev JBAffConjugateOf (p : JBAffPullDataOf E) : JBAffScalarOf E := p.1.congrLeft ℝ ℝ p.2
noncomputable abbrev JBAffLinearConjugateOf (p : JBAffPullDataOf E) : JBAffScalarOf E := p.1.congrLeftₗ ℝ ℝ p.2
noncomputable abbrev JBAffDilationMapOf (p : JBAffDilationOf E) : JBAffSymOf E := AffineEquiv.homothetyUnitsMulHom p.1 p.2
noncomputable abbrev JBAffDilationCoreOf (p : JBAffDilationOf E) : E := p.1
noncomputable abbrev JBAffDilatedCoreOf (p : JBAffDilationOf E) : E := JBAffDilationMapOf p p.1
abbrev JBAffLinearInverseOf (p : JBAffSymOf E) : Prop :=
  AffineEquiv.linearHom p.symm = (AffineEquiv.linearHom p).symm
end
section
open BoxIntegral
structure JBGaugedGridOf where
  n : ℕ
  I : Box (Fin n)
  π : TaggedPrepartition I
  r : (Fin n → ℝ) → Set.Ioi (0 : ℝ)
structure JBGridPairOf extends JBGaugedGridOf where
  τ : TaggedPrepartition I
  fine₁ : π.IsSubordinate r
  fine₂ : τ.IsSubordinate r
  disj : Disjoint π.iUnion τ.iUnion
structure JBGridCutsOf extends JBGaugedGridOf where
  fine : π.IsSubordinate r
  ρ : Prepartition I
structure JBGridRefineOf extends JBGaugedGridOf where
  fine : π.IsSubordinate r
  f : ∀ J : Box (Fin n), TaggedPrepartition J
  localFine : ∀ J ∈ π, (f J).IsSubordinate r
abbrev JBGaugeFineOf (p : JBGaugedGridOf) : Prop := p.π.IsSubordinate p.r
noncomputable abbrev JBGridUnionOf (p : JBGridPairOf) : JBGaugedGridOf :=
  { p.toJBGaugedGridOf with π := p.π.disjUnion p.τ p.disj }
abbrev JBGridCoversUnionOf (p : JBGridPairOf) : Prop :=
  (JBGridUnionOf p).π.iUnion = p.π.iUnion ∪ p.τ.iUnion
noncomputable abbrev JBGridMeetOf (p : JBGridCutsOf) : JBGaugedGridOf :=
  { p.toJBGaugedGridOf with π := p.π.infPrepartition p.ρ }
noncomputable abbrev JBOldTagsOf (p : JBGridRefineOf) : JBGaugedGridOf :=
  { p.toJBGaugedGridOf with π := p.π.biUnionPrepartition (fun J => (p.f J).toPrepartition) }
noncomputable abbrev JBNewTagsOf (p : JBGridRefineOf) : JBGaugedGridOf :=
  { p.toJBGaugedGridOf with π := p.π.toPrepartition.biUnionTagged p.f }
abbrev JBGridSameCoverOf (p : JBGridRefineOf) : Prop :=
  (JBOldTagsOf p).π.iUnion = (JBNewTagsOf p).π.iUnion
end
section
open MeasureTheory ProbabilityTheory
structure JBKernelBundleOf where
  A : MeasCat.{0}
  X : MeasCat.{0}
  k : Kernel A X
structure JBDensityPairOf extends JBKernelBundleOf where
  η : Kernel A X
  ck : MeasurableSpace.CountableOrCountablyGenerated A X
  fk : IsFiniteKernel k
  fe : IsFiniteKernel η
structure JBDensitySliceOf extends JBDensityPairOf where
  a : A
abbrev JBDensityFirstOf (p : JBDensityPairOf) : JBKernelBundleOf := p.toJBKernelBundleOf
noncomputable abbrev JBDensityRebuiltOf (p : JBDensityPairOf) : JBKernelBundleOf :=
  let _ := p.ck
  let _ := p.fk
  let _ := p.fe
  ⟨p.A, p.X, p.η.withDensity (p.k.rnDeriv p.η) + p.k.singularPart p.η⟩
noncomputable abbrev JBDensityWeightedOf (p : JBDensityPairOf) : JBKernelBundleOf :=
  let _ := p.ck
  let _ := p.fk
  let _ := p.fe
  ⟨p.A, p.X, (p.k + p.η).withDensity (fun a x => Real.toNNReal (p.k.rnDerivAux (p.k + p.η) a x))⟩
abbrev JBDensityJointOf (p : JBDensityPairOf) : Prop :=
  let _ := p.ck
  Measurable (fun z : p.A × p.X => p.k.rnDeriv p.η z.1 z.2)
abbrev JBDensitySetOf (p : JBDensityPairOf) : Prop :=
  let _ := p.ck
  MeasurableSet (p.k.mutuallySingularSet p.η)
abbrev JBDensitySliceMeasOf (p : JBDensitySliceOf) : Prop :=
  let _ := p.ck
  MeasurableSet (p.k.mutuallySingularSetSlice p.η p.a)
abbrev JBDensitySliceNullOf (p : JBDensitySliceOf) : Prop :=
  let _ := p.ck
  p.η p.a (p.k.mutuallySingularSetSlice p.η p.a) = 0
abbrev JBDensitySliceSupportOf (p : JBDensitySliceOf) : Prop :=
  let _ := p.ck
  let _ := p.fk
  let _ := p.fe
  p.k.singularPart p.η p.a (p.k.mutuallySingularSetSlice p.η p.a)ᶜ = 0
end
section
variable (R : Type) [CommRing R]
structure JBPerfectFormOf where
  M : ModuleCat.{0} R
  N : ModuleCat.{0} R
  p : M →ₗ[R] N →ₗ[R] R
  perf : p.IsPerfPair
structure JBPairedComplOf extends JBPerfectFormOf R where
  U : Submodule R M
  V : Submodule R N
  compl : let _ := perf; p.IsPerfectCompl U V
structure JBPairedPointsOf extends JBPerfectFormOf R where
  x : M
  y : N
variable {R}
noncomputable abbrev JBSwappedPairOf (a : JBPerfectFormOf R) : JBPerfectFormOf R :=
  ⟨a.N, a.M, a.p.flip, a.perf.flip⟩
abbrev JBPerfectWholeOf (a : JBPerfectFormOf R) : Prop :=
  let _ := a.perf
  a.p.IsPerfectCompl ⊤ ⊤
abbrev JBPerfectReflexiveOf (a : JBPerfectFormOf R) : Prop := Module.IsReflexive R a.M
noncomputable abbrev JBSwappedComplOf (a : JBPairedComplOf R) : JBPairedComplOf R :=
  let _ := a.perf
  ⟨JBSwappedPairOf a.toJBPerfectFormOf, a.V, a.U, a.compl.flip⟩
noncomputable abbrev JBPairedValueOf (a : JBPairedPointsOf R) : R := a.p a.x a.y
noncomputable abbrev JBDualValueOf (a : JBPairedPointsOf R) : R :=
  let _ := a.perf
  a.p.toPerfPair a.x a.y
noncomputable abbrev JBFlippedDualValueOf (a : JBPairedPointsOf R) : R :=
  let _ := a.perf
  let _ := Module.IsReflexive.of_isPerfPair a.p.flip
  a.p.toPerfPair.flip a.y a.x
end
section
variable (R : Type) [CommRing R]
structure JBRectArrayOf where
  m : ℕ
  n : ℕ
  a : Matrix (Fin m) (Fin n) R
structure JBRectFormOf where
  m : ℕ
  n : ℕ
  b : (Fin m → R) →ₗ[R] (Fin n → R) →ₗ[R] R
structure JBTwistedRectArrayOf extends JBRectArrayOf R where
  σ : R →+* R
  τ : R →+* R
structure JBTwistedRectFormOf where
  m : ℕ
  n : ℕ
  σ : R →+* R
  τ : R →+* R
  b : (Fin m → R) →ₛₗ[σ] (Fin n → R) →ₛₗ[τ] R
variable {R}
noncomputable abbrev JBRectToFormOf (p : JBRectArrayOf R) : JBRectFormOf R :=
  ⟨p.m, p.n, Matrix.toLinearMap₂' R p.a⟩
noncomputable abbrev JBFormToRectOf (p : JBRectFormOf R) : JBRectArrayOf R :=
  ⟨p.m, p.n, LinearMap.toMatrix₂' R p.b⟩
noncomputable abbrev JBTwistToFormOf (p : JBTwistedRectArrayOf R) : JBTwistedRectFormOf R :=
  ⟨p.m, p.n, p.σ, p.τ, Matrix.toLinearMapₛₗ₂' R p.σ p.τ p.a⟩
noncomputable abbrev JBFormToTwistOf (p : JBTwistedRectFormOf R) : JBTwistedRectArrayOf R :=
  ⟨⟨p.m, p.n, LinearMap.toMatrixₛₗ₂' R p.b⟩, p.σ, p.τ⟩
abbrev JBRectBasisValuesOf (p : JBRectArrayOf R) : Prop :=
  ∀ i j, (JBRectToFormOf p).b (Pi.single i 1) (Pi.single j 1) = p.a i j
abbrev JBTwistedBasisValuesOf (p : JBTwistedRectArrayOf R) : Prop :=
  ∀ i j, (JBTwistToFormOf p).b (Pi.single i 1) (Pi.single j 1) = p.a i j
end
section
structure JBStarElementOf where
  M : ModuleCat.{0} ℂ
  inv : StarAddMonoid M
  compat : let _ := inv; StarModule ℂ M
  x : M
noncomputable abbrev JBStarRealOf (a : JBStarElementOf) : JBStarElementOf :=
  let _ := a.inv
  let _ := a.compat
  { a with x := (realPart a.x : a.M) }
noncomputable abbrev JBStarImagOf (a : JBStarElementOf) : JBStarElementOf :=
  let _ := a.inv
  let _ := a.compat
  { a with x := (imaginaryPart a.x : a.M) }
noncomputable abbrev JBStarTurnOf (a : JBStarElementOf) : JBStarElementOf :=
  { a with x := Complex.I • a.x }
noncomputable abbrev JBStarRebuiltOf (a : JBStarElementOf) : JBStarElementOf :=
  let _ := a.inv
  let _ := a.compat
  { a with x := (realPart a.x : a.M) + Complex.I • (imaginaryPart a.x : a.M) }
abbrev JBStarFixedOf (a : JBStarElementOf) : Prop :=
  let _ := a.inv
  IsSelfAdjoint a.x
abbrev JBIUnitOf := Σ A : AlgCat.{0} ℝ, {i : A // i * i = -1}
abbrev JBComplexLiftOf := Σ A : AlgCat.{0} ℝ, ℂ →ₐ[ℝ] A
abbrev JBLiftArgumentOf := JBIUnitOf × ℂ
abbrev JBRealAlgValueOf := Σ A : AlgCat.{0} ℝ, A
noncomputable abbrev JBIMorphismOf (a : JBIUnitOf) : JBComplexLiftOf := ⟨a.1, Complex.lift a.2⟩
noncomputable abbrev JBIRootOf (a : JBComplexLiftOf) : JBIUnitOf := ⟨a.1, Complex.lift.symm a.2⟩
noncomputable abbrev JBIEvaluationOf (a : JBLiftArgumentOf) : JBRealAlgValueOf := ⟨a.1.1, Complex.lift a.1.2 a.2⟩
noncomputable abbrev JBIExpansionOf (a : JBLiftArgumentOf) : JBRealAlgValueOf :=
  ⟨a.1.1, algebraMap ℝ a.1.1 (Complex.basisOneI.repr a.2 0) +
    Complex.basisOneI.repr a.2 1 • a.1.2.val⟩
end
section
variable (R : Type) [CommRing R]
abbrev JBPMapListOf := Σ I : Type, Σ M : ModuleCat.{0} R, Σ N : I → ModuleCat.{0} R, ∀ i, M →ₗ[R] N i
abbrev JBPMapProductOf := Σ I : Type, Σ M : ModuleCat.{0} R, Σ N : I → ModuleCat.{0} R, M →ₗ[R] ∀ i, N i
abbrev JBPIndexFlatOf := Σ I : Type, Σ J : I → Type, Σ N : ∀ i, J i → ModuleCat.{0} R, ∀ z : Sigma J, N z.1 z.2
abbrev JBPIndexCurriedOf := Σ I : Type, Σ J : I → Type, Σ N : ∀ i, J i → ModuleCat.{0} R, ∀ i j, N i j
abbrev JBPVectorTupleOf := Σ n : ℕ, Σ M : ModuleCat.{0} R, Fin n → M
abbrev JBPVectorMapOf := Σ n : ℕ, Σ M : ModuleCat.{0} R, (Fin n → R) →ₗ[R] M
structure JBPRestrictedOf where
  I : Type
  S : Set I
  M : I → ModuleCat.{0} R
  N : ∀ i, Submodule R (M i)
  x : ∀ i, M i
  mem : ∀ i ∈ S, x i ∈ N i
variable {R}
noncomputable abbrev JBPMapAssembleOf (p : JBPMapListOf R) : JBPMapProductOf R :=
  ⟨p.1,p.2.1,p.2.2.1,LinearEquiv.linearMapPi R p.2.2.2⟩
noncomputable abbrev JBPMapProjectOf (p : JBPMapProductOf R) : JBPMapListOf R :=
  ⟨p.1,p.2.1,p.2.2.1,(LinearEquiv.linearMapPi R).symm p.2.2.2⟩
noncomputable abbrev JBPIndexCurryOf (p : JBPIndexFlatOf R) : JBPIndexCurriedOf R :=
  ⟨p.1,p.2.1,p.2.2.1,LinearEquiv.piCurry R (fun i j => p.2.2.1 i j) p.2.2.2⟩
noncomputable abbrev JBPIndexUncurryOf (p : JBPIndexCurriedOf R) : JBPIndexFlatOf R :=
  ⟨p.1,p.2.1,p.2.2.1,(LinearEquiv.piCurry R (fun i j => p.2.2.1 i j)).symm p.2.2.2⟩
noncomputable abbrev JBPGetTupleOf (p : JBPVectorMapOf R) : JBPVectorTupleOf R :=
  ⟨p.1,p.2.1,LinearEquiv.piRing R p.2.1 (Fin p.1) R p.2.2⟩
noncomputable abbrev JBPGetMapOf (p : JBPVectorTupleOf R) : JBPVectorMapOf R :=
  ⟨p.1,p.2.1,(LinearEquiv.piRing R p.2.1 (Fin p.1) R).symm p.2.2⟩
abbrev JBPRestrictedMemOf (p : JBPRestrictedOf R) : Prop := p.x ∈ Submodule.pi p.S p.N
end
section
variable (A : Type) [CStarAlgebra A]
structure JBSpectralInputOf where
  a : A
  ha : IsStarNormal a
  f : ContinuousMap (spectrum ℂ a) ℂ
structure JBSpectralEnclosureOf where
  a : A
  ha : IsStarNormal a
  s : Set ℂ
  hs : spectrum ℂ a ⊆ s
structure JBSpectralUnitOf where
  a : A
  ha : IsStarNormal a
  f : ℂ → ℂ
  hf : ContinuousOn f (spectrum ℂ a)
  hn : ∀ z ∈ spectrum ℂ a, f z ≠ 0
variable {A}
noncomputable abbrev JBSpectralImageOf (p : JBSpectralInputOf A) : A := cfcHom p.ha p.f
noncomputable abbrev JBSpectralLinearOf (p : JBSpectralInputOf A) : A := cfcL p.ha p.f
noncomputable abbrev JBSpectralIdOf (p : JBSpectralEnclosureOf A) : A :=
  cfcHomSuperset p.ha p.hs ((ContinuousMap.id ℂ).restrict p.s)
abbrev JBSpectralBaseOf (p : JBSpectralEnclosureOf A) : A := p.a
abbrev JBSpectralDerivedOf (p : JBSpectralEnclosureOf A) : Prop :=
  Function.Injective (cfcₙHom_of_cfcHom ℂ p.ha)
noncomputable abbrev JBSpectralUnitValueOf (p : JBSpectralUnitOf A) : A :=
  (cfcUnits p.f p.a p.hn p.hf p.ha).val
noncomputable abbrev JBSpectralDirectOf (p : JBSpectralUnitOf A) : A := cfc p.f p.a
abbrev JBSpectralInvertibleOf (p : JBSpectralUnitOf A) : Prop := IsUnit (JBSpectralUnitValueOf p)
end
section
variable (A : Type) [NonUnitalCStarAlgebra A]
structure JBZeroSpectrumInputOf where
  a : A
  ha : IsStarNormal a
  f : ContinuousMapZero (quasispectrum ℂ a) ℂ
structure JBZeroSpectrumDomainOf where
  a : A
  ha : IsStarNormal a
  s : Set ℂ
  hs : quasispectrum ℂ a ⊆ s
variable {A}
noncomputable abbrev JBZeroSpectrumImageOf (p : JBZeroSpectrumInputOf A) : A := cfcₙHom p.ha p.f
noncomputable abbrev JBZeroSpectrumLinearOf (p : JBZeroSpectrumInputOf A) : A := cfcₙL p.ha p.f
noncomputable abbrev JBZeroSpectrumIdOf (p : JBZeroSpectrumDomainOf A) : A :=
  let _ : Fact (0 ∈ p.s) := ⟨p.hs (quasispectrum.zero_mem ℂ p.a)⟩
  cfcₙHomSuperset p.ha p.hs (.id p.s)
abbrev JBZeroSpectrumBaseOf (p : JBZeroSpectrumDomainOf A) : A := p.a
end
section
variable (R : Type) [CommRing R]
structure JBRelabelArrayOf where
  I : Type
  J : Type
  X : ModuleCat.{0} R
  a : Matrix I J X
  e : Equiv.Perm I
  f : Equiv.Perm J
structure JBRelabelSquareOf where
  n : ℕ
  A : AlgCat.{0} R
  a : Matrix (Fin n) (Fin n) A
  e : Equiv.Perm (Fin n)
structure JBBlockEndOf where
  n : ℕ
  X : ModuleCat.{0} R
  f : Module.End R (Fin n → X)
structure JBBlockMatOf where
  n : ℕ
  X : ModuleCat.{0} R
  a : Matrix (Fin n) (Fin n) (Module.End R X)
structure JBOrderedEndOf where
  n : ℕ
  X : ModuleCat.{0} R
  b : Module.Basis (Fin n) R X
  f : Module.End R X
structure JBOrderedMatrixOf where
  n : ℕ
  X : ModuleCat.{0} R
  b : Module.Basis (Fin n) R X
  a : Matrix (Fin n) (Fin n) R
structure JBMutualInversesOf where
  m : ℕ
  n : ℕ
  a : Matrix (Fin m) (Fin n) R
  b : Matrix (Fin n) (Fin m) R
  ab : a * b = 1
  ba : b * a = 1
variable {R}
noncomputable abbrev JBAddRelabelOf (p : JBRelabelArrayOf R) : JBRelabelArrayOf R :=
  {p with a := Matrix.reindexAddEquiv p.X p.e p.f p.a}
noncomputable abbrev JBLinRelabelOf (p : JBRelabelArrayOf R) : JBRelabelArrayOf R :=
  {p with a := Matrix.reindexLinearEquiv R p.X p.e p.f p.a}
noncomputable abbrev JBRingRelabelOf (p : JBRelabelSquareOf R) : JBRelabelSquareOf R :=
  {p with a := Matrix.reindexRingEquiv p.A p.e p.a}
noncomputable abbrev JBAlgRelabelOf (p : JBRelabelSquareOf R) : JBRelabelSquareOf R :=
  {p with a := Matrix.reindexAlgEquiv R p.A p.e p.a}
noncomputable abbrev JBBlockRingOf (p : JBBlockEndOf R) : JBBlockMatOf R :=
  ⟨p.n,p.X,endVecRingEquivMatrixEnd (Fin p.n) R p.X p.f⟩
noncomputable abbrev JBBlockAlgOf (p : JBBlockEndOf R) : JBBlockMatOf R :=
  ⟨p.n,p.X,endVecAlgEquivMatrixEnd (Fin p.n) R R p.X p.f⟩
noncomputable abbrev JBOrderedEncodeOf (p : JBOrderedEndOf R) : JBOrderedMatrixOf R :=
  ⟨p.n,p.X,p.b,algEquivMatrix p.b p.f⟩
noncomputable abbrev JBOrderedDecodeOf (p : JBOrderedMatrixOf R) : JBOrderedEndOf R :=
  ⟨p.n,p.X,p.b,(algEquivMatrix p.b).symm p.a⟩
abbrev JBMatrixCoordIsoOf (p : JBMutualInversesOf R) : Prop :=
  Function.Bijective (Matrix.toLinOfInv (Pi.basisFun R (Fin p.n)) (Pi.basisFun R (Fin p.m)) p.ab p.ba)
end
section
open Module
variable (R : Type) [CommRing R]
abbrev JBModuleEntryOf := Σ M : ModuleCat.{0} R, M
structure JBBasisAugmentOf where
  n : ℕ
  M : ModuleCat.{0} R
  N : Submodule R M
  b : Basis (Fin n) R N
  y : M
  li : ∀ c : R, ∀ x ∈ N, c • y + x = 0 → c = 0
  sp : ∀ z : M, ∃ c : R, z + c • y ∈ N
structure JBBasisInsideOf where
  n : ℕ
  M : ModuleCat.{0} R
  N : Submodule R M
  O : Submodule R M
  b : Basis (Fin n) R N
  y : M
  h : N ≤ O
  hy : y ∈ O
  li : ∀ c : R, ∀ x ∈ N, c • y + x = 0 → c = 0
  sp : ∀ z ∈ O, ∃ c : R, z + c • y ∈ N
variable {R}
abbrev JBExtraEntryOf (p : JBBasisAugmentOf R) : JBModuleEntryOf R := ⟨p.M,p.y⟩
noncomputable abbrev JBPrefixEntryOf (p : JBBasisAugmentOf R) : JBModuleEntryOf R :=
  ⟨p.M,Basis.mkFinCons p.y p.b p.li p.sp 0⟩
noncomputable abbrev JBSuffixEntryOf (p : JBBasisAugmentOf R) : JBModuleEntryOf R :=
  ⟨p.M,Basis.mkFinSnoc p.b p.y p.li p.sp (Fin.last p.n)⟩
abbrev JBAugmentRetainsOf (p : JBBasisAugmentOf R) : Prop :=
  ∀ i : Fin p.n, Basis.mkFinCons p.y p.b p.li p.sp i.succ = (p.b i).val
abbrev JBInsideEntryOf (p : JBBasisInsideOf R) : JBModuleEntryOf R := ⟨p.M,p.y⟩
noncomputable abbrev JBInsidePrefixOf (p : JBBasisInsideOf R) : JBModuleEntryOf R :=
  ⟨p.M,(Basis.mkFinConsOfLE p.y p.hy p.b p.h p.li p.sp 0).val⟩
noncomputable abbrev JBInsideSuffixOf (p : JBBasisInsideOf R) : JBModuleEntryOf R :=
  ⟨p.M,(Basis.mkFinSnocOfLE p.b p.h p.y p.hy p.li p.sp (Fin.last p.n)).val⟩
abbrev JBInsideRetainsOf (p : JBBasisInsideOf R) : Prop :=
  ∀ i : Fin p.n, (Basis.mkFinConsOfLE p.y p.hy p.b p.h p.li p.sp i.succ).val = (p.b i).val
end
section
variable (R : Type) [CommRing R]
structure JBPartialSpanOf where
  I : Type
  M : ModuleCat.{0} R
  v : I → M
  s : Set I
structure JBSpannedEntryOf where
  M : ModuleCat.{0} R
  s : Set M
  x : Submodule.span R s
structure JBShearComboOf where
  I : Type
  M : ModuleCat.{0} R
  v : I → M
  w : I →₀ R
  i : I
  c : I → R
  h : c i = 0
structure JBWeightsTotalOf (t : R) where
  I : Type
  M : ModuleCat.{0} R
  s : Finset I
  v : I → M
  b : M
  w : I → R
  h : ∑ i ∈ s, w i = t
abbrev JBAffineWeightsOf := JBWeightsTotalOf R 1
abbrev JBBalancedWeightsOf := JBWeightsTotalOf R 0
variable {R}
abbrev JBPartialSpanSurjOf (p : JBPartialSpanOf R) : Prop :=
  LinearMap.range (Finsupp.linearCombinationOn p.I p.M R p.v p.s) = ⊤
abbrev JBSpannedValueOf (p : JBSpannedEntryOf R) : JBModuleEntryOf R := ⟨p.M,p.x.val⟩
noncomputable abbrev JBSpannedRebuiltOf (p : JBSpannedEntryOf R) : JBModuleEntryOf R :=
  ⟨p.M,Finsupp.bilinearCombination R R ((↑) : p.s → p.M) (Span.repr R p.s p.x)⟩
noncomputable abbrev JBShearWeightsOf (p : JBShearComboOf R) : JBModuleEntryOf R :=
  ⟨p.M,Finsupp.linearCombination R p.v (Finsupp.addSingleEquiv p.i p.c p.h p.w)⟩
noncomputable abbrev JBShearVectorsOf (p : JBShearComboOf R) : JBModuleEntryOf R :=
  ⟨p.M,Finsupp.linearCombination R (p.v + (p.c · • p.v p.i)) p.w⟩
noncomputable abbrev JBAffineValueOf (p : JBAffineWeightsOf R) : JBModuleEntryOf R :=
  ⟨p.M,p.s.affineCombination R p.v p.w⟩
noncomputable abbrev JBAffineCenteredOf (p : JBAffineWeightsOf R) : JBModuleEntryOf R :=
  ⟨p.M,p.s.weightedVSubOfPoint p.v p.b p.w +ᵥ p.b⟩
noncomputable abbrev JBBalancedValueOf (p : JBBalancedWeightsOf R) : JBModuleEntryOf R :=
  ⟨p.M,p.s.weightedVSub p.v p.w⟩
noncomputable abbrev JBBalancedCenteredOf (p : JBBalancedWeightsOf R) : JBModuleEntryOf R :=
  ⟨p.M,p.s.weightedVSubOfPoint p.v p.b p.w⟩
end
section
structure JBDenseBoundOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] where
  X : ModuleCat.{0} ℝ
  e : X →ₗ[ℝ] E
  f : X →ₗ[ℝ] E
  x : X
  C : ℝ
  dense : DenseRange e
  bound : ∀ t, ‖f t‖ ≤ C * ‖e t‖
structure JBDenseIsometryOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] where
  X : ModuleCat.{0} ℝ
  e : X →ₗ[ℝ] E
  f : X →ₗ[ℝ] E
  x : X
  dense : DenseRange e
  norm : ∀ t, ‖f t‖ = ‖e t‖
structure JBDenseDualOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] where
  X : ModuleCat.{0} ℝ
  Y : ModuleCat.{0} ℝ
  e : X →ₗ[ℝ] E
  d : Y →ₗ[ℝ] E
  f : X ≃ₗ[ℝ] Y
  x : X
  dense : DenseRange e
  dense' : DenseRange d
  norm : ∀ t, ‖d (f t)‖ = ‖e t‖
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
noncomputable abbrev JBDenseBoundEvalOf (p : JBDenseBoundOf E) : E := p.f.extendOfNorm p.e (p.e p.x)
noncomputable abbrev JBDenseBoundOriginalOf (p : JBDenseBoundOf E) : E := p.f p.x
abbrev JBDenseBoundGlobalOf (p : JBDenseBoundOf E) : Prop :=
  ∀ y : E, ‖p.f.extendOfNorm p.e y‖ ≤ p.C * ‖y‖
noncomputable abbrev JBDenseIsoEvalOf (p : JBDenseIsometryOf E) : E :=
  p.f.extendOfIsometry p.dense p.norm (p.e p.x)
noncomputable abbrev JBDenseIsoOriginalOf (p : JBDenseIsometryOf E) : E := p.f p.x
noncomputable abbrev JBDenseDualIsoEvalOf (p : JBDenseDualOf E) : E :=
  p.f.extendOfIsometry p.e p.d p.dense p.dense' p.norm (p.e p.x)
noncomputable abbrev JBDenseDualContEvalOf (p : JBDenseDualOf E) : E :=
  p.f.extend p.e p.d p.dense ⟨1,by simp [p.norm]⟩ p.dense' ⟨1,by
    intro y
    simpa using (p.norm (p.f.symm y)).symm.le⟩ (p.e p.x)
noncomputable abbrev JBDenseDualOrigOf (p : JBDenseDualOf E) : E := p.d (p.f p.x)
end
section
open scoped TensorProduct
variable (R : Type) [CommRing R]
structure JBJointMultiOf where
  I : Type
  J : Type
  N : I ⊕ J → ModuleCat.{0} R
  M : ModuleCat.{0} R
  f : MultilinearMap R (fun i => N i) M
structure JBSplitMultiOf where
  I : Type
  J : Type
  N : I ⊕ J → ModuleCat.{0} R
  M : ModuleCat.{0} R
  f : MultilinearMap R (fun i => N (.inl i)) (MultilinearMap R (fun j => N (.inr j)) M)
structure JBVarFactorsOf where
  I : Type
  J : Type
  N : I ⊕ J → ModuleCat.{0} R
  X : ModuleCat.{0} R
  Y : ModuleCat.{0} R
  a : MultilinearMap R (fun i => N (.inl i)) X
  b : MultilinearMap R (fun j => N (.inr j)) Y
structure JBConstFactorsOf where
  I : Type
  J : Type
  N : ModuleCat.{0} R
  X : ModuleCat.{0} R
  Y : ModuleCat.{0} R
  a : MultilinearMap R (fun _ : I => N) X
  b : MultilinearMap R (fun _ : J => N) Y
variable {R}
noncomputable abbrev JBSplitFromJointOf (p : JBJointMultiOf R) : JBSplitMultiOf R :=
  ⟨p.I,p.J,p.N,p.M,p.f.currySum⟩
noncomputable abbrev JBSplitByEquivOf (p : JBJointMultiOf R) : JBSplitMultiOf R :=
  ⟨p.I,p.J,p.N,p.M,MultilinearMap.currySumEquiv p.f⟩
noncomputable abbrev JBJointFromSplitOf (p : JBSplitMultiOf R) : JBJointMultiOf R :=
  ⟨p.I,p.J,p.N,p.M,MultilinearMap.uncurrySum (N := fun i => p.N i) p.f⟩
noncomputable abbrev JBJointVarProductOf (p : JBVarFactorsOf R) : JBJointMultiOf R :=
  ⟨p.I,p.J,p.N,ModuleCat.of R (p.X ⊗[R] p.Y),MultilinearMap.domCoprodDep (N := fun i => p.N i) p.a p.b⟩
noncomputable abbrev JBJointVarTensorOf (p : JBVarFactorsOf R) : JBJointMultiOf R :=
  ⟨p.I,p.J,p.N,ModuleCat.of R (p.X ⊗[R] p.Y),MultilinearMap.domCoprodDep' (N := fun i => p.N i) (p.a ⊗ₜ[R] p.b)⟩
noncomputable abbrev JBJointConstProductOf (p : JBConstFactorsOf R) : JBJointMultiOf R :=
  ⟨p.I,p.J,fun _ => p.N,ModuleCat.of R (p.X ⊗[R] p.Y),MultilinearMap.domCoprod p.a p.b⟩
noncomputable abbrev JBJointConstTensorOf (p : JBConstFactorsOf R) : JBJointMultiOf R :=
  ⟨p.I,p.J,fun _ => p.N,ModuleCat.of R (p.X ⊗[R] p.Y),MultilinearMap.domCoprod' (p.a ⊗ₜ[R] p.b)⟩
abbrev JBJointCurryLinearOf (p : JBJointMultiOf R) : Prop :=
  ∀ c : R, (c • p.f).currySum = c • p.f.currySum
end
section
open MultilinearMap
variable (R : Type) [CommRing R]
structure JBSlotChoiceOf where
  n : ℕ
  k : Fin n → ℕ
  X : ∀ i, Fin (k i) → ModuleCat.{0} R
  Y : ModuleCat.{0} R
  f : ∀ p : ∀ i, Fin (k i), MultilinearMap R (fun i => X i (p i)) Y
  p : ∀ i, Fin (k i)
  x : ∀ i, X i (p i)
structure JBSlotOutputOf where
  n : ℕ
  k : Fin n → ℕ
  Y : ModuleCat.{0} R
  y : Π₀ _ : ∀ i, Fin (k i), Y
structure JBFreeTableOf where
  n : ℕ
  k : Fin n → ℕ
  J : Type
  c : Π₀ _ : (∀ i, Fin (k i)) × J, R
structure JBFreeOperationOf where
  n : ℕ
  k : Fin n → ℕ
  J : Type
  f : MultilinearMap R (fun i => Π₀ _ : Fin (k i), R) (Π₀ _ : J, R)
variable {R}
noncomputable abbrev JBSlotGatherOf (a : JBSlotChoiceOf R) : JBSlotOutputOf R :=
  ⟨a.n,a.k,a.Y,dfinsuppFamily (R := R) (M := fun i j => a.X i j) (N := fun _ => a.Y)
    a.f (fun i => DFinsupp.single (a.p i) (a.x i))⟩
noncomputable abbrev JBSlotLinearOf (a : JBSlotChoiceOf R) : JBSlotOutputOf R :=
  ⟨a.n,a.k,a.Y,dfinsuppFamilyₗ (R := R) (M := fun i j => a.X i j) (N := fun _ => a.Y)
    a.f (fun i => DFinsupp.single (a.p i) (a.x i))⟩
noncomputable abbrev JBSlotSingleOf (a : JBSlotChoiceOf R) : JBSlotOutputOf R :=
  ⟨a.n,a.k,a.Y,DFinsupp.single a.p (a.f a.p a.x)⟩
abbrev JBSlotExtensionOf (a : JBSlotChoiceOf R) : Prop :=
  fromDFinsuppEquiv (fun i => Fin (a.k i)) R (M := fun i j => a.X i j)
    a.f (fun i => DFinsupp.single (a.p i) (a.x i)) = a.f a.p a.x
noncomputable abbrev JBFreeOpOf (a : JBFreeTableOf R) : JBFreeOperationOf R :=
  ⟨a.n,a.k,a.J,freeDFinsuppEquiv a.c⟩
noncomputable abbrev JBFreeCoeffsOf (a : JBFreeOperationOf R) : JBFreeTableOf R :=
  ⟨a.n,a.k,a.J,freeDFinsuppEquiv.symm a.f⟩
end
section
open SchwartzMap
open scoped NNReal ContDiff
variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
structure JBSchwartzActionOf where
  A : SchwartzMap E ℝ → E → ℝ
  hadd : ∀ f g x, A (f + g) x = A f x + A g x
  hsmul : ∀ (c : ℝ) f x, A (c • f) x = c • A f x
  hsmooth : ∀ f, ContDiff ℝ ∞ (A f)
  hbound : ∀ n : ℕ × ℕ, ∃ (s : Finset (ℕ × ℕ)) (C : ℝ), 0 ≤ C ∧ ∀ f x,
    ‖x‖ ^ n.fst * ‖iteratedFDeriv ℝ n.snd (A f) x‖ ≤ C * s.sup (schwartzSeminormFamily ℝ E ℝ) f
  f : SchwartzMap E ℝ
  x : E
structure JBSchwartzTestOf where
  A : SchwartzMap E ℝ → ℝ
  hadd : ∀ f g, A (f + g) = A f + A g
  hsmul : ∀ (c : ℝ) f, A (c • f) = c • A f
  hbound : ∃ (s : Finset (ℕ × ℕ)) (C : ℝ), 0 ≤ C ∧ ∀ f,
    ‖A f‖ ≤ C * s.sup (schwartzSeminormFamily ℝ E ℝ) f
  f : SchwartzMap E ℝ
structure JBSchwartzGrowthOf where
  g : E → E
  hg : g.HasTemperateGrowth
  upper : ∃ (k : ℕ) (C : ℝ), ∀ x, ‖x‖ ≤ C * (1 + ‖g x‖) ^ k
  f : SchwartzMap E ℝ
  x : E
structure JBSchwartzLowerOf where
  g : E → E
  hg : g.HasTemperateGrowth
  K : ℝ≥0
  lower : AntilipschitzWith K g
  f : SchwartzMap E ℝ
  x : E
structure JBSchwartzFactorOf where
  L : E →L[ℝ] E →L[ℝ] ℝ
  f : SchwartzMap E ℝ
  x : E
  y : E
variable {E}
noncomputable abbrev JBSchwartzLinearOf (p : JBSchwartzActionOf E) : ℝ :=
  mkLM (σ := RingHom.id ℝ) p.A p.hadd p.hsmul p.hsmooth p.hbound p.f p.x
noncomputable abbrev JBSchwartzContinuousOf (p : JBSchwartzActionOf E) : ℝ :=
  mkCLM (σ := RingHom.id ℝ) p.A p.hadd p.hsmul p.hsmooth p.hbound p.f p.x
abbrev JBSchwartzTestContOf (p : JBSchwartzTestOf E) : Prop := Continuous p.A
noncomputable abbrev JBSchwartzTestValueOf (p : JBSchwartzTestOf E) : ℝ :=
  mkCLMtoNormedSpace (σ := RingHom.id ℝ) p.A p.hadd p.hsmul p.hbound p.f
noncomputable abbrev JBSchwartzTestDirectOf (p : JBSchwartzTestOf E) : ℝ := p.A p.f
noncomputable abbrev JBSchwartzGrowthCompOf (p : JBSchwartzGrowthOf E) : ℝ :=
  compCLM ℝ p.hg p.upper p.f p.x
noncomputable abbrev JBSchwartzGrowthDirectOf (p : JBSchwartzGrowthOf E) : ℝ := p.f (p.g p.x)
noncomputable abbrev JBSchwartzLowerCompOf (p : JBSchwartzLowerOf E) : ℝ :=
  compCLMOfAntilipschitz ℝ p.hg p.lower p.f p.x
noncomputable abbrev JBSchwartzLowerDirectOf (p : JBSchwartzLowerOf E) : ℝ := p.f (p.g p.x)
noncomputable abbrev JBSchwartzFactorCLMOf (p : JBSchwartzFactorOf E) : ℝ :=
  smulRightCLM ℝ ℝ p.L p.f p.x p.y
noncomputable abbrev JBSchwartzFactorDirectOf (p : JBSchwartzFactorOf E) : ℝ := p.L p.x p.y * p.f p.x
end
section
open LineDeriv
open scoped TensorProduct
variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
structure JBSchwartzJetOf where
  n : ℕ
  f : SchwartzMap E ℝ
  m : Fin n → E
  x : E
structure JBSchwartzHessianOf where
  f : SchwartzMap E ℝ
  u : E
  v : E
  x : E
structure JBLaplaceFrameOf where
  n : ℕ
  f : SchwartzMap (EuclideanSpace ℝ (Fin n)) ℝ
  b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))
  x : EuclideanSpace ℝ (Fin n)
variable {E}
noncomputable abbrev JBJetLineOf (p : JBSchwartzJetOf E) : ℝ :=
  iteratedLineDerivOpCLM ℝ (SchwartzMap E ℝ) p.m p.f p.x
noncomputable abbrev JBJetFrechetOf (p : JBSchwartzJetOf E) : ℝ :=
  iteratedFDeriv ℝ p.n p.f p.x p.m
noncomputable abbrev JBHessianBilinOf (p : JBSchwartzHessianOf E) : ℝ :=
  bilinearLineDerivTwo ℝ p.f p.u p.v p.x
noncomputable abbrev JBHessianTensorOf (p : JBSchwartzHessianOf E) : ℝ :=
  tensorLineDerivTwo ℝ p.f (p.u ⊗ₜ[ℝ] p.v) p.x
abbrev JBJetSupportOf (p : JBSchwartzJetOf E) : Prop :=
  tsupport (iteratedLineDerivOpCLM ℝ (SchwartzMap E ℝ) p.m p.f) ⊆ tsupport p.f
noncomputable abbrev JBLaplaceFrameEvalOf (p : JBLaplaceFrameOf) : ℝ :=
  laplacianCLM ℝ (EuclideanSpace ℝ (Fin p.n)) (SchwartzMap (EuclideanSpace ℝ (Fin p.n)) ℝ) p.f p.x
noncomputable abbrev JBLaplaceFrameSumOf (p : JBLaplaceFrameOf) : ℝ :=
  (∑ i, bilinearLineDerivTwo ℝ p.f (p.b i) (p.b i)) p.x
end
section
open CategoryTheory ProfiniteGrp.ProfiniteCompletion
structure JBProfTestOf where
  G : GrpCat.{0}
  P : ProfiniteGrp.{0}
  f : G ⟶ (forget₂ ProfiniteGrp GrpCat).obj P
structure JBProfExtensionOf where
  G : GrpCat.{0}
  P : ProfiniteGrp.{0}
  f : completion G ⟶ P
noncomputable abbrev JBProfLiftOf (p : JBProfTestOf) : JBProfExtensionOf :=
  ⟨p.G,p.P,lift p.f⟩
noncomputable abbrev JBProfRestrictOf (p : JBProfExtensionOf) : JBProfTestOf :=
  ⟨p.G,p.P,homEquiv p.G p.P p.f⟩
noncomputable abbrev JBProfAdjointOf (p : JBProfExtensionOf) : JBProfTestOf :=
  ⟨p.G,p.P,adjunction.homEquiv p.G p.P p.f⟩
end
section
open ProfiniteAddGrp.ProfiniteCompletion
abbrev JBAddProfPointOf := Σ G : AddGrpCat.{0}, G
abbrev JBAddProfImageOf := Σ G : AddGrpCat.{0}, completion G
noncomputable abbrev JBAddProfFnOf (p : JBAddProfPointOf) : JBAddProfImageOf :=
  ⟨p.1,etaFn p.1 p.2⟩
noncomputable abbrev JBAddProfMapOf (p : JBAddProfPointOf) : JBAddProfImageOf :=
  ⟨p.1,eta p.1 p.2⟩
abbrev JBAddProfDenseOf (p : JBAddProfPointOf) : Prop := DenseRange (etaFn p.1)
end
section
open CategoryTheory CategoryTheory.Limits
variable (C : Type) [Leanify.Types.SmallCategory C]
structure JBSquareNerveOf where
  u : Arrow C
  v : Arrow C
  F : u ⟶ v
  hu : ∀ n : ℕ, HasWidePullback u.right (fun _ : Fin (n + 1) => u.left) fun _ => u.hom
  hv : ∀ n : ℕ, HasWidePullback v.right (fun _ : Fin (n + 1) => v.left) fun _ => v.hom
abbrev JBSquareNerveMapOf := Arrow (SimplicialObject C)
variable {C} in
noncomputable abbrev JBSquareNerveDirectOf (p : JBSquareNerveOf C) : JBSquareNerveMapOf C :=
  let _ := p.hu
  let _ := p.hv
  Arrow.mk (Arrow.mapCechNerve p.F)
variable {C} in
noncomputable abbrev JBSquareNerveForgetOf (p : JBSquareNerveOf C) : JBSquareNerveMapOf C :=
  let _ := p.hu
  let _ := p.hv
  Arrow.mk (Arrow.mapAugmentedCechNerve p.F).left
variable {C} in
abbrev JBSquareNerveBaseOf (p : JBSquareNerveOf C) : Prop :=
  let _ := p.hu
  let _ := p.hv
  (Arrow.mapAugmentedCechNerve p.F).right = p.F.right
structure JBSquareConerveOf where
  u : Arrow C
  v : Arrow C
  F : u ⟶ v
  hu : ∀ n : ℕ, HasWidePushout u.left (fun _ : Fin (n + 1) => u.right) fun _ => u.hom
  hv : ∀ n : ℕ, HasWidePushout v.left (fun _ : Fin (n + 1) => v.right) fun _ => v.hom
abbrev JBSquareConerveMapOf := Arrow (CosimplicialObject C)
variable {C} in
noncomputable abbrev JBSquareConerveDirectOf (p : JBSquareConerveOf C) : JBSquareConerveMapOf C :=
  let _ := p.hu
  let _ := p.hv
  Arrow.mk (Arrow.mapCechConerve p.F)
variable {C} in
noncomputable abbrev JBSquareConerveForgetOf (p : JBSquareConerveOf C) : JBSquareConerveMapOf C :=
  let _ := p.hu
  let _ := p.hv
  Arrow.mk (Arrow.mapAugmentedCechConerve p.F).right
variable {C} in
abbrev JBSquareConerveBaseOf (p : JBSquareConerveOf C) : Prop :=
  let _ := p.hu
  let _ := p.hv
  (Arrow.mapAugmentedCechConerve p.F).left = p.F.left
end
section
open CategoryTheory HomotopicalAlgebra
variable (C : Type) [Leanify.Types.SmallCategory C]
structure JBLeftWitnessOf where
  X : C
  Y : C
  P : Precylinder X
  f : X ⟶ Y
  g : X ⟶ Y
  H : P.LeftHomotopy f g
structure JBDualLeftWitnessOf where
  X : Cᵒᵖ
  Y : Cᵒᵖ
  P : Precylinder X
  f : X ⟶ Y
  g : X ⟶ Y
  H : P.LeftHomotopy f g
structure JBRightWitnessOf where
  X : C
  Y : C
  P : PrepathObject Y
  f : X ⟶ Y
  g : X ⟶ Y
  H : P.RightHomotopy f g
structure JBDualRightWitnessOf where
  X : Cᵒᵖ
  Y : Cᵒᵖ
  P : PrepathObject Y
  f : X ⟶ Y
  g : X ⟶ Y
  H : P.RightHomotopy f g
variable {C}
abbrev JBLeftWitnessOpOf (p : JBLeftWitnessOf C) : JBDualRightWitnessOf C :=
  ⟨_,_,p.P.op,p.f.op,p.g.op,p.H.op⟩
abbrev JBRightWitnessUnopOf (p : JBDualRightWitnessOf C) : JBLeftWitnessOf C :=
  ⟨_,_,p.P.unop,p.f.unop,p.g.unop,p.H.unop⟩
abbrev JBLeftWitnessSwapOf (p : JBLeftWitnessOf C) : JBLeftWitnessOf C :=
  ⟨_,_,p.P.symm,p.g,p.f,p.H.symm⟩
abbrev JBLeftWitnessReversedOf (p : JBLeftWitnessOf C) : Prop := (JBLeftWitnessSwapOf p).f = p.g ∧ (JBLeftWitnessSwapOf p).g = p.f
abbrev JBRightWitnessOpOf (p : JBRightWitnessOf C) : JBDualLeftWitnessOf C :=
  ⟨_,_,p.P.op,p.f.op,p.g.op,p.H.op⟩
abbrev JBLeftWitnessUnopOf (p : JBDualLeftWitnessOf C) : JBRightWitnessOf C :=
  ⟨_,_,p.P.unop,p.f.unop,p.g.unop,p.H.unop⟩
abbrev JBRightWitnessSwapOf (p : JBRightWitnessOf C) : JBRightWitnessOf C :=
  ⟨_,_,p.P.symm,p.g,p.f,p.H.symm⟩
abbrev JBRightWitnessReversedOf (p : JBRightWitnessOf C) : Prop := (JBRightWitnessSwapOf p).f = p.g ∧ (JBRightWitnessSwapOf p).g = p.f
end
section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Idempotents AlgebraicTopology.DoldKan
variable (C : Type) [Leanify.Types.SmallCategory C] [Preadditive C]
structure JBDoldComplexOf where
  cop : HasFiniteCoproducts C
  K : ChainComplex C ℕ
structure JBDoldRetractOf where
  cop : HasFiniteCoproducts C
  K : Karoubi (ChainComplex C ℕ)
abbrev JBDoldComparisonOf := Arrow (ChainComplex C ℕ)
abbrev JBDoldKaroubiMapOf := Arrow (Karoubi (ChainComplex C ℕ))
variable {C}
noncomputable abbrev JBDoldPointIsoOf (p : JBDoldComplexOf C) : JBDoldComparisonOf C :=
  let _ := p.cop
  Arrow.mk (Γ₀NondegComplexIso p.K).hom
noncomputable abbrev JBDoldNatIsoOf (p : JBDoldComplexOf C) : JBDoldComparisonOf C :=
  let _ := p.cop
  Arrow.mk (Γ₀'CompNondegComplexFunctor.hom.app p.K)
abbrev JBDoldInvertOf (p : JBDoldComparisonOf C) : Prop := IsIso p.hom
noncomputable abbrev JBDoldNormIsoOf (p : JBDoldComplexOf C) : JBDoldKaroubiMapOf C :=
  let _ := p.cop
  Arrow.mk (N₁Γ₀.hom.app p.K)
noncomputable abbrev JBDoldExtendIsoOf (p : JBDoldComplexOf C) : JBDoldKaroubiMapOf C :=
  let _ := p.cop
  Arrow.mk (N₂Γ₂ToKaroubiIso.hom.app p.K)
noncomputable abbrev JBDoldRetractIsoOf (p : JBDoldRetractOf C) : JBDoldKaroubiMapOf C :=
  let _ := p.cop
  Arrow.mk (N₂Γ₂.hom.app p.K)
abbrev JBDoldKaroubiInvOf (p : JBDoldKaroubiMapOf C) : Prop := IsIso p.hom
end
section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Idempotents AlgebraicTopology.DoldKan
abbrev JBSimpRetractOf (C : Type) [Leanify.Types.SmallCategory C] := Karoubi (SimplicialObject C)
variable (C : Type) [Leanify.Types.SmallCategory C] [Preadditive C]
abbrev JBChainRetractOf := Karoubi (ChainComplex C ℕ)
variable {C}
noncomputable abbrev JBDoldSplitOf (p : JBDoldComplexOf C) : JESplitOf C :=
  let _ := p.cop
  Γ₀'.obj p.K
noncomputable abbrev JBDoldSplittingOf (p : JBDoldComplexOf C) : JESplitOf C :=
  let _ := p.cop
  SimplicialObject.Split.mk' (Γ₀.splitting p.K)
noncomputable abbrev JBDoldExtendedOf (p : JBDoldRetractOf C) : JBSimpRetractOf C :=
  let _ := p.cop
  Γ₂.obj p.K
noncomputable abbrev JBDoldNormalOf (p : JESimplicialObjectOf C) : JBChainRetractOf C :=
  N₁.obj p
noncomputable abbrev JBDoldRetractNormalOf (p : JBSimpRetractOf C) : JBChainRetractOf C :=
  N₂.obj p
noncomputable abbrev JBDoldPlainCompareOf (p : JESimplicialObjectOf C) : JBDoldKaroubiMapOf C :=
  Arrow.mk (toKaroubiCompN₂IsoN₁.hom.app p)
noncomputable abbrev JBDoldSplitCompareOf (p : JESplitOf C) : JBDoldKaroubiMapOf C :=
  Arrow.mk (p.s.toKaroubiNondegComplexIsoN₁.hom)
noncomputable abbrev JBDoldSplitNatOf (p : JESplitOf C) : JBDoldKaroubiMapOf C :=
  Arrow.mk (SimplicialObject.Split.toKaroubiNondegComplexFunctorIsoN₁.hom.app p)
abbrev JBDoldArrowFromOf (p : JBDoldKaroubiMapOf C) : JBChainRetractOf C := p.left
abbrev JBDoldArrowToOf (p : JBDoldKaroubiMapOf C) : JBChainRetractOf C := p.right
abbrev JBDoldArrowIsoOf (p : JESimplicialObjectOf C) : Prop := IsIso (JBDoldPlainCompareOf p).hom
end
section
open scoped NNReal
structure JBPosExtensionOf (A : Type) [CStarAlgebra A] where
  X : TopCat.{0}
  φ : ContinuousMap X ℝ≥0 →⋆ₐ[ℝ≥0] A
  h : Continuous φ
  f : ContinuousMap X ℝ
structure JBPosPointedOf (A : Type) [NonUnitalCStarAlgebra A] where
  X : TopCat.{0}
  [pt : Zero X]
  φ : ContinuousMapZero X ℝ≥0 →⋆ₙₐ[ℝ≥0] A
  h : Continuous φ
  f : ContinuousMapZero X ℝ
variable {A : Type}
section
variable [CStarAlgebra A]
noncomputable abbrev JBPosExtendedOf (p : JBPosExtensionOf A) : A :=
  p.φ.realContinuousMapOfNNReal p.f
noncomputable abbrev JBPosDiffOf (p : JBPosExtensionOf A) : A :=
  p.φ p.f.toNNReal - p.φ (-p.f).toNNReal
abbrev JBPosContOf (p : JBPosExtensionOf A) : Prop :=
  Continuous p.φ.realContinuousMapOfNNReal
end
section
variable [NonUnitalCStarAlgebra A]
noncomputable abbrev JBPosPointEvalOf (p : JBPosPointedOf A) : A :=
  let _ := p.pt
  p.φ.realContinuousMapZeroOfNNReal p.f
noncomputable abbrev JBPosPointDiffOf (p : JBPosPointedOf A) : A :=
  let _ := p.pt
  p.φ p.f.toNNReal - p.φ (-p.f).toNNReal
abbrev JBPosPointContOf (p : JBPosPointedOf A) : Prop :=
  let _ := p.pt
  Continuous p.φ.realContinuousMapZeroOfNNReal
end
end
section
open scoped Manifold ContDiff
structure JBSmoothSMulOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  G : Type
  [gnorm : NormedAddCommGroup G]
  [gspace : NormedSpace ℝ G]
  [op : SMul G E]
  smooth : ContMDiffSMul 𝓘(ℝ,G) 𝓘(ℝ,E) ∞ G E
  g : G
  x : E
section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
abbrev JBFixedSMulOf (p : JBSmoothSMulOf E) : Prop :=
  let _ := p.gnorm
  let _ := p.gspace
  let _ := p.op
  ContMDiffConstSMul 𝓘(ℝ,E) ∞ p.G E
abbrev JBContSMulOf (p : JBSmoothSMulOf E) : Prop :=
  let _ := p.gnorm
  let _ := p.gspace
  let _ := p.op
  ContinuousSMul p.G E
noncomputable abbrev JBSmoothValueSMulOf (p : JBSmoothSMulOf E) : E :=
  let _ := p.gnorm
  let _ := p.gspace
  let _ := p.op
  p.g • p.x
noncomputable abbrev JBSmoothSliceSMulOf (p : JBSmoothSMulOf E) : E → E :=
  let _ := p.gnorm
  let _ := p.gspace
  let _ := p.op
  fun y => p.g • y
noncomputable abbrev JBSmoothPointSMulOf (p : JBSmoothSMulOf E) : E := JBSmoothSliceSMulOf p p.x
end
structure JBSmoothVAddOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  G : Type
  [gnorm : NormedAddCommGroup G]
  [gspace : NormedSpace ℝ G]
  [op : VAdd G E]
  smooth : ContMDiffVAdd 𝓘(ℝ,G) 𝓘(ℝ,E) ∞ G E
  g : G
  x : E
section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
abbrev JBFixedVAddOf (p : JBSmoothVAddOf E) : Prop :=
  let _ := p.gnorm
  let _ := p.gspace
  let _ := p.op
  ContMDiffConstVAdd 𝓘(ℝ,E) ∞ p.G E
abbrev JBContVAddOf (p : JBSmoothVAddOf E) : Prop :=
  let _ := p.gnorm
  let _ := p.gspace
  let _ := p.op
  ContinuousVAdd p.G E
noncomputable abbrev JBSmoothValueVAddOf (p : JBSmoothVAddOf E) : E :=
  let _ := p.gnorm
  let _ := p.gspace
  let _ := p.op
  p.g +ᵥ p.x
noncomputable abbrev JBSmoothSliceVAddOf (p : JBSmoothVAddOf E) : E → E :=
  let _ := p.gnorm
  let _ := p.gspace
  let _ := p.op
  fun y => p.g +ᵥ y
noncomputable abbrev JBSmoothPointVAddOf (p : JBSmoothVAddOf E) : E := JBSmoothSliceVAddOf p p.x
end
end
section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
abbrev JBRiskValueOf := ℝ≥0∞
structure JBDecisionTaskOf where
  T : MeasCat.{0}
  X : MeasCat.{0}
  Y : MeasCat.{0}
  P : Kernel T X
  k : Kernel X Y
  prior : Measure T
  loss : T → Y → ℝ≥0∞
  meas : Measurable (Function.uncurry loss)
  obs : IsMarkovKernel P
  rule : IsMarkovKernel k
  prob : IsProbabilityMeasure prior
structure JBFallbackRuleOf extends JBDecisionTaskOf where
  y : Y
  finite : ∫⁻ t, loss t y ∂prior ≠ ∞
structure JBPosteriorRuleOf extends JBDecisionTaskOf where
  [sb : StandardBorelSpace T]
  [ne : Nonempty T]
  f : X → Y
  min : let _ := obs; let _ := prob; IsArgminEstimator loss P prior f
noncomputable abbrev JBRiskAvgOf (a : JBDecisionTaskOf) : JBRiskValueOf := avgRisk a.loss a.P a.k a.prior
noncomputable abbrev JBRiskBayesOf (a : JBDecisionTaskOf) : JBRiskValueOf := bayesRisk a.loss a.P a.prior
noncomputable abbrev JBRiskWorstOf (a : JBDecisionTaskOf) : JBRiskValueOf := minimaxRisk a.loss a.P
abbrev JBRiskRuleBoundOf (a : JBDecisionTaskOf) : Prop := JBRiskBayesOf a ≤ JBRiskAvgOf a
abbrev JBRiskWorstBoundOf (a : JBDecisionTaskOf) : Prop := JBRiskBayesOf a ≤ JBRiskWorstOf a
abbrev JBRiskOptimalOf (a : JBDecisionTaskOf) : Prop := IsBayesEstimator a.loss a.P a.k a.prior
noncomputable abbrev JBRiskPenaltyOf (a : JBFallbackRuleOf) : JBRiskValueOf :=
  riskIncrease a.loss a.P a.prior
abbrev JBRiskFiniteOf (a : JBRiskValueOf) : Prop := a < ∞
noncomputable abbrev JBPosteriorDecisionOf (a : JBPosteriorRuleOf) : JBDecisionTaskOf :=
  let _ := a.sb
  let _ := a.ne
  let _ := a.obs
  let _ := a.prob
  {a.toJBDecisionTaskOf with k := a.min.kernel, rule := by unfold IsArgminEstimator.kernel; infer_instance}
noncomputable abbrev JBPosteriorLowerOf (a : JBPosteriorRuleOf) : JBRiskValueOf :=
  let _ := a.sb
  let _ := a.ne
  let _ := a.obs
  let _ := a.prob
  ∫⁻ x, ⨅ y, ∫⁻ t, a.loss t y ∂(posterior a.P a.prior x) ∂(a.P ∘ₘ a.prior)
end
section
open MeasureTheory ProbabilityTheory ProbabilityTheory.BrownianReal
open scoped NNReal
structure JBBrownianGridOf where
  I : Finset ℝ≥0
  s : I
  t : I
structure JBBrownianSampleOf where
  Ω : MeasCat.{0}
  P : Measure Ω
  B : ℝ≥0 → Ω → ℝ
  law : IsPreBrownianReal B P
  s : ℝ≥0
  t : ℝ≥0
noncomputable abbrev JBBrownianGridCovOf (p : JBBrownianGridOf) : ℝ :=
  cov[fun x => x p.s, fun x => x p.t; projectiveFamily p.I]
noncomputable abbrev JBBrownianMatrixOf (p : JBBrownianGridOf) : ℝ := covMatrix p.I p.s p.t
noncomputable abbrev JBBrownianGridMinOf (p : JBBrownianGridOf) : ℝ := min p.s.val p.t.val
abbrev JBBrownianPositiveOf (p : JBBrownianGridOf) : Prop := (covMatrix p.I).PosSemidef
abbrev JBBrownianConsistentOf (p : JBBrownianGridOf) : Prop :=
  ∀ J : Finset ℝ≥0, ∀ h : J ⊆ p.I,
    projectiveFamily J = (projectiveFamily p.I).map (Finset.restrict₂ (π := fun _ => ℝ) h)
noncomputable abbrev JBBrownianSampleCovOf (p : JBBrownianSampleOf) : ℝ :=
  cov[p.B p.s, p.B p.t; p.P]
noncomputable abbrev JBBrownianSampleMinOf (p : JBBrownianSampleOf) : ℝ := min p.s p.t
abbrev JBBrownianShiftOf (p : JBBrownianSampleOf) : Prop :=
  IsPreBrownianReal (fun t ω => p.B (p.s + t) ω - p.B p.s ω) p.P
abbrev JBBrownianIndepOf (p : JBBrownianSampleOf) : Prop := HasIndepIncrements p.B p.P
end
section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
structure JBMeasuredStepOf where
  X : MeasCat.{0}
  k : Kernel X X
  μ : Measure X
structure JBBalancedStepOf extends JBMeasuredStepOf where
  law : IsMarkovKernel k
  balance : k.IsReversible μ
structure JBReducedStepOf extends JBMeasuredStepOf where
  irr : Kernel.IsIrreducible μ k
  ν : Measure X
  le : ν ≤ μ
structure JBProperStepOf where
  X : Type
  B : MeasurableSpace X
  M : MeasurableSpace X
  le : B ≤ M
  k : Kernel[B, M] X X
  proper : k.IsProper
  A : Set X
  C : Set X
  ha : MeasurableSet[M] A
  hc : MeasurableSet[B] C
  x : X
abbrev JBBalancedSingleOf (p : JBBalancedStepOf) : JBMeasuredStepOf := p.toJBMeasuredStepOf
noncomputable abbrev JBBalancedDoubleOf (p : JBBalancedStepOf) : JBMeasuredStepOf :=
  {p.toJBMeasuredStepOf with k := p.k ∘ₖ p.k}
abbrev JBStepInvariantOf (p : JBMeasuredStepOf) : Prop := p.k.Invariant p.μ
abbrev JBStepReducedOf (p : JBReducedStepOf) : JBMeasuredStepOf :=
  {p.toJBMeasuredStepOf with μ := p.ν}
abbrev JBStepIrreducibleOf (p : JBMeasuredStepOf) : Prop := Kernel.IsIrreducible p.μ p.k
abbrev JBProperInterOf (p : JBProperStepOf) : Prop :=
  p.k p.x (p.A ∩ p.C) = p.C.indicator (1 : p.X → ℝ≥0∞) p.x * p.k p.x p.A
end
section
open MeasureTheory Filter
open scoped ENNReal _root_.Topology
variable (E : Type) [NormedAddCommGroup E]
structure JBPowerFamilyOf where
  X : MeasCat.{0}
  μ : Measure X
  I : Type
  p : ℝ≥0∞
  hp : 1 ≤ p
  fin : p ≠ ∞
  f : I → X → E
  lp : ∀ i, MemLp (f i) p μ
structure JBFinitePowerOf extends JBPowerFamilyOf E where
  finite : Finite I
structure JBPowerLimitOf where
  X : MeasCat.{0}
  μ : Measure X
  p : ℝ≥0∞
  hp : 1 ≤ p
  fin : p ≠ ∞
  f : ℕ → X → E
  lp : ∀ i, MemLp (f i) p μ
  g : X → E
  lg : MemLp g p μ
  conv : Tendsto (fun n => eLpNorm (f n - g) p μ) atTop (𝓝 0)
variable {E}
abbrev JBFinitePowerFamilyOf (a : JBFinitePowerOf E) : JBPowerFamilyOf E := a.toJBPowerFamilyOf
abbrev JBLimitPowerFamilyOf (a : JBPowerLimitOf E) : JBPowerFamilyOf E :=
  ⟨a.X,a.μ,ℕ,a.p,a.hp,a.fin,a.f,a.lp⟩
abbrev JBPowerSmallOf (a : JBPowerFamilyOf E) : Prop := UnifIntegrable a.f a.p a.μ
abbrev JBPowerBoundedOf (a : JBPowerFamilyOf E) : Prop := UniformIntegrable a.f a.p a.μ
abbrev JBPowerTightOf (a : JBPowerFamilyOf E) : Prop := UnifTight a.f a.p a.μ
abbrev JBPowerMeasureOf (a : JBPowerLimitOf E) : Prop := TendstoInMeasure a.μ a.f atTop a.g
end
section
open CategoryTheory
structure JBSSetFrameOf where
  X : SSet.{0}
  Y : SSet.{0}
  f : X ⟶ Y
  A : X.Subcomplex
  B : Y.Subcomplex
noncomputable abbrev JBSSetImageOf (p : JBSSetFrameOf) : JESubcomplexOf := ⟨p.Y,p.A.image p.f⟩
noncomputable abbrev JBSSetPreimageOf (p : JBSSetFrameOf) : JESubcomplexOf := ⟨p.X,p.B.preimage p.f⟩
abbrev JBSSetImageSquareOf (p : JBSSetFrameOf) : Prop :=
  p.A.toImage p.f ≫ (p.A.image p.f).ι = p.A.ι ≫ p.f
abbrev JBSSetPreimageSquareOf (p : JBSSetFrameOf) : Prop :=
  p.B.fromPreimage p.f ≫ p.B.ι = (p.B.preimage p.f).ι ≫ p.f
abbrev JBSSetPairFunctorOf (p : JESubcomplexOf) : Prop :=
  (SSet.Subcomplex.toPairFunctor p.1).obj p.2 = p.2.pair
abbrev JBSSetLevelwiseOf (p : JESubcomplexOf) : Prop :=
  ∀ j : SimplexCategoryᵒᵖ, (SSet.Subcomplex.evaluation p.1 j).obj p.2 = p.2.obj j
abbrev JBSSetClassifyOf (p : JESimplexOf) : Prop :=
  SSet.Subcomplex.toOfSimplex p.2.2 ≫ (SSet.Subcomplex.ofSimplex p.2.2).ι =
    SSet.yonedaEquiv.symm p.2.2
end
section
open CategoryTheory MonoidalCategory
abbrev JBSimplicialFactorsOf := JESubcomplexOf × JESubcomplexOf
noncomputable abbrev JBSSetProductOf (p : JBSimplicialFactorsOf) : JESubcomplexOf :=
  ⟨_,p.1.2.prod p.2.2⟩
noncomputable abbrev JBSSetUnionProductOf (p : JBSimplicialFactorsOf) : JESubcomplexOf :=
  ⟨_,p.1.2.unionProd p.2.2⟩
abbrev JBSSetProductInclusionOf (p : JBSimplicialFactorsOf) : Prop :=
  (p.1.2.prodIso p.2.2).inv ≫ (p.1.2.prod p.2.2).ι = p.1.2.ι ⊗ₘ p.2.2.ι
abbrev JBSSetLeftSideOf (p : JBSimplicialFactorsOf) : Prop :=
  SSet.Subcomplex.unionProd.ι₁ p.1.2 p.2.2 ≫ (p.1.2.unionProd p.2.2).ι = p.1.1 ◁ p.2.2.ι
abbrev JBSSetRightSideOf (p : JBSimplicialFactorsOf) : Prop :=
  SSet.Subcomplex.unionProd.ι₂ p.1.2 p.2.2 ≫ (p.1.2.unionProd p.2.2).ι = p.1.2.ι ▷ p.2.1
abbrev JBSSetPushoutBaseOf (p : JBSimplicialFactorsOf) : Prop :=
  (SSet.Subcomplex.unionProd.ιIso p.1.2 p.2.2).hom.right = 𝟙 _
abbrev JBSSetMonicOf (p : JESubcomplexOf) : Prop := Mono p.2.ι
end
section
abbrev JBCircularPointOf := Circle
abbrev JBCircularSubsetOf := Set Circle
noncomputable abbrev JBCircularExponentialOf (t : ℝ) : JBCircularPointOf := Circle.exp t
noncomputable abbrev JBProbabilityCharacterOf (t : ℝ) : JBCircularPointOf := Real.probChar t
noncomputable abbrev JBCircularArgumentOf (z : JBCircularPointOf) : ℝ := Circle.argPartialEquiv z
noncomputable abbrev JBCenteredArcOf (t : ℝ) : JBCircularSubsetOf := Circle.centeredArc t
abbrev JBCircularUnitOf (z : JBCircularPointOf) : Prop :=
  (↑(Circle.toUnits z) : ℂ) = (z : ℂ)
abbrev JBCircularArcTestOf (S : JBCircularSubsetOf) : Prop := S = ∅
abbrev JBCircularRangeOf (z : JBCircularPointOf) : Prop :=
  JBCircularArgumentOf z ∈ Set.Ioc (-Real.pi) Real.pi
end
section
variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
structure JBAffineSegmentDataOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  x : E
  y : E
  t : ℝ
abbrev JBAffineTransformationOf := E →ᴬ[ℝ] E
noncomputable abbrev JBAffineLineValueOf (p : JBAffineSegmentDataOf E) : E :=
  AffineMap.lineMap p.x p.y p.t
noncomputable abbrev JBContinuousLineValueOf (p : JBAffineSegmentDataOf E) : E :=
  ContinuousAffineMap.lineMap p.x p.y p.t
noncomputable abbrev JBHomothetyValueOf (p : JBAffineSegmentDataOf E) : E :=
  AffineMap.homothety p.x p.t p.y
abbrev JBHomothetyFixedOf (p : JBAffineSegmentDataOf E) : Prop :=
  AffineMap.homothety p.x p.t p.x = p.x
abbrev JBAffineDecompositionOf (f : JBAffineTransformationOf E) : Prop :=
  AffineMap.toConstProdLinearMap (R := ℝ) f.toAffineMap = (f 0,f.contLinear.toLinearMap)
abbrev JBAffineSlopeOf (f : JBAffineTransformationOf E) : Prop :=
  ∀ x y : E, f.contLinear (x - y) = f x - f y
end
section
open _root_.Asymptotics
structure JBFilteredComparisonOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  I : Type
  l : Filter I
  f : I → E
  g : I → E
variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
abbrev JBDiagonalComparisonOf (p : JBFilteredComparisonOf E) : JBFilteredComparisonOf E :=
  {p with g := p.f}
abbrev JBZeroComparisonOf (p : JBFilteredComparisonOf E) : JBFilteredComparisonOf E :=
  {p with f := 0}
abbrev JBGaugeBigOf (p : JBFilteredComparisonOf E) : Prop := IsBigOTVS ℝ p.l p.f p.g
abbrev JBGaugeLittleOf (p : JBFilteredComparisonOf E) : Prop := IsLittleOTVS ℝ p.l p.f p.g
abbrev JBGaugeThetaOf (p : JBFilteredComparisonOf E) : Prop := IsThetaTVS ℝ p.l p.f p.g
abbrev JBGaugeBigNormOf (p : JBFilteredComparisonOf E) : Prop :=
  JBGaugeBigOf E p ↔ IsBigO p.l p.f p.g
abbrev JBGaugeLittleNormOf (p : JBFilteredComparisonOf E) : Prop :=
  JBGaugeLittleOf E p ↔ IsLittleO p.l p.f p.g
abbrev JBGaugeThetaNormOf (p : JBFilteredComparisonOf E) : Prop :=
  JBGaugeThetaOf E p ↔ IsTheta p.l p.f p.g
end
section
open scoped ContDiff
structure JBWithinTaylorOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  s : Set E
  hs : UniqueDiffOn ℝ s
  f : E → ℝ
  hf : ContDiffOn ℝ ∞ f s
  x : E
  hx : x ∈ s
  n : ℕ
  v : Fin n → E
structure JBCurveFilterOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  L : Filter (ℝ × ℝ)
  f : ℝ → E
  v : ℝ →L[ℝ] E
variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBWithinCoefficientOf (p : JBWithinTaylorOf E) : ℝ :=
  ftaylorSeriesWithin ℝ p.f p.s p.x p.n p.v
noncomputable abbrev JBWithinDerivativeOf (p : JBWithinTaylorOf E) : ℝ :=
  iteratedFDerivWithin ℝ p.n p.f p.s p.x p.v
abbrev JBWithinTaylorValidOf (p : JBWithinTaylorOf E) : Prop :=
  HasFTaylorSeriesUpToOn ∞ p.f (ftaylorSeriesWithin ℝ p.f p.s) p.s
noncomputable abbrev JBFixedCurveOf (p : JBCurveFilterOf E) : JBCurveFilterOf E :=
  {p with f := fun _ => p.f 0, v := 0}
abbrev JBFilteredFrechetOf (p : JBCurveFilterOf E) : Prop :=
  HasFDerivAtFilter p.f p.v p.L
abbrev JBFilteredVelocityOf (p : JBCurveFilterOf E) : Prop :=
  HasDerivAtFilter p.f (p.v 1) p.L
abbrev JBFilteredAgreementOf (p : JBCurveFilterOf E) : Prop :=
  JBFilteredFrechetOf E p ↔ JBFilteredVelocityOf E p
end
section
open MeasureTheory Filter
open scoped MeasureTheory ENNReal
structure JBVitaliSelectionOf (X : Type) [MetricSpace X] where
  [m : MeasurableSpace X]
  μ : Measure X
  v : VitaliFamily μ
  f : X → Set (Set X)
  s : Set X
variable (X : Type) [MetricSpace X]
abbrev JBVitaliFullOf (p : JBVitaliSelectionOf X) : JBVitaliSelectionOf X :=
  {p with f := p.v.setsAt}
abbrev JBVitaliFineOf (p : JBVitaliSelectionOf X) : Prop :=
  p.v.FineSubfamilyOn p.f p.s
abbrev JBVitaliFrequentOf (p : JBVitaliSelectionOf X) : Prop :=
  p.v.FineSubfamilyOn p.f p.s ↔ ∀ x ∈ p.s, ∃ᶠ t in p.v.filterAt x, t ∈ p.f x
abbrev JBVitaliProperOf (p : JBVitaliSelectionOf X) : Prop :=
  ∀ x : X, (p.v.filterAt x).NeBot
structure JBVitaliDensityOf (X : Type) [MetricSpace X] where
  [m : MeasurableSpace X]
  [b : BorelSpace X]
  [c : SecondCountableTopology X]
  μ : Measure X
  ρ : Measure X
  [hμ : IsLocallyFiniteMeasure μ]
  [hρ : IsLocallyFiniteMeasure ρ]
  h : ρ ≪ μ
  v : VitaliFamily μ
abbrev JBVitaliAeOf (p : JBVitaliDensityOf X) : Prop :=
  letI := p.m
  letI := p.b
  letI := p.c
  letI := p.hμ
  letI := p.hρ
  p.v.limRatio p.ρ =ᵐ[p.μ] p.v.limRatioMeas p.h
abbrev JBVitaliRecoverOf (p : JBVitaliDensityOf X) : Prop :=
  letI := p.m
  letI := p.b
  letI := p.c
  letI := p.hμ
  letI := p.hρ
  p.μ.withDensity (p.v.limRatioMeas p.h) = p.ρ
abbrev JBVitaliFiniteOf (p : JBVitaliDensityOf X) : Prop :=
  letI := p.m
  letI := p.b
  letI := p.c
  letI := p.hμ
  letI := p.hρ
  p.μ {x | p.v.limRatioMeas p.h x = ∞} = 0
end
section
open MeasureTheory
structure JBBilinearConvolutionOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  f : ℝ → E
  g : ℝ → E
  L : E →L[ℝ] E →L[ℝ] ℝ
  μ : Measure ℝ
  x : ℝ
variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
abbrev JBConvolutionLocalOf (p : JBBilinearConvolutionOf E) : Prop :=
  ConvolutionExistsAt p.f p.g p.x p.L p.μ
abbrev JBConvolutionGlobalOf (p : JBBilinearConvolutionOf E) : Prop :=
  ConvolutionExists p.f p.g p.L p.μ
abbrev JBConvolutionPointOf := {p : JBBilinearConvolutionOf E // JBConvolutionLocalOf E p}
noncomputable abbrev JBConvolutionZeroOf (p : JBBilinearConvolutionOf E) : JBBilinearConvolutionOf E :=
  {p with g := 0}
noncomputable abbrev JBConvolutionValueOf (p : JBConvolutionPointOf E) : ℝ :=
  MeasureTheory.convolution p.1.f p.1.g p.1.L p.1.μ p.1.x
noncomputable abbrev JBConvolutionIntegralOf (p : JBConvolutionPointOf E) : ℝ :=
  ∫ t, p.1.L (p.1.f t) (p.1.g (p.1.x - t)) ∂p.1.μ
abbrev JBConvolutionUnpackOf (p : JBConvolutionPointOf E) : JBBilinearConvolutionOf E := p.1
end
section
open BoxIntegral
structure JBBoxGridOf where
  n : ℕ
  I : Box (Fin n)
  π : Prepartition I
structure JBBoxRefinementOf extends JBBoxGridOf where
  f : ∀ J : Box (Fin n), Prepartition J
structure JBOptionalGridOf where
  n : ℕ
  I : Box (Fin n)
  S : Finset (WithBot (Box (Fin n)))
  bound : ∀ J ∈ S, (J : WithBot (Box (Fin n))) ≤ I
  sep : Set.Pairwise (S : Set (WithBot (Box (Fin n)))) Disjoint
noncomputable abbrev JBBoxRefinedOf (p : JBBoxRefinementOf) : JBBoxGridOf :=
  ⟨p.n,p.I,p.π.biUnion p.f⟩
noncomputable abbrev JBBoxFilteredOf (p : JBOptionalGridOf) : JBBoxGridOf :=
  ⟨p.n,p.I,Prepartition.ofWithBot p.S p.bound p.sep⟩
abbrev JBBoxParentOf (p : JBBoxRefinementOf) : Prop :=
  ∀ J ∈ p.π.biUnion p.f, p.π.biUnionIndex p.f J ∈ p.π ∧ J ∈ p.f (p.π.biUnionIndex p.f J)
abbrev JBBoxFinerOf (p : JBBoxRefinementOf) : Prop := p.π.biUnion p.f ≤ p.π
abbrev JBBoxFilteredUnionOf (p : JBOptionalGridOf) : Prop :=
  (JBBoxFilteredOf p).π.iUnion = ⋃ J ∈ p.S, (J : Set (Fin p.n → ℝ))
abbrev JBBoxRemainderOf (p : JBBoxGridOf) : Prop :=
  p.π.compl.iUnion = (p.I : Set (Fin p.n → ℝ)) \ p.π.iUnion
end
section
open MeasureTheory AddCircle
structure JBFourierHarmonicOf where
  T : ℝ
  [hT : Fact (0 < T)]
  n : ℤ
structure JBPeriodicSignalOf where
  T : ℝ
  [hT : Fact (0 < T)]
  f : Lp ℂ 2 (@haarAddCircle T hT)
noncomputable abbrev JBFourierWaveOf (p : JBFourierHarmonicOf) : JBPeriodicSignalOf :=
  @JBPeriodicSignalOf.mk p.T p.hT (@fourierLp p.T p.hT 2 _ p.n)
noncomputable abbrev JBFourierVectorOf (p : JBFourierHarmonicOf) : JBPeriodicSignalOf :=
  @JBPeriodicSignalOf.mk p.T p.hT ((@fourierBasis p.T p.hT) p.n)
abbrev JBFourierPolynomialOf (p : JBFourierHarmonicOf) : Prop :=
  @fourier p.T p.n ∈ @fourierSubalgebra p.T
abbrev JBFourierCoordinatesOf (p : JBPeriodicSignalOf) : Prop :=
  letI := p.hT
  ∀ i : ℤ, fourierBasis.repr p.f i = fourierCoeff p.f i
abbrev JBFourierCompleteOf (p : JBPeriodicSignalOf) : Prop :=
  letI := p.hT
  HasSum (fun i => fourierCoeff p.f i • fourierLp 2 i) p.f
abbrev JBFourierParsevalOf (p : JBPeriodicSignalOf) : Prop :=
  letI := p.hT
  HasSum (fun i => ‖fourierCoeff p.f i‖ ^ 2)
    (∫ t : AddCircle p.T, ‖p.f t‖ ^ 2 ∂haarAddCircle)
end
section
open CategoryTheory TopologicalSpace
structure JBOpenArrowOf where
  X : TopCat.{0}
  Y : TopCat.{0}
  f : X ⟶ Y
  hf : IsOpenMap f
structure JBOpenInclusionOf where
  X : TopCat.{0}
  Y : TopCat.{0}
  f : X ⟶ Y
  hf : Topology.IsOpenEmbedding f
structure JBSpaceIsoOf where
  X : TopCat.{0}
  Y : TopCat.{0}
  e : X ≅ Y
abbrev JBOpenForgetOf (p : JBOpenInclusionOf) : JBOpenArrowOf :=
  ⟨p.X,p.Y,p.f,p.hf.isOpenMap⟩
abbrev JBOpenReflectOf (p : JBOpenInclusionOf) : Prop := Function.Injective p.hf.functor.obj
abbrev JBOpenRangeOf (p : JBOpenArrowOf) : Prop :=
  ∀ U : Opens p.Y, p.hf.functor.obj ((Opens.map p.f).obj U) = p.hf.functor.obj ⊤ ⊓ U
abbrev JBOpenAdjointOf (p : JBOpenArrowOf) : Prop :=
  Nonempty (p.hf.functor ⊣ Opens.map p.f)
abbrev JBSpaceIsoDualOf (p : JBSpaceIsoOf) : JBSpaceIsoOf := ⟨p.Y,p.X,p.e.symm⟩
abbrev JBSpaceIsoPullOf (p : JBSpaceIsoOf) : Prop :=
  (Opens.mapMapIso p.e).functor = Opens.map p.e.hom
abbrev JBSpaceIsoPushOf (p : JBSpaceIsoOf) : Prop :=
  (Opens.mapMapIso p.e).inverse = Opens.map p.e.inv
end
section
open Matrix
variable (R : Type) [CommRing R]
abbrev JBGLSquareOf := Σ n : ℕ, Matrix.GeneralLinearGroup (Fin n) R
abbrev JBGLChangeOf := JBGLSquareOf R × (R →+* R)
abbrev JBGLKernelOf := Σ n : ℕ, (Matrix.GeneralLinearGroup.det :
  Matrix.GeneralLinearGroup (Fin n) R →* Rˣ).ker
noncomputable abbrev JBGLChangedOf (p : JBGLChangeOf R) : JBGLSquareOf R :=
  ⟨p.1.1, Matrix.GeneralLinearGroup.map p.2 p.1.2⟩
abbrev JBGLEntriesOf (p : JBGLChangeOf R) : Prop :=
  ∀ i j, (Matrix.GeneralLinearGroup.map p.2 p.1.2) i j = p.2 (p.1.2 i j)
noncomputable abbrev JBGLToKernelOf (p : JBVSLSizeOf R) : JBGLKernelOf R :=
  ⟨p.1,Matrix.SpecialLinearGroup.toGLKerEquiv p.2⟩
noncomputable abbrev JBGLFromKernelOf (p : JBGLKernelOf R) : JBVSLSizeOf R :=
  ⟨p.1,Matrix.SpecialLinearGroup.toGLKerEquiv.symm p.2⟩
abbrev JBGLUnitOf (p : JBGLSquareOf R) : Prop := IsUnit p.2.val.det
abbrev JBGLPositiveOf := Σ n : ℕ, Matrix.GLPos (Fin n) ℝ
abbrev JBGLOrientationOf (p : JBGLPositiveOf) : Prop :=
  0 < (Matrix.GeneralLinearGroup.det p.2.val : ℝ)
end
section
structure JBIntegralFormOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  B : LinearMap.BilinForm ℝ E
  N : Submodule ℤ E
structure JBIntegralPairOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] extends JBIntegralFormOf E where
  x : B.dualSubmodule N
  y : N
structure JBIntegralSpanningOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] extends JBIntegralFormOf E where
  hB : B.Nondegenerate
  hN : Submodule.span ℝ (N : Set E) = ⊤
variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBIntegralDualOf (p : JBIntegralFormOf E) : JBIntegralFormOf E :=
  ⟨p.B.flip,p.B.dualSubmodule p.N⟩
abbrev JBIntegralBidualOf (p : JBIntegralFormOf E) : Prop :=
  p.N ≤ p.B.flip.dualSubmodule (p.B.dualSubmodule p.N)
noncomputable abbrev JBIntegralValueOf (p : JBIntegralPairOf E) : ℝ :=
  algebraMap ℤ ℝ (p.B.dualSubmoduleParing p.x p.y)
noncomputable abbrev JBIntegralFormValueOf (p : JBIntegralPairOf E) : ℝ := p.B p.x p.y
noncomputable abbrev JBIntegralFunctionalOf (p : JBIntegralPairOf E) : ℝ :=
  algebraMap ℤ ℝ (p.B.dualSubmoduleToDual p.N p.x p.y)
abbrev JBIntegralSeparatesOf (p : JBIntegralSpanningOf E) : Prop :=
  Function.Injective (p.B.dualSubmoduleToDual p.N)
end
section
open scoped TensorProduct
structure JBBilinearTensorTestOf (R : Type) [CommRing R] where
  m : ℕ
  n : ℕ
  B : LinearMap.BilinForm R (Fin m → R)
  C : LinearMap.BilinForm R (Fin n → R)
  x : Fin m → R
  y : Fin m → R
  u : Fin n → R
  v : Fin n → R
structure JBBilinearScalarTestOf (R : Type) [CommRing R] where
  A : Type
  [ring : CommRing A]
  [alg : Algebra R A]
  n : ℕ
  B : LinearMap.BilinForm R (Fin n → R)
  x : Fin n → R
  y : Fin n → R
  a : A
  b : A
variable (R : Type) [CommRing R]
noncomputable abbrev JBBilinearTensorValueOf (p : JBBilinearTensorTestOf R) : R :=
  LinearMap.BilinForm.tensorDistrib R R (p.B ⊗ₜ[R] p.C) (p.x ⊗ₜ[R] p.u) (p.y ⊗ₜ[R] p.v)
noncomputable abbrev JBBilinearTensorEquivOf (p : JBBilinearTensorTestOf R) : R :=
  LinearMap.BilinForm.tensorDistribEquiv R (p.B ⊗ₜ[R] p.C) (p.x ⊗ₜ[R] p.u) (p.y ⊗ₜ[R] p.v)
noncomputable abbrev JBBilinearProductValueOf (p : JBBilinearTensorTestOf R) : R :=
  p.C p.u p.v * p.B p.x p.y
abbrev JBBilinearScalarRuleOf (p : JBBilinearScalarTestOf R) : Prop :=
  letI := p.ring
  letI := p.alg
  p.B.baseChange p.A (p.a ⊗ₜ[R] p.x) (p.b ⊗ₜ[R] p.y) = p.B p.x p.y • (p.a * p.b)
abbrev JBBilinearScalarZeroOf (p : JBBilinearScalarTestOf R) : Prop :=
  letI := p.ring
  letI := p.alg
  (0 : LinearMap.BilinForm R (Fin p.n → R)).baseChange p.A = 0
end
section
open scoped TensorProduct
structure JBQuadTripleOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  B : QuadraticForm ℝ E
  C : QuadraticForm ℝ E
  D : QuadraticForm ℝ E
  x : (E ⊗[ℝ] E) ⊗[ℝ] E
structure JBQuadFormOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  B : QuadraticForm ℝ E
  x : E
abbrev JBRealQuadOf := Σ n : ℕ, QuadraticForm ℝ (Fin n → ℝ)
noncomputable abbrev JBRealQuadDiscrOf (p : JBRealQuadOf) : ℝ := p.2.discr'
noncomputable abbrev JBRealQuadDetOf (p : JBRealQuadOf) : ℝ := p.2.toMatrix'.det
abbrev JBRealQuadSymmOf (p : JBRealQuadOf) : Prop := p.2.toMatrix'.IsSymm
variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBQuadAssocOf (p : JBQuadTripleOf E) : ℝ :=
  (p.B.tmul (p.C.tmul p.D)) (p.B.tensorAssoc p.C p.D p.x)
noncomputable abbrev JBQuadOriginalOf (p : JBQuadTripleOf E) : ℝ :=
  ((p.B.tmul p.C).tmul p.D) p.x
noncomputable abbrev JBQuadLeftOf (p : JBQuadFormOf E) : E :=
  p.B.tensorLId ((1 : ℝ) ⊗ₜ[ℝ] p.x)
noncomputable abbrev JBQuadRightOf (p : JBQuadFormOf E) : E :=
  p.B.tensorRId (p.x ⊗ₜ[ℝ] (1 : ℝ))
noncomputable abbrev JBQuadPointOf (p : JBQuadFormOf E) : E := p.x
abbrev JBQuadScalarOf (p : JBQuadFormOf E) : Prop :=
  ∀ z : ℂ, p.B.baseChange ℂ (z ⊗ₜ[ℝ] p.x) = p.B p.x • (z * z)
end
section
open scoped TensorProduct DirectSum
structure JBGradedPairOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  i : ℕ
  j : ℕ
  x : E
  y : E
variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
abbrev JBGradedTensorOf := ⨁ _i : ℕ, E ⊗[ℝ] E
noncomputable abbrev JBGradedLeftOf (p : JBGradedPairOf E) : JBGradedTensorOf E :=
  TensorProduct.directSumLeft ℝ ℝ (fun _ : ℕ => E) E
    (DirectSum.lof ℝ ℕ (fun _ => E) p.i p.x ⊗ₜ[ℝ] p.y)
noncomputable abbrev JBGradedRightOf (p : JBGradedPairOf E) : JBGradedTensorOf E :=
  TensorProduct.directSumRight ℝ ℝ E (fun _ : ℕ => E)
    (p.x ⊗ₜ[ℝ] DirectSum.lof ℝ ℕ (fun _ => E) p.j p.y)
noncomputable abbrev JBGradedFirstOf (p : JBGradedPairOf E) : JBGradedTensorOf E :=
  DirectSum.lof ℝ ℕ (fun _ => E ⊗[ℝ] E) p.i (p.x ⊗ₜ[ℝ] p.y)
noncomputable abbrev JBGradedSecondOf (p : JBGradedPairOf E) : JBGradedTensorOf E :=
  DirectSum.lof ℝ ℕ (fun _ => E ⊗[ℝ] E) p.j (p.x ⊗ₜ[ℝ] p.y)
abbrev JBGradedDistributionOf (p : JBGradedPairOf E) : Prop :=
  TensorProduct.directSum ℝ ℝ (fun _ : ℕ => E) (fun _ : ℕ => E)
    (DirectSum.lof ℝ ℕ (fun _ => E) p.i p.x ⊗ₜ[ℝ] DirectSum.lof ℝ ℕ (fun _ => E) p.j p.y) =
    DirectSum.lof ℝ (ℕ × ℕ) (fun _ => E ⊗[ℝ] E) (p.i,p.j) (p.x ⊗ₜ[ℝ] p.y)
end
section
structure JBOrthogonalCorrespondenceOf (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  I : Type
  J : Type
  B : Module.Basis I ℝ E
  C : Module.Basis J ℝ E
  hB : Orthonormal ℝ B
  hC : Orthonormal ℝ C
  e : I ≃ J
  i : I
structure JBOrthogonalTestOf (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  I : Type
  B : Module.Basis I ℝ E
  hB : Orthonormal ℝ B
  f : E ≃ₗ[ℝ] E
  hf : Orthonormal ℝ (f ∘ B)
structure JBOrthogonalSizeOf (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  n : ℕ
  v : Fin (n+1) → E
  hv : Orthonormal ℝ v
  hn : Fintype.card (Fin (n+1)) = Module.finrank ℝ E
variable (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
noncomputable abbrev JBOrthogonalTransportOf (p : JBOrthogonalCorrespondenceOf E) : E :=
  p.hB.equiv p.hC p.e (p.B p.i)
noncomputable abbrev JBOrthogonalTargetOf (p : JBOrthogonalCorrespondenceOf E) : E :=
  p.C (p.e p.i)
abbrev JBOrthogonalInverseOf (p : JBOrthogonalCorrespondenceOf E) : Prop :=
  (p.hB.equiv p.hC p.e).symm = p.hC.equiv p.hB p.e.symm
abbrev JBOrthogonalIsometryOf (p : JBOrthogonalTestOf E) : Prop :=
  ∀ x : E, ‖p.f.isometryOfOrthonormal p.hB p.hf x‖ = ‖x‖
abbrev JBOrthogonalBasisOf (p : JBOrthogonalSizeOf E) : Prop :=
  ⇑(basisOfOrthonormalOfCardEqFinrank p.hv p.hn) = p.v
end
section
open CategoryTheory _root_.Convexity
structure JBSingularCellOf where
  X : TopCat.{0}
  n : SimplexCategoryᵒᵖ
  a : (TopCat.toSSet.obj X).obj n
structure JBTopologicalCellOf where
  X : TopCat.{0}
  n : SimplexCategoryᵒᵖ
  f : C(StdSimplex ℝ (Fin (n.unop.len + 1)), X)
structure JBRepresentableCellOf where
  t : SimplexCategory
  n : SimplexCategoryᵒᵖ
  a : (SSet.stdSimplex.{0}.obj t).obj n
noncomputable abbrev JBSingularEvaluationOf (p : JBSingularCellOf) : JBTopologicalCellOf :=
  ⟨p.X,p.n,p.X.toSSetObjEquiv p.n p.a⟩
noncomputable abbrev JBSingularClassOf (p : JBTopologicalCellOf) : JBSingularCellOf :=
  ⟨p.X,p.n,(p.X.toSSetObjEquiv p.n).symm p.f⟩
noncomputable abbrev JBRepresentableImageOf (p : JBRepresentableCellOf) : JBSingularCellOf :=
  ⟨SimplexCategory.toTop.obj p.t,p.n,(SSet.stdSimplexToTop.app p.t).app p.n p.a⟩
abbrev JBSingularUnitOf (p : JBSingularCellOf) : Prop :=
  ((sSetTopAdj.unit.app (TopCat.toSSet.obj p.X)).app p.n p.a).down =
    SSet.toTopSimplex.inv.app _ ≫ SSet.toTop.map (SSet.yonedaEquiv.symm p.a)
abbrev JBRealizationComparisonOf (p : JBRepresentableCellOf) : Prop :=
  SSet.toTopSimplex.{0}.hom.app p.t ≫ SSet.toTopSimplex.inv.app p.t = 𝟙 _
end
section
open CategoryTheory
structure JBNerveTestOf (C : Type) [Leanify.Types.SmallCategory C] where
  x : C
  y : C
  f : x ⟶ y
  F : C ⥤ C
variable (C : Type) [Leanify.Types.SmallCategory C]
abbrev JBNerveImageOf (p : JBNerveTestOf C) : JBNerveTestOf C :=
  ⟨p.F.obj p.x,p.F.obj p.y,p.F.map p.f,p.F⟩
abbrev JBNerveRecoverOf (p : JBNerveTestOf C) : Prop :=
  nerve.homEquiv (nerve.edgeMk p.f) = p.f
abbrev JBNerveTransportOf (p : JBNerveTestOf C) : Prop :=
  nerve.homEquiv ((nerve.edgeMk p.f).map (nerveMap p.F)) = p.F.map p.f
abbrev JBNerveVtxOf (p : JBNerveTestOf C) : Prop :=
  nerveEquiv (nerveEquiv.symm p.x) = p.x
structure JBPosetNerveOf where
  X : PartOrd.{0}
  x : X
noncomputable abbrev JBPosetComplexOf (p : JBPosetNerveOf) : LZSSetOf :=
  PartOrd.nerveFunctor.obj p.X
noncomputable abbrev JBPosetCategoricalOf (p : JBPosetNerveOf) : LZSSetOf :=
  nerveFunctor.obj (Cat.of p.X)
abbrev JBPosetVertexOf (p : JBPosetNerveOf) : Prop :=
  nerveEquiv (nerveEquiv.symm p.x) = p.x
end
section
variable (G : Type) [AddCommGroup G]
abbrev JBCircularCharacterOf := AddChar G Circle
abbrev JBAdditiveCharacterOf := AddChar G ℂ
abbrev JBAdditiveBidualOf := AddChar (AddChar G ℂ) ℂ
variable [Finite G]
noncomputable abbrev JBCharacterComplexOf (p : JBCircularCharacterOf G) : JBAdditiveCharacterOf G :=
  AddChar.circleEquivComplex p
noncomputable abbrev JBCharacterCircleOf (p : JBAdditiveCharacterOf G) : JBCircularCharacterOf G :=
  AddChar.circleEquivComplex.symm p
noncomputable abbrev JBCharacterBidualOf (p : G) : JBAdditiveBidualOf G := AddChar.doubleDualEquiv p
noncomputable abbrev JBCharacterRecoverOf (p : JBAdditiveBidualOf G) : G := AddChar.doubleDualEquiv.symm p
abbrev JBCharacterBasisOf (p : JBAdditiveCharacterOf G) : Prop :=
  AddChar.complexBasis G p = ⇑p
abbrev JBCharacterEvaluationOf (p : G) : Prop :=
  ∀ χ : AddChar G ℂ, AddChar.doubleDualEquiv p χ = χ p
end
section
open scoped TensorProduct
structure JBSpanTestOf (R : Type) [CommRing R] where
  A : Type
  [ring : CommRing A]
  [alg : Algebra R A]
  M : Type
  [grp : AddCommGroup M]
  [base : Module R M]
  [ext : Module A M]
  [tower : IsScalarTower R A M]
  s : Set M
  x : Submodule.span R s
  a : A
structure JBFlatSpanTestOf (R : Type) [CommRing R] extends JBSpanTestOf R where
  [epi : Algebra.IsEpi R A]
  [flat : Module.Flat R A]
variable (R : Type) [CommRing R]
abbrev JBSpanForgetOf (p : JBFlatSpanTestOf R) : JBSpanTestOf R := p.toJBSpanTestOf
abbrev JBSpanOntoOf (p : JBSpanTestOf R) : Prop :=
  letI := p.ring
  letI := p.alg
  letI := p.grp
  letI := p.base
  letI := p.ext
  letI := p.tower
  Function.Surjective ((Submodule.span R p.s).tensorToSpan p.A)
abbrev JBSpanPureOf (p : JBSpanTestOf R) : Prop :=
  letI := p.ring
  letI := p.alg
  letI := p.grp
  letI := p.base
  letI := p.ext
  letI := p.tower
  (((Submodule.span R p.s).tensorToSpan p.A (p.a ⊗ₜ[R] p.x)) : p.M) = p.a • (p.x : p.M)
abbrev JBSpanEquivOf (p : JBFlatSpanTestOf R) : Prop :=
  letI := p.ring
  letI := p.alg
  letI := p.grp
  letI := p.base
  letI := p.ext
  letI := p.tower
  letI := p.epi
  letI := p.flat
  (((Submodule.span R p.s).tensorEquivSpan p.A (p.a ⊗ₜ[R] p.x)) : p.M) = p.a • (p.x : p.M)
abbrev JBSpanGroundOf (p : JBFlatSpanTestOf R) : Prop :=
  letI := p.ring
  letI := p.alg
  letI := p.grp
  letI := p.base
  letI := p.ext
  letI := p.tower
  letI := p.epi
  letI := p.flat
  ((Submodule.tensorSpanEquivSpan R p.A p.s (p.a ⊗ₜ[R] p.x)) : p.M) = p.a • (p.x : p.M)
end
section
open scoped TensorProduct Classical
structure JBTensorCoordinateOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  I : Type
  B : Module.Basis I ℝ E
  i : I
  x : E
  y : E
variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBTensorCoordinateLeftOf (p : JBTensorCoordinateOf E) : E :=
  TensorProduct.equivFinsuppOfBasisLeft p.B (p.x ⊗ₜ[ℝ] p.y) p.i
noncomputable abbrev JBTensorCoordinateRightOf (p : JBTensorCoordinateOf E) : E :=
  TensorProduct.equivFinsuppOfBasisRight p.B (p.x ⊗ₜ[ℝ] p.y) p.i
noncomputable abbrev JBTensorScaleLeftOf (p : JBTensorCoordinateOf E) : E :=
  p.B.repr p.x p.i • p.y
noncomputable abbrev JBTensorScaleRightOf (p : JBTensorCoordinateOf E) : E :=
  p.B.repr p.y p.i • p.x
abbrev JBTensorComplexBasisOf (p : JBTensorCoordinateOf E) : Prop :=
  p.B.baseChange ℂ p.i = (1 : ℂ) ⊗ₜ[ℝ] p.B p.i
abbrev JBTensorComplexReprOf (p : JBTensorCoordinateOf E) : Prop :=
  ∀ z : ℂ, (p.B.baseChange ℂ).repr (z ⊗ₜ[ℝ] p.x) p.i = p.B.repr p.x p.i • z
end
section
open MeasureTheory
structure JBDominatedIntegralOf (X : Type) [MeasurableSpace X] where
  μ : Measure X
  T : Set X → ℝ →L[ℝ] ℝ
  C : ℝ
  hT : DominatedFinMeasAdditive μ T C
  f : X → ℝ
  g : X → ℝ
  hf : Integrable f μ
  hg : Integrable g μ
variable (X : Type) [MeasurableSpace X]
abbrev JBFiniteAdditivityOf (p : JBDominatedIntegralOf X) : Prop :=
  FinMeasAdditive p.μ p.T
abbrev JBDominatedNullOf (p : JBDominatedIntegralOf X) : Prop :=
  ∀ s : Set X, MeasurableSet s → p.μ s = 0 → p.T s = 0
noncomputable abbrev JBDominatedSumOf (p : JBDominatedIntegralOf X) : ℝ :=
  setToFun p.μ p.T p.hT (p.f + p.g)
noncomputable abbrev JBDominatedPartsOf (p : JBDominatedIntegralOf X) : ℝ :=
  setToFun p.μ p.T p.hT p.f + setToFun p.μ p.T p.hT p.g
noncomputable abbrev JBDominatedValueOf (p : JBDominatedIntegralOf X) : ℝ :=
  setToFun p.μ p.T p.hT p.f
noncomputable abbrev JBDominatedClassOf (p : JBDominatedIntegralOf X) : ℝ :=
  L1.setToL1 p.hT (p.hf.toL1 p.f)
end
section
open Bundle
open scoped Manifold ContDiff
structure JBLocalFramePointOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  n : ℕ
  s : Fin n → (x : E) → Bundle.Trivial E (Fin n → ℝ) x
  u : Set E
  hs : IsLocalFrameOn 𝓘(ℝ,E) (Fin n → ℝ) ∞ s u
  x : E
  hx : x ∈ u
  i : Fin n
  t : (x : E) → Bundle.Trivial E (Fin n → ℝ) x
structure JBTensorialPointOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  n : ℕ
  x : E
  Φ : ((z : E) → Bundle.Trivial E (Fin n → ℝ) z) → ℝ
  h : TensorialAt 𝓘(ℝ,E) (Fin n → ℝ) Φ x
  v : Bundle.Trivial E (Fin n → ℝ) x
structure JBTensorialPairOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  n : ℕ
  x : E
  Φ : ((z : E) → Bundle.Trivial E (Fin n → ℝ) z) →
    ((z : E) → Bundle.Trivial E (Fin n → ℝ) z) → ℝ
  hl : ∀ τ, TensorialAt 𝓘(ℝ,E) (Fin n → ℝ) (Φ · τ) x
  hr : ∀ σ, TensorialAt 𝓘(ℝ,E) (Fin n → ℝ) (Φ σ) x
  v : Bundle.Trivial E (Fin n → ℝ) x
variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBFrameCoefficientOf (p : JBLocalFramePointOf E) : ℝ :=
  p.hs.coeff p.i p.x (p.t p.x)
noncomputable abbrev JBFrameCoordinateOf (p : JBLocalFramePointOf E) : ℝ :=
  (p.hs.toBasisAt p.hx).repr (p.t p.x) p.i
abbrev JBFrameEvaluationOf (p : JBLocalFramePointOf E) : Prop :=
  p.hs.toBasisAt p.hx p.i = p.s p.i p.x
abbrev JBFrameReconstructionOf (p : JBLocalFramePointOf E) : Prop :=
  p.t p.x = ∑ i, p.hs.coeff i p.x (p.t p.x) • p.s i p.x
abbrev JBTensorialDoubleOf (p : JBTensorialPointOf E) : Prop :=
  let f := TensorialAt.mkHom p.Φ p.x p.h
  f (p.v + p.v) = f p.v + f p.v
abbrev JBTensorialZeroOf (p : JBTensorialPairOf E) : Prop :=
  let f := TensorialAt.mkHom₂ p.Φ p.x (fun τ _ => p.hl τ) (fun σ _ => p.hr σ)
  f p.v 0 = 0
end
section
open scoped Manifold ContDiff
structure JBMarkedConnectionOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  n : ℕ
  D : CovariantDerivative 𝓘(ℝ,E) (Fin n → ℝ) (Bundle.Trivial E (Fin n → ℝ))
  s : Set E
structure JBConnectionPairOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] extends JBMarkedConnectionOf E where
  D' : CovariantDerivative 𝓘(ℝ,E) (Fin n → ℝ) (Bundle.Trivial E (Fin n → ℝ))
  g : E → ℝ
structure JBConnectionSumOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  n : ℕ
  m : ℕ
  D : Fin m → CovariantDerivative 𝓘(ℝ,E) (Fin n → ℝ) (Bundle.Trivial E (Fin n → ℝ))
  g : Fin m → E → ℝ
  hg : ∑ i, g i = 1
  s : Set E
structure JBConnectionCoverOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  n : ℕ
  I : Type
  u : I → Set E
  hu : ⋃ i, u i = Set.univ
  D : ((z : E) → Bundle.Trivial E (Fin n → ℝ) z) →
    ((z : E) → TangentSpace 𝓘(ℝ,E) z →L[ℝ] Bundle.Trivial E (Fin n → ℝ) z)
  h : ∀ i, IsCovariantDerivativeOn (Fin n → ℝ) D (u i)
  s : Set E
variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBWeightedConnectionOf (p : JBConnectionPairOf E) : JBMarkedConnectionOf E :=
  ⟨p.n,p.D.affineCombination p.D' p.g,p.s⟩
noncomputable abbrev JBFiniteConnectionOf (p : JBConnectionSumOf E) : JBMarkedConnectionOf E :=
  ⟨p.n,CovariantDerivative.finiteAffineCombination p.D p.hg,p.s⟩
noncomputable abbrev JBCoveredConnectionOf (p : JBConnectionCoverOf E) : JBMarkedConnectionOf E :=
  ⟨p.n,CovariantDerivative.ofIsCovariantDerivativeOnOfOpenCover p.h p.hu,p.s⟩
abbrev JBConnectionValidOf (p : JBMarkedConnectionOf E) : Prop :=
  IsCovariantDerivativeOn (Fin p.n → ℝ) p.D p.s
abbrev JBConnectionZeroOf (p : JBMarkedConnectionOf E) : Prop := p.D 0 = 0
abbrev JBConnectionBundleOf (p : JBMarkedConnectionOf E) : Prop :=
  ContMDiffVectorBundle ∞ (Fin p.n → ℝ) (Bundle.Trivial E (Fin p.n → ℝ)) 𝓘(ℝ,E)
end
section
structure JBAdjointTestOf (R : Type) [CommRing R] where
  M : Type
  [grp : AddCommGroup M]
  [modR : Module R M]
  B : LinearMap.BilinForm R M
  C : LinearMap.BilinForm R M
  f : Module.End R M
structure JBOrthogonalCutOf (R : Type) [CommRing R] where
  M : Type
  [grp : AddCommGroup M]
  [modR : Module R M]
  B : LinearMap.BilinForm R M
  S : Submodule R M
variable (R : Type) [CommRing R]
noncomputable abbrev JBAdjointSameOf (p : JBAdjointTestOf R) : JBAdjointTestOf R :=
  letI := p.grp
  letI := p.modR
  {p with B := p.C}
noncomputable abbrev JBAdjointNegativeOf (p : JBAdjointTestOf R) : JBAdjointTestOf R :=
  letI := p.grp
  letI := p.modR
  {p with B := -p.C}
noncomputable abbrev JBAdjointCriterionOf (p : JBAdjointTestOf R) : Prop :=
  letI := p.grp
  letI := p.modR
  p.f ∈ p.B.isPairSelfAdjointSubmodule p.C ↔ ∀ x y, p.C (p.f x) y = p.B x (p.f y)
noncomputable abbrev JBAdjointDiagonalOf (p : JBAdjointTestOf R) : Prop :=
  letI := p.grp
  letI := p.modR
  p.B.isPairSelfAdjointSubmodule p.C = p.C.selfAdjointSubmodule
noncomputable abbrev JBAdjointSkewOf (p : JBAdjointTestOf R) : Prop :=
  letI := p.grp
  letI := p.modR
  p.B.isPairSelfAdjointSubmodule p.C = p.C.skewAdjointSubmodule
noncomputable abbrev JBAdjointTransposeOf (p : JBOrthogonalCutOf R) : JBOrthogonalCutOf R :=
  letI := p.grp
  letI := p.modR
  {p with S := p.S.orthogonalBilin p.B, B := p.B.flip}
noncomputable abbrev JBAdjointOrthogonalityOf (p : JBOrthogonalCutOf R) : Prop :=
  letI := p.grp
  letI := p.modR
  ∀ y, y ∈ p.S.orthogonalBilin p.B ↔ ∀ x ∈ p.S, p.B x y = 0
end
section
variable (K : Type) [Field K]
structure JBFullFamilyOf where
  M : ModuleCat.{0} K
  I : Type
  [idx : Fintype I]
  b : I → M
  span : ⊤ ≤ Submodule.span K (Set.range b)
  card : Fintype.card I = Module.finrank K M
  i : I
structure JBFullSetOf where
  M : ModuleCat.{0} K
  s : Finset M
  span : ⊤ ≤ Submodule.span K (s : Set M)
  card : s.card = Module.finrank K M
  i : {x // x ∈ s}
noncomputable abbrev JBFullIndexedOf (p : JBFullSetOf K) : JBFullFamilyOf K where
  M := p.M
  I := {x // x ∈ p.s}
  idx := inferInstance
  b := fun i => i.1
  span := by simpa using p.span
  card := (Fintype.card_coe _).trans p.card
  i := p.i
abbrev JBFullBasisVectorOf (p : JBFullFamilyOf K) : Prop :=
  letI := p.idx
  basisOfTopLeSpanOfCardEqFinrank p.b p.span p.card p.i = p.b p.i
abbrev JBFullIndependentOf (p : JBFullFamilyOf K) : Prop := LinearIndependent K p.b
abbrev JBFullFinsetVectorOf (p : JBFullSetOf K) : Prop :=
  finsetBasisOfTopLeSpanOfCardEqFinrank (s := p.s) p.span p.card p.i = p.i.1
abbrev JBFullSetVectorOf (p : JBFullSetOf K) : Prop :=
  setBasisOfTopLeSpanOfCardEqFinrank (s := (p.s : Set p.M)) p.span
    (by simpa using p.card) p.i = p.i.1
end
section
structure JBBilinearFlipOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  B : E →L[ℝ] E →L[ℝ] ℝ
  x : E
  y : E
variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBBilinearReverseOf (p : JBBilinearFlipOf E) : ℝ :=
  ContinuousLinearMap.flipₗᵢ ℝ E E ℝ p.B p.y p.x
noncomputable abbrev JBBilinearDirectOf (p : JBBilinearFlipOf E) : ℝ := p.B p.x p.y
abbrev JBBilinearNormFlipOf (p : JBBilinearFlipOf E) : Prop :=
  ‖ContinuousLinearMap.flipₗᵢ ℝ E E ℝ p.B‖ = ‖p.B‖
structure JBSesquilinearFlipOf where
  m : ℕ
  n : ℕ
  B : (Fin m → ℂ) →SL[starRingEnd ℂ] (Fin n → ℂ) →L[ℂ] ℂ
  x : Fin m → ℂ
  y : Fin n → ℂ
abbrev JBSesquilinearReverseOf (p : JBSesquilinearFlipOf) : Prop :=
  ContinuousLinearMap.flipₗᵢ' (Fin p.m → ℂ) (Fin p.n → ℂ) ℂ (RingHom.id ℂ) (starRingEnd ℂ) p.B p.y p.x =
    p.B p.x p.y
abbrev JBSesquilinearApplyOf (p : JBSesquilinearFlipOf) : Prop :=
  ContinuousLinearMap.apply' ((Fin p.n → ℂ) →L[ℂ] ℂ) (starRingEnd ℂ) p.x p.B = p.B p.x
end
section
variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
abbrev JBOperatorPairOf := (E →L[ℝ] E) × (E →L[ℝ] E)
abbrev JBProductOperatorOf := E →L[ℝ] E × E
noncomputable abbrev JBOperatorProdLinearOf (p : JBOperatorPairOf E) : JBProductOperatorOf E :=
  ContinuousLinearMap.prodₗ ℝ p
noncomputable abbrev JBOperatorProdContinuousOf (p : JBOperatorPairOf E) : JBProductOperatorOf E :=
  ContinuousLinearMap.prodL ℝ p
noncomputable abbrev JBOperatorProdIsometryOf (p : JBOperatorPairOf E) : JBProductOperatorOf E :=
  ContinuousLinearMap.prodₗᵢ ℝ p
abbrev JBOperatorProdNormOf (p : JBOperatorPairOf E) : Prop :=
  ‖ContinuousLinearMap.prodₗᵢ ℝ p‖ = max ‖p.1‖ ‖p.2‖
abbrev JBOperatorScalarLinearOf (x : E) : Prop :=
  ContinuousLinearMap.toSpanSingletonLE ℝ ℝ E x =
    (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) x)
abbrev JBOperatorScalarIsometryOf (x : E) : Prop :=
  ‖ContinuousLinearMap.toSpanSingletonLIE ℝ E x‖ = ‖x‖
abbrev JBOperatorScalarUnitOf (x : E) : Prop :=
  ContinuousLinearMap.toSpanSingletonLIE ℝ E x 1 = x
end
section
structure JBScalarSlotOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  n : ℕ
  z : E
  a : Fin n → ℝ
variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBScalarContinuousOf (p : JBScalarSlotOf E) : E :=
  ContinuousMultilinearMap.piFieldEquiv ℝ (Fin p.n) E p.z p.a
noncomputable abbrev JBScalarAlgebraicOf (p : JBScalarSlotOf E) : E :=
  MultilinearMap.piRingEquiv (R := ℝ) (ι := Fin p.n) p.z p.a
noncomputable abbrev JBScalarProductOf (p : JBScalarSlotOf E) : E :=
  (∏ i, p.a i) • p.z
abbrev JBScalarNormOf (p : JBScalarSlotOf E) : Prop :=
  ‖ContinuousMultilinearMap.piFieldEquiv ℝ (Fin p.n) E p.z‖ = ‖p.z‖
structure JBComplexSlotFormOf where
  n : ℕ
  m : ℕ
  f : ContinuousMultilinearMap ℂ (fun _ : Fin n => Fin m → ℂ) ℂ
abbrev JBComplexSlotNormOf (p : JBComplexSlotFormOf) : Prop :=
  ‖p.f.restrictScalars ℝ‖ = ‖p.f‖
abbrev JBComplexSlotRestrictOf (p : JBComplexSlotFormOf) : Prop :=
  ContinuousMultilinearMap.restrictScalarsₗᵢ ℝ p.f = p.f.restrictScalars ℝ
end
section
structure JBMultiComponentOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  n : ℕ
  f : ContinuousMultilinearMap ℝ (fun _ : Fin n => E) ℝ
  s : Finset (Fin n)
  x : Fin n → E
  d : (i : ↥s) → Fin n → E
structure JBMultiParametricOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  n : ℕ
  f : E →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin n => E) ℝ
variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBMultiContinuousComponentOf (p : JBMultiComponentOf E) : ℝ :=
  p.f.iteratedFDerivComponent (s := (p.s : Set (Fin p.n))) (Equiv.refl _) (fun j => p.x j) p.d
noncomputable abbrev JBMultiAlgebraicComponentOf (p : JBMultiComponentOf E) : ℝ :=
  p.f.toMultilinearMap.iteratedFDerivComponent (s := (p.s : Set (Fin p.n))) (Equiv.refl _) (fun j => p.x j) p.d
noncomputable abbrev JBMultiComponentValueOf (p : JBMultiComponentOf E) : ℝ :=
  p.f (fun i => if h : i ∈ p.s then p.d ⟨i,h⟩ i else p.x i)
abbrev JBMultiFinitePowerOf (p : JBMultiComponentOf E) : Prop :=
  HasFiniteFPowerSeriesOnBall p.f p.f.toFormalMultilinearSeries 0 (Fintype.card (Fin p.n) + 1) ⊤
abbrev JBMultiParameterPowerOf (p : JBMultiParametricOf E) : Prop :=
  HasFiniteFPowerSeriesOnBall (fun q : E × (Fin p.n → E) => p.f q.1 q.2)
    p.f.toFormalMultilinearSeriesOfMultilinear 0 (Fintype.card (Option (Fin p.n)) + 1) ⊤
end
section
open scoped Classical
structure JBSummandDatumOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  I : Type
  J : Type
  e : I ≃ J
  V : I → Submodule ℝ E
  ind : iSupIndep V
  span : ⨆ i, V i = ⊤
  i : I
  x : V i
variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBSummandCoproductOf (p : JBSummandDatumOf E) : E :=
  DFinsupp.coprodMap (fun i => (p.V i).subtype) (DFinsupp.single (β := fun i => ↥(p.V i)) p.i p.x)
noncomputable abbrev JBSummandAmbientValueOf (p : JBSummandDatumOf E) : E := p.x.1
abbrev JBSummandComponentsOf (p : JBSummandDatumOf E) : Prop :=
  (p.ind.linearEquiv p.span).symm p.x.1 = DFinsupp.single (β := fun i => ↥(p.V i)) p.i p.x
abbrev JBSummandReindexOf (p : JBSummandDatumOf E) : Prop :=
  let e := DFinsupp.domLCongr (R := ℝ) (M := fun i => ↥(p.V i)) p.e
  e.symm (e (DFinsupp.single (β := fun i => ↥(p.V i)) p.i p.x)) = DFinsupp.single (β := fun i => ↥(p.V i)) p.i p.x
abbrev JBSummandPermutationOf (p : JBSummandDatumOf E) : Prop :=
  let e := DFinsupp.domLCongr (R := ℝ) (M := fun i => ↥(p.V i)) p.e
  ∀ j : p.J, e (DFinsupp.single (β := fun i => ↥(p.V i)) p.i p.x) j = DFinsupp.single (β := fun i => ↥(p.V i)) p.i p.x (p.e.symm j)
end
section
variable (R : Type) [CommRing R]
structure JBCentralFinsuppOf where
  M : ModuleCat.{0} R
  I : Type
  i : I
  x : I →₀ M
  f : Module.End (Module.End R M) M
abbrev JBCentralExtensionOf (p : JBCentralFinsuppOf R) : Prop :=
  Module.End.ringHomEndFinsupp p.I p.f p.x p.i = p.f (p.x p.i)
abbrev JBCentralEquivalenceOf (p : JBCentralFinsuppOf R) : Prop :=
  Module.End.ringEquivEndFinsupp p.i p.f = Module.End.ringHomEndFinsupp p.I p.f
structure JBSingleFinsuppOf where
  M : ModuleCat.{0} R
  x : Unit →₀ M
  f : Module.End (Module.End R M) M
abbrev JBSingleToCentralOf (p : JBSingleFinsuppOf R) : JBCentralFinsuppOf R :=
  ⟨p.M,Unit,(),p.x,p.f⟩
abbrev JBSingleEvaluationOf (p : JBSingleFinsuppOf R) : Prop :=
  Finsupp.uniqueLinearEquiv R p.M () p.x = p.x ()
structure JBTrivialModuleOf where
  K : Type
  [ring : CommRing K]
  [triv : Subsingleton K]
  V : ModuleCat.{0} K
  I : Type
  x : V
abbrev JBTrivialCoordinatesOf (p : JBTrivialModuleOf) : Prop :=
  letI := p.ring
  letI := p.triv
  Module.subsingletonEquiv p.K p.V p.I p.x = 0
end
section
structure JBSparseSupportOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  I : Type
  J : Type
  s : Set I
  t : Set J
  e : s ≃ t
  f : Finsupp.supported E ℝ s
structure JBSparseRecursionOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  S : ℕ → Submodule ℝ E
  g : E × E →ₗ[ℝ] E
  x : ℕ →₀ E
variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBSparseChangeOf (p : JBSparseSupportOf E) : JBSparseSupportOf E :=
  ⟨p.J,p.I,p.t,p.s,p.e.symm,Finsupp.congr (M := E) (R := ℝ) p.s p.t p.e p.f⟩
abbrev JBSparseRestrictOf (p : JBSparseSupportOf E) : Prop :=
  let e := Finsupp.supportedEquivFinsupp (M := E) (R := ℝ) p.s
  e.symm (e p.f) = p.f
abbrev JBSparseRecoverOf (p : JBSparseSupportOf E) : Prop :=
  let e := Finsupp.congr (M := E) (R := ℝ) p.s p.t p.e
  e.symm (e p.f) = p.f
abbrev JBSparseCriterionOf (p : JBSparseRecursionOf E) : Prop :=
  p.x ∈ Finsupp.submodule p.S ↔ ∀ i, p.x i ∈ p.S i
noncomputable abbrev JBSparseFirstOf (p : JBSparseRecursionOf E) : E :=
  (p.g.prodOfFinsuppNat p.x).1
noncomputable abbrev JBSparseHeadOf (p : JBSparseRecursionOf E) : E := p.x 0
end
section
variable (R : Type) [CommRing R]
structure JBSparseBasisOf where
  n : ℕ
  M : ModuleCat.{0} R
  I : Fin n → Type
  b : ∀ i, Module.Basis (I i) R M
  x : Fin n →₀ M
  j : Σ i, I i
structure JBDependentBasisOf where
  n : ℕ
  M : Fin n → ModuleCat.{0} R
  I : Fin n → Type
  b : ∀ i, Module.Basis (I i) R (M i)
  x : Π₀ i, M i
  j : Σ i, I i
noncomputable abbrev JBSparseCoordinateOf (p : JBSparseBasisOf R) : R :=
  (Finsupp.basis p.b).repr p.x p.j
noncomputable abbrev JBSparseFiberOf (p : JBSparseBasisOf R) : R :=
  (p.b p.j.1).repr (p.x p.j.1) p.j.2
noncomputable abbrev JBDependentCoordinateOf (p : JBDependentBasisOf R) : R :=
  (DFinsupp.basis (M := fun i => ↥(p.M i)) p.b).repr p.x p.j
noncomputable abbrev JBDependentFiberOf (p : JBDependentBasisOf R) : R :=
  (p.b p.j.1).repr (p.x p.j.1) p.j.2
abbrev JBSparseSplitOf (p : JBSparseBasisOf R) : Prop :=
  Finsupp.sigmaFinsuppLEquivPiFinsupp R ((Finsupp.basis p.b).repr p.x) p.j.1 p.j.2 =
    (p.b p.j.1).repr (p.x p.j.1) p.j.2
abbrev JBDependentSplitOf (p : JBDependentBasisOf R) : Prop :=
  Finsupp.sigmaFinsuppLEquivPiFinsupp R ((DFinsupp.basis (M := fun i => ↥(p.M i)) p.b).repr p.x)
    p.j.1 p.j.2 = (p.b p.j.1).repr (p.x p.j.1) p.j.2
end
section
open scoped Classical
structure JBOrthoSelectionOf (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  I : Type
  v : I → E
  hv : Orthonormal ℝ v
  s : Finset I
  i : s
structure JBOrthoDirectionOf (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  n : ℕ
  [finite : FiniteDimensional ℝ E]
  dim : Module.finrank ℝ E = n+1
  v : E
  hv : v ≠ 0
variable (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
noncomputable abbrev JBOrthoSpanVectorOf (p : JBOrthoSelectionOf E) : E :=
  OrthonormalBasis.span p.hv p.s p.i
abbrev JBOrthoChosenOf (p : JBOrthoSelectionOf E) : E := p.v p.i
abbrev JBOrthoComplementFrameOf (p : JBOrthoDirectionOf E) : Prop :=
  letI : Fact (Module.finrank ℝ E = p.n+1) := ⟨p.dim⟩
  Orthonormal ℝ (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) p.n p.hv)
structure JBEuclideanMarkOf where
  n : ℕ
  x : EuclideanSpace ℝ (Fin n)
  i : Fin n
noncomputable abbrev JBEuclideanProjOf (p : JBEuclideanMarkOf) : ℝ :=
  EuclideanSpace.proj p.i p.x
noncomputable abbrev JBEuclideanBasisCoordOf (p : JBEuclideanMarkOf) : ℝ :=
  (Pi.orthonormalBasis (E := fun _ : Fin p.n => ℝ) (ι := fun _ => Unit)
    (fun _ => OrthonormalBasis.singleton Unit ℝ)).repr p.x ⟨p.i,()⟩
noncomputable abbrev JBEuclideanReadOf (p : JBEuclideanMarkOf) : ℝ := p.x p.i
end
section
structure JBBasedTestOf (E : Type) [NormedAddCommGroup E] where
  h : E ≃ₜ E
  hz : h 0 = 0
  f : ContinuousMapZero E ℂ
  x : E
structure JBPostTestOf (E : Type) [NormedAddCommGroup E] where
  φ : ℂ →⋆ₙₐ[ℝ] ℂ
  hφ : Continuous φ
  f : ContinuousMapZero E ℂ
variable (E : Type) [NormedAddCommGroup E]
noncomputable abbrev JBBasedPullbackNormOf (p : JBBasedTestOf E) : ℝ :=
  ‖ContinuousMapZero.starAlgEquivPrecomp ℂ p.h p.hz p.f p.x‖
noncomputable abbrev JBBasedValueNormOf (p : JBBasedTestOf E) : ℝ := ‖p.f (p.h p.x)‖
abbrev JBBasedPullbackAgreesOf (p : JBBasedTestOf E) : Prop :=
  ContinuousMapZero.nonUnitalStarAlgHom_precomp ℂ (X := E) (Y := E) ⟨p.h, p.hz⟩ p.f =
    ContinuousMapZero.starAlgEquivPrecomp ℂ p.h p.hz p.f
abbrev JBPostTestActsOf (p : JBPostTestOf E) : Prop :=
  ∀ x : E, ContinuousMapZero.nonUnitalStarAlgHom_postcomp E p.φ p.hφ p.f x = p.φ (p.f x)
end
section
open AugmentedSimplexCategory
abbrev JBOrdinalSummandsOf := SimplexCategory × SimplexCategory
noncomputable abbrev JBOrdinalSumLengthOf (p : JBOrdinalSummandsOf) : ℝ :=
  (AugmentedSimplexCategory.tensorObjOf p.1 p.2).len
noncomputable abbrev JBOrdinalDimTotalOf (p : JBOrdinalSummandsOf) : ℝ :=
  ↑(p.1.len + p.2.len + 1)
abbrev JBOrdinalFirstOf (p : JBOrdinalSummandsOf) : Prop :=
  ∀ i : Fin (p.1.len + 1), ((inl' p.1 p.2).toOrderHom i).val = i.val
abbrev JBOrdinalSecondOf (p : JBOrdinalSummandsOf) : Prop :=
  ∀ i : Fin (p.2.len + 1), ((inr' p.1 p.2).toOrderHom i).val = (p.1.len + 1) + i.val
end
section
open CategoryTheory AlgebraicTopology
open scoped Simplicial
structure JBCofaceDegreeOf (C : Type) [Leanify.Types.SmallCategory C] [Preadditive C] where
  X : CosimplicialObject C
  n : ℕ
structure JBCofaceMorphismOf (C : Type) [Leanify.Types.SmallCategory C] [Preadditive C] where
  X : CosimplicialObject C
  Y : CosimplicialObject C
  f : X ⟶ Y
variable {C : Type} [Leanify.Types.SmallCategory C] [Preadditive C]
noncomputable abbrev JBCofaceDegreeObjOf (p : JBCofaceDegreeOf C) : C :=
  (AlternatingCofaceMapComplex.obj p.X).X p.n
noncomputable abbrev JBCofaceOriginalObjOf (p : JBCofaceDegreeOf C) : C :=
  p.X.obj ⦋p.n⦌
abbrev JBCofaceSquareOf (p : JBCofaceDegreeOf C) : Prop :=
  AlternatingCofaceMapComplex.objD p.X p.n ≫
    AlternatingCofaceMapComplex.objD p.X (p.n + 1) = 0
abbrev JBCofaceComponentOf (p : JBCofaceMorphismOf C) : Prop :=
  ∀ n : ℕ, (AlternatingCofaceMapComplex.map p.f).f n = p.f.app ⦋n⦌
abbrev JBCofaceFunctorialOf (p : JBCofaceMorphismOf C) : Prop :=
  (alternatingCofaceMapComplex C).map p.f = AlternatingCofaceMapComplex.map p.f
end
section
open scoped Matrix
structure JBHermitianEntryOf where
  n : ℕ
  A : Matrix (Fin n) (Fin n) ℂ
  h : A.IsHermitian
  i : Fin n
  j : Fin n
abbrev JBHermitianEntryMatchesOf (p : JBHermitianEntryOf) : Prop :=
  p.h.eigenvectorUnitary p.i p.j = p.h.eigenvectorBasis p.j p.i
abbrev JBHermitianEntryActsOf (p : JBHermitianEntryOf) : Prop :=
  p.A *ᵥ ⇑(p.h.eigenvectorBasis p.j) = p.h.eigenvalues p.j • ⇑(p.h.eigenvectorBasis p.j)
structure JBSymmetricMarkedOf (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  [fd : FiniteDimensional ℝ E]
  T : E →ₗ[ℝ] E
  h : T.IsSymmetric
  i : Fin (Module.finrank ℝ E)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
noncomputable abbrev JBSpectralEigenImageOf (p : JBSymmetricMarkedOf E) : E :=
  letI := p.fd
  p.T (p.h.eigenvectorBasis rfl p.i)
noncomputable abbrev JBSpectralMultipleOf (p : JBSymmetricMarkedOf E) : E :=
  letI := p.fd
  p.h.eigenvalues rfl p.i • p.h.eigenvectorBasis rfl p.i
end
section
structure JBParityMatrixOf (R : Type) [CommSemiring R] where
  n : ℕ
  A : Matrix (Fin n) (Fin n) R
  s : ℤˣ
variable {R : Type} [CommSemiring R]
noncomputable abbrev JBParityDetOf (p : JBParityMatrixOf R) : R := p.A.detp p.s
noncomputable abbrev JBParityDetTransposeOf (p : JBParityMatrixOf R) : R :=
  p.A.transpose.detp p.s
abbrev JBParityAdjTransposeOf (p : JBParityMatrixOf R) : Prop :=
  p.A.transpose.adjp p.s = (p.A.adjp p.s).transpose
end
section
structure JBCoordinatePairingOf (R : Type) [CommSemiring R] where
  n : ℕ
  A : Matrix (Fin n) (Fin n) R
  i : Fin n
  j : Fin n
structure JBSubmodulePairingOf (R : Type) [CommSemiring R] where
  M : Type
  [add : AddCommMonoid M]
  [modu : Module R M]
  B : LinearMap.BilinForm R M
  W : Submodule R M
  x : W
  y : W
variable {R : Type} [CommSemiring R]
noncomputable abbrev JBCoordinateBilinValueOf (p : JBCoordinatePairingOf R) : R :=
  Matrix.toBilin' p.A (Pi.single p.i 1) (Pi.single p.j 1)
abbrev JBCoordinateMatrixValueOf (p : JBCoordinatePairingOf R) : R := p.A p.i p.j
abbrev JBCoordinateMatrixReturnOf (p : JBCoordinatePairingOf R) : Prop :=
  LinearMap.BilinForm.toMatrix' (Matrix.toBilin' p.A) = p.A
abbrev JBSubmodulePairingValueOf (p : JBSubmodulePairingOf R) : R :=
  letI := p.add
  letI := p.modu
  LinearMap.BilinForm.restrict p.B p.W p.x p.y
abbrev JBAmbientPairingValueOf (p : JBSubmodulePairingOf R) : R :=
  letI := p.add
  letI := p.modu
  p.B p.x p.y
abbrev JBReversedPairingValueOf (p : JBSubmodulePairingOf R) : R :=
  letI := p.add
  letI := p.modu
  LinearMap.BilinForm.flipHom p.B p.y p.x
abbrev JBReversedCurriedValueOf (p : JBSubmodulePairingOf R) : R :=
  letI := p.add
  letI := p.modu
  (LinearMap.lflip : LinearMap.BilinForm R p.M ≃ₗ[R] LinearMap.BilinForm R p.M) p.B p.y p.x
end
section
open MeasureTheory Measure
structure JBMulHaarShiftOf where
  G : Type
  [grp : Group G]
  [top : TopologicalSpace G]
  [tg : IsTopologicalGroup G]
  [lc : LocallyCompactSpace G]
  [meas : MeasurableSpace G]
  [borelG : BorelSpace G]
  μ : Measure G
  [hμ : IsHaarMeasure μ]
  g : G
attribute [local instance] JBMulHaarShiftOf.grp JBMulHaarShiftOf.top JBMulHaarShiftOf.tg JBMulHaarShiftOf.lc JBMulHaarShiftOf.meas JBMulHaarShiftOf.borelG JBMulHaarShiftOf.hμ
noncomputable abbrev JBMulModularValueOf (p : JBMulHaarShiftOf) : ℝ :=
  modularCharacterFun p.g
noncomputable abbrev JBMulTranslationFactorOf (p : JBMulHaarShiftOf) : ℝ :=
  haarScalarFactor (Measure.map (· * p.g) p.μ) p.μ
abbrev JBMulHaarNormalizedOf (p : JBMulHaarShiftOf) : Prop :=
  haarScalarFactor p.μ p.μ = 1
structure JBAddHaarShiftOf where
  G : Type
  [grp : AddGroup G]
  [top : TopologicalSpace G]
  [tg : IsTopologicalAddGroup G]
  [lc : LocallyCompactSpace G]
  [meas : MeasurableSpace G]
  [borelG : BorelSpace G]
  μ : Measure G
  [hμ : IsAddHaarMeasure μ]
  g : G
attribute [local instance] JBAddHaarShiftOf.grp JBAddHaarShiftOf.top JBAddHaarShiftOf.tg JBAddHaarShiftOf.lc JBAddHaarShiftOf.meas JBAddHaarShiftOf.borelG JBAddHaarShiftOf.hμ
noncomputable abbrev JBAddModularValueOf (p : JBAddHaarShiftOf) : ℝ :=
  addModularCharacterFun p.g
noncomputable abbrev JBAddTranslationFactorOf (p : JBAddHaarShiftOf) : ℝ :=
  addHaarScalarFactor (Measure.map (· + p.g) p.μ) p.μ
abbrev JBAddHaarNormalizedOf (p : JBAddHaarShiftOf) : Prop :=
  addHaarScalarFactor p.μ p.μ = 1
end
section
open MeasureTheory ProbabilityTheory
structure JBKernelEventFamilyOf where
  A : MeasCat.{0}
  X : MeasCat.{0}
  k : Kernel A X
  μ : Measure A
  I : Type
  f : I → Set X
  hf : ∀ i, MeasurableSet (f i)
abbrev JBKernelFamilyIndepOf (p : JBKernelEventFamilyOf) : Prop :=
  Kernel.iIndepSet p.f p.k p.μ
abbrev JBKernelFamilyProductOf (p : JBKernelEventFamilyOf) : Prop :=
  ∀ s : Finset p.I, ∀ᵐ a ∂p.μ, p.k a (⋂ i ∈ s, p.f i) = ∏ i ∈ s, p.k a (p.f i)
structure JBKernelEventPairOf where
  A : MeasCat.{0}
  X : MeasCat.{0}
  k : Kernel A X
  markov : IsMarkovKernel k
  μ : Measure A
  s : Set X
  t : Set X
  hs : MeasurableSet s
  ht : MeasurableSet t
abbrev JBKernelPairIndepOf (p : JBKernelEventPairOf) : Prop :=
  Kernel.IndepSet p.s p.t p.k p.μ
abbrev JBKernelPairProductOf (p : JBKernelEventPairOf) : Prop :=
  ∀ᵐ a ∂p.μ, p.k a (p.s ∩ p.t) = p.k a p.s * p.k a p.t
abbrev JBKernelReversePairOf (p : JBKernelEventPairOf) : JBKernelEventPairOf :=
  {p with s := p.t, t := p.s, hs := p.ht, ht := p.hs}
end
section
open MeasureTheory ProbabilityTheory
structure JBIncrementTestOf where
  T : Type
  E : Type
  [mt : MetricSpace T]
  [me : MetricSpace E]
  Ω : MeasCat.{0}
  μ : Measure Ω
  X : T → Ω → E
  p : ℝ
  q : ℝ
  M : NNReal
  hp : 0 < p
  hq : 0 < q
attribute [local instance] JBIncrementTestOf.mt JBIncrementTestOf.me
abbrev JBIncrementStrongOf (z : JBIncrementTestOf) : Prop :=
  IsKolmogorovProcess z.X z.μ z.p z.q z.M
abbrev JBIncrementWeakOf (z : JBIncrementTestOf) : Prop :=
  IsAEKolmogorovProcess z.X z.μ z.p z.q z.M
abbrev JBIncrementProcessOf := {z : JBIncrementTestOf // JBIncrementStrongOf z}
abbrev JBIncrementVersionOf := {z : JBIncrementTestOf // JBIncrementWeakOf z}
abbrev JBIncrementUnderlyingOf (z : JBIncrementProcessOf) : JBIncrementTestOf := z.val
noncomputable abbrev JBIncrementSelectedOf (z : JBIncrementVersionOf) : JBIncrementTestOf :=
  {z.val with X := IsAEKolmogorovProcess.mk z.val.X z.property}
abbrev JBIncrementMatchOf (z : JBIncrementVersionOf) : Prop :=
  ∀ t, z.val.X t =ᵐ[z.val.μ] (JBIncrementSelectedOf z).X t
end
section
open MeasureTheory
structure JBSubsigmaTestOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  Ω : MeasCat.{0}
  m : MeasurableSpace Ω
  hm : m ≤ (inferInstance : MeasurableSpace Ω)
  μ : Measure Ω
  p : ENNReal
  hp : 1 ≤ p
  f : Lp E p μ
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
abbrev JBSubsigmaModuleMem {Ω : Type} {m m₀ : MeasurableSpace Ω}
    {μ : @Measure Ω m₀} {p : ENNReal} (f : Lp E p μ) (_ : m ≤ m₀) : Prop :=
  f ∈ lpMeas E ℝ m p μ
abbrev JBSubsigmaGroupMem {Ω : Type} {m m₀ : MeasurableSpace Ω}
    {μ : @Measure Ω m₀} {p : ENNReal} (f : Lp E p μ) (_ : m ≤ m₀) : Prop :=
  f ∈ lpMeasSubgroup E m p μ
abbrev JBSubsigmaModuleOf (z : JBSubsigmaTestOf E) : Prop :=
  JBSubsigmaModuleMem z.f z.hm
abbrev JBSubsigmaGroupOf (z : JBSubsigmaTestOf E) : Prop :=
  JBSubsigmaGroupMem z.f z.hm
abbrev JBSubsigmaStrongOf (z : JBSubsigmaTestOf E) : Prop :=
  AEStronglyMeasurable[z.m] z.f z.μ
abbrev JBSubsigmaMemberOf (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] :=
  {z : JBSubsigmaTestOf F // JBSubsigmaGroupOf z}
noncomputable abbrev JBSubsigmaOriginalNormOf (z : JBSubsigmaMemberOf E) : ℝ :=
  letI : Fact (1 ≤ z.val.p) := ⟨z.val.hp⟩
  ‖z.val.f‖
noncomputable abbrev JBSubsigmaTrimNormOf (z : JBSubsigmaMemberOf E) : ℝ :=
  letI : Fact (1 ≤ z.val.p) := ⟨z.val.hp⟩
  ‖lpMeasSubgroupToLpTrim E z.val.p z.val.μ z.val.hm ⟨z.val.f, z.property⟩‖
end
section
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace
structure JBSecondMomentOf (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  complete : CompleteSpace E
  [meas : MeasurableSpace E]
  [borelE : BorelSpace E]
  μ : Measure E
  prob : IsProbabilityMeasure μ
  finite : MemLp id 2 μ
  x : E
  y : E
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
noncomputable abbrev JBCenteredMomentOf (z : JBSecondMomentOf E) : ℝ :=
  letI := z.meas
  letI := z.borelE
  covarianceBilin z.μ z.x z.y
noncomputable abbrev JBCenteredProjectionIntegralOf (z : JBSecondMomentOf E) : ℝ :=
  letI := z.meas
  ∫ u, ⟪z.x, u - (∫ v, id v ∂z.μ)⟫ * ⟪z.y, u - (∫ v, id v ∂z.μ)⟫ ∂z.μ
noncomputable abbrev JBUncenteredMomentOf (z : JBSecondMomentOf E) : ℝ :=
  letI := z.complete
  letI := z.meas
  letI := z.borelE
  ⟪covarianceOperator z.μ z.x, z.y⟫
noncomputable abbrev JBRawProjectionIntegralOf (z : JBSecondMomentOf E) : ℝ :=
  letI := z.meas
  ∫ u, ⟪z.x, u⟫ * ⟪z.y, u⟫ ∂z.μ
abbrev JBSecondMomentPositiveOf (z : JBSecondMomentOf E) : Prop :=
  let _ := z.meas
  let _ := z.borelE
  0 ≤ covarianceBilin z.μ z.x z.x
end
section
open MeasureTheory
structure JBCompactPointOf (X : Type) [TopologicalSpace X] where
  f : CompactlySupportedContinuousMap X ℝ
  x : X
structure JBCompactIntegralOf (X : Type) [TopologicalSpace X] where
  [meas : MeasurableSpace X]
  [op : OpensMeasurableSpace X]
  μ : Measure X
  fin : IsFiniteMeasureOnCompacts μ
  f : CompactlySupportedContinuousMap X NNReal
variable {X : Type} [TopologicalSpace X]
noncomputable abbrev JBCompactPositiveValueOf (z : JBCompactPointOf X) : ℝ :=
  z.f.nnrealPart.toReal z.x
noncomputable abbrev JBCompactPointTruncationOf (z : JBCompactPointOf X) : ℝ :=
  ContinuousMap.realToNNReal (z.f z.x)
abbrev JBCompactRecombinationOf (z : JBCompactPointOf X) : Prop :=
  z.f.nnrealPart.toReal - (-z.f).nnrealPart.toReal = z.f
noncomputable abbrev JBCompactFunctionalOf (z : JBCompactIntegralOf X) : ℝ :=
  letI := z.meas
  letI := z.op
  letI := z.fin
  CompactlySupportedContinuousMap.integralLinearMap z.μ z.f
noncomputable abbrev JBCompactRealIntegralOf (z : JBCompactIntegralOf X) : ℝ :=
  letI := z.meas
  ∫ x, z.f.toReal x ∂z.μ
end
section
abbrev JBRealFunctionIdealOf (X : Type) [TopologicalSpace X] := Ideal C(X, ℝ)
variable {X : Type} [TopologicalSpace X]
abbrev JBExteriorVanishingOf (s : Set X) : JBRealFunctionIdealOf X :=
  ContinuousMap.idealOfSet ℝ s
abbrev JBNonvanishingLocusOf (I : JBRealFunctionIdealOf X) : Set X :=
  ContinuousMap.setOfIdeal I
abbrev JBRealFunctionClosureOf [CompactSpace X] [T2Space X] (I : JBRealFunctionIdealOf X) : JBRealFunctionIdealOf X :=
  I.closure
abbrev JBRealFunctionClosedOf (I : JBRealFunctionIdealOf X) : Prop :=
  IsClosed (I : Set C(X, ℝ))
abbrev JBInteriorAsLocusOf (s : Set X) : Prop :=
  ContinuousMap.setOfIdeal (ContinuousMap.idealOfSet ℝ s) = interior s
end
section
structure JBDilationSampleOf (X : Type) [MetricSpace X] where
  f : DilationEquiv X X
  x : X
  y : X
  ne : x ≠ y
variable {X : Type} [MetricSpace X]
noncomputable abbrev JBDilationRatioOf (z : JBDilationSampleOf X) : ℝ :=
  Dilation.ratio z.f
noncomputable abbrev JBDilationHomValueOf (z : JBDilationSampleOf X) : ℝ :=
  DilationEquiv.ratioHom z.f
abbrev JBDilationDistOf (z : JBDilationSampleOf X) : Prop :=
  dist (z.f z.x) (z.f z.y) = Dilation.ratio z.f * dist z.x z.y
abbrev JBDilationSquaredOf (z : JBDilationSampleOf X) : Prop :=
  Dilation.ratio (z.f * z.f) = Dilation.ratio z.f * Dilation.ratio z.f
end
section
open DiscreteConvolution
structure JBMulConvTestOf (M : Type) [Monoid M] where
  L : ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ
  f : M → ℝ
  g : M → ℝ
  c : ℝ
  x : M
  h : ConvolutionExistsAt L f g x
noncomputable abbrev JBMulScaledConvOf {M : Type} [Monoid M] (z : JBMulConvTestOf M) : ℝ :=
  z.c • convolution z.L z.f z.g z.x
noncomputable abbrev JBMulRightConvOf {M : Type} [Monoid M] (z : JBMulConvTestOf M) : ℝ :=
  convolution z.L z.f (z.c • z.g) z.x
abbrev JBMulLeftConvOf {M : Type} [Monoid M] (z : JBMulConvTestOf M) : Prop :=
  convolution z.L (z.c • z.f) z.g z.x = z.c • convolution z.L z.f z.g z.x
structure JBAddConvTestOf (M : Type) [AddMonoid M] where
  L : ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ
  f : M → ℝ
  g : M → ℝ
  c : ℝ
  x : M
  h : AddConvolutionExistsAt L f g x
noncomputable abbrev JBAddScaledConvOf {M : Type} [AddMonoid M] (z : JBAddConvTestOf M) : ℝ :=
  z.c • addConvolution z.L z.f z.g z.x
noncomputable abbrev JBAddRightConvOf {M : Type} [AddMonoid M] (z : JBAddConvTestOf M) : ℝ :=
  addConvolution z.L z.f (z.c • z.g) z.x
abbrev JBAddLeftConvOf {M : Type} [AddMonoid M] (z : JBAddConvTestOf M) : Prop :=
  addConvolution z.L (z.c • z.f) z.g z.x = z.c • addConvolution z.L z.f z.g z.x
end
section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
structure JBAlgebraicExtensionOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  [cpx : NormedSpace ℂ E]
  [tower : IsScalarTower ℝ ℂ E]
  f : Module.Dual ℝ E
  x : E
noncomputable abbrev JBAlgebraicExtReOf (z : JBAlgebraicExtensionOf E) : ℝ :=
  letI := z.cpx
  letI := z.tower
  RCLike.re (Module.Dual.extendRCLike (𝕜 := ℂ) z.f z.x)
noncomputable abbrev JBAlgebraicOriginalReOf (z : JBAlgebraicExtensionOf E) : ℝ := z.f z.x
abbrev JBAlgebraicRoundTripOf (z : JBAlgebraicExtensionOf E) : Prop :=
  let _ := z.cpx
  let _ := z.tower
  let e := Module.Dual.extendRCLikeₗ (𝕜 := ℂ) (F := E)
  e.symm (e z.f) = z.f
structure JBWeakExtensionOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  [cpx : NormedSpace ℂ E]
  [tower : IsScalarTower ℝ ℂ E]
  f : WeakDual ℝ E
  x : E
noncomputable abbrev JBWeakExtReOf (z : JBWeakExtensionOf E) : ℝ :=
  letI := z.cpx
  letI := z.tower
  RCLike.re (WeakDual.extendRCLikeL (𝕜 := ℂ) z.f z.x)
noncomputable abbrev JBWeakOriginalReOf (z : JBWeakExtensionOf E) : ℝ := z.f z.x
abbrev JBWeakRoundTripOf (z : JBWeakExtensionOf E) : Prop :=
  let _ := z.cpx
  let _ := z.tower
  let e := WeakDual.extendRCLikeL (𝕜 := ℂ) (F := E)
  e.symm (e z.f) = z.f
end
section
structure JBPositiveAlternatingOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  n : ℕ
  f : ContinuousAlternatingMap ℝ E ℝ (Fin (n+1))
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBCurriedAlternatingNormOf (z : JBPositiveAlternatingOf E) : ℝ :=
  ‖ContinuousAlternatingMap.curryLeft z.f‖
noncomputable abbrev JBOriginalAlternatingNormOf (z : JBPositiveAlternatingOf E) : ℝ := ‖z.f‖
abbrev JBAlgebraicAlternatingRestoreOf (z : JBPositiveAlternatingOf E) : Prop :=
  AlternatingMap.alternatizeUncurryFin (AlternatingMap.curryLeft z.f.toAlternatingMap) =
    (z.n + 1) • z.f.toAlternatingMap
abbrev JBContinuousAlternatingRestoreOf (z : JBPositiveAlternatingOf E) : Prop :=
  ContinuousAlternatingMap.alternatizeUncurryFin (ContinuousAlternatingMap.curryLeft z.f) =
    (z.n + 1) • z.f
abbrev JBOperatorAlternatingRestoreOf (z : JBPositiveAlternatingOf E) : Prop :=
  ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E ℝ
    (ContinuousAlternatingMap.curryLeft z.f) =
    ContinuousAlternatingMap.alternatizeUncurryFin (ContinuousAlternatingMap.curryLeft z.f)
end
section
structure JBCyclicSignalOf where
  n : ℕ
  f : ZMod (n+1) → ℂ
noncomputable abbrev JBCyclicDCOf (z : JBCyclicSignalOf) : ℝ :=
  ‖ZMod.dft z.f 0‖
noncomputable abbrev JBCyclicSumNormOf (z : JBCyclicSignalOf) : ℝ :=
  ‖∑ j, z.f j‖
abbrev JBCyclicRecoveryOf (z : JBCyclicSignalOf) : Prop :=
  ZMod.dft.symm (ZMod.dft z.f) = z.f
structure JBCyclicAngleOf where
  n : ℕ
  j : ZMod (n+1)
abbrev JBCyclicCircleOf (z : JBCyclicAngleOf) : Prop :=
  rootsOfUnitytoCircle (z.n+1)
    (rootsOfUnityCircleEquiv (z.n+1) (ZMod.rootsOfUnityAddChar (z.n+1) z.j)) =
    ZMod.toCircle z.j
end
section InternalActionPairs
open CategoryTheory CategoryTheory.Limits Opposite
open MonoidalCategory CartesianMonoidalCategory
abbrev JFIAcPrQDiagramOf (C : Type) [Leanify.Types.SmallCategory C] [CartesianMonoidalCategory C] := Σ M : CategoryTheory.Mon C, CategoryTheory.Mod C M.X
open Classical in
noncomputable abbrev JFIAcPrQPairOf {C : Type} [Leanify.Types.SmallCategory C] [CartesianMonoidalCategory C] (S : JFIAcPrQDiagramOf C) : (S.1.X ⊗ S.2.X) ⟶ (S.2.X ⊗ S.2.X) := ModObj.leftSMul S.1.X S.2.X
open Classical in
noncomputable abbrev JFIAcPrQFirstOf {C : Type} [Leanify.Types.SmallCategory C] [CartesianMonoidalCategory C] (S : JFIAcPrQDiagramOf C) : (S.1.X ⊗ S.2.X) ⟶ S.2.X := ModObj.leftSMul S.1.X S.2.X ≫ fst _ _
open Classical in
noncomputable abbrev JFIAcPrQSecondOf {C : Type} [Leanify.Types.SmallCategory C] [CartesianMonoidalCategory C] (S : JFIAcPrQDiagramOf C) : (S.1.X ⊗ S.2.X) ⟶ S.2.X := ModObj.leftSMul S.1.X S.2.X ≫ snd _ _
open Classical in
noncomputable abbrev JFIAcPrQProjectionOf {C : Type} [Leanify.Types.SmallCategory C] [CartesianMonoidalCategory C] (S : JFIAcPrQDiagramOf C) : (S.1.X ⊗ S.2.X) ⟶ S.2.X := snd S.1.X S.2.X
end InternalActionPairs
section OppositeProductObjects
open CategoryTheory CategoryTheory.Limits Opposite
abbrev JFOpPrObQCombinedOf := Σ C D : JFCatSmallOf, (C × D)ᵒᵖ
abbrev JFOpPrObQSeparatedOf := Σ C D : JFCatSmallOf, Cᵒᵖ × Dᵒᵖ
open Classical in
noncomputable abbrev JFOpPrObQSeparateOf (S : JFOpPrObQCombinedOf) : JFOpPrObQSeparatedOf := ⟨S.1,S.2.1,(prodOpEquiv (C := S.1) (D := S.2.1)).functor.obj S.2.2⟩
open Classical in
noncomputable abbrev JFOpPrObQCombineOf (S : JFOpPrObQSeparatedOf) : JFOpPrObQCombinedOf := ⟨S.1,S.2.1,(prodOpEquiv (C := S.1) (D := S.2.1)).inverse.obj S.2.2⟩
end OppositeProductObjects
section IteratedSliceObjects
open CategoryTheory CategoryTheory.Limits Opposite
abbrev JFItSlObQIteratedOf (C : Type) [Leanify.Types.SmallCategory C] := Σ X : C, Σ f : Over X, Over f
abbrev JFItSlObQDomainOf (C : Type) [Leanify.Types.SmallCategory C] := Σ X : C, Σ f : Over X, Over f.left
open Classical in
noncomputable abbrev JFItSlObQForwardOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFItSlObQIteratedOf C) : JFItSlObQDomainOf C := ⟨S.1,S.2.1,(Over.iteratedSliceEquiv S.2.1).functor.obj S.2.2⟩
open Classical in
noncomputable abbrev JFItSlObQBackwardOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFItSlObQDomainOf C) : JFItSlObQIteratedOf C := ⟨S.1,S.2.1,(Over.iteratedSliceEquiv S.2.1).inverse.obj S.2.2⟩
open Classical in
noncomputable abbrev JFItSlObQIteratedSourceOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFItSlObQIteratedOf C) : C := S.2.2.left.left
open Classical in
noncomputable abbrev JFItSlObQSourceOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFItSlObQDomainOf C) : C := S.2.2.left
end IteratedSliceObjects
section SubfunctorEqualizers
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSuEqQData (C : Type) [Leanify.Types.SmallCategory C] where
  F : C ⥤ Type
  G : C ⥤ Type
  A : Subfunctor F
  f : A.toFunctor ⟶ G
  g : A.toFunctor ⟶ G
abbrev JFSuEqQDiagramOf (C : Type) [Leanify.Types.SmallCategory C] := JFSuEqQData C
open Classical in
noncomputable abbrev JFSuEqQEqualizingOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSuEqQDiagramOf C) : Prop := Subfunctor.equalizer.ι S.f S.g ≫ S.f = Subfunctor.equalizer.ι S.f S.g ≫ S.g
open Classical in
noncomputable abbrev JFSuEqQMonicOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSuEqQDiagramOf C) : Prop := Mono (Subfunctor.equalizer.ι S.f S.g)
open Classical in
noncomputable abbrev JFSuEqQLimitingOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSuEqQDiagramOf C) : Prop := Nonempty (IsLimit (Subfunctor.equalizer.fork S.f S.g))
end SubfunctorEqualizers
section EvaluatedFunctorTensors
open CategoryTheory CategoryTheory.Limits Opposite
open MonoidalCategory
structure JFEvFnTQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : JFCatSmallOf
  F : D ⥤ C
  G : D ⥤ C
  H : D ⥤ C
  K : D ⥤ C
  f : F ⟶ G
  g : H ⟶ K
  X : D
abbrev JFEvFnTQDiagramOf (C : Type) [Leanify.Types.SmallCategory C] [MonoidalCategory C] := JFEvFnTQData C
open Classical in
noncomputable abbrev JFEvFnTQTensorOf {C : Type} [Leanify.Types.SmallCategory C] [MonoidalCategory C] (S : JFEvFnTQDiagramOf C) : (S.F.obj S.X ⊗ S.H.obj S.X) ⟶ (S.G.obj S.X ⊗ S.K.obj S.X) := (Monoidal.FunctorCategory.tensorHom S.f S.g).app S.X
open Classical in
noncomputable abbrev JFEvFnTQPointwiseOf {C : Type} [Leanify.Types.SmallCategory C] [MonoidalCategory C] (S : JFEvFnTQDiagramOf C) : (S.F.obj S.X ⊗ S.H.obj S.X) ⟶ (S.G.obj S.X ⊗ S.K.obj S.X) := S.f.app S.X ⊗ₘ S.g.app S.X
open Classical in
noncomputable abbrev JFEvFnTQEvaluatedOf {C : Type} [Leanify.Types.SmallCategory C] [MonoidalCategory C] (S : JFEvFnTQDiagramOf C) : C := (Monoidal.FunctorCategory.tensorObj S.F S.H).obj S.X
open Classical in
noncomputable abbrev JFEvFnTQSourceOf {C : Type} [Leanify.Types.SmallCategory C] [MonoidalCategory C] (S : JFEvFnTQDiagramOf C) : C := (S.F.obj S.X ⊗ S.H.obj S.X)
end EvaluatedFunctorTensors
section SpectralPageSequences
open CategoryTheory CategoryTheory.Limits Opposite
open Classical in
noncomputable abbrev JFSpPgSqQKernelOf {C : Type} [Leanify.Types.SmallCategory C] [Abelian C] (S : JFSpCyQInputsOf C) : JEShortComplexOf C := S.X.kernelSequenceE S.a S.b S.c (S.b ≫ S.c) rfl S.n (S.n+1) (S.n+1+1) rfl rfl
open Classical in
noncomputable abbrev JFSpPgSqQCokernelOf {C : Type} [Leanify.Types.SmallCategory C] [Abelian C] (S : JFSpCyQInputsOf C) : JEShortComplexOf C := S.X.cokernelSequenceE S.a S.b S.c (S.a ≫ S.b) rfl S.n (S.n+1) (S.n+1+1) rfl rfl
open Classical in
noncomputable abbrev JFSpPgSqQOpcyclesOf {C : Type} [Leanify.Types.SmallCategory C] [Abelian C] (S : JFSpCyQInputsOf C) : JEShortComplexOf C := S.X.shortComplexOpcyclesThreeδ₂Toδ₁ S.a S.b S.c (S.a ≫ S.b) (S.b ≫ S.c) rfl rfl S.n (S.n+1) (S.n+1+1) rfl rfl
end SpectralPageSequences
section ProductCoconePoints
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPrCoPtQData (C : Type) [Leanify.Types.SmallCategory C] where
  I : Type
  [p : HasProductsOfShape I C]
  D : I → JFCatSmallOf
  F : ∀ i, D i ⥤ C
  T : ∀ i, Cocone (F i)
abbrev JFPrCoPtQDiagramOf (C : Type) [Leanify.Types.SmallCategory C] := JFPrCoPtQData C
open Classical in
noncomputable abbrev JFPrCoPtQPointOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPrCoPtQDiagramOf C) : C := let _ := S.p; (coconePointwiseProduct (F := S.F) S.T).pt
open Classical in
noncomputable abbrev JFPrCoPtQProductOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPrCoPtQDiagramOf C) : C := let _ := S.p; ∏ᶜ fun i => (S.T i).pt
end ProductCoconePoints
section LocalizationComparisonEquivalences
open CategoryTheory CategoryTheory.Limits Opposite
structure JFLcCmpQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : JFCatSmallOf
  E : JFCatSmallOf
  W : MorphismProperty C
  F : C ⥤ D
  G : C ⥤ E
  [a : F.IsLocalization W]
  [b : G.IsLocalization W]
abbrev JFLcCmpQDiagramOf (C : Type) [Leanify.Types.SmallCategory C] := JFLcCmpQData C
open Classical in
noncomputable abbrev JFLcCmpQSymmetricOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLcCmpQDiagramOf C) : Prop := let _ := S.a; let _ := S.b; (Localization.uniq S.F S.G S.W).symm = Localization.uniq S.G S.F S.W
open Classical in
noncomputable abbrev JFLcCmpQForwardOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLcCmpQDiagramOf C) : Prop := let _ := S.a; let _ := S.b; Nonempty (S.F ⋙ (Localization.uniq S.F S.G S.W).functor ≅ S.G)
open Classical in
noncomputable abbrev JFLcCmpQBackwardOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLcCmpQDiagramOf C) : Prop := let _ := S.a; let _ := S.b; Nonempty (S.G ⋙ (Localization.uniq S.F S.G S.W).inverse ≅ S.F)
end LocalizationComparisonEquivalences
section BeckCreationCriteria
open CategoryTheory CategoryTheory.Limits Opposite
open Classical in
noncomputable abbrev JFBckCrQCoequalizersOf {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] (F : C ⥤ D) : Prop := Nonempty (CategoryTheory.Monad.CreatesColimitOfIsSplitPair F)
open Classical in
noncomputable abbrev JFBckCrQEqualizersOf {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] (F : C ⥤ D) : Prop := Nonempty (CategoryTheory.Comonad.CreatesLimitOfIsCosplitPair F)
end BeckCreationCriteria
section GradedBifunctorUnitors
open CategoryTheory CategoryTheory.Limits Opposite
structure JFGrUnQLeftData (C : Type) [Leanify.Types.SmallCategory C] where
  D : JFCatSmallOf
  I : Type
  J : Type
  [zero : Zero I]
  [dec : DecidableEq I]
  [init : HasInitial D]
  F : D ⥤ C ⥤ C
  X : D
  e : F.obj X ≅ 𝟭 C
  [pres : ∀ Z : C, PreservesColimit (Functor.empty.{0} D) (F.flip.obj Z)]
  p : I × J → J
  hp : ∀ j : J, p ⟨0, j⟩ = j
  Y : GradedObject J C
  j : J
abbrev JFGrUnQLeftDiagramOf (C : Type) [Leanify.Types.SmallCategory C] := JFGrUnQLeftData C
open Classical in
noncomputable abbrev JFGrUnQLeftCompositeOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFGrUnQLeftDiagramOf C) : S.Y S.j ⟶ S.Y S.j := let _ := S.zero; let _ := S.dec; let _ := S.init; let _ := S.pres; let _ := GradedObject.mapBifunctorLeftUnitor_hasMap S.F S.X S.e S.p S.hp S.Y; let e := GradedObject.mapBifunctorLeftUnitor S.F S.X S.e S.p S.hp S.Y; (e.inv ≫ e.hom) S.j
open Classical in
noncomputable abbrev JFGrUnQLeftIdentityOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFGrUnQLeftDiagramOf C) : S.Y S.j ⟶ S.Y S.j := 𝟙 (S.Y S.j)
structure JFGrUnQRightData (C : Type) [Leanify.Types.SmallCategory C] where
  D : JFCatSmallOf
  I : Type
  J : Type
  [zero : Zero I]
  [dec : DecidableEq I]
  [init : HasInitial D]
  F : C ⥤ D ⥤ C
  X : D
  e : F.flip.obj X ≅ 𝟭 C
  [pres : ∀ Z : C, PreservesColimit (Functor.empty.{0} D) (F.obj Z)]
  p : J × I → J
  hp : ∀ j : J, p ⟨j, 0⟩ = j
  Y : GradedObject J C
  j : J
abbrev JFGrUnQRightDiagramOf (C : Type) [Leanify.Types.SmallCategory C] := JFGrUnQRightData C
open Classical in
noncomputable abbrev JFGrUnQRightCompositeOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFGrUnQRightDiagramOf C) : S.Y S.j ⟶ S.Y S.j := let _ := S.zero; let _ := S.dec; let _ := S.init; let _ := S.pres; let _ := GradedObject.mapBifunctorRightUnitor_hasMap S.F S.X S.e S.p S.hp S.Y; let e := GradedObject.mapBifunctorRightUnitor S.F S.X S.e S.p S.hp S.Y; (e.inv ≫ e.hom) S.j
open Classical in
noncomputable abbrev JFGrUnQRightIdentityOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFGrUnQRightDiagramOf C) : S.Y S.j ⟶ S.Y S.j := 𝟙 (S.Y S.j)
end GradedBifunctorUnitors
section KaroubiDiagramEvaluation
open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.Idempotents
structure JFKarEvQData (C : Type) [Leanify.Types.SmallCategory C] where
  J : JFCatSmallOf
  P : Karoubi (J ⥤ C)
  j : J
  k : J
  f : j ⟶ k
abbrev JFKarEvQDiagramOf (C : Type) [Leanify.Types.SmallCategory C] := JFKarEvQData C
open Classical in
noncomputable abbrev JFKarEvQEmbeddedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFKarEvQDiagramOf C) : S.P.X.obj S.j ⟶ S.P.X.obj S.j := (((karoubiFunctorCategoryEmbedding S.J C).obj S.P).obj S.j).p
open Classical in
noncomputable abbrev JFKarEvQPointwiseOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFKarEvQDiagramOf C) : S.P.X.obj S.j ⟶ S.P.X.obj S.k := ((KaroubiFunctorCategoryEmbedding.obj S.P).map S.f).f
open Classical in
noncomputable abbrev JFKarEvQCompositeOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFKarEvQDiagramOf C) : S.P.X.obj S.j ⟶ S.P.X.obj S.k := S.P.p.app S.j ≫ S.P.X.map S.f
open Classical in
noncomputable abbrev JFKarEvQComponentOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFKarEvQDiagramOf C) : S.P.X.obj S.j ⟶ S.P.X.obj S.j := S.P.p.app S.j
end KaroubiDiagramEvaluation
section KaroubiExtensionProjectors
open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.Idempotents
structure JFKarExQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : JFCatSmallOf
  F : D ⥤ Karoubi C
  P : Karoubi D
abbrev JFKarExQDiagramOf (C : Type) [Leanify.Types.SmallCategory C] := JFKarExQData C
open Classical in
noncomputable abbrev JFKarExQExtendedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFKarExQDiagramOf C) : (S.F.obj S.P.X).X ⟶ (S.F.obj S.P.X).X := ((FunctorExtension₁.obj S.F).obj S.P).p
open Classical in
noncomputable abbrev JFKarExQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFKarExQDiagramOf C) : (S.F.obj S.P.X).X ⟶ (S.F.obj S.P.X).X := (S.F.map S.P.p).f
end KaroubiExtensionProjectors
section NestedKaroubiProjectors
open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.Idempotents
abbrev JFNstKarQNestedOf (C : Type) [Leanify.Types.SmallCategory C] := Karoubi (Karoubi C)
open Classical in
noncomputable abbrev JFNstKarQFlattenedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNstKarQNestedOf C) : S.X.X ⟶ S.X.X := ((KaroubiKaroubi.equivalence C).inverse.obj S).p
open Classical in
noncomputable abbrev JFNstKarQUnderlyingOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNstKarQNestedOf C) : S.X.X ⟶ S.X.X := S.p.f
end NestedKaroubiProjectors
section BifunctorConePoints
open CategoryTheory CategoryTheory.Limits Opposite
structure JFBiCoPtQConeData (C : Type) [Leanify.Types.SmallCategory C] where
  A : JFCatSmallOf
  B : JFCatSmallOf
  I : JFCatSmallOf
  J : JFCatSmallOf
  F : A ⥤ B ⥤ C
  X : I ⥤ A
  Y : J ⥤ B
  L : Cone X
  R : Cone Y
abbrev JFBiCoPtQConeDiagramOf (C : Type) [Leanify.Types.SmallCategory C] := JFBiCoPtQConeData C
open Classical in
noncomputable abbrev JFBiCoPtQConePointOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFBiCoPtQConeDiagramOf C) : C := (Functor.mapCone₂ S.F S.L S.R).pt
open Classical in
noncomputable abbrev JFBiCoPtQConeImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFBiCoPtQConeDiagramOf C) : C := (S.F.obj S.L.pt).obj S.R.pt
structure JFBiCoPtQCoconeData (C : Type) [Leanify.Types.SmallCategory C] where
  A : JFCatSmallOf
  B : JFCatSmallOf
  I : JFCatSmallOf
  J : JFCatSmallOf
  F : A ⥤ B ⥤ C
  X : I ⥤ A
  Y : J ⥤ B
  L : Cocone X
  R : Cocone Y
abbrev JFBiCoPtQCoconeDiagramOf (C : Type) [Leanify.Types.SmallCategory C] := JFBiCoPtQCoconeData C
open Classical in
noncomputable abbrev JFBiCoPtQCoconePointOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFBiCoPtQCoconeDiagramOf C) : C := (Functor.mapCocone₂ S.F S.L S.R).pt
open Classical in
noncomputable abbrev JFBiCoPtQCoconeImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFBiCoPtQCoconeDiagramOf C) : C := (S.F.obj S.L.pt).obj S.R.pt
end BifunctorConePoints
section CompositeAdjointComparisons
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCmpAdQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : JFCatSmallOf
  B : JFCatSmallOf
  F : A ⥤ B
  G : B ⥤ A
  H : B ⥤ C
  K : C ⥤ B
  L : A ⥤ C
  R : C ⥤ A
  a : F ⊣ G
  b : H ⊣ K
  c : L ⊣ R
  e : K ⋙ G ≅ R
  X : A
abbrev JFCmpAdQDiagramOf (C : Type) [Leanify.Types.SmallCategory C] := JFCmpAdQData C
open Classical in
noncomputable abbrev JFCmpAdQComparisonOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCmpAdQDiagramOf C) : S.H.obj (S.F.obj S.X) ⟶ S.L.obj S.X := (Adjunction.leftAdjointCompIso S.a S.b S.c S.e).hom.app S.X
open Classical in
noncomputable abbrev JFCmpAdQMateOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCmpAdQDiagramOf C) : S.H.obj (S.F.obj S.X) ⟶ S.L.obj S.X := (Adjunction.leftAdjointCompNatTrans S.a S.b S.c S.e.inv).app S.X
end CompositeAdjointComparisons
section WeightedLimitChanges
open CategoryTheory CategoryTheory.Limits Opposite
structure JFWgtChQData (C : Type) [Leanify.Types.SmallCategory C] where
  J : JFCatSmallOf
  W : J ⥤ Type
  V : J ⥤ Type
  g : W ⟶ V
  F : J ⥤ C
  [a : HasWeightedLimit W F]
  [b : HasWeightedLimit V F]
  j : J
  x : W.obj j
abbrev JFWgtChQDiagramOf (C : Type) [Leanify.Types.SmallCategory C] := JFWgtChQData C
open Classical in
noncomputable abbrev JFWgtChQTransportOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFWgtChQDiagramOf C) : (let _ := S.b; S.V.weightedLimObjObj S.F) ⟶ S.F.obj S.j := let _ := S.a; let _ := S.b; Functor.weightedLimFlipObjMap S.g S.F ≫ S.W.weightedLimObjObjπ S.F S.x
open Classical in
noncomputable abbrev JFWgtChQChangedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFWgtChQDiagramOf C) : (let _ := S.b; S.V.weightedLimObjObj S.F) ⟶ S.F.obj S.j := let _ := S.b; S.V.weightedLimObjObjπ S.F (S.g.app S.j S.x)
end WeightedLimitChanges
section SpectralPageComparisons
open CategoryTheory CategoryTheory.Limits Opposite
open Classical in
noncomputable abbrev JFSpPgCmpQCycleOf {C : Type} [Leanify.Types.SmallCategory C] [Abelian C] (S : JFSpCyQInputsOf C) : JEShortComplexOf C := S.X.cokernelSequenceCyclesE S.a S.b S.c S.n (S.n+1) (S.n+1+1) rfl rfl
open Classical in
noncomputable abbrev JFSpPgCmpQCycleComparisonOf {C : Type} [Leanify.Types.SmallCategory C] [Abelian C] (S : JFSpCyQInputsOf C) : Prop := IsIso (S.X.cokernelSequenceCyclesEIso S.a S.b S.c S.n (S.n+1) (S.n+1+1) rfl rfl).hom
open Classical in
noncomputable abbrev JFSpPgCmpQOpcycleOf {C : Type} [Leanify.Types.SmallCategory C] [Abelian C] (S : JFSpCyQInputsOf C) : JEShortComplexOf C := S.X.kernelSequenceOpcyclesE S.a S.b S.c S.n (S.n+1) (S.n+1+1) rfl rfl
open Classical in
noncomputable abbrev JFSpPgCmpQOpcycleComparisonOf {C : Type} [Leanify.Types.SmallCategory C] [Abelian C] (S : JFSpCyQInputsOf C) : Prop := IsIso (S.X.kernelSequenceOpcyclesEIso S.a S.b S.c S.n (S.n+1) (S.n+1+1) rfl rfl).hom
end SpectralPageComparisons
section SpectralPageRefinements
open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.ComposableArrows
structure JFSpRefQData (C : Type) [Leanify.Types.SmallCategory C] [Abelian C] where
  I : Type
  [pre : Preorder I]
  X : Abelian.SpectralObject C I
  i : I
  j : I
  k : I
  l : I
  m : I
  a : i ≤ j
  b : j ≤ k
  c : k ≤ l
  d : l ≤ m
  n : ℤ
abbrev JFSpRefQDiagramOf (C : Type) [Leanify.Types.SmallCategory C] [Abelian C] := JFSpRefQData C
open Classical in
noncomputable abbrev JFSpRefQRefineOf {C : Type} [Leanify.Types.SmallCategory C] [Abelian C] (S : JFSpRefQDiagramOf C) : (let _ := S.pre; S.X.E (homOfLE S.a) (homOfLE (S.b.trans S.c)) (homOfLE S.d) S.n (S.n+1) (S.n+1+1) rfl rfl) ⟶ (let _ := S.pre; S.X.E (homOfLE (S.a.trans S.b)) (homOfLE S.c) (homOfLE S.d) S.n (S.n+1) (S.n+1+1) rfl rfl) := let _ := S.pre; S.X.mapFourδ₂Toδ₁' S.i S.j S.k S.l S.m S.a S.b S.c S.d S.n (S.n+1) (S.n+1+1) rfl rfl
open Classical in
noncomputable abbrev JFSpRefQAdjacentOf {C : Type} [Leanify.Types.SmallCategory C] [Abelian C] (S : JFSpRefQDiagramOf C) : Prop := let _ := S.pre; IsIso ((S.X.H (S.n+1)).map (twoδ₁Toδ₀' S.j S.k S.l S.b S.c)) ∧ IsIso ((S.X.H (S.n+1+1)).map (twoδ₂Toδ₁' S.i S.j S.k S.a S.b))
end SpectralPageRefinements
section SpectralPageFunctoriality
open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.ComposableArrows
structure JFSpPgFnQData (C : Type) [Leanify.Types.SmallCategory C] [Abelian C] where
  I : JFCatSmallOf
  X : Abelian.SpectralObject C I
  U : I
  V : I
  W : I
  Y : I
  A : I
  B : I
  D : I
  E : I
  a : U ⟶ V
  b : V ⟶ W
  c : W ⟶ Y
  f : A ⟶ B
  g : B ⟶ D
  h : D ⟶ E
  u : mk₃ a b c ⟶ mk₃ f g h
  n : ℤ
abbrev JFSpPgFnQDiagramOf (C : Type) [Leanify.Types.SmallCategory C] [Abelian C] := JFSpPgFnQData C
open Classical in
noncomputable abbrev JFSpPgFnQMapOf {C : Type} [Leanify.Types.SmallCategory C] [Abelian C] (S : JFSpPgFnQDiagramOf C) : S.X.E S.a S.b S.c S.n (S.n+1) (S.n+1+1) rfl rfl ⟶ S.X.E S.f S.g S.h S.n (S.n+1) (S.n+1+1) rfl rfl := S.X.map S.a S.b S.c S.f S.g S.h S.u S.n (S.n+1) (S.n+1+1) rfl rfl
open Classical in
noncomputable abbrev JFSpPgFnQHomologyOf {C : Type} [Leanify.Types.SmallCategory C] [Abelian C] (S : JFSpPgFnQDiagramOf C) : S.X.E S.a S.b S.c S.n (S.n+1) (S.n+1+1) rfl rfl ⟶ S.X.E S.f S.g S.h S.n (S.n+1) (S.n+1+1) rfl rfl := ShortComplex.homologyMap (S.X.shortComplexMap S.a S.b S.c S.f S.g S.h S.u S.n (S.n+1) (S.n+1+1) rfl rfl)
end SpectralPageFunctoriality
section SpectralCycleComposites
open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.ComposableArrows
structure JFSpCyCmpQData (C : Type) [Leanify.Types.SmallCategory C] [Abelian C] where
  I : JFCatSmallOf
  X : Abelian.SpectralObject C I
  U : I
  V : I
  W : I
  A : I
  B : I
  D : I
  P : I
  Q : I
  R : I
  a : U ⟶ V
  b : V ⟶ W
  f : A ⟶ B
  g : B ⟶ D
  p : P ⟶ Q
  q : Q ⟶ R
  u : mk₂ a b ⟶ mk₂ f g
  v : mk₂ f g ⟶ mk₂ p q
  n : ℤ
abbrev JFSpCyCmpQDiagramOf (C : Type) [Leanify.Types.SmallCategory C] [Abelian C] := JFSpCyCmpQData C
open Classical in
noncomputable abbrev JFSpCyCmpQCycleOf {C : Type} [Leanify.Types.SmallCategory C] [Abelian C] (S : JFSpCyCmpQDiagramOf C) : S.X.cycles S.a S.b S.n ⟶ S.X.cycles S.p S.q S.n := S.X.cyclesMap S.a S.b S.f S.g S.u S.n ≫ S.X.cyclesMap S.f S.g S.p S.q S.v S.n
open Classical in
noncomputable abbrev JFSpCyCmpQCycleCompositeOf {C : Type} [Leanify.Types.SmallCategory C] [Abelian C] (S : JFSpCyCmpQDiagramOf C) : S.X.cycles S.a S.b S.n ⟶ S.X.cycles S.p S.q S.n := S.X.cyclesMap S.a S.b S.p S.q (S.u ≫ S.v) S.n
open Classical in
noncomputable abbrev JFSpCyCmpQOpcycleOf {C : Type} [Leanify.Types.SmallCategory C] [Abelian C] (S : JFSpCyCmpQDiagramOf C) : S.X.opcycles S.a S.b S.n ⟶ S.X.opcycles S.p S.q S.n := S.X.opcyclesMap S.a S.b S.f S.g S.u S.n ≫ S.X.opcyclesMap S.f S.g S.p S.q S.v S.n
open Classical in
noncomputable abbrev JFSpCyCmpQOpcycleCompositeOf {C : Type} [Leanify.Types.SmallCategory C] [Abelian C] (S : JFSpCyCmpQDiagramOf C) : S.X.opcycles S.a S.b S.n ⟶ S.X.opcycles S.p S.q S.n := S.X.opcyclesMap S.a S.b S.p S.q (S.u ≫ S.v) S.n
end SpectralCycleComposites
section SpectralConnectingSequences
open CategoryTheory CategoryTheory.Limits Opposite
open Classical in
noncomputable abbrev JFSpCSeqQConnectingOf {C : Type} [Leanify.Types.SmallCategory C] [Abelian C] (S : JFSpCyQInputsOf C) : Prop := (S.X.sequenceΨ S.a S.b S.c (S.a ≫ S.b) rfl (S.b ≫ S.c) rfl S.n (S.n+1) rfl).Exact
open Classical in
noncomputable abbrev JFSpCSeqQFiveOf {C : Type} [Leanify.Types.SmallCategory C] [Abelian C] (S : JFSpCyQInputsOf C) : Prop := (S.X.composableArrows₅ S.a S.b (S.a ≫ S.b) rfl S.n (S.n+1) rfl).Exact ∧ (S.X.composableArrows₅ S.b S.c (S.b ≫ S.c) rfl S.n (S.n+1) rfl).Exact
end SpectralConnectingSequences
section SpectralDifferentialHomology
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSpDHmQInputs (C : Type) [Leanify.Types.SmallCategory C] [Abelian C] where
  I : JFCatSmallOf
  X : Abelian.SpectralObject C I
  U : I
  V : I
  W : I
  Y : I
  Z : I
  T : I
  P : I
  Q : I
  a : U ⟶ V
  b : V ⟶ W
  c : W ⟶ Y
  d : Y ⟶ Z
  e : Z ⟶ T
  f : T ⟶ P
  g : P ⟶ Q
  n : ℤ
abbrev JFSpDHmQInputsOf (C : Type) [Leanify.Types.SmallCategory C] [Abelian C] := JFSpDHmQInputs C
open Classical in
noncomputable abbrev JFSpDHmQComplexOf {C : Type} [Leanify.Types.SmallCategory C] [Abelian C] (S : JFSpDHmQInputsOf C) : JEShortComplexOf C := S.X.dShortComplex S.a S.b S.c S.d S.e S.f S.g S.n (S.n+1) (S.n+1+1) (S.n+1+1+1) (S.n+1+1+1+1) rfl rfl rfl rfl
open Classical in
noncomputable abbrev JFSpDHmQComparisonOf {C : Type} [Leanify.Types.SmallCategory C] [Abelian C] (S : JFSpDHmQInputsOf C) : (JFSpDHmQComplexOf S).homology ⟶ S.X.E (S.b ≫ S.c) S.d (S.e ≫ S.f) (S.n+1) (S.n+1+1) (S.n+1+1+1) rfl rfl := (S.X.dHomologyIso S.a S.b S.c S.d S.e S.f S.g (S.b ≫ S.c) rfl (S.e ≫ S.f) rfl S.n (S.n+1) (S.n+1+1) (S.n+1+1+1) (S.n+1+1+1+1) rfl rfl rfl rfl).hom
end SpectralDifferentialHomology
section SpectralQuadrantSupport
open CategoryTheory CategoryTheory.Limits Opposite
abbrev JFSpQdrQObjectOf (C : Type) [Leanify.Types.SmallCategory C] [Abelian C] := Abelian.SpectralObject C EInt
open Classical in
noncomputable abbrev JFSpQdrQFirstOf {C : Type} [Leanify.Types.SmallCategory C] [Abelian C] (S : JFSpQdrQObjectOf C) : Prop := Nonempty (S.IsFirstQuadrant)
open Classical in
noncomputable abbrev JFSpQdrQFirstSupportOf {C : Type} [Leanify.Types.SmallCategory C] [Abelian C] (S : JFSpQdrQObjectOf C) : Prop := ∀ (r : ℤ) (hr : 2 ≤ r), ∀ p q : ℤ, (p < 0 ∨ q < 0) → IsZero ((S.E₂SpectralSequence.page r hr).X ⟨p,q⟩)
open Classical in
noncomputable abbrev JFSpQdrQThirdOf {C : Type} [Leanify.Types.SmallCategory C] [Abelian C] (S : JFSpQdrQObjectOf C) : Prop := Nonempty (S.IsThirdQuadrant)
open Classical in
noncomputable abbrev JFSpQdrQThirdSupportOf {C : Type} [Leanify.Types.SmallCategory C] [Abelian C] (S : JFSpQdrQObjectOf C) : Prop := ∀ (r : ℤ) (hr : 2 ≤ r), ∀ p q : ℤ, (0 < p ∨ 0 < q) → IsZero ((S.E₂SpectralSequence.page r hr).X ⟨p,q⟩)
end SpectralQuadrantSupport
section SpectralQuadrantEntries
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSpQEnQFirstData (C : Type) [Leanify.Types.SmallCategory C] [Abelian C] where
  Y : Abelian.SpectralObject C EInt
  [h : Y.IsFirstQuadrant]
  r : ℤ
  hr : 2 ≤ r
  p : ℕ
  q : ℕ
abbrev JFSpQEnQFirstDiagramOf (C : Type) [Leanify.Types.SmallCategory C] [Abelian C] := JFSpQEnQFirstData C
open Classical in
noncomputable abbrev JFSpQEnQFirstOf {C : Type} [Leanify.Types.SmallCategory C] [Abelian C] (S : JFSpQEnQFirstDiagramOf C) : C := let _ := S.h; (S.Y.E₂SpectralSequenceNat.page S.r S.hr).X ⟨S.p,S.q⟩
open Classical in
noncomputable abbrev JFSpQEnQFirstIntegerOf {C : Type} [Leanify.Types.SmallCategory C] [Abelian C] (S : JFSpQEnQFirstDiagramOf C) : C := (S.Y.E₂SpectralSequence.page S.r S.hr).X ⟨(S.p : ℤ),(S.q : ℤ)⟩
structure JFSpQEnQThirdData (C : Type) [Leanify.Types.SmallCategory C] [Abelian C] where
  Y : Abelian.SpectralObject C EInt
  [h : Y.IsThirdQuadrant]
  r : ℤ
  hr : 2 ≤ r
  p : ℕ
  q : ℕ
abbrev JFSpQEnQThirdDiagramOf (C : Type) [Leanify.Types.SmallCategory C] [Abelian C] := JFSpQEnQThirdData C
open Classical in
noncomputable abbrev JFSpQEnQThirdOf {C : Type} [Leanify.Types.SmallCategory C] [Abelian C] (S : JFSpQEnQThirdDiagramOf C) : C := let _ := S.h; (S.Y.E₂HomologicalSpectralSequenceNat.page S.r S.hr).X ⟨S.p,S.q⟩
open Classical in
noncomputable abbrev JFSpQEnQThirdIntegerOf {C : Type} [Leanify.Types.SmallCategory C] [Abelian C] (S : JFSpQEnQThirdDiagramOf C) : C := (S.Y.E₂SpectralSequence.page S.r S.hr).X ⟨-(S.p : ℤ),-(S.q : ℤ)⟩
end SpectralQuadrantEntries
section SliceProductProjections
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSlPrPjQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  Y : Over X
  Z : Over X
  [p : HasPullback Y.hom Z.hom]
  [b : HasBinaryProduct Y Z]
abbrev JFSlPrPjQDiagramOf (C : Type) [Leanify.Types.SmallCategory C] := JFSlPrPjQData C
open Classical in
noncomputable abbrev JFSlPrPjQFirstOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSlPrPjQDiagramOf C) : (let _ := S.b; (S.Y ⨯ S.Z).left) ⟶ S.Y.left := let _ := S.p; let _ := S.b; (Over.prodLeftIsoPullback S.Y S.Z).hom ≫ pullback.fst _ _
open Classical in
noncomputable abbrev JFSlPrPjQUnderlyingFirstOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSlPrPjQDiagramOf C) : (let _ := S.b; (S.Y ⨯ S.Z).left) ⟶ S.Y.left := let _ := S.b; (Limits.prod.fst (X := S.Y) (Y := S.Z)).left
open Classical in
noncomputable abbrev JFSlPrPjQSecondOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSlPrPjQDiagramOf C) : (let _ := S.b; (S.Y ⨯ S.Z).left) ⟶ S.Z.left := let _ := S.p; let _ := S.b; (Over.prodLeftIsoPullback S.Y S.Z).hom ≫ pullback.snd _ _
open Classical in
noncomputable abbrev JFSlPrPjQUnderlyingSecondOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSlPrPjQDiagramOf C) : (let _ := S.b; (S.Y ⨯ S.Z).left) ⟶ S.Z.left := let _ := S.b; (Limits.prod.snd (X := S.Y) (Y := S.Z)).left
end SliceProductProjections
section ShiftedPreimages
open CategoryTheory CategoryTheory.Limits Opposite
structure JFShPreQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : JFCatSmallOf
  [sh : HasShift D ℤ]
  F : C ⥤ D
  [full : F.Full]
  X : C
  Y : C
  K : C
  Q : C
  Z : D
  u : (F.obj K)⟦(1 : ℤ)⟧ ⟶ Z
  v : Z ⟶ (F.obj X)⟦(1 : ℤ)⟧
  f : F.obj Y ⟶ Z
  g : Z ⟶ F.obj Q
abbrev JFShPreQDiagramOf (C : Type) [Leanify.Types.SmallCategory C] := JFShPreQData C
open Classical in
noncomputable abbrev JFShPreQShiftedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFShPreQDiagramOf C) : S.K ⟶ S.X := let _ := S.sh; let _ := S.full; Triangulated.AbelianSubcategory.ιK S.v S.u
open Classical in
noncomputable abbrev JFShPreQOrdinaryOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFShPreQDiagramOf C) : S.Y ⟶ S.Q := let _ := S.full; Triangulated.AbelianSubcategory.πQ S.f S.g
open Classical in
noncomputable abbrev JFShPreQShiftedImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFShPreQDiagramOf C) : Prop := let _ := S.sh; let _ := S.full; (shiftFunctor S.D (1 : ℤ)).map (S.F.map (JFShPreQShiftedOf S)) = S.u ≫ S.v
open Classical in
noncomputable abbrev JFShPreQOrdinaryImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFShPreQDiagramOf C) : Prop := S.F.map (JFShPreQOrdinaryOf S) = S.f ≫ S.g
end ShiftedPreimages
section ArrowKernelNaturality
open CategoryTheory CategoryTheory.Limits Opposite
abbrev JFArKerNQDiagramOf (C : Type) [Leanify.Types.SmallCategory C] := Σ X Y : Arrow C, X ⟶ Y
open Classical in
noncomputable abbrev JFArKerNQKernelMapOf {C : Type} [Leanify.Types.SmallCategory C] [HasZeroMorphisms C] [HasKernels C] (S : JFArKerNQDiagramOf C) : kernel S.1.hom ⟶ S.2.1.left := (Limits.ker (C := C)).map S.2.2 ≫ (Limits.ker.ι C).app S.2.1
open Classical in
noncomputable abbrev JFArKerNQKernelOtherOf {C : Type} [Leanify.Types.SmallCategory C] [HasZeroMorphisms C] [HasKernels C] (S : JFArKerNQDiagramOf C) : kernel S.1.hom ⟶ S.2.1.left := (Limits.ker.ι C).app S.1 ≫ S.2.2.left
open Classical in
noncomputable abbrev JFArKerNQCokernelMapOf {C : Type} [Leanify.Types.SmallCategory C] [HasZeroMorphisms C] [HasCokernels C] (S : JFArKerNQDiagramOf C) : S.1.right ⟶ cokernel S.2.1.hom := (Limits.coker.π C).app S.1 ≫ (Limits.coker (C := C)).map S.2.2
open Classical in
noncomputable abbrev JFArKerNQCokernelOtherOf {C : Type} [Leanify.Types.SmallCategory C] [HasZeroMorphisms C] [HasCokernels C] (S : JFArKerNQDiagramOf C) : S.1.right ⟶ cokernel S.2.1.hom := S.2.2.right ≫ (Limits.coker.π C).app S.2.1
end ArrowKernelNaturality
section FunctorProductEvaluation
open CategoryTheory CategoryTheory.Limits Opposite
structure JFFnPrEvQProductData (C : Type) [Leanify.Types.SmallCategory C] where
  D : JFCatSmallOf
  I : Type
  [p : HasLimitsOfShape (Discrete I) C]
  F : I → D ⥤ C
  X : D
  i : I
abbrev JFFnPrEvQProductDiagramOf (C : Type) [Leanify.Types.SmallCategory C] := JFFnPrEvQProductData C
open Classical in
noncomputable abbrev JFFnPrEvQProductOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFnPrEvQProductDiagramOf C) : (let _ := S.p; (∏ᶜ S.F).obj S.X) ⟶ (S.F S.i).obj S.X := let _ := S.p; (Limits.piObjIso S.F S.X).hom ≫ Limits.Pi.π (fun i => (S.F i).obj S.X) S.i
open Classical in
noncomputable abbrev JFFnPrEvQProductLegOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFnPrEvQProductDiagramOf C) : (let _ := S.p; (∏ᶜ S.F).obj S.X) ⟶ (S.F S.i).obj S.X := let _ := S.p; (Limits.Pi.π S.F S.i).app S.X
structure JFFnPrEvQCoproductData (C : Type) [Leanify.Types.SmallCategory C] where
  D : JFCatSmallOf
  I : Type
  [p : HasColimitsOfShape (Discrete I) C]
  F : I → D ⥤ C
  X : D
  i : I
abbrev JFFnPrEvQCoproductDiagramOf (C : Type) [Leanify.Types.SmallCategory C] := JFFnPrEvQCoproductData C
open Classical in
noncomputable abbrev JFFnPrEvQCoproductOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFnPrEvQCoproductDiagramOf C) : (S.F S.i).obj S.X ⟶ (let _ := S.p; (∐ S.F).obj S.X) := let _ := S.p; Limits.Sigma.ι (fun i => (S.F i).obj S.X) S.i ≫ (Limits.sigmaObjIso S.F S.X).inv
open Classical in
noncomputable abbrev JFFnPrEvQCoproductLegOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFnPrEvQCoproductDiagramOf C) : (S.F S.i).obj S.X ⟶ (let _ := S.p; (∐ S.F).obj S.X) := let _ := S.p; (Limits.Sigma.ι S.F S.i).app S.X
end FunctorProductEvaluation
section EssentialPreimageComparisons
open CategoryTheory CategoryTheory.Limits Opposite
structure JFEsPrCmpQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : JFCatSmallOf
  F : D ⥤ C
  [h : F.EssSurj]
  Y : C
abbrev JFEsPrCmpQDiagramOf (C : Type) [Leanify.Types.SmallCategory C] := JFEsPrCmpQData C
open Classical in
noncomputable abbrev JFEsPrCmpQForwardOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFEsPrCmpQDiagramOf C) : (let _ := S.h; S.F.obj (S.F.objPreimage S.Y)) ⟶ S.Y := let _ := S.h; (S.F.objObjPreimageIso S.Y).hom
open Classical in
noncomputable abbrev JFEsPrCmpQBackwardOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFEsPrCmpQDiagramOf C) : S.Y ⟶ (let _ := S.h; S.F.obj (S.F.objPreimage S.Y)) := let _ := S.h; (S.F.objObjPreimageIso S.Y).inv
end EssentialPreimageComparisons
section InternalRelationPairs
open CategoryTheory CategoryTheory.Limits Opposite
abbrev JFIntRelQPairOf (C : Type) [Leanify.Types.SmallCategory C] := Σ R X : C, (R ⟶ X) × (R ⟶ X)
open Classical in
noncomputable abbrev JFIntRelQEquivalenceOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFIntRelQPairOf C) : Prop := CategoryTheory.IsEquivalenceRelation S.2.2.1 S.2.2.2
open Classical in
noncomputable abbrev JFIntRelQMonicOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFIntRelQPairOf C) : Prop := CategoryTheory.JointlyMono₂ S.2.2.1 S.2.2.2
open Classical in
noncomputable abbrev JFIntRelQSymmetricOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFIntRelQPairOf C) : Prop := Nonempty (CategoryTheory.SymmetricRelation S.2.2.1 S.2.2.2)
end InternalRelationPairs
section BicategoryEqualityComparisons
open CategoryTheory CategoryTheory.Limits Opposite
structure JFBiEqCmpQData (C : Type) where
  X : C
  Y : C
  Z : C
  e : X = Y
  f : Y = Z
abbrev JFBiEqCmpQDiagramOf (C : Type) [Leanify.Types.SmallBicategory C] := JFBiEqCmpQData C
open Classical in
noncomputable abbrev JFBiEqCmpQForwardOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFBiEqCmpQDiagramOf C) : JFBiZCellOf C := ⟨_,_,_,_,(Bicategory.eqToHomTransIso S.e S.f).hom⟩
open Classical in
noncomputable abbrev JFBiEqCmpQBackwardOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFBiEqCmpQDiagramOf C) : JFBiZCellOf C := ⟨_,_,_,_,(Bicategory.eqToHomTransIso S.e S.f).inv⟩
open Classical in
noncomputable abbrev JFBiEqCmpQInvertibleOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFBiZCellOf C) : Prop := IsIso S.2.2.2.2
end BicategoryEqualityComparisons
section EndofunctorMonoids
open CategoryTheory CategoryTheory.Limits Opposite
attribute [local instance] CategoryTheory.endofunctorMonoidalCategory
abbrev JFEnMonQObjectOf (C : Type) [Leanify.Types.SmallCategory C] := CategoryTheory.Mon (C ⥤ C)
open Classical in
noncomputable abbrev JFEnMonQToMonoidOf {C : Type} [Leanify.Types.SmallCategory C] (S : JDMonadOnOf C) : JFEnMonQObjectOf C := (CategoryTheory.Monad.monadToMon C).obj S
open Classical in
noncomputable abbrev JFEnMonQToMonadOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFEnMonQObjectOf C) : JDMonadOnOf C := (CategoryTheory.Monad.monToMonad C).obj S
end EndofunctorMonoids
section FreeGroupoidFunctoriality
open CategoryTheory CategoryTheory.Limits Opposite
open Classical in
noncomputable abbrev JFFrGpFnQFreeOf (S : JFGpdFQArrowOf) : JFGpdFQFunctorOf := ⟨_,_,Grpd.free.map S.2.2⟩
open Classical in
noncomputable abbrev JFFrGpFnQCompatibleOf (S : JFGpdFQArrowOf) : Prop := CategoryTheory.FreeGroupoid.of S.1 ⋙ Grpd.free.map S.2.2 = S.2.2.toFunctor ⋙ CategoryTheory.FreeGroupoid.of S.2.1
end FreeGroupoidFunctoriality
section OneHypercoverContinuity
open CategoryTheory CategoryTheory.Limits Opposite
open Classical in
noncomputable abbrev JFOnHypCntQPreservesOf {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] (J : LZGrothendieckTopologyOf C) (K : LZGrothendieckTopologyOf D) (F : C ⥤ D) : Prop := Functor.PreservesOneHypercovers.{0} F J K
end OneHypercoverContinuity
section BipointedExchanges
open CategoryTheory CategoryTheory.Limits Opposite
open Classical in
noncomputable abbrev JFBiExQForgetOf (S : TwoPObject) : JCBipointedOf := TwoP.toBipointed S
open Classical in
noncomputable abbrev JFBiExQOrdinarySwapOf (S : JCBipointedOf) : JCBipointedOf := Bipointed.swap.obj S
open Classical in
noncomputable abbrev JFBiExQOrdinaryRoundOf (S : JCBipointedOf) : Prop := Bipointed.swapEquiv.inverse.obj (Bipointed.swap.obj S) = S
open Classical in
noncomputable abbrev JFBiExQDistinctSwapOf (S : TwoPObject) : TwoPObject := TwoP.swap.obj S
open Classical in
noncomputable abbrev JFBiExQDistinctRoundOf (S : TwoPObject) : Prop := TwoP.swapEquiv.inverse.obj (TwoP.swap.obj S) = S
open Classical in
noncomputable abbrev JFBiExQFstOf (S : JCPointedOf) : TwoPObject := pointedToTwoPFst.obj S
open Classical in
noncomputable abbrev JFBiExQFstPointOf (S : JCBipointedOf) : JCPointedOf := bipointedToPointedFst.obj S
open Classical in
noncomputable abbrev JFBiExQSndOf (S : JCPointedOf) : TwoPObject := pointedToTwoPSnd.obj S
open Classical in
noncomputable abbrev JFBiExQSndPointOf (S : JCBipointedOf) : JCPointedOf := bipointedToPointedSnd.obj S
open Classical in
noncomputable abbrev JFBiExQDiagonalOf (S : JCPointedOf) : JCBipointedOf := pointedToBipointed.obj S
end BipointedExchanges
section LimitColimitComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFLmClCmpQData (C : Type) [Leanify.Types.SmallCategory C] where
  J : JFCatSmallOf
  K : JFCatSmallOf
  F : J × K ⥤ C
  j : J
  k : K
  [l : HasLimitsOfShape J C]
  [r : HasColimitsOfShape K C]
abbrev JFLmClCmpQDiagramOf (C : Type) [Leanify.Types.SmallCategory C] := JFLmClCmpQData C
open Classical in
noncomputable abbrev JFLmClCmpQComparisonOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLmClCmpQDiagramOf C) : (let _ := S.l; limit ((Functor.flippingEquiv (Functor.curryingEquiv.symm S.F)).obj S.k)) ⟶ (let _ := S.r; colimit ((Functor.curryingEquiv.symm S.F).obj S.j)) := let _ := S.l; let _ := S.r; colimit.ι (Functor.curry.obj (CategoryTheory.Prod.swap S.K S.J ⋙ S.F) ⋙ lim) S.k ≫ colimitLimitToLimitColimit S.F ≫ limit.π ((Functor.curryingEquiv.symm S.F) ⋙ colim) S.j
open Classical in
noncomputable abbrev JFLmClCmpQEntryOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLmClCmpQDiagramOf C) : (let _ := S.l; limit ((Functor.flippingEquiv (Functor.curryingEquiv.symm S.F)).obj S.k)) ⟶ (let _ := S.r; colimit ((Functor.curryingEquiv.symm S.F).obj S.j)) := let _ := S.l; let _ := S.r; limit.π ((Functor.flippingEquiv (Functor.curryingEquiv.symm S.F)).obj S.k) S.j ≫ colimit.ι ((Functor.curryingEquiv.symm S.F).obj S.j) S.k
end LimitColimitComponents
section ExactPairingTransposes
open CategoryTheory CategoryTheory.Limits Opposite
open MonoidalCategory
structure JFExPairTQLeftData (C : Type) [Leanify.Types.SmallCategory C] [MonoidalCategory C] where
  X : C
  Y : C
  D : C
  Z : C
  [p : ExactPairing Y D]
  f : D ⊗ X ⟶ Z
abbrev JFExPairTQLeftDiagramOf (C : Type) [Leanify.Types.SmallCategory C] [MonoidalCategory C] := JFExPairTQLeftData C
open Classical in
noncomputable abbrev JFExPairTQLeftOf {C : Type} [Leanify.Types.SmallCategory C] [MonoidalCategory C] (S : JFExPairTQLeftDiagramOf C) : S.X ⟶ (S.Y ⊗ S.Z) := let _ := S.p; (tensorLeftHomEquiv S.X S.Y S.D S.Z) S.f
open Classical in
noncomputable abbrev JFExPairTQLeftRecoverOf {C : Type} [Leanify.Types.SmallCategory C] [MonoidalCategory C] (S : JFExPairTQLeftDiagramOf C) : Prop := let _ := S.p; (tensorLeftHomEquiv S.X S.Y S.D S.Z).symm (JFExPairTQLeftOf S) = S.f
structure JFExPairTQRightData (C : Type) [Leanify.Types.SmallCategory C] [MonoidalCategory C] where
  X : C
  Y : C
  D : C
  Z : C
  [p : ExactPairing Y D]
  f : X ⊗ Y ⟶ Z
abbrev JFExPairTQRightDiagramOf (C : Type) [Leanify.Types.SmallCategory C] [MonoidalCategory C] := JFExPairTQRightData C
open Classical in
noncomputable abbrev JFExPairTQRightOf {C : Type} [Leanify.Types.SmallCategory C] [MonoidalCategory C] (S : JFExPairTQRightDiagramOf C) : S.X ⟶ (S.Z ⊗ S.D) := let _ := S.p; (tensorRightHomEquiv S.X S.Y S.D S.Z) S.f
open Classical in
noncomputable abbrev JFExPairTQRightRecoverOf {C : Type} [Leanify.Types.SmallCategory C] [MonoidalCategory C] (S : JFExPairTQRightDiagramOf C) : Prop := let _ := S.p; (tensorRightHomEquiv S.X S.Y S.D S.Z).symm (JFExPairTQRightOf S) = S.f
end ExactPairingTransposes
section CoendGenerators
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCoendGQData (C : Type) [Leanify.Types.SmallCategory C] where
  F : Cᵒᵖ ⥤ C ⥤ Type
  x : Σ j : C, (F.obj (op j)).obj j
  y : Σ j : C, (F.obj (op j)).obj j
abbrev JFCoendGQDiagramOf (C : Type) [Leanify.Types.SmallCategory C] := JFCoendGQData C
open Classical in
noncomputable abbrev JFCoendGQRelatedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCoendGQDiagramOf C) : Prop := Limits.Types.coendRel.{0,0,0} S.F S.x S.y
open Classical in
noncomputable abbrev JFCoendGQEqualOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCoendGQDiagramOf C) : Prop := @Eq (Limits.Types.coend.{0,0,0} S.F) (Quot.mk _ S.x) (Quot.mk _ S.y)
end CoendGenerators
section SieveSubstitution
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSvSubQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  P : Presieve X
  R : ∀ ⦃Y : C⦄ ⦃f : Y ⟶ X⦄, P f → Sieve Y
abbrev JFSvSubQDiagramOf (C : Type) [Leanify.Types.SmallCategory C] := JFSvSubQData C
open Classical in
noncomputable abbrev JFSvSubQBindOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSvSubQDiagramOf C) : JFSieveOf C := ⟨S.X, Sieve.bind S.P S.R⟩
open Classical in
noncomputable abbrev JFSvSubQContainsOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSvSubQDiagramOf C) : Prop := ∀ (Y : C) (f : Y ⟶ S.X) (h : S.P f), (S.R h).pushforward f ≤ Sieve.bind S.P S.R
end SieveSubstitution
section InternalHomAdjunctions
open CategoryTheory CategoryTheory.Limits Opposite
abbrev JFIhAdjQDiagramOf (C : Type) [Leanify.Types.SmallCategory C] := Σ F G : C ⥤ C, F ⊣ G
open Classical in
noncomputable abbrev JFIhAdjQLeftOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFIhAdjQDiagramOf C) : Prop := ∀ X : C, S.1.map (S.2.2.unit.app X) ≫ S.2.2.counit.app (S.1.obj X) = 𝟙 _
open Classical in
noncomputable abbrev JFIhAdjQRightOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFIhAdjQDiagramOf C) : Prop := ∀ X : C, S.2.2.unit.app (S.2.1.obj X) ≫ S.2.1.map (S.2.2.counit.app X) = 𝟙 _
open Classical in
noncomputable abbrev JFIhAdjQAdjunctionOf {C : Type} [Leanify.Types.SmallCategory C] [MonoidalCategory C] [MonoidalClosed C] (X : C) : JFIhAdjQDiagramOf C := ⟨_,_,CategoryTheory.ihom.adjunction X⟩
end InternalHomAdjunctions
section CategoryProductReindexing
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPrReIdxQData where
  I : Type
  J : Type
  D : I → JFCatSmallOf
  e : J ≃ I
abbrev JFPrReIdxQDiagramOf := JFPrReIdxQData
open Classical in
noncomputable abbrev JFPrReIdxQObjectOf (S : JFPrReIdxQDiagramOf) : Prop := ∀ (X : ∀ i, S.D i) (j : S.J), (CategoryTheory.Pi.equivalenceOfEquiv (fun i => (S.D i : Type)) S.e).inverse.obj X j = X (S.e j)
open Classical in
noncomputable abbrev JFPrReIdxQArrowOf (S : JFPrReIdxQDiagramOf) : Prop := ∀ (X Y : ∀ i, S.D i) (f : X ⟶ Y) (j : S.J), (CategoryTheory.Pi.equivalenceOfEquiv (fun i => (S.D i : Type)) S.e).inverse.map f j = f (S.e j)
end CategoryProductReindexing
section CofilteredSliceCones
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCfSlCnQData (C : Type) [Leanify.Types.SmallCategory C] where
  J : JFCatSmallOf
  [cof : IsCofiltered J]
  F : J ⥤ C
  i : J
  T : Cone F
abbrev JFCfSlCnQDiagramOf (C : Type) [Leanify.Types.SmallCategory C] := JFCfSlCnQData C
open Classical in
noncomputable abbrev JFCfSlCnQOriginalOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCfSlCnQDiagramOf C) : Prop := Nonempty (IsLimit S.T)
open Classical in
noncomputable abbrev JFCfSlCnQSliceOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCfSlCnQDiagramOf C) : Prop := Nonempty (IsLimit ((Over.conePost S.F S.i).obj S.T))
end CofilteredSliceCones
section TransfiniteLimitClosures
open CategoryTheory CategoryTheory.Limits Opposite
structure JFTrLmClQData (C : Type) [Leanify.Types.SmallCategory C] where
  I : Type
  D : I → JFCatSmallOf
  P : ObjectProperty C
  B : Type
  [lin : LinearOrder B]
  [bot : OrderBot B]
  [succ : SuccOrder B]
  [wf : WellFoundedLT B]
  b : B
abbrev JFTrLmClQDiagramOf (C : Type) [Leanify.Types.SmallCategory C] := JFTrLmClQData C
open Classical in
noncomputable abbrev JFTrLmClQStageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFTrLmClQDiagramOf C) : Set C := let _ := S.lin; let _ := S.bot; let _ := S.succ; let _ := S.wf; fun X => S.P.strictLimitsClosureIter (fun i => (S.D i : Type)) S.b X
open Classical in
noncomputable abbrev JFTrLmClQContainsOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFTrLmClQDiagramOf C) : Prop := let _ := S.lin; let _ := S.bot; let _ := S.succ; let _ := S.wf; S.P ≤ S.P.strictLimitsClosureIter (fun i => (S.D i : Type)) S.b
open Classical in
noncomputable abbrev JFTrLmClQContainedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFTrLmClQDiagramOf C) : Prop := let _ := S.lin; let _ := S.bot; let _ := S.succ; let _ := S.wf; S.P.strictLimitsClosureIter (fun i => (S.D i : Type)) S.b ≤ S.P.limitsClosure (fun i => (S.D i : Type))
end TransfiniteLimitClosures
section LocalizedMorphismSums
open CategoryTheory CategoryTheory.Limits Opposite
structure JFLocAddQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [cat : Leanify.Types.SmallCategory D]
  [pre : Preadditive D]
  W : MorphismProperty D
  L : D ⥤ C
  [loc : L.IsLocalization W]
  [frac : W.HasLeftCalculusOfFractions]
  M : C
  N : C
  f : M ⟶ N
  g : M ⟶ N
  X : D
  Y : D
  u : L.obj X ≅ M
  v : L.obj Y ≅ N
abbrev JFLocAddQDiagramOf (C : Type) [Leanify.Types.SmallCategory C] := JFLocAddQData C
open Classical in
noncomputable abbrev JFLocAddQSumOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLocAddQDiagramOf C) : S.M ⟶ S.N := let _ := S.cat; let _ := S.pre; let _ := S.loc; let _ := S.frac; Localization.Preadditive.add S.W S.u S.v S.f S.g
open Classical in
noncomputable abbrev JFLocAddQIndependentOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLocAddQDiagramOf C) : Prop := let _ := S.cat; let _ := S.pre; let _ := S.loc; let _ := S.frac; ∀ (X Y : S.D) (u : S.L.obj X ≅ S.M) (v : S.L.obj Y ≅ S.N), JFLocAddQSumOf S = Localization.Preadditive.add S.W u v S.f S.g
end LocalizedMorphismSums

section
variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
structure JBInvertibleExpansionOf where
  p : JBEndoSeriesOf E
  i : E ≃L[ℝ] E
  h : p 1 = (continuousMultilinearCurryFin1 ℝ E E).symm i
  x : E
abbrev JBNonzeroExpansionOf := {p : JBEndoSeriesOf E // p ≠ 0}
variable {E}
noncomputable abbrev JBFormalLeftOf (z : JBInvertibleExpansionOf E) : JBEndoSeriesOf E :=
  z.p.leftInv z.i z.x
noncomputable abbrev JBFormalRightOf (z : JBInvertibleExpansionOf E) : JBEndoSeriesOf E :=
  z.p.rightInv z.i z.x
abbrev JBExpansionLeftLawOf (z : JBInvertibleExpansionOf E) : Prop :=
  (z.p.leftInv z.i z.x).comp z.p = FormalMultilinearSeries.id ℝ E z.x
abbrev JBExpansionRightLawOf (z : JBInvertibleExpansionOf E) : Prop :=
  z.p.comp (z.p.rightInv z.i z.x) = FormalMultilinearSeries.id ℝ E (z.p 0 0)
abbrev JBExpansionLeadingOf (z : JBNonzeroExpansionOf E) : Prop :=
  z.val z.val.order ≠ 0
abbrev JBExpansionPrecedingOf (z : JBNonzeroExpansionOf E) : Prop :=
  ∀ n : ℕ, n < z.val.order → z.val n = 0
end
section
structure JBSubspacePolarOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ
  W : Submodule ℝ E
structure JBDualPolarTestOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  W : Submodule ℝ E
  f : StrongDual ℝ E
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
abbrev JBRightPolarOf (z : JBSubspacePolarOf E) : Set E := z.B.polar z.W
abbrev JBPolarSpaceSetOf (z : JBSubspacePolarOf E) : Set E := z.B.polarSubmodule z.W
abbrev JBPairingAnnihilatorOf (z : JBSubspacePolarOf E) : Set E :=
  {y | ∀ x ∈ z.W, z.B x y = 0}
abbrev JBStrongPolarMemberOf (z : JBDualPolarTestOf E) : Prop :=
  z.f ∈ StrongDual.polarSubmodule ℝ z.W
abbrev JBStrongPolarVanishesOf (z : JBDualPolarTestOf E) : Prop :=
  ∀ x ∈ z.W, z.f x = 0
end
section
variable {R : Type} [Ring R]
structure JBShearTestOf (R : Type) [Ring R] where
  M : Type
  [add : AddCommGroup M]
  [modu : Module R M]
  f : Module.Dual R M
  v : M
  h : f v = 0
  x : M
attribute [local instance] JBShearTestOf.add JBShearTestOf.modu
noncomputable abbrev JBShearTestValueOf (z : JBShearTestOf R) : R :=
  z.f (LinearEquiv.transvection z.h z.x)
noncomputable abbrev JBShearTestPredictionOf (z : JBShearTestOf R) : R :=
  z.f z.x
abbrev JBShearTestFormulaOf (z : JBShearTestOf R) : Prop :=
  LinearEquiv.transvection z.h z.x = z.x + z.f z.x • z.v
structure JBDilaTestOf (R : Type) [Ring R] where
  M : Type
  [add : AddCommGroup M]
  [modu : Module R M]
  f : Module.Dual R M
  v : M
  h : IsUnit (1 + f v)
  x : M
attribute [local instance] JBDilaTestOf.add JBDilaTestOf.modu
noncomputable abbrev JBDilaTestValueOf (z : JBDilaTestOf R) : R :=
  z.f (LinearEquiv.dilatransvection z.h z.x)
noncomputable abbrev JBDilaTestPredictionOf (z : JBDilaTestOf R) : R :=
  z.f z.x * (1 + z.f z.v)
abbrev JBDilaTestFormulaOf (z : JBDilaTestOf R) : Prop :=
  LinearEquiv.dilatransvection z.h z.x = z.x + z.f z.x • z.v
end
section
structure JBSymplecticElementOf (R : Type) [CommRing R] where
  n : ℕ
  A : Matrix.symplecticGroup (Fin n) R
variable {R : Type} [CommRing R]
noncomputable abbrev JBSymplecticStandardOf (z : JBSymplecticElementOf R) : JBSymplecticElementOf R :=
  ⟨z.n, SymplecticGroup.symJ (Fin z.n) R⟩
noncomputable abbrev JBSymplecticDetOf (z : JBSymplecticElementOf R) : R :=
  z.A.val.det
abbrev JBSymplecticSpecialOf (z : JBSymplecticElementOf R) : Prop :=
  z.A.val.det = 1
abbrev JBSymplecticNegSquareOf (z : JBSymplecticElementOf R) : Prop :=
  z.A.val * z.A.val = -1
end
section
structure JBAffineListOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  l : List E
  f : E ≃ᵃ[ℝ] E
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBAffineImageListOf (z : JBAffineListOf E) : JBAffineListOf E :=
  {z with l := z.l.map z.f}
abbrev JBWeakListOrderOf (z : JBAffineListOf E) : Prop :=
  z.l.Wbtw ℝ
abbrev JBStrictListOrderOf (z : JBAffineListOf E) : Prop :=
  z.l.Sbtw ℝ
end
section
abbrev JBRealFunctionAlgebraOf (X : Type) [TopologicalSpace X] := Subalgebra ℝ C(X, ℝ)
abbrev JBSeparatingFunctionAlgebraOf (X : Type) [TopologicalSpace X] :=
  {A : JBRealFunctionAlgebraOf X // Subalgebra.SeparatesPoints A}
variable {X : Type} [TopologicalSpace X]
abbrev JBUnderlyingRealAlgebraOf (A : JBSeparatingFunctionAlgebraOf X) :
    JBRealFunctionAlgebraOf X := A.val
abbrev JBStronglySeparatingOf (A : JBRealFunctionAlgebraOf X) : Prop :=
  Set.SeparatesPointsStrongly (A : Set C(X, ℝ))
abbrev JBUniformlyDenseAlgebraOf [CompactSpace X] (A : JBRealFunctionAlgebraOf X) : Prop :=
  A.topologicalClosure = ⊤
end
section
abbrev JBRingUnitPointOf (R : Type) [NormedRing R] := Rˣ × R
variable {R : Type} [NormedRing R]
noncomputable abbrev JBRingAutValueOf (z : JBRingUnitPointOf R) : R :=
  ContinuousLinearEquiv.unitsEquivAut R z.1 z.2
noncomputable abbrev JBRingLinearAutValueOf (z : JBRingUnitPointOf R) : R :=
  ContinuousLinearEquiv.toLinearEquivMonoidHom (ContinuousLinearEquiv.unitsEquivAut R z.1) z.2
abbrev JBRingRightValueOf (z : JBRingUnitPointOf R) : R := z.2 * z.1.val
structure JBMultiTransportOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  n : ℕ
  f : ContinuousMultilinearMap ℝ (fun _ : Fin n => E) E
  a : Fin n → E ≃L[ℝ] E
  b : E ≃L[ℝ] E
  x : Fin n → E
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
abbrev JBMultiLeftTransportOf (z : JBMultiTransportOf E) : Prop :=
  ContinuousLinearEquiv.continuousMultilinearMapCongrLeft E
    (E := fun _ : Fin z.n => E) (E₁ := fun _ : Fin z.n => E) z.a z.f z.x =
    z.f (fun i => z.a i (z.x i))
abbrev JBMultiRightTransportOf (z : JBMultiTransportOf E) : Prop :=
  z.b.continuousMultilinearMapCongrRight (fun _ : Fin z.n => E) z.f z.x = z.b (z.f z.x)
end
section
open TensorProduct
open scoped RealInnerProductSpace
structure JBMetricTensorTestOf (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  fd : FiniteDimensional ℝ E
  n : ℕ
  b : OrthonormalBasis (Fin n) ℝ E
  x : E
  y : E
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
noncomputable abbrev JBMetricTensorValueOf (z : JBMetricTensorTestOf E) : ℝ :=
  InnerProductSpace.canonicalContravariantTensor E (z.x ⊗ₜ[ℝ] z.y)
noncomputable abbrev JBMetricTensorInnerOf (z : JBMetricTensorTestOf E) : ℝ :=
  ⟪z.x, z.y⟫
abbrev JBMetricTensorSumOf (z : JBMetricTensorTestOf E) : Prop :=
  let _ := z.fd
  InnerProductSpace.canonicalCovariantTensor E = ∑ i, z.b i ⊗ₜ[ℝ] z.b i
end
section
open scoped LinearAlgebra.Projectivization Classical
abbrev JBCoordinatePlanePointOf (F : Type) [Field F] := ℙ F (Fin 3 → F)
structure JBProjectivePairOf (F : Type) [Field F] where
  p : JBCoordinatePlanePointOf F
  q : JBCoordinatePlanePointOf F
  h : p ≠ q
variable {F : Type} [Field F]
noncomputable abbrev JBProjectiveCrossOf (z : JBProjectivePairOf F) : JBCoordinatePlanePointOf F :=
  Projectivization.cross z.p z.q
abbrev JBProjectiveSwapOf (z : JBProjectivePairOf F) : JBProjectivePairOf F :=
  ⟨z.q, z.p, z.h.symm⟩
abbrev JBProjectiveFirstOf (z : JBProjectivePairOf F) (x : JBCoordinatePlanePointOf F) : Prop :=
  Projectivization.orthogonal x z.p
abbrev JBProjectiveLastOf (z : JBProjectivePairOf F) (x : JBCoordinatePlanePointOf F) : Prop :=
  Projectivization.orthogonal x z.q
end
section
structure JBSpanSampleOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  I : Type
  v : I → E
  h : LinearIndependent ℝ v
  x : Submodule.span ℝ (Set.range v)
structure JBBasisAssignmentOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  n : ℕ
  b : Module.Basis (Fin n) ℝ E
  v : Fin n → E
  x : E
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBSpanReconstructionOf (z : JBSpanSampleOf E) : E :=
  Finsupp.linearCombination ℝ z.v (z.h.repr z.x)
abbrev JBSpanMarkedVectorOf (z : JBSpanSampleOf E) : E := z.x.val
abbrev JBSpanCoordinateInverseOf (z : JBSpanSampleOf E) : Prop :=
  z.h.linearCombinationEquiv.symm z.x = z.h.repr z.x
noncomputable abbrev JBBasisLinearValueOf (z : JBBasisAssignmentOf E) : E :=
  z.b.constr ℝ z.v z.x
noncomputable abbrev JBBasisContinuousValueOf (z : JBBasisAssignmentOf E) : E :=
  z.b.constrL z.v z.x
abbrev JBBasisLinearMatchOf (z : JBBasisAssignmentOf E) : Prop :=
  ∀ i, z.b.constr ℝ z.v (z.b i) = z.v i
end
section
structure JBTaylorCompositionOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  p : FormalMultilinearSeries ℝ E E
  q : FormalMultilinearSeries ℝ E E
  n : ℕ
  x : Fin n → E
structure JBZeroSeriesTermOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  p : FormalMultilinearSeries ℝ E E
  n : ℕ
  k : ℕ
  h : p (n+k) = 0
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBTaylorCompositeValueOf (z : JBTaylorCompositionOf E) : E :=
  z.q.taylorComp z.p z.n z.x
noncomputable abbrev JBTaylorPartitionValueOf (z : JBTaylorCompositionOf E) : E :=
  (∑ c : OrderedFinpartition z.n, z.q.compAlongOrderedFinpartition z.p c) z.x
abbrev JBDerivativeCoefficientZeroOf (z : JBZeroSeriesTermOf E) : Prop :=
  z.p.iteratedFDerivSeries z.k z.n = 0
end
section
structure JBSmoothSeminormOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  K : TopologicalSpace.Compacts E
  f : ContDiffMapSupportedIn E ℝ ⊤ K
  n : ℕ
  x : E
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBSmoothDerivativeSizeOf (z : JBSmoothSeminormOf E) : ℝ :=
  ‖iteratedFDeriv ℝ z.n z.f z.x‖
noncomputable abbrev JBSmoothDerivativeBoundOf (z : JBSmoothSeminormOf E) : ℝ :=
  ContDiffMapSupportedIn.seminorm ℝ E ℝ ⊤ z.K z.n z.f
noncomputable abbrev JBSmoothCumulativeBoundOf (z : JBSmoothSeminormOf E) : ℝ :=
  ContDiffMapSupportedIn.supSeminorm ℝ E ℝ ⊤ z.K z.n z.f
abbrev JBSmoothSeminormHierarchyOf (z : JBSmoothSeminormOf E) : Prop :=
  ContDiffMapSupportedIn.seminorm ℝ E ℝ ⊤ z.K z.n ≤
    ContDiffMapSupportedIn.supSeminorm ℝ E ℝ ⊤ z.K z.n
end
section
structure JBExteriorSampleOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  n : ℕ
  ω : E → ContinuousAlternatingMap ℝ E ℝ (Fin n)
  s : Set E
  x : E
  hx : x ∈ s
  h : DifferentiableAt ℝ ω x
  u : UniqueDiffWithinAt ℝ s x
  v : Fin (n+1) → E
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBExteriorValueOf (z : JBExteriorSampleOf E) : ℝ :=
  extDeriv z.ω z.x z.v
noncomputable abbrev JBExteriorRestrictedValueOf (z : JBExteriorSampleOf E) : ℝ :=
  extDerivWithin z.ω z.s z.x z.v
abbrev JBExteriorAlternatingOf (z : JBExteriorSampleOf E) : Prop :=
  extDeriv z.ω z.x z.v =
    ∑ i : Fin (z.n+1), (-1 : ℤ) ^ i.val • fderiv ℝ (z.ω · (i.removeNth z.v)) z.x (z.v i)
end
section
open MeasureTheory MeasurableSpace ProbabilityTheory
structure JBKernelDensityTestOf where
  A : MeasCat.{0}
  G : MeasCat.{0}
  B : MeasCat.{0}
  [cg : CountablyGenerated G]
  κ : Kernel A (G × B)
  ν : Kernel A G
  finite : IsFiniteKernel ν
  dom : Kernel.fst κ ≤ ν
  a : A
  pos : ∀ (n : ℕ) (x : G), 0 < ν a (countablePartitionSet n x)
  s : Set B
  hs : MeasurableSet s
  t : Set G
  ht : MeasurableSet t
attribute [local instance] JBKernelDensityTestOf.cg
noncomputable abbrev JBKernelDensityIntegralOf (z : JBKernelDensityTestOf) : ℝ :=
  ∫ x in z.t, Kernel.density z.κ z.ν z.a x z.s ∂(z.ν z.a)
noncomputable abbrev JBKernelRectMassOf (z : JBKernelDensityTestOf) : ℝ :=
  (z.κ z.a).real (z.t ×ˢ z.s)
abbrev JBKernelDensityAdaptedOf (z : JBKernelDensityTestOf) : Prop :=
  StronglyAdapted (countableFiltration z.G) (fun n x => Kernel.densityProcess z.κ z.ν n z.a x z.s)
abbrev JBKernelDensityBoundedOf (z : JBKernelDensityTestOf) : Prop :=
  ∀ (n : ℕ) (x : z.G), Kernel.densityProcess z.κ z.ν n z.a x z.s ≤ 1
end
section
open MeasureTheory MeasurableSpace ProbabilityTheory
structure JBCountableDisintegrationOf where
  A : MeasCat.{0}
  B : MeasCat.{0}
  Ω : MeasCat.{0}
  cnt : Countable A
  κ : Kernel A (B × Ω)
  sf : IsSFiniteKernel κ
  η : A → Kernel B Ω
  mh : ∀ a, IsMarkovKernel (η a)
  hh : ∀ a, (κ a).IsCondKernel (η a)
  atom : ∀ x y, x ∈ measurableAtom y → η x = η y
abbrev JBAssembledKernelOf (z : JBCountableDisintegrationOf) : Prop :=
  let _ := z.cnt
  Kernel.IsCondKernel z.κ (Kernel.condKernelCountable z.η z.atom)
structure JBConditionalPairOf where
  A : MeasCat.{0}
  B : MeasCat.{0}
  Ω : MeasCat.{0}
  sb : StandardBorelSpace B
  ne : Nonempty B
  P : Measure Ω
  pr : IsProbabilityMeasure P
  X : Ω → A
  Y : Ω → B
  hx : Measurable X
  hy : Measurable Y
structure JBConditionalProposalOf where
  z : JBConditionalPairOf
  κ : Kernel z.A z.B
noncomputable abbrev JBRegularProposalOf (z : JBConditionalPairOf) : JBConditionalProposalOf :=
  letI := z.sb
  letI := z.ne
  letI := z.pr
  ⟨z, condDistrib z.Y z.X z.P⟩
abbrev JBConditionalLawOf (p : JBConditionalProposalOf) : Prop :=
  HasCondDistrib p.z.Y p.z.X p.κ p.z.P
abbrev JBConditionalMarkovOf (p : JBConditionalProposalOf) : Prop :=
  IsMarkovKernel p.κ
end
section
open CategoryTheory CategoryTheory.Limits
structure JBMarkedSimpIsoOf where
  X : SSet.{0}
  Y : SSet.{0}
  e : X ≅ Y
  x : X.N
noncomputable abbrev JBSimpImageDimOf (z : JBMarkedSimpIsoOf) : ℝ :=
  (SSet.S.equivOfIso z.e z.x.toS).dim
noncomputable abbrev JBSimpMarkDimOf (z : JBMarkedSimpIsoOf) : ℝ :=
  z.x.dim
abbrev JBSimpTransportOf (z : JBMarkedSimpIsoOf) : Prop :=
  (SSet.N.orderIsoOfIso z.e z.x).toS = SSet.S.equivOfIso z.e z.x.toS
abbrev JBSimpGeneratorOf (z : JBMarkedSimpIsoOf) : Prop :=
  z.X.orderEmbeddingN z.x = z.x.subcomplex
abbrev JBNonsingularSetOf := {X : SSet.{0} // X.Nonsingular}
abbrev JBGeneratedColimitOf (X : SSet.{0}) : Prop :=
  Nonempty (IsColimit X.coconeN)
abbrev JBStandardColimitOf (z : JBNonsingularSetOf) : Prop :=
  let _ := z.property
  Nonempty (IsColimit z.val.coconeN')
abbrev JBStandardDescOf (z : JBNonsingularSetOf) : Prop :=
  let _ := z.property
  z.val.isColimitCoconeN'.desc z.val.coconeN' = 𝟙 z.val.coconeN'.pt
end
section
open CategoryTheory
open scoped Simplicial
structure JBCoherentImageOf where
  X : SSet.{0}
  f : SSet.coherentIso.{0} ⟶ X
abbrev JBCoherentInverseOf (z : JBCoherentImageOf) : Prop :=
  (SSet.coherentIso.invStructHom.map z.f).inv = SSet.coherentIso.inv.map z.f
abbrev JBCoherentForwardOf (z : JBCoherentImageOf) : Prop :=
  Nonempty (SSet.Edge.InvStruct (SSet.coherentIso.hom.map z.f))
abbrev JBCoherentHomotopyOf (z : JBCoherentImageOf) : Prop :=
  SSet.hoFunctor.map z.f = (SSet.mapHomotopyCategory z.f).toCatHom
structure JBContainedEdgeOf where
  X : SSet.{0}
  A : X.Subcomplex
  x : X _⦋0⦌
  y : X _⦋0⦌
  e : SSet.Edge x y
  h : e.edge ∈ A.obj _
abbrev JBEdgeUntouchedOf (z : JBContainedEdgeOf) : Prop :=
  (z.e.toSubcomplex z.A z.h).edge.val = z.e.edge
structure JBVertexLabelOf where
  X : SSet.{0}
  f : X _⦋0⦌ → ℝ
  flat : ∀ ⦃x y : X _⦋0⦌⦄ (_ : X.Edge x y), f x = f y
  x : X _⦋0⦌
abbrev JBDescendedLabelOf (z : JBVertexLabelOf) : ℝ :=
  SSet.π₀.lift z.f z.flat (.mk z.x)
abbrev JBMarkedLabelOf (z : JBVertexLabelOf) : ℝ := z.f z.x
end
section PresheafCharacteristicMaps
open CategoryTheory CategoryTheory.Limits Opposite
abbrev JFPrCharQDiagramOf (C : Type) [Leanify.Types.SmallCategory C] := Σ F G : Cᵒᵖ ⥤ Type, F ⟶ G
open Classical in
noncomputable abbrev JFPrCharQMonicOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPrCharQDiagramOf C) : Prop := Mono S.2.2
open Classical in
noncomputable abbrev JFPrCharQTruthOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPrCharQDiagramOf C) : Prop := S.2.2 ≫ (Presheaf.χ S.2.2) = ((Functor.isTerminalConst _ Limits.Types.isTerminalPUnit).from S.1) ≫ Presheaf.truth C
open Classical in
noncomputable abbrev JFPrCharQPullbackOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPrCharQDiagramOf C) : Prop := IsPullback S.2.2 ((Functor.isTerminalConst _ Limits.Types.isTerminalPUnit).from S.1) (Presheaf.χ S.2.2) (Presheaf.truth C)
end PresheafCharacteristicMaps
section SheafificationComparisonComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFShfCmpQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : JFCatSmallOf
  A : JFCatSmallOf
  J : GrothendieckTopology D
  F : A ⥤ C
  P : Dᵒᵖ ⥤ A
  X : D
  [a : HasWeakSheafify J A]
  [b : HasWeakSheafify J C]
  [d : J.HasSheafCompose F]
  [e : J.PreservesSheafification F]
abbrev JFShfCmpQDiagramOf (C : Type) [Leanify.Types.SmallCategory C] := JFShfCmpQData C
open Classical in
noncomputable abbrev JFShfCmpQComparisonOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFShfCmpQDiagramOf C) : S.F.obj (S.P.obj (op S.X)) ⟶ (let _ := S.a; S.F.obj ((sheafify S.J S.P).obj (op S.X))) := let _ := S.a; let _ := S.b; let _ := S.d; let _ := S.e; (toSheafify S.J (S.P ⋙ S.F) ≫ (sheafifyComposeIso S.J S.F S.P).hom).app (op S.X)
open Classical in
noncomputable abbrev JFShfCmpQWhiskeredOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFShfCmpQDiagramOf C) : S.F.obj (S.P.obj (op S.X)) ⟶ (let _ := S.a; S.F.obj ((sheafify S.J S.P).obj (op S.X))) := let _ := S.a; S.F.map ((toSheafify S.J S.P).app (op S.X))
end SheafificationComparisonComponents
section YonedaKanComparisons
open CategoryTheory CategoryTheory.Limits Opposite
open Classical in
noncomputable abbrev JFYnKanQIsoOf {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] (F : C ⥤ D) : Prop := ∀ X : C, IsIso ((Presheaf.compULiftYonedaIsoULiftYonedaCompLan.{0} F).hom.app X)
open Classical in
noncomputable abbrev JFYnKanQIdentityOf {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] (F : C ⥤ D) : Prop := ∀ X : C, ((Presheaf.compULiftYonedaIsoULiftYonedaCompLan.{0} F).inv.app X).app (op (F.obj X)) ((F.op.lanUnit.app (uliftYoneda.{0}.obj X)).app (op X) (ULift.up (𝟙 X))) = ULift.up (𝟙 (F.obj X))
end YonedaKanComparisons
section SmallMonoidYoneda
open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.MonObj
structure JFSmMonYQData (C : Type) [Leanify.Types.SmallCategory C] [CartesianMonoidalCategory C] where
  M : CategoryTheory.Mon C
  X : C
  Y : C
  u : Y ⟶ X
  f : X ⟶ M.X
abbrev JFSmMonYQDiagramOf (C : Type) [Leanify.Types.SmallCategory C] [CartesianMonoidalCategory C] := JFSmMonYQData C
open Classical in
noncomputable abbrev JFSmMonYQRestrictionOf {C : Type} [Leanify.Types.SmallCategory C] [CartesianMonoidalCategory C] (S : JFSmMonYQDiagramOf C) : S.Y ⟶ S.M.X := (shrinkYonedaMonObjObjEquiv.{0} (M := S.M) (Y := op S.Y)) ((shrinkYonedaMon.{0}.obj S.M).map S.u.op ((shrinkYonedaMonObjObjEquiv.{0} (M := S.M) (Y := op S.X)).symm S.f))
open Classical in
noncomputable abbrev JFSmMonYQCompositeOf {C : Type} [Leanify.Types.SmallCategory C] [CartesianMonoidalCategory C] (S : JFSmMonYQDiagramOf C) : S.Y ⟶ S.M.X := S.u ≫ S.f
end SmallMonoidYoneda
section OppositeBicategoryCells
open CategoryTheory CategoryTheory.Limits Opposite
abbrev JFOpBiClQReverseOf (C : Type) [Leanify.Types.SmallBicategory C] := Σ (X Y : Cᵒᵖ) (f g : X ⟶ Y), f ⟶ g
open Classical in
noncomputable abbrev JFOpBiClQOppositeOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFBiZCellOf C) : JFOpBiClQReverseOf C := ⟨_,_,_,_,(Bicategory.Opposite.opFunctor S.1 S.2.1).map S.2.2.2.2⟩
open Classical in
noncomputable abbrev JFOpBiClQOriginalOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFOpBiClQReverseOf C) : JFBiZCellOf C := ⟨_,_,_,_,(Bicategory.Opposite.unopFunctor S.1 S.2.1).map S.2.2.2.2⟩
end OppositeBicategoryCells
section OppositeDistinguishedTriangles
open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.Pretriangulated CategoryTheory.Pretriangulated.Opposite
abbrev JFOpDTrQDiagramOf (C : Type) [Leanify.Types.SmallCategory C] [Preadditive C] [HasZeroObject C] [Leanify.Types.PretriangulatedCat C] := Triangle Cᵒᵖ
open Classical in
noncomputable abbrev JFOpDTrQDistinguishedOf {C : Type} [Leanify.Types.SmallCategory C] [Preadditive C] [HasZeroObject C] [Leanify.Types.PretriangulatedCat C] (S : JFOpDTrQDiagramOf C) : Prop := S ∈ Pretriangulated.Opposite.distinguishedTriangles C
open Classical in
noncomputable abbrev JFOpDTrQRotateOf {C : Type} [Leanify.Types.SmallCategory C] [Preadditive C] [HasZeroObject C] [Leanify.Types.PretriangulatedCat C] (S : JFOpDTrQDiagramOf C) : JFOpDTrQDiagramOf C := S.rotate
end OppositeDistinguishedTriangles
section DiscreteProductEquivalences
open CategoryTheory CategoryTheory.Limits Opposite
abbrev JFDiPEqQProductOf := Σ J K : Type, Discrete (J × K)
abbrev JFDiPEqQSeparatedOf := Σ J K : Type, Discrete J × Discrete K
open Classical in
noncomputable abbrev JFDiPEqQSeparateOf (S : JFDiPEqQProductOf) : JFDiPEqQSeparatedOf := ⟨_,_,Discrete.productEquiv.functor.obj S.2.2⟩
open Classical in
noncomputable abbrev JFDiPEqQCombineOf (S : JFDiPEqQSeparatedOf) : JFDiPEqQProductOf := ⟨_,_,Discrete.productEquiv.inverse.obj S.2.2⟩
end DiscreteProductEquivalences
section SliceDiagramLegs
open CategoryTheory CategoryTheory.Limits Opposite
abbrev JFSlDLQMarkedCoconeOf (C : Type) [Leanify.Types.SmallCategory C] := Σ (J : JFCatSmallOf) (F : J ⥤ C), Cocone F × J
open Classical in
noncomputable abbrev JFSlDLQCoconeOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSlDLQMarkedCoconeOf C) : (S.2.1.obj S.2.2.2) ⟶ S.2.2.1.pt := S.2.2.1.ι.app S.2.2.2
open Classical in
noncomputable abbrev JFSlDLQOverOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSlDLQMarkedCoconeOf C) : (S.2.1.obj S.2.2.2) ⟶ S.2.2.1.pt := ((S.2.1.toOver S.2.2.1.pt S.2.2.1.ι.app (fun g => S.2.2.1.w g)).obj S.2.2.2).hom
abbrev JFSlDLQMarkedConeOf (C : Type) [Leanify.Types.SmallCategory C] := Σ (J : JFCatSmallOf) (F : J ⥤ C), Cone F × J
open Classical in
noncomputable abbrev JFSlDLQConeOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSlDLQMarkedConeOf C) : S.2.2.1.pt ⟶ (S.2.1.obj S.2.2.2) := S.2.2.1.π.app S.2.2.2
open Classical in
noncomputable abbrev JFSlDLQUnderOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSlDLQMarkedConeOf C) : S.2.2.1.pt ⟶ (S.2.1.obj S.2.2.2) := ((S.2.1.toUnder S.2.2.1.pt S.2.2.1.π.app (fun g => S.2.2.1.w g)).obj S.2.2.2).hom
end SliceDiagramLegs
section BundledArrowEncodings
open CategoryTheory CategoryTheory.Limits Opposite
abbrev JFArSgZQObjectOf (C : Type) [Leanify.Types.SmallCategory C] := Arrow C
abbrev JFArSgZQTripleOf (C : Type) [Leanify.Types.SmallCategory C] := Σ X Y : C, X ⟶ Y
open Classical in
noncomputable abbrev JFArSgZQEncodeOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFArSgZQObjectOf C) : JFArSgZQTripleOf C := Arrow.equivSigma C S
open Classical in
noncomputable abbrev JFArSgZQDecodeOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFArSgZQTripleOf C) : JFArSgZQObjectOf C := (Arrow.equivSigma C).symm S
end BundledArrowEncodings
section DerivedFactorizations
open CategoryTheory CategoryTheory.Limits Opposite
structure JFDrFCQLeftData (C : Type) [Leanify.Types.SmallCategory C] where
  D : JFCatSmallOf
  H : JFCatSmallOf
  L : C ⥤ D
  W : MorphismProperty C
  loc : L.IsLocalization W
  F : C ⥤ H
  R : D ⥤ H
  α : L ⋙ R ⟶ F
  der : letI := loc; R.IsLeftDerivedFunctor α W
  G : D ⥤ H
  β : L ⋙ G ⟶ F
abbrev JFDrFCQLeftOf (C : Type) [Leanify.Types.SmallCategory C] := JFDrFCQLeftData C
open Classical in
noncomputable abbrev JFDrFCQLiftOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFDrFCQLeftOf C) : Prop := letI := S.loc; letI := S.der; Functor.whiskerLeft S.L (S.R.leftDerivedLift S.α S.W S.G S.β) ≫ S.α = S.β
structure JFDrFCQRightData (C : Type) [Leanify.Types.SmallCategory C] where
  D : JFCatSmallOf
  H : JFCatSmallOf
  L : C ⥤ D
  W : MorphismProperty C
  loc : L.IsLocalization W
  F : C ⥤ H
  R : D ⥤ H
  α : F ⟶ L ⋙ R
  der : letI := loc; R.IsRightDerivedFunctor α W
  G : D ⥤ H
  β : F ⟶ L ⋙ G
abbrev JFDrFCQRightOf (C : Type) [Leanify.Types.SmallCategory C] := JFDrFCQRightData C
open Classical in
noncomputable abbrev JFDrFCQDescOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFDrFCQRightOf C) : Prop := letI := S.loc; letI := S.der; S.α ≫ Functor.whiskerLeft S.L (S.R.rightDerivedDesc S.α S.W S.G S.β) = S.β
end DerivedFactorizations
section ReplacedEquivalenceFunctors
open CategoryTheory CategoryTheory.Limits Opposite
abbrev JFEqRfZQForwardChangeOf (C : Type) [Leanify.Types.SmallCategory C] := Σ (D : JFCatSmallOf) (e : C ≌ D) (F : C ⥤ D), e.functor ≅ F
abbrev JFEqRfZQDiagramOf (C : Type) [Leanify.Types.SmallCategory C] := Σ D : JFCatSmallOf, C ⥤ D
open Classical in
noncomputable abbrev JFEqRfZQForwardOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFEqRfZQForwardChangeOf C) : JFEqRfZQDiagramOf C := ⟨S.1,S.2.2.1⟩
open Classical in
noncomputable abbrev JFEqRfZQReplacedForwardOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFEqRfZQForwardChangeOf C) : JFEqRfZQDiagramOf C := ⟨S.1,(S.2.1.changeFunctor S.2.2.2).functor⟩
abbrev JFEqRfZQInverseChangeOf (C : Type) [Leanify.Types.SmallCategory C] := Σ (D : JFCatSmallOf) (e : D ≌ C) (F : C ⥤ D), e.inverse ≅ F
open Classical in
noncomputable abbrev JFEqRfZQInverseOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFEqRfZQInverseChangeOf C) : JFEqRfZQDiagramOf C := ⟨S.1,S.2.2.1⟩
open Classical in
noncomputable abbrev JFEqRfZQReplacedInverseOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFEqRfZQInverseChangeOf C) : JFEqRfZQDiagramOf C := ⟨S.1,(S.2.1.changeInverse S.2.2.2).inverse⟩
end ReplacedEquivalenceFunctors
section WhiskeredAdjunctionUnits
open CategoryTheory CategoryTheory.Limits Opposite
structure JFWhUnAQUnitData (C : Type) [Leanify.Types.SmallCategory C] where
  D : JFCatSmallOf
  J : JFCatSmallOf
  F : C ⥤ D
  G : D ⥤ C
  adj : F ⊣ G
  K : J ⥤ C
  j : J
abbrev JFWhUnAQUnitMarkOf (C : Type) [Leanify.Types.SmallCategory C] := JFWhUnAQUnitData C
open Classical in
noncomputable abbrev JFWhUnAQUnitOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFWhUnAQUnitMarkOf C) : (S.K.obj S.j) ⟶ (S.G.obj (S.F.obj (S.K.obj S.j))) := S.adj.unit.app (S.K.obj S.j)
open Classical in
noncomputable abbrev JFWhUnAQPostUnitOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFWhUnAQUnitMarkOf C) : (S.K.obj S.j) ⟶ (S.G.obj (S.F.obj (S.K.obj S.j))) := ((S.adj.whiskerRight S.J).unit.app S.K).app S.j
structure JFWhUnAQCounitData (C : Type) [Leanify.Types.SmallCategory C] where
  D : JFCatSmallOf
  J : JFCatSmallOf
  F : D ⥤ C
  G : C ⥤ D
  adj : F ⊣ G
  K : J ⥤ C
  j : J
abbrev JFWhUnAQCounitMarkOf (C : Type) [Leanify.Types.SmallCategory C] := JFWhUnAQCounitData C
open Classical in
noncomputable abbrev JFWhUnAQCounitOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFWhUnAQCounitMarkOf C) : (S.F.obj (S.G.obj (S.K.obj S.j))) ⟶ (S.K.obj S.j) := S.adj.counit.app (S.K.obj S.j)
open Classical in
noncomputable abbrev JFWhUnAQPostCounitOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFWhUnAQCounitMarkOf C) : (S.F.obj (S.G.obj (S.K.obj S.j))) ⟶ (S.K.obj S.j) := ((S.adj.whiskerRight S.J).counit.app S.K).app S.j
end WhiskeredAdjunctionUnits
section BifunctorCoordinateComparisons
open CategoryTheory CategoryTheory.Limits Opposite
structure JFBfFpZQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : JFCatSmallOf
  E : JFCatSmallOf
  F : D ⥤ E ⥤ C
  X : D
  Y : E
abbrev JFBfFpZQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFBfFpZQData C
open Classical in
noncomputable abbrev JFBfFpZQFlipOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFBfFpZQInputOf C) : ((S.F.obj S.X).obj S.Y) ⟶ ((S.F.obj S.X).obj S.Y) := ((Functor.flipIsoCurrySwapUncurry S.F).hom.app S.Y).app S.X
open Classical in
noncomputable abbrev JFBfFpZQUncurryOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFBfFpZQInputOf C) : ((S.F.obj S.X).obj S.Y) ⟶ ((S.F.obj S.X).obj S.Y) := (Functor.uncurryObjFlip S.F).hom.app (S.Y,S.X)
open Classical in
noncomputable abbrev JFBfFpZQIdentityOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFBfFpZQInputOf C) : ((S.F.obj S.X).obj S.Y) ⟶ ((S.F.obj S.X).obj S.Y) := 𝟙 ((S.F.obj S.X).obj S.Y)
end BifunctorCoordinateComparisons
section TriangleFunctorComparisons
open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.Pretriangulated
structure JFTrFvZQComposed (C : Type) [Leanify.Types.SmallCategory C] where
  D : JFCatSmallOf
  E : JFCatSmallOf
  [sC : HasShift C ℤ]
  [sD : HasShift D ℤ]
  [sE : HasShift E ℤ]
  T : Triangle D
  F : D ⥤ E
  G : E ⥤ C
  [f : F.CommShift ℤ]
  [g : G.CommShift ℤ]
structure JFTrFvZQIsomorphic (C : Type) [Leanify.Types.SmallCategory C] where
  D : JFCatSmallOf
  [sC : HasShift C ℤ]
  [sD : HasShift D ℤ]
  T : Triangle D
  F : D ⥤ C
  G : D ⥤ C
  [f : F.CommShift ℤ]
  [g : G.CommShift ℤ]
  e : F ≅ G
  [he : NatTrans.CommShift e.hom ℤ]
abbrev JFTrFvZQCompOf (C : Type) [Leanify.Types.SmallCategory C] := JFTrFvZQComposed C
abbrev JFTrFvZQIsoOf (C : Type) [Leanify.Types.SmallCategory C] := JFTrFvZQIsomorphic C
open Classical in
noncomputable abbrev JFTrFvZQIdentityOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFOSHTriangleOf C) : letI := S.1; S.2.obj₂ ⟶ S.2.obj₂ := letI := S.1; ((Functor.mapTriangleIdIso C).hom.app S.2).hom₂
open Classical in
noncomputable abbrev JFTrFvZQMiddleOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFOSHTriangleOf C) : letI := S.1; S.2.obj₂ ⟶ S.2.obj₂ := letI := S.1; 𝟙 S.2.obj₂
open Classical in
noncomputable abbrev JFTrFvZQCompositionOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFTrFvZQCompOf C) : letI := S.sC; letI := S.sD; letI := S.sE; letI := S.f; letI := S.g; S.G.obj (S.F.obj S.T.obj₂) ⟶ S.G.obj (S.F.obj S.T.obj₂) := letI := S.sC; letI := S.sD; letI := S.sE; letI := S.f; letI := S.g; ((Functor.mapTriangleCompIso S.F S.G).hom.app S.T).hom₂
open Classical in
noncomputable abbrev JFTrFvZQCompositeOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFTrFvZQCompOf C) : letI := S.sC; letI := S.sD; letI := S.sE; letI := S.f; letI := S.g; S.G.obj (S.F.obj S.T.obj₂) ⟶ S.G.obj (S.F.obj S.T.obj₂) := letI := S.sC; letI := S.sD; letI := S.sE; letI := S.f; letI := S.g; 𝟙 (S.G.obj (S.F.obj S.T.obj₂))
open Classical in
noncomputable abbrev JFTrFvZQIsoMapOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFTrFvZQIsoOf C) : letI := S.sC; letI := S.sD; letI := S.f; letI := S.g; letI := S.he; S.F.obj S.T.obj₂ ⟶ S.G.obj S.T.obj₂ := letI := S.sC; letI := S.sD; letI := S.f; letI := S.g; letI := S.he; ((Functor.mapTriangleIso S.e).hom.app S.T).hom₂
open Classical in
noncomputable abbrev JFTrFvZQComponentOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFTrFvZQIsoOf C) : letI := S.sC; letI := S.sD; letI := S.f; letI := S.g; letI := S.he; S.F.obj S.T.obj₂ ⟶ S.G.obj S.T.obj₂ := letI := S.sC; letI := S.sD; letI := S.f; letI := S.g; letI := S.he; S.e.hom.app S.T.obj₂
end TriangleFunctorComparisons
section EndMapComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFEcMpQEndData (C : Type) [Leanify.Types.SmallCategory C] where
  J : JFCatSmallOf
  F : Jᵒᵖ ⥤ J ⥤ C
  G : Jᵒᵖ ⥤ J ⥤ C
  f : F ⟶ G
  j : J
  hF : HasEnd F
  hG : HasEnd G
abbrev JFEcMpQEndInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFEcMpQEndData C
open Classical in
noncomputable abbrev JFEcMpQEndMapOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFEcMpQEndInputOf C) : letI := S.hF; letI := S.hG; end_ S.F ⟶ (S.G.obj (op S.j)).obj S.j := letI := S.hF; letI := S.hG; end_.map S.f ≫ end_.π S.G S.j
open Classical in
noncomputable abbrev JFEcMpQEndLegOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFEcMpQEndInputOf C) : letI := S.hF; letI := S.hG; end_ S.F ⟶ (S.G.obj (op S.j)).obj S.j := letI := S.hF; letI := S.hG; end_.π S.F S.j ≫ (S.f.app (op S.j)).app S.j
structure JFEcMpQCoendData (C : Type) [Leanify.Types.SmallCategory C] where
  J : JFCatSmallOf
  F : Jᵒᵖ ⥤ J ⥤ C
  G : Jᵒᵖ ⥤ J ⥤ C
  f : F ⟶ G
  j : J
  hF : HasCoend F
  hG : HasCoend G
abbrev JFEcMpQCoendInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFEcMpQCoendData C
open Classical in
noncomputable abbrev JFEcMpQCoendMapOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFEcMpQCoendInputOf C) : letI := S.hF; letI := S.hG; (S.F.obj (op S.j)).obj S.j ⟶ coend S.G := letI := S.hF; letI := S.hG; coend.ι S.F S.j ≫ coend.map S.f
open Classical in
noncomputable abbrev JFEcMpQCoendLegOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFEcMpQCoendInputOf C) : letI := S.hF; letI := S.hG; (S.F.obj (op S.j)).obj S.j ⟶ coend S.G := letI := S.hF; letI := S.hG; (S.f.app (op S.j)).app S.j ≫ coend.ι S.G S.j
end EndMapComponents

section
open CategoryTheory
structure JBRealizedSimplexOf where
  n : SimplexCategory
  m : SimplexCategory
  f : n ⟶ m
  x : SSet.toTop.{0}.obj (SSet.stdSimplex.{0}.obj n)
  i : Fin (m.len + 1)
noncomputable abbrev JBRealizedWeightOf (z : JBRealizedSimplexOf) : ℝ :=
  (z.m.toTopHomeo (SSet.toTop.{0}.map (SSet.stdSimplex.map z.f) z.x)).weights z.i
noncomputable abbrev JBStandardWeightOf (z : JBRealizedSimplexOf) : ℝ :=
  let y : _root_.Convexity.StdSimplex ℝ (Fin (z.m.len + 1)) :=
    SimplexCategory.toTop₀.map z.f (z.n.toTopHomeo z.x)
  y.weights z.i
abbrev JBRealizedRecoveredOf (z : JBRealizedSimplexOf) : Prop :=
  z.n.toTopHomeo.symm (z.n.toTopHomeo z.x) = z.x
end
section
open CategoryTheory
structure JBSkeletalLevelOf where
  X : SSet.{0}
  n : ℕ
abbrev JBCoskeletalLevelOf :=
  {z : JBSkeletalLevelOf // SimplicialObject.IsCoskeletal z.X z.n}
noncomputable abbrev JBSkeletalStageOf (z : JBSkeletalLevelOf) : SSet.{0} :=
  (SimplicialObject.sk (C := Type) z.n).obj z.X
noncomputable abbrev JBSkeletalExtensionOf (z : JBSkeletalLevelOf) : SSet.{0} :=
  (SSet.Truncated.sk z.n).obj ((SSet.truncation z.n).obj z.X)
noncomputable abbrev JBCoskeletalStageOf (z : JBSkeletalLevelOf) : SSet.{0} :=
  (SimplicialObject.cosk (C := Type) z.n).obj z.X
noncomputable abbrev JBCoskeletalExtensionOf (z : JBSkeletalLevelOf) : SSet.{0} :=
  (SSet.Truncated.cosk z.n).obj ((SSet.truncation z.n).obj z.X)
abbrev JBCoskeletalComparisonOf (z : JBCoskeletalLevelOf) : Prop :=
  let _ := z.property
  (SimplicialObject.isoCoskOfIsCoskeletal z.val.X z.val.n).hom =
    (SSet.coskAdj z.val.n).unit.app z.val.X
abbrev JBCoskeletalIsIsoOf (z : JBCoskeletalLevelOf) : Prop :=
  IsIso ((SSet.coskAdj z.val.n).unit.app z.val.X)
end
section
open CategoryTheory AlgebraicTopology AlgebraicTopology.DoldKan
open scoped Simplicial
variable (C : Type) [Leanify.Types.SmallCategory C] [Preadditive C]
structure JBLastFacesOf where
  X : SimplicialObject C
  n : ℕ
  q : ℕ
  Y : C
  φ : Y ⟶ X _⦋n+1⦌
structure JBEarlyDegeneracyOf where
  X : SimplicialObject C
  n : ℕ
  q : ℕ
  h : n < q
variable {C}
abbrev JBLastFacesZeroOf (z : JBLastFacesOf C) : Prop :=
  HigherFacesVanish (X := z.X) (n := z.n) z.q z.φ
abbrev JBLastFacesFixedOf (z : JBLastFacesOf C) : Prop :=
  z.φ ≫ (AlgebraicTopology.DoldKan.P (X := z.X) z.q).f (z.n+1) = z.φ
abbrev JBEarlyHomotopyZeroOf (z : JBEarlyDegeneracyOf C) : Prop :=
  hσ' (X := z.X) z.q z.n (z.n+1) rfl = 0
noncomputable abbrev JBEarlyHomotopySourceOf (z : JBEarlyDegeneracyOf C) : C :=
  (AlternatingFaceMapComplex.obj z.X).X z.n
abbrev JBEarlySimplicialSourceOf (z : JBEarlyDegeneracyOf C) : C :=
  z.X _⦋z.n⦌
end
section
open CategoryTheory AlgebraicTopology AlgebraicTopology.DoldKan
open scoped Simplicial
structure JBSplittingTransferOf (C : Type) [Leanify.Types.SmallCategory C] where
  X : SimplicialObject C
  Y : SimplicialObject C
  s : X.Splitting
  e : X ≅ Y
  n : ℕ
variable {C : Type} [Leanify.Types.SmallCategory C]
noncomputable abbrev JBTransferredSummandOf (z : JBSplittingTransferOf C) : C :=
  (z.s.ofIso z.e).N z.n
abbrev JBOriginalSummandOf (z : JBSplittingTransferOf C) : C := z.s.N z.n
abbrev JBTransferredInclusionOf (z : JBSplittingTransferOf C) : Prop :=
  (z.s.ofIso z.e).ι z.n = z.s.ι z.n ≫ z.e.hom.app (Opposite.op ⦋z.n⦌)
variable [Abelian C]
abbrev JBMooreNormalizationOf (X : SimplicialObject C) : Prop :=
  IsIso ((N₁_iso_normalizedMooreComplex_comp_toKaroubi C).hom.app X)
abbrev JBMooreInverseOf (X : SimplicialObject C) : Prop :=
  ((N₁_iso_normalizedMooreComplex_comp_toKaroubi C).inv.app X).f = inclusionOfMooreComplexMap X
end
section
open CategoryTheory
structure JBConstrainedPathOf (X : Type) [TopologicalSpace X] where
  f : C(X, ℝ)
  g : C(X, ℝ)
  P : C(X, ℝ) → Prop
  H : ContinuousMap.HomotopyWith f g P
  x : X
  t : ℝ
  ht : t ≤ 0
variable {X : Type} [TopologicalSpace X]
noncomputable abbrev JBConstrainedValueOf (z : JBConstrainedPathOf X) : ℝ :=
  z.H.toHomotopy.extend z.t z.x
abbrev JBConstrainedInitialOf (z : JBConstrainedPathOf X) : ℝ := z.f z.x
abbrev JBConstrainedReverseOf (z : JBConstrainedPathOf X) : Prop :=
  ContinuousMap.HomotopicWith z.g z.f z.P
structure JBCoveringLiftOf where
  A : TopCat.{0}
  E : TopCat.{0}
  B : TopCat.{0}
  p : E ⟶ B
  cov : IsCoveringMap p
  H : C(unitInterval × A, B)
  f : C(A, E)
  h : ∀ a, H (0,a) = p (f a)
abbrev JBCoveringProjectsOf (z : JBCoveringLiftOf) : Prop :=
  z.p ∘ z.cov.liftHomotopy z.H z.f z.h = z.H
abbrev JBCoveringStartsOf (z : JBCoveringLiftOf) : Prop :=
  ∀ a, z.cov.liftHomotopy z.H z.f z.h (0,a) = z.f a
abbrev JBCoveringGroupoidOf (z : JBCoveringLiftOf) : Prop :=
  FundamentalGroupoid.fundamentalGroupoidFunctor.map z.p = FundamentalGroupoid.map z.p.hom
end
section
structure JBKroneckerEntryOf (R : Type) [CommRing R] where
  l : ℕ
  m : ℕ
  n : ℕ
  p : ℕ
  A : Matrix (Fin l) (Fin m) R
  B : Matrix (Fin n) (Fin p) R
  i : Fin l
  j : Fin m
  k : Fin n
  t : Fin p
structure JBRepresentingMatrixOf (R : Type) [CommRing R] where
  M : Type
  [add : AddCommGroup M]
  [modu : Module R M]
  n : ℕ
  b : Fin n → M
  A : Matrix (Fin n) (Fin n) R
  f : Module.End R M
attribute [local instance] JBRepresentingMatrixOf.add JBRepresentingMatrixOf.modu
variable {R : Type} [CommRing R]
noncomputable abbrev JBKroneckerScalarOf (z : JBKroneckerEntryOf R) : R :=
  TensorProduct.lid R R (Matrix.kroneckerTMul R z.A z.B (z.i,z.k) (z.j,z.t))
abbrev JBKroneckerFactorOf (z : JBKroneckerEntryOf R) : R := z.A z.i z.j * z.B z.k z.t
abbrev JBKroneckerBilinearOf (z : JBKroneckerEntryOf R) : Prop :=
  Matrix.kroneckerTMulBilinear R R z.A z.B = Matrix.kroneckerTMul R z.A z.B
abbrev JBRepresentsMapOf (z : JBRepresentingMatrixOf R) : Prop :=
  Matrix.Represents z.b z.A z.f
abbrev JBRepresentsColumnsOf (z : JBRepresentingMatrixOf R) : Prop :=
  ∀ j, ∑ i, z.A i j • z.b i = z.f (z.b j)
abbrev JBRepresentsSomeOf (z : JBRepresentingMatrixOf R) : Prop :=
  ∃ g : Module.End R z.M, Matrix.Represents z.b z.A g
abbrev JBInRepresentationsOf (z : JBRepresentingMatrixOf R) : Prop :=
  z.A ∈ Matrix.isRepresentation R z.b
end
section
structure JBUniversalMatrixOf (R : Type) [CommRing R] where
  n : ℕ
  A : Matrix (Fin n) (Fin n) R
  i : ℕ
structure JBUnitMatrixOf (R : Type) [CommRing R] where
  n : ℕ
  A : Matrix (Fin n) (Fin n) R
  hA : IsUnit A.det
  v : Fin n → R
  j : Fin n
structure JBPermutedColumnOf (R : Type) [CommRing R] where
  n : ℕ
  p : Equiv.Perm (Fin n)
  v : Fin n → R
  j : Fin n
variable {R : Type} [CommRing R]
noncomputable abbrev JBUniversalCoefficientOf (z : JBUniversalMatrixOf R) : R :=
  ((Matrix.charpoly.univ R (Fin z.n)).map (MvPolynomial.eval₂Hom (RingHom.id R)
    (Function.uncurry z.A))).coeff z.i
noncomputable abbrev JBMatrixCoefficientOf (z : JBUniversalMatrixOf R) : R :=
  z.A.charpoly.coeff z.i
abbrev JBUniversalVariableOf (z : JBUniversalMatrixOf R) : Prop :=
  Matrix.charpoly.univ R (Fin z.n) = (Matrix.mvPolynomialX (Fin z.n) (Fin z.n) R).charpoly
noncomputable abbrev JBMatrixAutoValueOf (z : JBUnitMatrixOf R) : R :=
  Matrix.toLinearEquiv (Pi.basisFun R (Fin z.n)) z.A z.hA z.v z.j
noncomputable abbrev JBMatrixLinearValueOf (z : JBUnitMatrixOf R) : R :=
  Matrix.toLin (Pi.basisFun R (Fin z.n)) (Pi.basisFun R (Fin z.n)) z.A z.v z.j
abbrev JBMatrixPermutationOf (z : JBPermutedColumnOf R) : R :=
  Matrix.mulVec (Matrix.permMatrixHom z.p) z.v z.j
abbrev JBColumnPermutationOf (z : JBPermutedColumnOf R) : R :=
  z.v (z.p.symm z.j)
end
section
structure JBZeroSpaceOf (K : Type) [Field K] where
  V : Type
  [add : AddCommGroup V]
  [modu : Module K V]
  [fd : FiniteDimensional K V]
  zero : Module.finrank K V = 0
structure JBBasisMatchingOf (K : Type) [Field K] where
  V : Type
  [add : AddCommGroup V]
  [modu : Module K V]
  I : Type
  J : Type
  b : Module.Basis I K V
  c : Module.Basis J K V
  f : V → V
  g : V → V
  k : I
  hf : ∀ i, f (b i) ∈ Set.range c
  hg : ∀ j, g (c j) ∈ Set.range b
  hgf : ∀ i, g (f (b i)) = b i
  hfg : ∀ j, f (g (c j)) = c j
attribute [local instance] JBZeroSpaceOf.add JBZeroSpaceOf.modu JBZeroSpaceOf.fd
  JBBasisMatchingOf.add JBBasisMatchingOf.modu
variable {K : Type} [Field K]
abbrev JBZeroRankBasisOf (z : JBZeroSpaceOf K) : Prop :=
  let _ : Subsingleton z.V := Module.finrank_zero_iff.mp z.zero
  (Basis.ofRankEqZero (rank_zero_iff.mpr (inferInstance : Subsingleton z.V) :
    Module.rank K z.V = 0) : Module.Basis Empty K z.V) = Module.Basis.empty z.V
abbrev JBZeroDimBasisOf (z : JBZeroSpaceOf K) : Prop :=
  let _ : Subsingleton z.V := Module.finrank_zero_iff.mp z.zero
  (basisOfFinrankZero z.zero : Module.Basis Empty K z.V) = Module.Basis.empty z.V
abbrev JBForwardBasisOf (z : JBBasisMatchingOf K) : Prop :=
  ∀ i, z.b.equiv' z.c z.f z.g z.hf z.hg z.hgf z.hfg (z.b i) = z.f (z.b i)
abbrev JBBackwardBasisOf (z : JBBasisMatchingOf K) : Prop :=
  ∀ j, (z.b.equiv' z.c z.f z.g z.hf z.hg z.hgf z.hfg).symm (z.c j) = z.g (z.c j)
noncomputable abbrev JBMatchedIndexOf (z : JBBasisMatchingOf K) : K :=
  z.b.repr (z.b ((z.b.indexEquiv z.c).symm (z.b.indexEquiv z.c z.k))) z.k
noncomputable abbrev JBTargetIndexOf (z : JBBasisMatchingOf K) : K :=
  z.b.repr (z.b z.k) z.k
end
section
open scoped TensorProduct
structure JBBalancedSquareOf (R : Type) [CommRing R] where
  A : Type
  [ring : CommRing A]
  [alg : Algebra R A]
  [bal : TensorProduct.CompatibleSMul R A A A]
  [rev : TensorProduct.CompatibleSMul A R A A]
  x : A
  y : A
structure JBTensorBilinearPairOf (R : Type) [CommRing R] where
  f : R →ₗ[R] R →ₗ[R] R
  g : R →ₗ[R] R →ₗ[R] R
  a : R
  b : R
  c : R
  d : R
attribute [local instance] JBBalancedSquareOf.ring JBBalancedSquareOf.alg
  JBBalancedSquareOf.bal JBBalancedSquareOf.rev
variable {R : Type} [CommRing R]
abbrev JBBalancedTransportOf (z : JBBalancedSquareOf R) : Prop :=
  TensorProduct.mapOfCompatibleSMul R z.A z.A z.A z.A (z.x ⊗ₜ[z.A] z.y) =
    z.x ⊗ₜ[R] z.y
abbrev JBBalancedReturnOf (z : JBBalancedSquareOf R) : Prop :=
  (TensorProduct.equivOfCompatibleSMul R z.A z.A z.A z.A).symm (z.x ⊗ₜ[R] z.y) =
    z.x ⊗ₜ[z.A] z.y
abbrev JBBalancedProductOf (z : JBBalancedSquareOf R) : Prop :=
  TensorProduct.lidOfCompatibleSMul R z.A z.A (z.x ⊗ₜ[R] z.y) = z.x * z.y
noncomputable abbrev JBTensorBilinearValueOf (z : JBTensorBilinearPairOf R) : R :=
  TensorProduct.lid R R (TensorProduct.map₂ z.f z.g (z.a ⊗ₜ[R] z.b) (z.c ⊗ₜ[R] z.d))
abbrev JBTensorBilinearProductOf (z : JBTensorBilinearPairOf R) : R :=
  z.f z.a z.c * z.g z.b z.d
end
section
open scoped TensorProduct
structure JBExtendedCoefficientOf (R : Type) [CommRing R] where
  V : Type
  [add : AddCommGroup V]
  [modu : Module R V]
  n : ℕ
  b : Module.Basis (Fin n) R V
  i : Fin n
  x : V
  r : R
structure JBOppositeFactorsOf (R : Type) [CommRing R] where
  A : Type
  B : Type
  [ringA : Ring A]
  [ringB : Ring B]
  [algA : Algebra R A]
  [algB : Algebra R B]
  a : A
  b : B
  c : A
  d : B
attribute [local instance] JBExtendedCoefficientOf.add JBExtendedCoefficientOf.modu
  JBOppositeFactorsOf.ringA JBOppositeFactorsOf.ringB JBOppositeFactorsOf.algA JBOppositeFactorsOf.algB
variable {R : Type} [CommRing R]
noncomputable abbrev JBExtendedTupleOf (z : JBExtendedCoefficientOf R) : R :=
  Algebra.TensorProduct.equivPiOfFiniteBasis R z.b (z.r ⊗ₜ[R] z.x) z.i
noncomputable abbrev JBExtendedFinsuppOf (z : JBExtendedCoefficientOf R) : R :=
  Algebra.TensorProduct.equivFinsuppOfBasis R z.b (z.r ⊗ₜ[R] z.x) z.i
noncomputable abbrev JBExtendedProductOf (z : JBExtendedCoefficientOf R) : R :=
  z.r * z.b.repr z.x z.i
abbrev JBOppositePureOf (z : JBOppositeFactorsOf R) : Prop :=
  Algebra.TensorProduct.opAlgEquiv R R z.A z.B (MulOpposite.op z.a ⊗ₜ[R] MulOpposite.op z.b) =
    MulOpposite.op (z.a ⊗ₜ[R] z.b)
abbrev JBRegroupPureOf (z : JBOppositeFactorsOf R) : Prop :=
  TensorProduct.AlgebraTensorModule.tensorTensorTensorComm R R R R z.A z.B z.A z.B
    ((z.a ⊗ₜ[R] z.b) ⊗ₜ[R] (z.c ⊗ₜ[R] z.d)) = ((z.a ⊗ₜ[R] z.c) ⊗ₜ[R] (z.b ⊗ₜ[R] z.d))
end
section AdjointShiftComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFAdShCpQLeftData (C : Type) [Leanify.Types.SmallCategory C] where
  D : JFCatSmallOf
  A : Type
  [add : AddGroup A]
  [sc : HasShift C A]
  [sd : HasShift D A]
  F : D ⥤ C
  G : C ⥤ D
  adj : F ⊣ G
  [comm : G.CommShift A]
  X : D
  a : A
abbrev JFAdShCpQLeftInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFAdShCpQLeftData C
open Classical in
noncomputable abbrev JFAdShCpQLeftIsoOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFAdShCpQLeftInputOf C) : letI := S.add; letI := S.sc; letI := S.sd; letI := S.comm; S.F.obj ((shiftFunctor S.D S.a).obj S.X) ⟶ (shiftFunctor C S.a).obj (S.F.obj S.X) := letI := S.add; letI := S.sc; letI := S.sd; letI := S.comm; (Adjunction.LeftAdjointCommShift.iso S.adj S.a).hom.app S.X
open Classical in
noncomputable abbrev JFAdShCpQLeftShiftOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFAdShCpQLeftInputOf C) : letI := S.add; letI := S.sc; letI := S.sd; letI := S.comm; S.F.obj ((shiftFunctor S.D S.a).obj S.X) ⟶ (shiftFunctor C S.a).obj (S.F.obj S.X) := letI := S.add; letI := S.sc; letI := S.sd; letI := S.comm; letI := Adjunction.leftAdjointCommShift S.adj S.A; (S.F.commShiftIso S.a).hom.app S.X
structure JFAdShCpQRightData (C : Type) [Leanify.Types.SmallCategory C] where
  D : JFCatSmallOf
  A : Type
  [add : AddGroup A]
  [sc : HasShift C A]
  [sd : HasShift D A]
  F : C ⥤ D
  G : D ⥤ C
  adj : F ⊣ G
  [comm : F.CommShift A]
  X : D
  a : A
abbrev JFAdShCpQRightInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFAdShCpQRightData C
open Classical in
noncomputable abbrev JFAdShCpQRightIsoOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFAdShCpQRightInputOf C) : letI := S.add; letI := S.sc; letI := S.sd; letI := S.comm; S.G.obj ((shiftFunctor S.D S.a).obj S.X) ⟶ (shiftFunctor C S.a).obj (S.G.obj S.X) := letI := S.add; letI := S.sc; letI := S.sd; letI := S.comm; (Adjunction.RightAdjointCommShift.iso S.adj S.a).hom.app S.X
open Classical in
noncomputable abbrev JFAdShCpQRightShiftOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFAdShCpQRightInputOf C) : letI := S.add; letI := S.sc; letI := S.sd; letI := S.comm; S.G.obj ((shiftFunctor S.D S.a).obj S.X) ⟶ (shiftFunctor C S.a).obj (S.G.obj S.X) := letI := S.add; letI := S.sc; letI := S.sd; letI := S.comm; letI := Adjunction.rightAdjointCommShift S.adj S.A; (S.G.commShiftIso S.a).hom.app S.X
end AdjointShiftComponents
section ChosenPullbackLiftComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFChPLqZData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  Y : C
  Z : C
  W : C
  f : Y ⟶ X
  g : Z ⟶ X
  ch : ChosenPullbacksAlong g
  a : W ⟶ Y
  b : W ⟶ Z
  h : a ≫ f = b ≫ g
abbrev JFChPLqZConeOf (C : Type) [Leanify.Types.SmallCategory C] := JFChPLqZData C
abbrev JFChPLqZChoiceOf (C : Type) [Leanify.Types.SmallCategory C] := Σ X : C, ChosenPullbacksAlong (𝟙 X)
open Classical in
noncomputable abbrev JFChPLqZFirstOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFChPLqZConeOf C) : S.W ⟶ S.Y := letI := S.ch; ChosenPullbacksAlong.lift S.a S.b S.h ≫ ChosenPullbacksAlong.fst S.f S.g
open Classical in
noncomputable abbrev JFChPLqZFirstLegOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFChPLqZConeOf C) : S.W ⟶ S.Y := S.a
open Classical in
noncomputable abbrev JFChPLqZSecondOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFChPLqZConeOf C) : S.W ⟶ S.Z := letI := S.ch; ChosenPullbacksAlong.lift S.a S.b S.h ≫ ChosenPullbacksAlong.snd S.f S.g
open Classical in
noncomputable abbrev JFChPLqZSecondLegOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFChPLqZConeOf C) : S.W ⟶ S.Z := S.b
open Classical in
noncomputable abbrev JFChPLqZIdentityOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFChPLqZChoiceOf C) : Prop := letI := S.2; ∀ Y : Over S.1, IsIso ((ChosenPullbacksAlong.pullbackId S.1).hom.app Y)
end ChosenPullbackLiftComponents
section EventuallyRestrictedSections
open CategoryTheory CategoryTheory.Limits Opposite
structure JFEvRSQOrig (C : Type) [Leanify.Types.SmallCategory C] where
  co : IsCofilteredOrEmpty C
  F : C ⥤ Type
  s : F.sections
structure JFEvRSQRes (C : Type) [Leanify.Types.SmallCategory C] where
  co : IsCofilteredOrEmpty C
  F : C ⥤ Type
  s : letI := co; F.toEventualRanges.sections
abbrev JFEvRSQOriginalOf (C : Type) [Leanify.Types.SmallCategory C] := JFEvRSQOrig C
abbrev JFEvRSQRestrictedOf (C : Type) [Leanify.Types.SmallCategory C] := JFEvRSQRes C
abbrev JFEvRSQFactorOf (C : Type) [Leanify.Types.SmallCategory C] := Σ (F G : C ⥤ Type) (f : F ⟶ G), { A : Subfunctor G // Subfunctor.range f ≤ A }
open Classical in
noncomputable abbrev JFEvRSQExtendOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFEvRSQRestrictedOf C) : JFEvRSQOriginalOf C := letI := S.co; let f : S.F.toEventualRanges.sections := S.s; ⟨S.co,S.F,S.F.toEventualRangesSectionsEquiv f⟩
open Classical in
noncomputable abbrev JFEvRSQRestrictOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFEvRSQOriginalOf C) : JFEvRSQRestrictedOf C := letI := S.co; ⟨S.co,S.F,S.F.toEventualRangesSectionsEquiv.symm S.s⟩
open Classical in
noncomputable abbrev JFEvRSQLiftOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFEvRSQFactorOf C) : Prop := Subfunctor.lift S.2.2.1 S.2.2.2.property ≫ S.2.2.2.val.ι = S.2.2.1
open Classical in
noncomputable abbrev JFEvRSQRangeOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFEvRSQFactorOf C) : Prop := Subfunctor.toRange S.2.2.1 ≫ (Subfunctor.range S.2.2.1).ι = S.2.2.1
end EventuallyRestrictedSections
section AbelianArrowImages
open CategoryTheory CategoryTheory.Limits Opposite
open Classical in
noncomputable abbrev JFAbArIZQImageOf {C : Type} [Leanify.Types.SmallCategory C] [Abelian C] (S : JFArSgZQObjectOf C) : C := Abelian.im.obj S
open Classical in
noncomputable abbrev JFAbArIZQUnderlyingImageOf {C : Type} [Leanify.Types.SmallCategory C] [Abelian C] (S : JFArSgZQObjectOf C) : C := Abelian.image S.hom
open Classical in
noncomputable abbrev JFAbArIZQCoimageOf {C : Type} [Leanify.Types.SmallCategory C] [Abelian C] (S : JFArSgZQObjectOf C) : C := Abelian.coim.obj S
open Classical in
noncomputable abbrev JFAbArIZQUnderlyingCoimageOf {C : Type} [Leanify.Types.SmallCategory C] [Abelian C] (S : JFArSgZQObjectOf C) : C := Abelian.coimage S.hom
open Classical in
noncomputable abbrev JFAbArIZQComparisonOf {C : Type} [Leanify.Types.SmallCategory C] [Abelian C] (S : JFArSgZQObjectOf C) : Abelian.coimage S.hom ⟶ Abelian.image S.hom := Abelian.coimIsoIm.hom.app S
open Classical in
noncomputable abbrev JFAbArIZQComponentOf {C : Type} [Leanify.Types.SmallCategory C] [Abelian C] (S : JFArSgZQObjectOf C) : Abelian.coimage S.hom ⟶ Abelian.image S.hom := (Abelian.coimageIsoImage S.hom).hom
end AbelianArrowImages
section OppositeTriangleCompatibility
open CategoryTheory CategoryTheory.Limits Opposite
open Pretriangulated Pretriangulated.Opposite
structure JFOpTgFQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : JFCatSmallOf
  [sc : HasShift C ℤ]
  [sd : HasShift D ℤ]
  F : D ⥤ C
  [comm : F.CommShift ℤ]
  T : Pretriangulated.Triangle D
abbrev JFOpTgFQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFOpTgFQData C
open Classical in
noncomputable abbrev JFOpTgFQOppositeOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFOpTgFQInputOf C) : letI := S.sc; letI := S.sd; letI := S.comm; S.F.obj S.T.obj₂ ⟶ S.F.obj S.T.obj₂ := letI := S.sc; letI := S.sd; letI := S.comm; (Functor.mapTriangleOpCompTriangleOpEquivalenceFunctorApp S.F S.T).hom.hom₂.unop
open Classical in
noncomputable abbrev JFOpTgFQNaturalOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFOpTgFQInputOf C) : letI := S.sc; letI := S.sd; letI := S.comm; S.F.obj S.T.obj₂ ⟶ S.F.obj S.T.obj₂ := letI := S.sc; letI := S.sd; letI := S.comm; ((Functor.mapTriangleOpCompTriangleOpEquivalenceFunctor S.F).hom.app (op S.T)).hom₂.unop
open Classical in
noncomputable abbrev JFOpTgFQIdentityOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFOpTgFQInputOf C) : letI := S.sc; letI := S.sd; letI := S.comm; S.F.obj S.T.obj₂ ⟶ S.F.obj S.T.obj₂ := letI := S.sc; letI := S.sd; letI := S.comm; 𝟙 (S.F.obj S.T.obj₂)
end OppositeTriangleCompatibility
section MonadicAdjointTriangles
open CategoryTheory CategoryTheory.Limits Opposite
abbrev JFMAdjTQMonadicInputOf (C : Type) [Leanify.Types.SmallCategory C] := Σ (D : JFCatSmallOf) (F : C ⥤ D), MonadicRightAdjoint F × D
open Classical in
noncomputable abbrev JFMAdjTQMonadicOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFMAdjTQMonadicInputOf C) : letI := S.2.2.1; ((monadicLeftAdjoint S.2.1).obj S.2.2.2) ⟶ ((monadicLeftAdjoint S.2.1).obj S.2.2.2) := letI := S.2.2.1; (monadicLeftAdjoint S.2.1).map ((monadicAdjunction S.2.1).unit.app S.2.2.2) ≫ (monadicAdjunction S.2.1).counit.app ((monadicLeftAdjoint S.2.1).obj S.2.2.2)
open Classical in
noncomputable abbrev JFMAdjTQIdentityOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFMAdjTQMonadicInputOf C) : letI := S.2.2.1; ((monadicLeftAdjoint S.2.1).obj S.2.2.2) ⟶ ((monadicLeftAdjoint S.2.1).obj S.2.2.2) := letI := S.2.2.1; 𝟙 ((monadicLeftAdjoint S.2.1).obj S.2.2.2)
abbrev JFMAdjTQComonadicInputOf (C : Type) [Leanify.Types.SmallCategory C] := Σ (D : JFCatSmallOf) (F : C ⥤ D), ComonadicLeftAdjoint F × D
open Classical in
noncomputable abbrev JFMAdjTQComonadicOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFMAdjTQComonadicInputOf C) : letI := S.2.2.1; ((comonadicRightAdjoint S.2.1).obj S.2.2.2) ⟶ ((comonadicRightAdjoint S.2.1).obj S.2.2.2) := letI := S.2.2.1; (comonadicAdjunction S.2.1).unit.app ((comonadicRightAdjoint S.2.1).obj S.2.2.2) ≫ (comonadicRightAdjoint S.2.1).map ((comonadicAdjunction S.2.1).counit.app S.2.2.2)
open Classical in
noncomputable abbrev JFMAdjTQCoidentityOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFMAdjTQComonadicInputOf C) : letI := S.2.2.1; ((comonadicRightAdjoint S.2.1).obj S.2.2.2) ⟶ ((comonadicRightAdjoint S.2.1).obj S.2.2.2) := letI := S.2.2.1; 𝟙 ((comonadicRightAdjoint S.2.1).obj S.2.2.2)
end MonadicAdjointTriangles
section LocalizerDerivedComparisons
open CategoryTheory CategoryTheory.Limits Opposite
structure JFLocDrZQLeftData (C : Type) [Leanify.Types.SmallCategory C] where
  A : JFCatSmallOf
  B : JFCatSmallOf
  D : JFCatSmallOf
  E : JFCatSmallOf
  W : MorphismProperty A
  V : MorphismProperty B
  φ : LocalizerMorphism W V
  L : A ⥤ D
  M : B ⥤ E
  l : L.IsLocalization W
  r : M.IsLocalization V
  F : B ⥤ C
  G : D ⥤ C
  α : L ⋙ G ⟶ φ.functor ⋙ F
  H : E ⥤ C
  β : M ⋙ H ⟶ F
  der : letI := l; G.IsLeftDerivedFunctor α W
  X : A
abbrev JFLocDrZQLeftInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFLocDrZQLeftData C
open Classical in
noncomputable abbrev JFLocDrZQLeftMapOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLocDrZQLeftInputOf C) : letI := S.l; letI := S.r; letI := S.der; S.H.obj ((S.φ.localizedFunctor S.L S.M).obj (S.L.obj S.X)) ⟶ S.F.obj (S.φ.functor.obj S.X) := letI := S.l; letI := S.r; letI := S.der; (S.φ.leftDerivedFunctorComparison S.L S.M S.F S.G S.α S.H S.β).app (S.L.obj S.X) ≫ S.α.app S.X
open Classical in
noncomputable abbrev JFLocDrZQLeftSquareOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLocDrZQLeftInputOf C) : letI := S.l; letI := S.r; letI := S.der; S.H.obj ((S.φ.localizedFunctor S.L S.M).obj (S.L.obj S.X)) ⟶ S.F.obj (S.φ.functor.obj S.X) := letI := S.l; letI := S.r; letI := S.der; S.H.map ((S.φ.catCommSq S.L S.M).iso.inv.app S.X) ≫ S.β.app (S.φ.functor.obj S.X)
structure JFLocDrZQRightData (C : Type) [Leanify.Types.SmallCategory C] where
  A : JFCatSmallOf
  B : JFCatSmallOf
  D : JFCatSmallOf
  E : JFCatSmallOf
  W : MorphismProperty A
  V : MorphismProperty B
  φ : LocalizerMorphism W V
  L : A ⥤ D
  M : B ⥤ E
  l : L.IsLocalization W
  r : M.IsLocalization V
  F : B ⥤ C
  G : D ⥤ C
  α : φ.functor ⋙ F ⟶ L ⋙ G
  H : E ⥤ C
  β : F ⟶ M ⋙ H
  der : letI := l; G.IsRightDerivedFunctor α W
  X : A
abbrev JFLocDrZQRightInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFLocDrZQRightData C
open Classical in
noncomputable abbrev JFLocDrZQRightMapOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLocDrZQRightInputOf C) : letI := S.l; letI := S.r; letI := S.der; S.F.obj (S.φ.functor.obj S.X) ⟶ S.H.obj ((S.φ.localizedFunctor S.L S.M).obj (S.L.obj S.X)) := letI := S.l; letI := S.r; letI := S.der; S.α.app S.X ≫ (S.φ.rightDerivedFunctorComparison S.L S.M S.F S.G S.α S.H S.β).app (S.L.obj S.X)
open Classical in
noncomputable abbrev JFLocDrZQRightSquareOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLocDrZQRightInputOf C) : letI := S.l; letI := S.r; letI := S.der; S.F.obj (S.φ.functor.obj S.X) ⟶ S.H.obj ((S.φ.localizedFunctor S.L S.M).obj (S.L.obj S.X)) := letI := S.l; letI := S.r; letI := S.der; S.β.app (S.φ.functor.obj S.X) ≫ S.H.map ((S.φ.catCommSq S.L S.M).iso.hom.app S.X)
end LocalizerDerivedComparisons
section MorphismPropertySpreading
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSpMPzQTest (C : Type) [Leanify.Types.SmallCategory C] where
  P : MorphismProperty C
  X : C
  Y : C
  f : X ⟶ Y
structure JFSpMPzQDiagram (C : Type) [Leanify.Types.SmallCategory C] where
  P : MorphismProperty C
  J : JFCatSmallOf
  filt : IsFiltered J
  D : J ⥤ C
  c : Cocone D
  colim : IsColimit c
  T : C
  f : c.pt ⟶ T
  mem : P f
abbrev JFSpMPzQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSpMPzQTest C
abbrev JFSpMPzQFilteredOf (C : Type) [Leanify.Types.SmallCategory C] := JFSpMPzQDiagram C
open Classical in
noncomputable abbrev JFSpMPzQContainsOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSpMPzQInputOf C) : Prop := MorphismProperty.single S.f ≤ S.P
open Classical in
noncomputable abbrev JFSpMPzQMemberOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSpMPzQInputOf C) : Prop := S.P S.f
open Classical in
noncomputable abbrev JFSpMPzQConditionOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSpMPzQFilteredOf C) : Prop := MorphismProperty.PreIndSpreads.{0} S.P
open Classical in
noncomputable abbrev JFSpMPzQSpreadsOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSpMPzQFilteredOf C) : Prop := ∃ (j : S.J) (Y : C) (a : S.D.obj j ⟶ Y) (b : Y ⟶ S.T), IsPushout (S.c.ι.app j) a S.f b ∧ S.P a
end MorphismPropertySpreading
section WeightedBifunctorValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFWbValQData (C : Type) [Leanify.Types.SmallCategory C] where
  J : JFCatSmallOf
  W : J ⥤ Type
  F : J ⥤ C
  lim : ∀ (V : J ⥤ Type), V.HasWeightedLimObj C
abbrev JFWbValQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFWbValQData C
open Classical in
noncomputable abbrev JFWbValQBifunctorOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFWbValQInputOf C) : C := letI := S.lim; (Limits.weightedLim.obj (op S.W)).obj S.F
open Classical in
noncomputable abbrev JFWbValQFlippedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFWbValQInputOf C) : C := letI : Functor.HasWeightedLimFlipObj.{0} S.F := fun V => S.lim V S.F; S.F.weightedLimFlipObj.obj (op S.W)
open Classical in
noncomputable abbrev JFWbValQFixedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFWbValQInputOf C) : C := letI := S.lim S.W; S.W.weightedLimObj.obj S.F
end WeightedBifunctorValues
section UniversalRelationPresentations
open CategoryTheory CategoryTheory.Limits Opposite
open Classical in
noncomputable abbrev JFUvRelQUniversalOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSLfRelationOf C) : Prop := IsUniversallyEffectiveEquivalenceRelation S.2.2.1 S.2.2.2.1
open Classical in
noncomputable abbrev JFUvRelQPresentedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSLfRelationOf C) : Prop := IsEquivalenceRelation S.2.2.1 S.2.2.2.1
open Classical in
noncomputable abbrev JFUvRelQEffectiveOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSLfRelationOf C) : Prop := IsEffectiveEquivalenceRelation S.2.2.1 S.2.2.2.1
end UniversalRelationPresentations
section ExternalProductExtensionUnits
open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.MonoidalCategory
structure JFExtPrUXData (C : Type) [Leanify.Types.SmallCategory C] where
  D : JFCatSmallOf
  E : JFCatSmallOf
  B : JFCatSmallOf
  H : D ⥤ C
  K : E ⥤ C
  L : D ⥤ B
  G : B ⥤ C
  α : H ⟶ L ⋙ G
  X : D
  Y : E
abbrev JFExtPrUXInputOf (C : Type) [Leanify.Types.SmallCategory C] [MonoidalCategory C] := JFExtPrUXData C
open Classical in
noncomputable abbrev JFExtPrUXLeftOf {C : Type} [Leanify.Types.SmallCategory C] [MonoidalCategory C] (S : JFExtPrUXInputOf C) : S.H.obj S.X ⊗ S.K.obj S.Y ⟶ S.G.obj (S.L.obj S.X) ⊗ S.K.obj S.Y := (MonoidalCategory.ExternalProduct.extensionUnitLeft S.G S.α S.K).app (S.X,S.Y)
open Classical in
noncomputable abbrev JFExtPrUXLeftTensorOf {C : Type} [Leanify.Types.SmallCategory C] [MonoidalCategory C] (S : JFExtPrUXInputOf C) : S.H.obj S.X ⊗ S.K.obj S.Y ⟶ S.G.obj (S.L.obj S.X) ⊗ S.K.obj S.Y := S.α.app S.X ⊗ₘ 𝟙 (S.K.obj S.Y)
open Classical in
noncomputable abbrev JFExtPrUXRightOf {C : Type} [Leanify.Types.SmallCategory C] [MonoidalCategory C] (S : JFExtPrUXInputOf C) : S.K.obj S.Y ⊗ S.H.obj S.X ⟶ S.K.obj S.Y ⊗ S.G.obj (S.L.obj S.X) := (MonoidalCategory.ExternalProduct.extensionUnitRight S.G S.α S.K).app (S.Y,S.X)
open Classical in
noncomputable abbrev JFExtPrUXRightTensorOf {C : Type} [Leanify.Types.SmallCategory C] [MonoidalCategory C] (S : JFExtPrUXInputOf C) : S.K.obj S.Y ⊗ S.H.obj S.X ⟶ S.K.obj S.Y ⊗ S.G.obj (S.L.obj S.X) := 𝟙 (S.K.obj S.Y) ⊗ₘ S.α.app S.X
end ExternalProductExtensionUnits
section EnrichedHomActions
open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.MonoidalCategory
structure JFEnHAcQData (C : Type) [Leanify.Types.SmallCategory C] [MonoidalCategory C] where
  D : JFCatSmallOf
  e : EnrichedOrdinaryCategory C D
  X : D
  Y : D
  Z : D
  f : X ⟶ Y
abbrev JFEnHAcQInputOf (C : Type) [Leanify.Types.SmallCategory C] [MonoidalCategory C] := JFEnHAcQData C
open Classical in
noncomputable abbrev JFEnHAcQCovariantOf {C : Type} [Leanify.Types.SmallCategory C] [MonoidalCategory C] (S : JFEnHAcQInputOf C) : letI := S.e; (S.Z ⟶[C] S.X) ⟶ (S.Z ⟶[C] S.Y) := letI := S.e; (eHomFunctor C S.D).obj (op S.Z) |>.map S.f
open Classical in
noncomputable abbrev JFEnHAcQPostcomposeOf {C : Type} [Leanify.Types.SmallCategory C] [MonoidalCategory C] (S : JFEnHAcQInputOf C) : letI := S.e; (S.Z ⟶[C] S.X) ⟶ (S.Z ⟶[C] S.Y) := letI := S.e; eHomWhiskerLeft C S.Z S.f
open Classical in
noncomputable abbrev JFEnHAcQContravariantOf {C : Type} [Leanify.Types.SmallCategory C] [MonoidalCategory C] (S : JFEnHAcQInputOf C) : letI := S.e; (S.Y ⟶[C] S.Z) ⟶ (S.X ⟶[C] S.Z) := letI := S.e; ((eHomFunctor C S.D).map S.f.op).app S.Z
open Classical in
noncomputable abbrev JFEnHAcQPrecomposeOf {C : Type} [Leanify.Types.SmallCategory C] [MonoidalCategory C] (S : JFEnHAcQInputOf C) : letI := S.e; (S.Y ⟶[C] S.Z) ⟶ (S.X ⟶[C] S.Z) := letI := S.e; eHomWhiskerRight C S.f S.Z
end EnrichedHomActions
section PrecompositionLimitComparisons
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPrLcZQLimitData (C : Type) [Leanify.Types.SmallCategory C] where
  J : JFCatSmallOf
  K : JFCatSmallOf
  D : JFCatSmallOf
  F : J ⥤ K ⥤ C
  G : D ⥤ K
  j : J
  X : D
  has : HasLimitsOfShape J C
abbrev JFPrLcZQLimitInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFPrLcZQLimitData C
open Classical in
noncomputable abbrev JFPrLcZQLimitMapOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPrLcZQLimitInputOf C) : letI := S.has; (limit (S.F ⋙ (Functor.whiskeringLeft _ _ _).obj S.G)).obj S.X ⟶ (S.F.obj S.j).obj (S.G.obj S.X) := letI := S.has; (limitCompWhiskeringLeftIsoCompLimit S.F S.G).hom.app S.X ≫ (limit.π S.F S.j).app (S.G.obj S.X)
open Classical in
noncomputable abbrev JFPrLcZQLimitLegOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPrLcZQLimitInputOf C) : letI := S.has; (limit (S.F ⋙ (Functor.whiskeringLeft _ _ _).obj S.G)).obj S.X ⟶ (S.F.obj S.j).obj (S.G.obj S.X) := letI := S.has; (limit.π (S.F ⋙ (Functor.whiskeringLeft _ _ _).obj S.G) S.j).app S.X
structure JFPrLcZQColimitData (C : Type) [Leanify.Types.SmallCategory C] where
  J : JFCatSmallOf
  K : JFCatSmallOf
  D : JFCatSmallOf
  F : J ⥤ K ⥤ C
  G : D ⥤ K
  j : J
  X : D
  has : HasColimitsOfShape J C
abbrev JFPrLcZQColimitInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFPrLcZQColimitData C
open Classical in
noncomputable abbrev JFPrLcZQColimitMapOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPrLcZQColimitInputOf C) : letI := S.has; (S.F.obj S.j).obj (S.G.obj S.X) ⟶ (colimit S.F).obj (S.G.obj S.X) := letI := S.has; (colimit.ι (S.F ⋙ (Functor.whiskeringLeft _ _ _).obj S.G) S.j).app S.X ≫ (colimitCompWhiskeringLeftIsoCompColimit S.F S.G).hom.app S.X
open Classical in
noncomputable abbrev JFPrLcZQColimitLegOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPrLcZQColimitInputOf C) : letI := S.has; (S.F.obj S.j).obj (S.G.obj S.X) ⟶ (colimit S.F).obj (S.G.obj S.X) := letI := S.has; (colimit.ι S.F S.j).app (S.G.obj S.X)
end PrecompositionLimitComparisons
end Leanify.Types
