import Mathlib.Analysis.LocallyConvex.Barrelled
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Valuation.ValuationRing
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Topology.Compactness.Paracompact
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Topology.Irreducible
import Mathlib.Topology.Separation.CompletelyRegular
import Mathlib.GroupTheory.FreeGroup.IsFreeGroup
import Mathlib.Algebra.Order.Archimedean.Defs
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.Order.ModularLattice
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Topology.MetricSpace.Ultra.Basic
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Flat.Basic
import Mathlib.Algebra.Module.Torsion.Free
import Mathlib.Order.Heyting.Basic
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Order.Bounds.Defs
import Mathlib.Order.Monotone.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.GroupTheory.Subgroup.Simple
import Mathlib.GroupTheory.Finiteness
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.Solvable
import Mathlib.GroupTheory.FinitelyPresentedGroup
import Mathlib.RingTheory.LocalRing.Defs
import Mathlib.RingTheory.Noetherian.Defs
import Mathlib.RingTheory.Artinian.Defs
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.UniqueFactorizationDomain.Defs
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Perfect
import Mathlib.Algebra.EuclideanDomain.Defs
import Mathlib.RingTheory.SimpleRing.Defs
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.Topology.Bases
import Mathlib.Topology.Separation.Regular
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.MetricSpace.Polish
import Mathlib.Topology.Metrizable.Basic
import Mathlib.Topology.Compactness.SigmaCompact
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Algebra.Lie.Nilpotent
import Mathlib.Algebra.Lie.Solvable
import Mathlib.Order.BooleanAlgebra.Defs
import Mathlib.Order.CompleteLattice.Defs
import Mathlib.MeasureTheory.MeasurableSpace.Defs
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.Algebra.Module.Projective
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Algebra.Algebra.Equiv

/-! # The meaning of the field `types`

The constants of the field are written for every type with the classes they need. Each
is Mathlib's notion: where Mathlib has it as notation (`x * y`) or with the structure as
an instance (`IsOpen`), the declaration here names it, as an abbreviation that the
statements of claims write out (`Leanify.Translate.tidy`), so that a claim reads
`(g * h)⁻¹ = h⁻¹ * g⁻¹` and `IsOpen[τ] U`. -/

namespace Leanify.Types

variable {α : Type}

abbrev mul [Mul α] (x y : α) : α := x * y
abbrev inv [Inv α] (x : α) : α := x⁻¹
/-- `x ^ n` for a natural number `n` given as a real number (the claim asks that it is one). -/
noncomputable abbrev npow [Monoid α] (x : α) (n : ℝ) : α := x ^ ⌊n⌋₊
abbrev add [Add α] (x y : α) : α := x + y
abbrev neg [Neg α] (x : α) : α := -x
abbrev sub [Sub α] (x y : α) : α := x - y
noncomputable abbrev dist [Dist α] (x y : α) : ℝ := Dist.dist x y

/-! A topology that the article names (`Let $\tau$ be a topology on $X$`) is a variable
`τ : TopologicalSpace α`, and every notion takes it as an argument. -/

abbrev IsOpenIn (τ : TopologicalSpace α) (U : Set α) : Prop := @IsOpen α τ U
abbrev IsClosedIn (τ : TopologicalSpace α) (U : Set α) : Prop := @IsClosed α τ U
abbrev IsCompactIn (τ : TopologicalSpace α) (U : Set α) : Prop := @IsCompact α τ U
abbrev DenseIn (τ : TopologicalSpace α) (U : Set α) : Prop := @Dense α τ U
abbrev closureIn (τ : TopologicalSpace α) (U : Set α) : Set α := @closure α τ U
abbrev interiorIn (τ : TopologicalSpace α) (U : Set α) : Set α := @interior α τ U
/-- `τ` is finer than `σ`: every `σ`-open set is `τ`-open (Mathlib's order of topologies). -/
abbrev Finer (τ σ : TopologicalSpace α) : Prop := τ ≤ σ
abbrev HausdorffIn (τ : TopologicalSpace α) : Prop := @T2Space α τ
abbrev CompactIn (τ : TopologicalSpace α) : Prop := @CompactSpace α τ
abbrev ConnectedIn (τ : TopologicalSpace α) : Prop := @ConnectedSpace α τ
abbrev DiscreteIn (τ : TopologicalSpace α) : Prop := @DiscreteTopology α τ

/-! Normed and inner product spaces are over the real numbers; an order is the type's. -/

noncomputable abbrev norm [Norm α] (x : α) : ℝ := ‖x‖
/-- `c • x` for a real number `c`. -/
noncomputable abbrev smul [NormedAddCommGroup α] [NormedSpace ℝ α] (c : ℝ) (x : α) : α := c • x
/-- The inner product, with real values. -/
noncomputable abbrev inner [NormedAddCommGroup α] [InnerProductSpace ℝ α] (x y : α) : ℝ := Inner.inner ℝ x y
/-- The multiple of an element of a module by a scalar of its ring. -/
abbrev smulOf {β : Type} [Ring β] [AddCommGroup α] [Module β α] (c : β) (x : α) : α := c • x
/-- The inner product of an inner product space over the real or the complex numbers, with
values in its scalars. -/
noncomputable abbrev innerOver {β : Type} [RCLike β] [NormedAddCommGroup α] [InnerProductSpace β α] (x y : α) : β :=
  Inner.inner β x y
/-- A complex number, where the compiler asks that the type has one. -/
def complexZero : ℂ := 0
/-- The bracket of a Lie ring. -/
abbrev bracket [LieRing α] (x y : α) : α := ⁅x, y⁆
/-- The join and the meet of two elements of a lattice. -/
abbrev sup [Lattice α] (x y : α) : α := x ⊔ y
abbrev inf [Lattice α] (x y : α) : α := x ⊓ y

/-- The star of an element of a ring with a star (`a^*`). -/
abbrev star [Ring α] [StarRing α] (x : α) : α := Star.star x
abbrev le [LE α] (x y : α) : Prop := x ≤ y
abbrev lt [LT α] (x y : α) : Prop := x < y

/-! A sequence of elements of a type is a function of the numbers that is meant at the
natural numbers, `x 0, x 1, …` (as a sequence of real numbers is in the core): each notion
is Mathlib's of the sequence `fun n : ℕ => x n`, and says nothing of the other values. -/

/-- The sequence converges to `a` (Mathlib's `Filter.Tendsto` along `atTop`). -/
def SeqTendsto [TopologicalSpace α] (x : ℝ → α) (a : α) : Prop :=
  Filter.Tendsto (fun n : ℕ => x (n : ℝ)) Filter.atTop (nhds a)
/-- A Cauchy sequence of a metric space (Mathlib's `CauchySeq`). -/
def IsCauchySeq [MetricSpace α] (x : ℝ → α) : Prop := CauchySeq fun n : ℕ => x (n : ℝ)
/-- The terms of the sequence lie in a ball (Mathlib's `Bornology.IsBounded` of their set). -/
def SeqBounded [MetricSpace α] (x : ℝ → α) : Prop := Bornology.IsBounded (Set.range fun n : ℕ => x (n : ℝ))

/-! The maps between two types are functions `f : α → β`. A homomorphism is one that is the
map of a homomorphism of Mathlib, which is a structure of its own there (`G →* H`). -/

variable {β : Type}

/-- The set of the values of a map (Mathlib's `Set.range`, with the domain first). -/
abbrev range (f : α → β) : Set β := Set.range f
/-- A map of metric spaces that keeps the distances (Mathlib's `Isometry`, which asks for
less than a metric). -/
abbrev IsIsometry [MetricSpace α] [MetricSpace β] (f : α → β) : Prop := Isometry f
/-- A uniformly continuous map of metric spaces (Mathlib's `UniformContinuous`, of the
uniform structures of the metrics). -/
abbrev IsUniformContinuous [MetricSpace α] [MetricSpace β] (f : α → β) : Prop := UniformContinuous f
/-- A linear map between normed spaces over the real numbers (Mathlib's `IsLinearMap ℝ`). -/
abbrev IsLinear [NormedAddCommGroup α] [NormedSpace ℝ α] [NormedAddCommGroup β] [NormedSpace ℝ β]
    (f : α → β) : Prop := IsLinearMap ℝ f
/-! Of the subsets of a module: the ring of the scalars is written out (`IsSubspace K U`),
since no argument names it. -/

/-- A subset that is a submodule: a linear subspace. -/
def IsSubspace (β : Type) [Ring β] [AddCommGroup α] [Module β α] (U : Set α) : Prop :=
  ∃ p : Submodule β α, (p : Set α) = U
/-- The span of a subset, as a set. -/
def spanOf (β : Type) [Ring β] [AddCommGroup α] [Module β α] (s : Set α) : Set α := (Submodule.span β s : Set α)
/-- The elements of a subset are linearly independent. -/
def IsLinearIndep (β : Type) [Ring β] [AddCommGroup α] [Module β α] (s : Set α) : Prop :=
  LinearIndependent β (fun x : s => (x : α))
/-- A basis as a subset: linearly independent, and its span is the whole module. -/
def IsBasis (β : Type) [Ring β] [AddCommGroup α] [Module β α] (s : Set α) : Prop :=
  LinearIndependent β (fun x : s => (x : α)) ∧ Submodule.span β s = ⊤
/-- The dimension of the span of a subset (of the whole module: of the module); `0` where
it is infinite, as Mathlib's `Module.finrank`. -/
noncomputable def dimOf (β : Type) [Ring β] [AddCommGroup α] [Module β α] (s : Set α) : ℝ :=
  (Module.finrank β (Submodule.span β s) : ℝ)
/-- A linear map between two modules over the same ring (Mathlib's `IsLinearMap`). -/
abbrev IsLinearOver {γ : Type} [Ring γ] [AddCommGroup α] [Module γ α] [AddCommGroup β] [Module γ β]
    (f : α → β) : Prop := IsLinearMap γ f
/-- `f` is the map of a homomorphism of monoids. -/
def IsMonoidHom [Monoid α] [Monoid β] (f : α → β) : Prop := ∃ φ : α →* β, ⇑φ = f
/-- `f` is the map of a homomorphism of groups. -/
def IsGroupHom [Group α] [Group β] (f : α → β) : Prop := ∃ φ : α →* β, ⇑φ = f
/-- `f` is the map of a homomorphism of rings. -/
def IsRingHom [Ring α] [Ring β] (f : α → β) : Prop := ∃ φ : α →+* β, ⇑φ = f

/-- `f` is the map of a homomorphism of algebras over the same ring. -/
def IsAlgHom {γ : Type} [CommRing γ] [Ring α] [Algebra γ α] [Ring β] [Algebra γ β] (f : α → β) : Prop :=
  ∃ φ : α →ₐ[γ] β, ⇑φ = f
/-- A subset that is a subalgebra. -/
def IsSubalgebra (β : Type) [CommRing β] [Ring α] [Algebra β α] (U : Set α) : Prop :=
  ∃ S : Subalgebra β α, (S : Set α) = U

/-! Of two types: a relation of the types themselves, which no argument names; both are
written out (`GroupIso G H`). -/

/-- Two groups are isomorphic: there is an isomorphism of groups between them (Mathlib's
`G ≃* H`). -/
def GroupIso (α β : Type) [Group α] [Group β] : Prop := Nonempty (α ≃* β)
/-- Two rings are isomorphic (Mathlib's `R ≃+* S`). -/
def RingIso (α β : Type) [Ring α] [Ring β] : Prop := Nonempty (α ≃+* β)
/-- Two topological spaces are homeomorphic (Mathlib's `X ≃ₜ Y`). -/
def Homeomorphic (α β : Type) [TopologicalSpace α] [TopologicalSpace β] : Prop := Nonempty (α ≃ₜ β)
/-- Two metric spaces are isometric: there is a bijective isometry between them (Mathlib's
`X ≃ᵢ Y`). -/
def Isometric (α β : Type) [MetricSpace α] [MetricSpace β] : Prop := Nonempty (α ≃ᵢ β)
/-- Two modules over the same ring are isomorphic (Mathlib's `V ≃ₗ[K] W`). -/
def LinearIso (α β γ : Type) [Ring γ] [AddCommGroup α] [Module γ α] [AddCommGroup β] [Module γ β] : Prop :=
  Nonempty (α ≃ₗ[γ] β)

/-- Two algebras over the same ring are isomorphic (Mathlib's `A ≃ₐ[K] B`). -/
def AlgIso (α β γ : Type) [CommRing γ] [Ring α] [Algebra γ α] [Ring β] [Algebra γ β] : Prop :=
  Nonempty (α ≃ₐ[γ] β)

end Leanify.Types
