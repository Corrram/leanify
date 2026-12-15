import Mathlib.Order.Atoms
import Mathlib.Order.SuccPred.Limit
import Mathlib.Algebra.Regular.Defs
import Mathlib.Order.Antichain
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.Inseparable
import Mathlib.Topology.UniformSpace.UniformEmbedding
import Mathlib.Order.Cover
import Mathlib.Algebra.Divisibility.Units
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.RingTheory.Bialgebra.Basic
import Mathlib.Order.OmegaCompletePartialOrder
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Metrizable.Basic
import Mathlib.Algebra.Order.Star.Basic
import Mathlib.Algebra.Order.GroupWithZero.Canonical
import Mathlib.Algebra.Order.Monoid.Canonical.Defs
import Mathlib.Order.CompleteBooleanAlgebra
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.IsDiag
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.LinearAlgebra.Matrix.Hadamard
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.VertexCover
import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.Star
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.RingTheory.Polynomial.Content
import Mathlib.Algebra.Polynomial.Mirror
import Mathlib.FieldTheory.SeparableDegree
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.FieldTheory.Separable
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
import Mathlib.Order.Defs.Unbundled
import Mathlib.Topology.Defs.Induced
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.RingTheory.Noetherian.Defs
import Mathlib.RingTheory.Artinian.Module
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Topology.Algebra.Monoid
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
import Mathlib.RingTheory.Coalgebra.Primitive
import Mathlib.LinearAlgebra.Ray
import Mathlib.Order.BooleanAlgebra.Defs
import Mathlib.Order.CompleteLattice.Defs
import Mathlib.MeasureTheory.MeasurableSpace.Defs
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.Algebra.Module.Projective
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Algebra.Algebra.Equiv
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Group.Commutator
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.Ring.Subring.Defs
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.RingTheory.Ideal.Prime
import Mathlib.RingTheory.Nilpotent.Defs
import Mathlib.Algebra.Prime.Defs
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.CharP.Defs
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Defs.Sequences
import Mathlib.Topology.ExtremallyDisconnected
import Mathlib.Topology.Separation.GDelta
import Mathlib.Topology.Sober
import Mathlib.Order.RelClasses
import Mathlib.Topology.UniformSpace.Defs
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Algebra.Ring.BooleanRing
import Mathlib.Order.Lattice
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GCDMonoid.Basic
import Mathlib.Topology.GDelta.Basic
import Mathlib.Algebra.Star.SelfAdjoint
import Mathlib.Topology.Defs.Induced
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.IsLocalHomeomorph
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Order.Max
import Mathlib.Order.SymmDiff
import Mathlib.Analysis.Convex.Extreme
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.InnerProductSpace.Orthogonal
import Mathlib.Combinatorics.Additive.AP.Three.Defs
import Mathlib.Order.SuccPred.Basic
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
-- «SegA3: imports» (after this line)
import Mathlib.Logic.Encodable.Basic
import Mathlib.Basic.Denumerable
import Mathlib.Order.Circular
import Mathlib.Order.JordanHolder
import Mathlib.Order.RelSeries
import Mathlib.Order.KrullDimension
import Mathlib.Order.Heyting.Boundary
import Mathlib.SetTheory.Cardinal.Cofinality.Club
import Mathlib.Order.DirSupClosed
import Mathlib.Order.CountableSupClosed
import Mathlib.Order.SupIndep
import Mathlib.Combinatorics.SetFamily.Intersecting
import Mathlib.Combinatorics.Additive.Dissociation
import Mathlib.Order.Interval.Set.OrdConnectedComponent
import Mathlib.Order.IsNormal
import Mathlib.Order.SemiconjSup
import Mathlib.Data.Set.Equitable
import Mathlib.Basic.Real.Basic
import Mathlib.Logic.Function.Conjugate
import Mathlib.Logic.Relation
import Mathlib.Order.Antisymmetrization
import Mathlib.Order.Comparable
import Mathlib.Order.Heyting.Basic
import Mathlib.Order.ModularLattice
import Mathlib.Order.ConditionallyCompletePartialOrder.Defs
import Mathlib.Order.CompletePartialOrder
import Mathlib.Order.BourbakiWitt
import Mathlib.Order.Ideal
import Mathlib.Order.PFilter
import Mathlib.Order.Irreducible
import Mathlib.Order.Cofinal
import Mathlib.Order.CompactlyGenerated.Basic
import Mathlib.Order.Preorder.Chain
import Mathlib.Order.WellQuasiOrder
import Mathlib.Order.SupClosed
import Mathlib.Order.GaloisConnection.Defs
import Mathlib.Order.ScottContinuity
import Mathlib.Order.OrdContinuous
import Mathlib.Order.WellFoundedSet
import Mathlib.Order.Interval.Set.UnorderedInterval
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Order.Directed
import Mathlib.Order.SuccPred.Archimedean
import Mathlib.Order.Max
import Mathlib.Order.Radical
import Mathlib.Order.BooleanGenerators
import Mathlib.Logic.Function.Const
import Mathlib.Order.Filter.TendstoCofinite
import Mathlib.Order.Northcott
import Mathlib.Order.Filter.Extr
import Mathlib.Order.CompleteLattice.Chain
import Mathlib.Data.Set.Sups
import Mathlib.Combinatorics.Additive.CovBySMul
import Mathlib.Combinatorics.Additive.ApproximateSubgroup
import Mathlib.Combinatorics.Extremal.RuzsaSzemeredi
import Mathlib.Combinatorics.SetFamily.Compression.UV
import Mathlib.Logic.Equiv.Basic
import Mathlib.Logic.Function.Basic
import Mathlib.SetTheory.Cardinal.Cofinality.Enum
import Mathlib.Logic.Function.Coequalizer
-- (the imports of segment A are written above this line; nothing else is written here)
-- «SegB3: imports» (after this line)
import Mathlib.Algebra.Group.Conj
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.Group.SelfInv
import Mathlib.Algebra.Star.StarProjection
import Mathlib.Algebra.Group.Irreducible.Defs
import Mathlib.Algebra.GroupWithZero.Divisibility
import Mathlib.Algebra.Group.EvenFunction
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Algebra.Notation.Support
import Mathlib.Algebra.FiniteSupport.Defs
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Algebra.Order.Group.PosPart
import Mathlib.Algebra.Order.Round
import Mathlib.Algebra.EuclideanDomain.Basic
import Mathlib.Algebra.GCDMonoid.Basic
import Mathlib.Algebra.CharP.MixedCharZero
import Mathlib.Algebra.Order.Kleene
import Mathlib.Algebra.Order.Archimedean.Defs
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Algebra.Lie.Abelian
import Mathlib.Algebra.Lie.Nilpotent
import Mathlib.Algebra.Group.Action.Pretransitive
import Mathlib.Algebra.Group.Action.Faithful
import Mathlib.Algebra.Quandle
import Mathlib.Algebra.Order.Kleene
import Mathlib.Algebra.Order.Quantale
import Mathlib.Algebra.NonAssoc.PreLie.Basic
import Mathlib.Algebra.NonAssoc.LieAdmissible.Defs
import Mathlib.Algebra.Jordan.Basic
import Mathlib.Algebra.Ring.Semireal.Defs
import Mathlib.Algebra.Star.Basic
import Mathlib.Algebra.Torsor.Defs
import Mathlib.Algebra.Module.Injective
import Mathlib.Algebra.Module.FinitePresentation
import Mathlib.Algebra.Module.StablyFree.Basic
import Mathlib.Algebra.Central.Defs
import Mathlib.Algebra.Azumaya.Defs
import Mathlib.Algebra.Lie.Killing
import Mathlib.Algebra.Lie.Semisimple.Defs
import Mathlib.Algebra.Group.Action.Pretransitive
import Mathlib.Algebra.Group.Action.Faithful
import Mathlib.Algebra.Algebra.Spectrum.Quasispectrum
import Mathlib.Algebra.Polynomial.RuleOfSigns
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Algebra.Ring.SumsOfSquares
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Algebra.Ring.Associator
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.Group.Center
import Mathlib.Algebra.Regular.Defs
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.Group.UniqueProds.Basic
import Mathlib.Algebra.Order.AddGroupWithTop
import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.Algebra.Order.GroupWithZero.Defs
import Mathlib.Algebra.Order.Monoid.Unbundled.Defs
import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
import Mathlib.Algebra.Group.Monoid
import Mathlib.Algebra.AffineMonoid.Basic
import Mathlib.Algebra.Order.Module.Defs
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.NoZeroSMulDivisors.Defs
import Mathlib.Algebra.Divisibility.Basic
import Mathlib.Algebra.EuclideanDomain.Defs
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Algebra.Order.Star.Basic
import Mathlib.Algebra.Order.SuccPred
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Algebra.AffineMonoid.Embedding
-- (the imports of segment B are written above this line; nothing else is written here)
-- «SegC3: imports» (after this line)
import Mathlib.Topology.Spectral.Prespectral
import Mathlib.Topology.JacobsonSpace
import Mathlib.Topology.Compactness.CompactlyCoherentSpace
import Mathlib.Topology.Perfect
import Mathlib.Topology.Spectral.Basic
import Mathlib.Topology.Homotopy.LocallyContractible
import Mathlib.Topology.NoetherianSpace
import Mathlib.Topology.Compactness.CompactlyGeneratedSpace
import Mathlib.Topology.UniformSpace.DiscreteUniformity
import Mathlib.Topology.UniformSpace.Ultra.Basic
import Mathlib.Topology.Algebra.IsUniformGroup.Defs
import Mathlib.Topology.MetricSpace.Algebra
import Mathlib.Topology.Algebra.IsOpenUnits
import Mathlib.Topology.Algebra.Star
import Mathlib.Topology.Order.Priestley
import Mathlib.Topology.Order.LawsonTopology
import Mathlib.Topology.Algebra.UniformField
import Mathlib.MeasureTheory.Order.Lattice
import Mathlib.Topology.Bornology.BoundedOperation
import Mathlib.Analysis.Normed.Group.AddTorsor
import Mathlib.Analysis.Convex.StrictConvexSpace
import Mathlib.Analysis.Convex.Uniform
import Mathlib.Analysis.InnerProductSpace.OfNorm
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.CStarAlgebra.Basic
import Mathlib.Topology.Algebra.ProperAction.Basic
import Mathlib.Topology.MetricSpace.IsometricSMul
import Mathlib.Dynamics.Minimal
import Mathlib.Dynamics.Transitive
import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Topology.Separation.SeparatedNhds
import Mathlib.Topology.MetricSpace.MetricSeparated
import Mathlib.Topology.Algebra.TopologicallyNilpotent
import Mathlib.Topology.Maps.Strict.Basic
import Mathlib.Topology.SeparatedMap
import Mathlib.Topology.Baire.BaireMeasurable
import Mathlib.Analysis.Convex.Star
import Mathlib.Analysis.Convex.Strict
import Mathlib.Analysis.LocallyConvex.Basic
import Mathlib.Topology.Bornology.Absorbs
import Mathlib.Analysis.Convex.Gauge
import Mathlib.Topology.DiscreteSubset
import Mathlib.Topology.Compactness.CountablyCompact
import Mathlib.Topology.Sequences
import Mathlib.Topology.UniformSpace.Cauchy
import Mathlib.Topology.Constructible
import Mathlib.Topology.NhdsKer
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Maps.OpenQuotient
import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.DenseEmbedding
import Mathlib.Topology.EMetricSpace.Lipschitz
import Mathlib.Topology.Spectral.Hom
import Mathlib.Topology.Metrizable.CompletelyMetrizable
import Mathlib.Topology.Algebra.Field
import Mathlib.Topology.Algebra.Nonarchimedean.Basic
import Mathlib.Topology.Order.LowerUpperTopology
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Topology.AlexandrovDiscrete
import Mathlib.Topology.QuasiSeparated
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Order.Lattice
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.MeasureTheory.MeasurableSpace.CountablyGenerated
import Mathlib.MeasureTheory.Group.Arithmetic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Topology.Order.Cadlag
import Mathlib.Topology.Algebra.Support
import Mathlib.Topology.CantorBendixson
import Mathlib.Topology.TietzeExtension
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Algebra.Order.UpperLower
import Mathlib.Topology.Order.Bornology
import Mathlib.Topology.Algebra.Group.Defs
import Mathlib.Topology.Compactness.DeltaGeneratedSpace
import Mathlib.Topology.SmallInductiveDimension
import Mathlib.Topology.MetricSpace.Infsep
import Mathlib.Topology.Order.LeftRightLim
import Mathlib.Topology.EMetricSpace.BoundedVariation
import Mathlib.Topology.EMetricSpace.VariationOnFromTo
import Mathlib.Topology.LocallyClosed
import Mathlib.Topology.Order.ScottTopology
import Mathlib.Topology.Algebra.Module.ModuleTopology
import Mathlib.Topology.Algebra.LinearTopology
import Mathlib.Topology.Order.HullKernel
import Mathlib.Topology.Algebra.ProperConstSMul
import Mathlib.Topology.Algebra.UniformMulAction
import Mathlib.Topology.Algebra.Group.Torsor
import Mathlib.Topology.Homotopy.HSpaces
import Mathlib.Topology.Order.LocalExtr
import Mathlib.Topology.Semicontinuity.Defs
import Mathlib.Topology.LocallyFinsupp
import Mathlib.Topology.OmegaCompletePartialOrder
-- (the imports of segment C are written above this line; nothing else is written here)
-- «SegD3: imports» (after this line)
import Mathlib.FieldTheory.Differential.Basic
import Mathlib.FieldTheory.FinTrdeg
import Mathlib.FieldTheory.Galois.Abelian
import Mathlib.FieldTheory.Minpoly.IsConjRoot
import Mathlib.GroupTheory.CommutingProbability
import Mathlib.GroupTheory.Complement
import Mathlib.GroupTheory.Coset.Basic
import Mathlib.GroupTheory.Coxeter.Basic
import Mathlib.GroupTheory.DoubleCoset
import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.GroupTheory.SpecificGroups.KleinFour
import Mathlib.GroupTheory.Torsion
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.ModelTheory.Arithmetic.Presburger.Semilinear.Defs
import Mathlib.NumberTheory.NumberField.CMField
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.House
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.NumberField.Units.Basic
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
import Mathlib.NumberTheory.NumberField.Units.Regulator
import Mathlib.RingTheory.Algebraic.StronglyTranscendental
import Mathlib.RingTheory.Bialgebra.Primitive
import Mathlib.RingTheory.Binomial
import Mathlib.RingTheory.Derivation.DifferentialRing
import Mathlib.RingTheory.Etale.StandardEtale
import Mathlib.RingTheory.FiniteLength
import Mathlib.RingTheory.Ideal.GoingDown
import Mathlib.RingTheory.Ideal.HasGoingUp
import Mathlib.RingTheory.IntegralClosure.IsIntegral.AlmostIntegral
import Mathlib.RingTheory.KrullDimension.Basic
import Mathlib.RingTheory.Lasker
import Mathlib.RingTheory.Nilpotent.GeometricallyReduced
import Mathlib.RingTheory.SimpleModule.Isotypic
import Mathlib.RingTheory.Smooth.StandardSmooth
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.PicardGroup
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.InvariantBasisNumber
import Mathlib.RingTheory.OrzechProperty
import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic
import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.Jacobson.Semiprimary
import Mathlib.RingTheory.Henselian
import Mathlib.FieldTheory.IsRealClosed.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.GroupTheory.IsPerfect
import Mathlib.GroupTheory.SpecificGroups.ZGroup
import Mathlib.GroupTheory.ResiduallyFinite
import Mathlib.GroupTheory.SpecificGroups.VirtuallyCyclic
import Mathlib.GroupTheory.Subgroup.Simple
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.Finiteness
import Mathlib.GroupTheory.Exponent
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.RingTheory.Multiplicity
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.RingTheory.Ideal.Nonunits
import Mathlib.GroupTheory.GroupAction.Blocks
import Mathlib.GroupTheory.GroupAction.Primitive
import Mathlib.LinearAlgebra.Matrix.Permanent
import Mathlib.RingTheory.Polynomial.Wronskian
import Mathlib.RingTheory.Polynomial.ScaleRoots
import Mathlib.RingTheory.Polynomial.IntegralNormalization
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.RingTheory.IntegralClosure.Algebra.Defs
import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.FinitePresentation
import Mathlib.RingTheory.EssentialFiniteness
import Mathlib.RingTheory.Unramified.Basic
import Mathlib.RingTheory.Smooth.Basic
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.QuasiFinite.Basic
import Mathlib.RingTheory.Algebraic.Defs
import Mathlib.FieldTheory.PurelyInseparable.Basic
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.Normal.Defs
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.RingTheory.Coalgebra.GroupLike
import Mathlib.FieldTheory.SeparableDegree
import Mathlib.FieldTheory.SeparableClosure
import Mathlib.RingTheory.Valuation.ValuativeRel.Basic
import Mathlib.GroupTheory.Divisible
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.Algebra.Module.Injective
import Mathlib.RingTheory.RingHom.OpenImmersion
import Mathlib.FieldTheory.PurelyInseparable.Exponent
import Mathlib.FieldTheory.Differential.Liouville
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.FieldTheory.TranscendentalSeparable
import Mathlib.RingTheory.TotallySplit
import Mathlib.Algebra.Algebra.Epi
import Mathlib.Algebra.Algebra.Spectrum.Basic
import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity
import Mathlib.Algebra.QuadraticAlgebra.Discriminant
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.RingTheory.AlgebraicIndependent.Defs
import Mathlib.Algebra.Lie.Engel
import Mathlib.Algebra.Lie.Solvable
-- (the imports of segment D are written above this line; nothing else is written here)
-- «SegE3: imports» (after this line)
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Combinatorics.SimpleGraph.Cayley
import Mathlib.Combinatorics.SimpleGraph.Circulant
import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Combinatorics.SimpleGraph.Triangle.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.EdgeConnectivity
import Mathlib.Combinatorics.SimpleGraph.UniversalVerts
import Mathlib.Combinatorics.SimpleGraph.Diam
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Combinatorics.SimpleGraph.Operations
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Charpoly.Disc
import Mathlib.LinearAlgebra.Matrix.HadamardMatrix
import Mathlib.LinearAlgebra.Matrix.Determinant.TotallyUnimodular
import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
import Mathlib.LinearAlgebra.Matrix.Orthogonal
import Mathlib.LinearAlgebra.Matrix.Swap
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.Polynomial.EraseLead
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Algebra.Polynomial.CancelLeads
import Mathlib.Algebra.Polynomial.Degree.TrailingDegree
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.Polynomial.Bernstein
import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.LinearAlgebra.AnnihilatingPolynomial
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.Analysis.Polynomial.Norm
import Mathlib.RingTheory.Polynomial.Dickson
import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.Combinatorics.SimpleGraph.Tutte
import Mathlib.Combinatorics.SimpleGraph.Partition
import Mathlib.Combinatorics.SimpleGraph.Extremal.Basic
import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
import Mathlib.Combinatorics.SimpleGraph.Extremal.TuranDensity
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.RowCol
import Mathlib.LinearAlgebra.Matrix.ElementaryRowOperations
import Mathlib.LinearAlgebra.Matrix.SesquilinearForm
import Mathlib.RingTheory.Polynomial.HilbertPoly
import Mathlib.Dynamics.Newton
import Mathlib.RingTheory.Polynomial.SeparableDegree
import Mathlib.Algebra.Polynomial.UnitTrinomial
import Mathlib.LinearAlgebra.Matrix.Echelon.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.TotallyNonneg
import Mathlib.Algebra.Polynomial.Smeval
import Mathlib.LinearAlgebra.Matrix.Circulant
-- (the imports of segment E are written above this line; nothing else is written here)
-- «SegF3: imports» (after this line)
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.Analysis.LocallyConvex.Montel
import Mathlib.Analysis.LocallyConvex.Bounded
import Mathlib.MeasureTheory.Order.Lattice
import Mathlib.MeasureTheory.Group.Arithmetic
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.Geometry.Diffeology.Basic
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Geometry.Euclidean.Sphere.Basic
import Mathlib.Analysis.Convex.Between
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.LocallyConvex.AbsConvex
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Analysis.Convex.AmpleSet
import Mathlib.Analysis.Convex.Join
import Mathlib.Analysis.LocallyConvex.BalancedCoreHull
import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.Analysis.Convex.Exposed
import Mathlib.Analysis.Convex.Extreme
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Analysis.Calculus.TangentCone.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Conformal.NormedSpace
import Mathlib.Analysis.Distribution.TemperateGrowth
import Mathlib.Geometry.Euclidean.Inversion.Basic
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Analysis.Normed.Algebra.Exponential
-- (the imports of segment F are written above this line; nothing else is written here)
-- «SegA: imports» (after this line)
import Mathlib.Analysis.Convex.Side
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.Geometry.Euclidean.PerpBisector
import Mathlib.RepresentationTheory.Character
import Mathlib.RepresentationTheory.Irreducible
import Mathlib.RepresentationTheory.Semisimple
import Mathlib.RepresentationTheory.Coinvariants
import Mathlib.RepresentationTheory.Stabilizer
import Mathlib.RepresentationTheory.Submodule
import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
import Mathlib.RingTheory.Support
import Mathlib.RingTheory.Flat.Rank
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.FieldTheory.RatFunc.Degree
import Mathlib.FieldTheory.Laurent
import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.LinearAlgebra.TensorAlgebra.Basic
import Mathlib.Algebra.FreeAlgebra
import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
import Mathlib.LinearAlgebra.CliffordAlgebra.SpinGroup
import Mathlib.LinearAlgebra.CliffordAlgebra.Even
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.FieldTheory.PerfectClosure
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.NumberTheory.Padics.MahlerBasis
import Mathlib.RingTheory.WittVector.Frobenius
import Mathlib.RingTheory.WittVector.InitTail
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.FractionalIdeal.Norm
import Mathlib.RingTheory.DedekindDomain.Ideal.Basic
import Mathlib.Order.Hom.CompleteLattice
import Mathlib.Order.Hom.BoundedLattice
import Mathlib.Algebra.Ring.CentroidHom
import Mathlib.GroupTheory.GroupAction.Hom
import Mathlib.RingTheory.Bialgebra.Hom
import Mathlib.RingTheory.GradedAlgebra.RingHom
import Mathlib.LinearAlgebra.QuadraticForm.Isometry
import Mathlib.LinearAlgebra.LinearPMap
import Mathlib.RepresentationTheory.Intertwining
import Mathlib.Analysis.InnerProductSpace.LinearPMap
import Mathlib.Topology.Algebra.Module.LinearPMap
import Mathlib.RingTheory.IsAdjoinRoot
import Mathlib.MeasureTheory.Measure.Haar.MulEquivHaarChar
import Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.AlgebraicGeometry.Fiber
import Mathlib.AlgebraicGeometry.SpreadingOut
import Mathlib.CategoryTheory.RepresentedBy
import Mathlib.CategoryTheory.Quotient
import Mathlib.CategoryTheory.Shift.Quotient
import Mathlib.CategoryTheory.Sites.IsSheafFor
import Mathlib.CategoryTheory.CofilteredSystem
import Mathlib.AlgebraicTopology.ModelCategory.LeftHomotopy
import Mathlib.AlgebraicTopology.ModelCategory.RightHomotopy
import Mathlib.Algebra.Homology.Embedding.Extend
import Mathlib.Algebra.Homology.Embedding.Restriction
import Mathlib.Algebra.Homology.Embedding.StupidTrunc
import Mathlib.Algebra.Homology.Embedding.TruncLE
import Mathlib.Algebra.Homology.Embedding.ExtendHomology
import Mathlib.Algebra.Homology.Embedding.Boundary
import Mathlib.AlgebraicGeometry.Over
import Mathlib.AlgebraicGeometry.Birational.RationalMap
import Mathlib.AlgebraicGeometry.Birational.Dominant
import Mathlib.AlgebraicGeometry.Birational.Composition
import Mathlib.AlgebraicGeometry.Birational.Birational
import Mathlib.CategoryTheory.Monoidal.Closed.InternalCurrying
import Mathlib.Algebra.Homology.HomotopyFiber
import Mathlib.Algebra.Homology.HomotopyCategory.MappingCocone
import Mathlib.Algebra.Homology.Bifunctor
import Mathlib.Algebra.Homology.BifunctorShift
import Mathlib.Algebra.Homology.Monoidal
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.Algebra.Homology.Homotopy
import Mathlib.Algebra.Homology.Single
import Mathlib.Algebra.Homology.HomotopyCofiber
import Mathlib.Algebra.Homology.HomotopyCategory.MappingCone
import Mathlib.Algebra.Homology.HomotopyCategory.Shift
import Mathlib.Algebra.Homology.Embedding.CochainComplex
import Mathlib.Algebra.Homology.CochainComplexPlus
import Mathlib.Algebra.Homology.Additive
import Mathlib.Data.EReal.Basic
import Mathlib.Data.EReal.Inv
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
import Mathlib.Analysis.SpecialFunctions.Log.ERealExp
import Mathlib.Analysis.Asymptotics.ExpGrowth
import Mathlib.NumberTheory.LSeries.Convergence
import Mathlib.Dynamics.TopologicalEntropy.CoverEntropy
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.Complex.ValueDistribution.CharacteristicFunction
import Mathlib.Analysis.Complex.ValueDistribution.LogCounting.Basic
import Mathlib.Analysis.Complex.ValueDistribution.Proximity.Basic
import Mathlib.Probability.Process.Stopping
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Combinatorics.SimpleGraph.LineGraph
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.Algebra.MvPolynomial.Expand
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Supported
import Mathlib.FieldTheory.Finite.Polynomial
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
import Mathlib.CategoryTheory.Monoidal.Bimon_
import Mathlib.CategoryTheory.Monoidal.Cartesian.Normal
import Mathlib.CategoryTheory.CopyDiscardCategory.Widesubcategory
import Mathlib.CategoryTheory.ObjectProperty.FunctorCategory.PreservesLimits
import Mathlib.CategoryTheory.Localization.Bifunctor
import Mathlib.CategoryTheory.Subobject.Limits
import Mathlib.CategoryTheory.Monoidal.Arrow
import Mathlib.CategoryTheory.Subobject.Lattice
import Mathlib.CategoryTheory.Comma.Over.Pullback
import Mathlib.CategoryTheory.Abelian.Pseudoelements
import Mathlib.CategoryTheory.MorphismProperty.Comma
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Convex.EGauge
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Analysis.LConvolution
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Distributions.Cauchy
import Mathlib.Probability.Distributions.Exponential
import Mathlib.Probability.Distributions.Gamma
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Topology.MetricSpace.CoveringExponent
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Analysis.Oscillation
import Mathlib.RingTheory.Length
import Mathlib.RingTheory.KrullDimension.Module
import Mathlib.Topology.KrullDimension
import Mathlib.RingTheory.OrderOfVanishing.Basic
import Mathlib.Topology.MetricSpace.CoveringNumbers
import Mathlib.Order.Height
import Mathlib.GroupTheory.Order.Min
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Data.Set.Card
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Girth
import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
import Mathlib.Topology.EMetricSpace.Diam
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.RingTheory.MvPowerSeries.Basic
import Mathlib.RingTheory.MvPowerSeries.Equiv
import Mathlib.RingTheory.MvPowerSeries.Order
import Mathlib.RingTheory.MvPowerSeries.Trunc
import Mathlib.RingTheory.MvPowerSeries.Inverse
import Mathlib.RingTheory.MvPowerSeries.Expand
import Mathlib.RingTheory.MvPowerSeries.Derivative
import Mathlib.RingTheory.MvPowerSeries.GaussNorm
import Mathlib.RingTheory.MvPowerSeries.Restricted
import Mathlib.RingTheory.MvPowerSeries.Substitution
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.CategoryTheory.Sites.Canonical
import Mathlib.AlgebraicGeometry.Geometrically.Integral
import Mathlib.AlgebraicGeometry.Geometrically.Irreducible
import Mathlib.AlgebraicGeometry.Geometrically.Reduced
import Mathlib.AlgebraicGeometry.Geometrically.Connected
import Mathlib.AlgebraicTopology.Quasicategory.Basic
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Algebra.Category.Ring.Basic
import Mathlib.Topology.Category.TopCat.Basic
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.Integral
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.Morphisms.Preimmersion
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyInjective
import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
import Mathlib.AlgebraicGeometry.Morphisms.WeaklyEtale
import Mathlib.AlgebraicGeometry.Morphisms.SurjectiveOnStalks
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import Mathlib.AlgebraicGeometry.Morphisms.LocalIso
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.Artinian
import Mathlib.AlgebraicGeometry.QuasiAffine
import Mathlib.CategoryTheory.Products.Basic
import Mathlib.CategoryTheory.Adjunction.Evaluation
import Mathlib.RingTheory.PowerSeries.Restricted
import Mathlib.RingTheory.PowerSeries.GaussNorm
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.NumberTheory.Bernoulli
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.Topology.ApproximateUnit
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Algebra.Module.Torsion.PrimaryComponent
import Mathlib.RingTheory.Localization.InvSubmonoid
import Mathlib.RingTheory.Localization.LocalizationLocalization
import Mathlib.RingTheory.Ideal.IsAugmentation
import Mathlib.LinearAlgebra.Transvection.Generation
import Mathlib.NumberTheory.HeckeRing.Defs
import Mathlib.Topology.Algebra.Algebra
import Mathlib.Topology.Algebra.NonUnitalAlgebra
import Mathlib.RingTheory.Etale.Locus
import Mathlib.RingTheory.Smooth.Locus
import Mathlib.RingTheory.ZariskisMainTheorem
import Mathlib.RingTheory.LocalRing.ResidueField.Separable
import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
import Mathlib.RingTheory.Ideal.Oka
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Order.Filter.Cocardinal
import Mathlib.Order.Filter.Map
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.Algebra.Homology.ShortComplex.Abelian
import Mathlib.Algebra.Homology.ImageToKernel
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
import Mathlib.CategoryTheory.Limits.Shapes.KernelPair
import Mathlib.Data.DFinsupp.NeLocus
import Mathlib.Data.Finsupp.NeLocus
import Mathlib.Data.Sym.Sym2.Order
import Mathlib.CategoryTheory.Monad.Monadicity
import Mathlib.CategoryTheory.Monad.Comonadicity
import Mathlib.CategoryTheory.Adjunction.AdjointFunctorTheorems
import Mathlib.CategoryTheory.Functor.KanExtension.Preserves
import Mathlib.CategoryTheory.Abelian.EpiWithInjectiveKernel
import Mathlib.CategoryTheory.MorphismProperty.TransfiniteComposition
import Mathlib.CategoryTheory.ObjectProperty.FiniteLimits
import Mathlib.CategoryTheory.ObjectProperty.Orthogonal
import Mathlib.CategoryTheory.ObjectProperty.InheritedFromHom
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
import Mathlib.CategoryTheory.Localization.Predicate
import Mathlib.CategoryTheory.FiberedCategory.Fibered
import Mathlib.CategoryTheory.Functor.Derived.PointwiseRightDerived
import Mathlib.CategoryTheory.Functor.Derived.PointwiseLeftDerived
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.LinearAlgebra.Alternating.Basic
import Mathlib.Analysis.Normed.Module.Multilinear.Basic
import Mathlib.LinearAlgebra.QuadraticForm.IsometryEquiv
import Mathlib.Algebra.Polynomial.DenomsClearable
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.Order.OrderIsoNat
import Mathlib.LinearAlgebra.SesquilinearForm.Basic
import Mathlib.LinearAlgebra.BilinearForm.IsometryEquiv
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Normed.Unbundled.SeminormFromConst
import Mathlib.MeasureTheory.Group.ModularCharacter
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.CategoryTheory.Monoidal.PushoutProduct
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks
import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers
import Mathlib.CategoryTheory.Limits.Shapes.Terminal
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.CategoryTheory.Limits.Preserves.Limits
import Mathlib.CategoryTheory.Limits.Constructions.BinaryProducts
import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms
import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.ProdComparison
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts
import Mathlib.CategoryTheory.Limits.Shapes.Kernels
import Mathlib.CategoryTheory.Limits.Constructions.ZeroObjects
import Mathlib.GroupTheory.Frattini
import Mathlib.Algebra.Group.Subgroup.Even
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.Ideal.Pure
import Mathlib.GroupTheory.Subgroup.Saturated
import Mathlib.RingTheory.PowerSeries.WeierstrassPreparation
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.CategoryTheory.Whiskering
import Mathlib.CategoryTheory.Functor.Category
import Mathlib.CategoryTheory.Limits.HasLimits
import Mathlib.CategoryTheory.Limits.Preserves.Filtered
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Group.Defs
import Mathlib.Dynamics.Ergodic.Action.Basic
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Probability.Distributions.Gaussian.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
import Mathlib.Probability.Moments.IntegrableExpMul
import Mathlib.Probability.Moments.ComplexMGF
import Mathlib.Probability.Density
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Probability.Independence.Process.HasIndepIncrements.Basic
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Dynamics.Ergodic.Conservative
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.MeasureTheory.Measure.WithDensityFinite
import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
import Mathlib.MeasureTheory.Measure.Decomposition.Exhaustion
import Mathlib.Data.Multiset.Sort
import Mathlib.Data.Multiset.Basic
import Mathlib.Data.List.Shortlex
import Mathlib.InformationTheory.Coding.UniquelyDecodable
import Mathlib.InformationTheory.Coding.PrefixFree
import Mathlib.Data.Multiset.DershowitzManna
import Mathlib.CategoryTheory.MorphismProperty.Limits
import Mathlib.CategoryTheory.ObjectProperty.LimitsOfShape
import Mathlib.CategoryTheory.ObjectProperty.ColimitsOfShape
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
import Mathlib.CategoryTheory.Limits.Shapes.SplitEqualizer
import Mathlib.CategoryTheory.Limits.Shapes.SplitCoequalizer
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.BicartesianSq
import Mathlib.CategoryTheory.Limits.VanKampen
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Equifibered
import Mathlib.CategoryTheory.Limits.Shapes.Biproducts
import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.BinaryProducts
import Mathlib.CategoryTheory.Limits.Shapes.Diagonal
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Assoc
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Pasting
import Mathlib.Algebra.Homology.ShortComplex.LeftHomology
import Mathlib.Algebra.Homology.ShortComplex.RightHomology
import Mathlib.AlgebraicTopology.ModelCategory.CategoryWithCofibrations
import Mathlib.AlgebraicTopology.ModelCategory.Bifibrant
import Mathlib.CategoryTheory.Localization.Monoidal.Basic
import Mathlib.CategoryTheory.Monoidal.Widesubcategory
import Mathlib.CategoryTheory.MorphismProperty.Composition
import Mathlib.CategoryTheory.MorphismProperty.Factorization
import Mathlib.CategoryTheory.MorphismProperty.WeakFactorizationSystem
import Mathlib.CategoryTheory.MorphismProperty.Descent
import Mathlib.CategoryTheory.MorphismProperty.Basic
import Mathlib.CategoryTheory.MorphismProperty.Retract
import Mathlib.CategoryTheory.ObjectProperty.Basic
import Mathlib.CategoryTheory.MorphismProperty.Representable
import Mathlib.CategoryTheory.Abelian.SerreClass.Basic
import Mathlib.CategoryTheory.ObjectProperty.EpiMono
import Mathlib.CategoryTheory.ObjectProperty.Extensions
import Mathlib.CategoryTheory.ObjectProperty.Kernels
import Mathlib.CategoryTheory.ObjectProperty.ContainsZero
import Mathlib.CategoryTheory.ObjectProperty.Retract
import Mathlib.CategoryTheory.Monoidal.Subcategory
import Mathlib.CategoryTheory.Generator.StrongGenerator
import Mathlib.CategoryTheory.Triangulated.Subcategory
import Mathlib.CategoryTheory.Abelian.SerreClass.MorphismProperty
import Mathlib.CategoryTheory.ObjectProperty.Local
import Mathlib.CategoryTheory.Localization.Bousfield
import Mathlib.CategoryTheory.CopyDiscardCategory.Deterministic
import Mathlib.CategoryTheory.Abelian.Images
import Mathlib.CategoryTheory.Functor.Derived.RightDerived
import Mathlib.CategoryTheory.Functor.Derived.LeftDerived
import Mathlib.CategoryTheory.ExtremalEpi
import Mathlib.CategoryTheory.ObjectProperty.FiniteProducts
import Mathlib.CategoryTheory.ObjectProperty.Shift
import Mathlib.CategoryTheory.Shift.Localization
import Mathlib.RingTheory.Perfection
import Mathlib.RingTheory.Frobenius
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.Topology.DerivedSet
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Logic.Equiv.PartialEquiv
import Mathlib.Topology.OpenPartialHomeomorph.Defs
import Mathlib.Topology.PartialHomeomorph.Defs
import Mathlib.Topology.OpenPartialHomeomorph.IsImage
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.CategoryTheory.Preadditive.Projective.Preserves
import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
import Mathlib.CategoryTheory.IsoCat
import Mathlib.CategoryTheory.Monoidal.Closed.Ideal
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Biproducts
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.Probability.Moments.Basic
import Mathlib.Algebra.Polynomial.SumIteratedDerivative
import Mathlib.FieldTheory.NormalizedTrace
import Mathlib.NumberTheory.GaussSum
import Mathlib.NumberTheory.JacobiSum.Basic
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.NumberTheory.MulChar.Basic
import Mathlib.Algebra.Order.AbsoluteValue.Euclidean
import Mathlib.CategoryTheory.Monoidal.Functor
import Mathlib.CategoryTheory.Adjunction.Reflective
import Mathlib.CategoryTheory.Monad.Adjunction
import Mathlib.CategoryTheory.Limits.Creates
import Mathlib.CategoryTheory.Limits.Preserves.Creates.Finite
import Mathlib.CategoryTheory.Limits.Preserves.Finite
import Mathlib.CategoryTheory.Functor.KanExtension.Dense
import Mathlib.CategoryTheory.Functor.Flat
import Mathlib.CategoryTheory.EffectiveEpi.Preserves
import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
import Mathlib.CategoryTheory.Limits.Constructions.EventuallyConstant
import Mathlib.CategoryTheory.Limits.Preserves.Basic
import Mathlib.CategoryTheory.Functor.KanExtension.Basic
import Mathlib.CategoryTheory.Functor.KanExtension.Pointwise
import Mathlib.CategoryTheory.Shift.CommShift
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.List.Defs
import Mathlib.GroupTheory.Perm.List
import Mathlib.Data.List.Rotate
import Mathlib.Data.List.Duplicate
import Mathlib.Data.List.Palindrome
import Mathlib.RingTheory.Regular.RegularSequence
import Mathlib.Data.List.Cycle
import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.Data.List.Sublists
import Mathlib.Algebra.BigOperators.Group.List.Defs
import Mathlib.Algebra.Polynomial.CoeffList
import Mathlib.Data.List.PeriodicityLemma
import Mathlib.Data.List.SignVariations
import Mathlib.Data.List.DropRight
import Mathlib.Data.Multiset.AddSub
import Mathlib.Data.Multiset.Defs
import Mathlib.Data.Multiset.UnionInter
import Mathlib.Data.Multiset.ZeroCons
import Mathlib.Data.Multiset.MapFold
import Mathlib.Data.Multiset.Count
import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors
import Mathlib.Data.Multiset.Dedup
import Mathlib.Data.Multiset.Replicate
import Mathlib.Data.Multiset.FinsetOps
import Mathlib.Data.Multiset.Powerset
import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
import Mathlib.Algebra.GCDMonoid.Multiset
import Mathlib.Data.Multiset.Lattice
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Data.List.Intervals
import Mathlib.Data.Nat.BitIndices
import Mathlib.Data.Nat.Fib.Zeckendorf
import Mathlib.AlgebraicTopology.SimplexCategory.GeneratorsRelations.NormalForms
import Mathlib.Data.Multiset.Range
import Mathlib.Combinatorics.Enumerative.Bell
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.RingTheory.PowerSeries.Log
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.Analysis.Normed.Group.Hom
import Mathlib.Analysis.AbsoluteValue.Equivalence
import Mathlib.LinearAlgebra.Semisimple
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Order.FixedPoints
import Mathlib.RingTheory.RingHom.StandardSmooth
import Mathlib.RingTheory.Valuation.Basic
import Mathlib.RingTheory.Valuation.RankOne
import Mathlib.RingTheory.Valuation.Discrete.Basic
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Determinant
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Defs
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.RingTheory.RingHom.Flat
import Mathlib.RingTheory.RingHom.Smooth
import Mathlib.RingTheory.SurjectiveOnStalks
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import Mathlib.Topology.Homotopy.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.RingTheory.Norm.Defs
import Mathlib.RingTheory.Trace.Defs
import Mathlib.RingTheory.Coalgebra.Basic
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.LinearAlgebra.Projection
import Mathlib.Order.PartialSups
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.Data.Matrix.Diagonal
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Algebra.Polynomial.HasseDeriv
import Mathlib.RingTheory.RingHom.FaithfullyFlat
import Mathlib.RingTheory.RingHom.Unramified
import Mathlib.RingTheory.RingHom.QuasiFinite
import Mathlib.Analysis.Normed.Module.ContinuousInverse
import Mathlib.Algebra.Module.LinearMap.FiniteRange
import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
import Mathlib.Algebra.Lie.Ideal
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.RingTheory.RingHom.Etale
import Mathlib.RingTheory.RingHom.PurelyInseparable
import Mathlib.RingTheory.RootsOfUnity.Basic
import Mathlib.Topology.MetricSpace.Antilipschitz
import Mathlib.Topology.MetricSpace.HolderNorm
import Mathlib.Topology.MetricSpace.Holder
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Analysis.SpecialFunctions.ArithmeticGeometricMean
import Mathlib.LinearAlgebra.LinearDisjoint
import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
import Mathlib.Analysis.Asymptotics.SuperpolynomialDecay
import Mathlib.RingTheory.Conductor
import Mathlib.RingTheory.FractionalIdeal.Basic
import Mathlib.GroupTheory.IsSubnormal
import Mathlib.RingTheory.Polynomial.ContentIdeal
import Mathlib.RingTheory.Polynomial.Eisenstein.Distinguished
import Mathlib.FieldTheory.IsPerfectClosure
import Mathlib.Analysis.Convex.DoublyStochasticMatrix
import Mathlib.LinearAlgebra.Matrix.Stochastic
import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.GroupTheory.Focal
import Mathlib.Algebra.Group.Submonoid.Saturation
import Mathlib.Order.RelIso.Basic
import Mathlib.Algebra.Star.StarAlgHom
import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
import Mathlib.Topology.Algebra.ContinuousAffineEquiv
import Mathlib.Topology.UniformSpace.Equiv
import Mathlib.Topology.MetricSpace.DilationEquiv
import Mathlib.Algebra.Order.Hom.Ring
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Algebra.Module.Equiv.Defs
import Mathlib.Algebra.Ring.Equiv
import Mathlib.Topology.Algebra.Module.Equiv
import Mathlib.Order.Hom.Basic
import Mathlib.LinearAlgebra.Transvection.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Order.Filter.Defs
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.Cofinite
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.Bornology.Basic
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Mathlib.Algebra.Group.Submonoid.Basic
import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.Algebra.GroupWithZero.NonZeroDivisors
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Defs
import Mathlib.Algebra.Star.Unitary
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.RingTheory.Ideal.Defs
import Mathlib.GroupTheory.OreLocalization.OreSet
import Mathlib.Algebra.Lie.CartanSubalgebra
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Localization.Defs
import Mathlib.Data.Set.Restrict
import Mathlib.Order.RelIso.Set
import Mathlib.Order.Filter.EventuallyConst
import Mathlib.MeasureTheory.MeasurableSpace.MeasurablyGenerated
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.SmallSets
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Algebra.Ring.Subsemiring.Basic
import Mathlib.Algebra.Group.Subsemigroup.Basic
import Mathlib.RingTheory.NonUnitalSubring.Basic
import Mathlib.RingTheory.NonUnitalSubsemiring.Basic
import Mathlib.Algebra.Lie.Subalgebra
import Mathlib.Algebra.Group.Submonoid.Membership
import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.RingTheory.Nilpotent.Lemmas
import Mathlib.RingTheory.Jacobson.Radical
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.GroupTheory.GroupAction.FixingSubgroup
import Mathlib.GroupTheory.Commensurable
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Finiteness.Cofinite
import Mathlib.LinearAlgebra.SModEq.Basic
import Mathlib.Algebra.Module.SpanRank
import Mathlib.RingTheory.Adjoin.FG
import Mathlib.RingTheory.Ideal.Height
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.Order.LiminfLimsup
import Mathlib.RingTheory.Unramified.Locus
import Mathlib.Algebra.Lie.Normalizer
import Mathlib.Algebra.Lie.EngelSubalgebra
import Mathlib.GroupTheory.Submonoid.Centralizer
import Mathlib.RingTheory.Ideal.IsPrimary
import Mathlib.RingTheory.IsPrimary
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
import Mathlib.RingTheory.Ideal.Over
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Order.Filter.Subsingleton
import Mathlib.Order.Filter.ZeroAndBoundedAtFilter
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import Mathlib.Topology.Algebra.Module.Complement
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.NumberTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.Ideal.Colon
import Mathlib.Analysis.Normed.Field.UnitBall
import Mathlib.GroupTheory.Submonoid.Inverses
import Mathlib.GroupTheory.MonoidLocalization.Basic
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.RingTheory.AdicCompletion.Basic
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Ideal.AssociatedPrime.Basic
import Mathlib.Algebra.Order.Monoid.Submonoid
import Mathlib.Topology.Algebra.Nonarchimedean.Bases
import Mathlib.MeasureTheory.Measure.Filter
import Mathlib.RingTheory.Jacobson.Ideal
import Mathlib.Algebra.Group.Submonoid.Support
import Mathlib.Topology.Order.UpperLowerSetTopology
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Data.Set.Operations
import Mathlib.Data.Set.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Data.Int.Fib.Basic
import Mathlib.Data.Int.GCD
import Mathlib.NumberTheory.Height.Basic
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.Calculus.Conformal.InnerProduct
import Mathlib.Analysis.Matrix.LDL
import Mathlib.Order.CompleteLattice.Basic
import Mathlib.Analysis.Distribution.Support
import Mathlib.NumberTheory.ModularForms.LFunction
import Mathlib.Combinatorics.SetFamily.DualVC
import Mathlib.Algebra.Order.Sub.Defs
import Mathlib.Algebra.Order.Sub.Basic
import Mathlib.Algebra.Group.NatPowAssoc
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Data.Finset.NoncommProd
import Mathlib.Computability.AkraBazzi.GrowsPolynomially
import Mathlib.NumberTheory.FunctionField
import Mathlib.Order.Heyting.Regular
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.LocalInvariantProperties
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.ModelTheory.Algebra.Ring.Basic
import Mathlib.ModelTheory.ElementarySubstructures
import Mathlib.ModelTheory.Graph
import Mathlib.RingTheory.WittVector.Isocrystal
import Mathlib.RingTheory.WittVector.MulCoeff
import Mathlib.RingTheory.WittVector.FrobeniusFractionField
import Mathlib.LinearAlgebra.RootSystem.Chain
import Mathlib.Combinatorics.Graph.Basic
import Mathlib.Algebra.Group.WithOne.Defs
import Mathlib.Geometry.Euclidean.MongePoint
import Mathlib.Geometry.Convex.ConvexSpace.AffineSpace
import Mathlib.LinearAlgebra.Orientation
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Vec
import Mathlib.Data.Matrix.Block
import Mathlib.MeasureTheory.Constructions.Cylinders
import Mathlib.MeasureTheory.Constructions.ClosedCompactCylinders
import Mathlib.Logic.Function.DependsOn
import Mathlib.Topology.Hom.ContinuousEval
import Mathlib.Topology.Hom.ContinuousEvalConst
import Mathlib.Analysis.Normed.MulAction
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.RingTheory.IsTensorProduct
import Mathlib.Topology.Convenient.ContinuousMapGeneratedBy
import Mathlib.Order.Filter.CardinalInter
import Mathlib.LinearAlgebra.QuadraticForm.Radical
import Mathlib.Analysis.CStarAlgebra.CompletelyPositiveMap
import Mathlib.Data.Nat.Count
import Mathlib.Combinatorics.Schnirelmann
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Subadditive
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Real.Pi.Chudnovsky
import Mathlib.NumberTheory.SelbergSieve
import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
import Mathlib.Analysis.Convex.Quasiconvex
import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.Probability.Decision.BayesEstimator
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Algebra.GradedMonoid
import Mathlib.Algebra.DirectSum.Ring
import Mathlib.Algebra.DirectSum.Algebra
import Mathlib.Topology.FiberBundle.Basic
import Mathlib.Topology.VectorBundle.Basic
import Mathlib.Topology.Convenient.GeneratedBy
import Mathlib.Algebra.Module.GradedModule
import Mathlib.Topology.VectorBundle.Riemannian
import Mathlib.LinearAlgebra.Matrix.Integer
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Real.OfDigits
import Mathlib.Data.Fin.Tuple.NatAntidiagonal
import Mathlib.Algebra.Order.Antidiag.Nat
import Mathlib.Combinatorics.Additive.AP.Three.Behrend
import Mathlib.Combinatorics.Optimization.ValuedCSP
import Mathlib.Basic.Real.ConjExponents
import Mathlib.Data.Finset.Sort
import Mathlib.Analysis.Polynomial.MahlerMeasure
import Mathlib.Analysis.Complex.Polynomial.GaussLucas
import Mathlib.MeasureTheory.Integral.TorusIntegral
import Mathlib.Algebra.GradedMulAction
import Mathlib.Algebra.Lie.Graded
import Mathlib.LinearAlgebra.TensorProduct.Vanishing
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.CategoryTheory.CommSq
import Mathlib.NumberTheory.ModularForms.SlashActions
import Mathlib.Combinatorics.SimpleGraph.Prod
import Mathlib.Order.GameAdd
import Mathlib.Logic.Equiv.Prod
import Mathlib.Order.CompleteLattice.MulticoequalizerDiagram
import Mathlib.Probability.Kernel.Disintegration.MeasurableStieltjes
import Mathlib.Analysis.Asymptotics.LinearGrowth
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.Order.TransfiniteIteration
import Mathlib.Topology.MetricSpace.GromovHausdorff
import Mathlib.Probability.Martingale.Upcrossing
import Mathlib.Probability.Martingale.BorelCantelli
import Mathlib.NumberTheory.Dioph
import Mathlib.NumberTheory.Cyclotomic.Basic
import Mathlib.RingTheory.Localization.Integer
import Mathlib.FieldTheory.Minpoly.MinpolyDiv
import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
import Mathlib.Algebra.Order.CauSeq.Basic
import Mathlib.Algebra.Order.CompleteField
import Mathlib.RingTheory.Invariant.Basic
import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal
import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
import Mathlib.Algebra.Order.Group.Cyclic
import Mathlib.Geometry.Convex.ConvexSpace.Module
import Mathlib.Analysis.Normed.Field.Krasner
import Mathlib.RingTheory.Morita.Basic
import Mathlib.RingTheory.TensorProduct.IncludeLeftSubRight
import Mathlib.InformationTheory.KullbackLeibler.KLFun
import Mathlib.Probability.Distributions.Beta
import Mathlib.Probability.Distributions.Pareto
import Mathlib.MeasureTheory.Integral.IntervalIntegral.TrapezoidalRule
import Mathlib.SetTheory.Ordinal.Notation
import Mathlib.NumberTheory.FrobeniusNumber
import Mathlib.NumberTheory.PythagoreanTriples
import Mathlib.NumberTheory.FLT.Four
import Mathlib.NumberTheory.LucasLehmer
import Mathlib.NumberTheory.Divisors
import Mathlib.NumberTheory.SmoothNumbers
import Mathlib.NumberTheory.LSeries.Basic
import Mathlib.NumberTheory.LSeries.Deriv
import Mathlib.NumberTheory.ModularForms.DedekindEta
import Mathlib.Analysis.SpecialFunctions.RegularizedHypergeometric
import Mathlib.MeasureTheory.Integral.CircleAverage
import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.RingTheory.Localization.NumDen
import Mathlib.Analysis.RCLike.Basic
import Mathlib.RingTheory.Nilpotent.Exp
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.LinearAlgebra.Matrix.Cartan.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unital
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.NonUnital
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.GroupTheory.GroupAction.MultiplePrimitivity
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Dynamics.Flow
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Algebra.Star.CHSH
import Mathlib.Combinatorics.SimpleGraph.StronglyRegular
import Mathlib.Geometry.Manifold.PoincareConjecture
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.CStarAlgebra.Module.Defs
import Mathlib.Algebra.Group.PNatPowAssoc
import Mathlib.Data.LawfulXor.Equiv
import Mathlib.Algebra.LieRinehartAlgebra.Defs
import Mathlib.Analysis.InnerProductSpace.Reproducing
import Mathlib.Algebra.Lie.Basic
import Mathlib.Algebra.Lie.Weights.Basic
import Mathlib.Algebra.Lie.Weights.Linear
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.RingTheory.IsGaloisGroup.Defs
import Mathlib.RingTheory.Invariant.Defs
import Mathlib.Algebra.BigOperators.Balance
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.Algebra.Group.Units.Hom
import Mathlib.Algebra.GroupWithZero.Action.Defs
import Mathlib.Algebra.Order.AddTorsor
import Mathlib.Algebra.Order.CauSeq.Completion
import Mathlib.Algebra.Polynomial.GroupRingAction
import Mathlib.Algebra.Regular.SMul
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Formula
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Normed.Module.MStructure
import Mathlib.Analysis.ODE.Basic
import Mathlib.Combinatorics.Additive.FreimanHom
import Mathlib.Combinatorics.Configuration
import Mathlib.Combinatorics.Matroid.Basic
import Mathlib.Computability.Reduce
import Mathlib.Data.Set.PowersetCard
import Mathlib.Data.Set.SMulAntidiagonal
import Mathlib.Dynamics.BirkhoffSum.Average
import Mathlib.FieldTheory.SplittingField.IsSplittingField
import Mathlib.GroupTheory.FixedPointFree
import Mathlib.GroupTheory.GroupAction.Support
import Mathlib.GroupTheory.Rank
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.FinTwo
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.NumberTheory.BernoulliPolynomials
import Mathlib.NumberTheory.LocalField.Basic
import Mathlib.Order.Interval.Finset.Box
import Mathlib.Order.SaddlePoint
import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree
import Mathlib.RepresentationTheory.Homological.GroupHomology.LowDegree
import Mathlib.RingTheory.LocalIso
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Polynomial.GaussNorm
import Mathlib.RingTheory.UniqueFactorizationDomain.Moebius
import Mathlib.Topology.Algebra.InfiniteSum.DiscreteConvolution
import Mathlib.Topology.Algebra.ValuativeRel.ValuativeTopology
import Mathlib.Topology.Algebra.Valued.ValuationTopology
import Mathlib.Topology.CWComplex.Classical.Finite
import Mathlib.Topology.Covering.Quotient
import Mathlib.Topology.FiberBundle.IsHomeomorphicTrivialBundle
import Mathlib.Algebra.Lie.Rank
import Mathlib.Analysis.RCLike.Sqrt
import Mathlib.Analysis.Convex.Visible
import Mathlib.Algebra.DirectSum.Basic
import Mathlib.Order.Disjointed
import Mathlib.RingTheory.MvPowerSeries.Evaluation
import Mathlib.Probability.Process.HittingTime
import Mathlib.RingTheory.Discriminant
import Mathlib.RingTheory.Trace.Basic
import Mathlib.Order.SetAccumulate
import Mathlib.Order.SetDissipate
import Mathlib.Order.Filter.Bases.Basic
import Mathlib.Order.Filter.CountablyGenerated
import Mathlib.Data.Set.MemPartition
import Mathlib.Topology.MetricSpace.PiNat
import Mathlib.Analysis.SpecificLimits.ArithmeticGeometric
import Mathlib.Topology.ExtendFrom
import Mathlib.Order.PiLex
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.Topology.Algebra.FilterBasis
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Topology.Sets.CompactOpenCovered
import Mathlib.RingTheory.FilteredAlgebra.Basic
import Mathlib.Dynamics.SymbolicDynamics.Basic
import Mathlib.Analysis.ConstantSpeed
import Mathlib.Algebra.Group.Irreducible.Indecomposable
import Mathlib.CategoryTheory.Triangulated.Triangulated
import Mathlib.CategoryTheory.ConcreteCategory.Forget
import Mathlib.CategoryTheory.MorphismProperty.Concrete
import Mathlib.Combinatorics.Quiver.ReflQuiver
import Mathlib.CategoryTheory.Monoidal.Mod
import Mathlib.CategoryTheory.Monoidal.Comon_
import Mathlib.CategoryTheory.Limits.Chosen.End
import Mathlib.GroupTheory.FreeGroup.NielsenSchreier
import Mathlib.CategoryTheory.Groupoid.Basic
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.CategoryTheory.Limits.FilteredColimitCommutesProduct
import Mathlib.AlgebraicTopology.ModelCategory.CofibrantObjectHomotopy
import Mathlib.AlgebraicTopology.ModelCategory.FibrantObjectHomotopy
import Mathlib.CategoryTheory.Functor.Functorial
import Mathlib.CategoryTheory.Enriched.Limits.HasConicalLimits
import Mathlib.CategoryTheory.Enriched.Limits.HasConicalProducts
import Mathlib.CategoryTheory.Enriched.Limits.HasConicalTerminal
import Mathlib.CategoryTheory.Enriched.Limits.HasConicalPullbacks
import Mathlib.CategoryTheory.EquivalenceRelation
import Mathlib.CategoryTheory.Sites.Grothendieck
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.Order.Antidiag.Prod
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Abs
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Sups
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Fintype.Inv
import Mathlib.Data.Set.Countable
import Mathlib.FieldTheory.Normal.Closure
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
import Mathlib.LinearAlgebra.AffineSpace.Centroid
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.AffineSpace.Slope
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Defs
import Mathlib.Algebra.Group.Action.Equidecomp
import Mathlib.Analysis.Calculus.VectorField
import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
import Mathlib.Analysis.InnerProductSpace.Harmonic.HarmonicContOnCl
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
import Mathlib.Combinatorics.Colex
import Mathlib.Combinatorics.SetFamily.AhlswedeZhang
import Mathlib.Combinatorics.SetFamily.LYM
import Mathlib.Combinatorics.SimpleGraph.Regularity.Uniform
import Mathlib.NumberTheory.NumberField.DedekindZeta
import Mathlib.NumberTheory.WellApproximable
import Mathlib.Topology.Algebra.AsymptoticCone
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.MeasureTheory.Group.FundamentalDomain
import Mathlib.Analysis.BoxIntegral.UnitPartition
import Mathlib.MeasureTheory.Function.Egorov
import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
import Mathlib.MeasureTheory.Measure.MutuallySingular
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Order.Filter.CountableSeparatingOn
import Mathlib.NumberTheory.EllipticDivisibilitySequence
import Mathlib.Combinatorics.SetFamily.Shadow
import Mathlib.Combinatorics.SetFamily.Shatter
import Mathlib.Combinatorics.SetFamily.Compression.Down
import Mathlib.Data.Finset.Slice
import Mathlib.Analysis.Convex.Combination
import Mathlib.Combinatorics.SimpleGraph.Density
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Analysis.Normed.Unbundled.SeminormFromBounded
import Mathlib.InformationTheory.Hamming
import Mathlib.Computability.Primrec.Basic
import Mathlib.Computability.RE
import Mathlib.Computability.Partrec
import Mathlib.Topology.UniformSpace.Basic
import Mathlib.Algebra.Exact.Basic
import Mathlib.Probability.StrongLaw
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Data.Set.NAry
import Mathlib.Logic.Relator
import Mathlib.Order.Concept
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.Perm.Support
import Mathlib.Topology.UniformSpace.Equicontinuity
import Mathlib.Topology.Algebra.InfiniteSum.UniformOn
import Mathlib.CategoryTheory.Monoidal.Hopf_
import Mathlib.CategoryTheory.Monoidal.Ring
import Mathlib.CategoryTheory.Monoidal.Grp
import Mathlib.CategoryTheory.Comma.Over.OverClass
import Mathlib.CategoryTheory.Bicategory.Strict.Basic
import Mathlib.CategoryTheory.Bicategory.LocallyGroupoid
import Mathlib.CategoryTheory.Bicategory.LocallyDiscrete
import Mathlib.CategoryTheory.Monoidal.Action.Basic
import Mathlib.CategoryTheory.Enriched.Ordinary.Basic
import Mathlib.RingTheory.GradedAlgebra.Basic
import Mathlib.Algebra.DirectSum.Decomposition
import Mathlib.Combinatorics.Additive.Corner.Defs
import Mathlib.Data.Set.MulAntidiagonal
import Mathlib.CategoryTheory.Monoidal.Cartesian.CommGrp_
import Mathlib.Data.Nat.DvdSequence
import Mathlib.Topology.MetricSpace.Similarity
import Mathlib.Topology.MetricSpace.Congruence
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.GroupTheory.GroupAction.MultipleTransitivity
import Mathlib.Analysis.Convex.Strong
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Geometry.Convex.Star
import Mathlib.Analysis.Convex.MetricSpace
import Mathlib.Algebra.Lie.Sl2
import Mathlib.Algebra.RingQuot
import Mathlib.GroupTheory.Congruence.Defs
import Mathlib.RingTheory.Congruence.Defs
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Algebra.Group.Translate
import Mathlib.Algebra.Star.Conjneg
import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.Combinatorics.Quiver.Symmetric
import Mathlib.Combinatorics.Quiver.ConnectedComponent
import Mathlib.Combinatorics.Quiver.Arborescence
import Mathlib.NumberTheory.FLT.Basic
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Order.Grade
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.CategoryTheory.Shift.Basic
import Mathlib.CategoryTheory.Enriched.Basic
import Mathlib.Dynamics.BirkhoffSum.Basic
import Mathlib.Algebra.Group.Semiconj.Defs
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Order.Monotone.Monovary
import Mathlib.Combinatorics.Additive.Energy
import Mathlib.Combinatorics.Additive.Convolution
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Data.Setoid.Partition
import Mathlib.MeasureTheory.SetAlgebra
import Mathlib.Topology.Compactness.CompactSystem
import Mathlib.Order.TeichmullerTukey
import Mathlib.MeasureTheory.MeasurableSpace.Basic
import Mathlib.Data.Set.Constructions
import Mathlib.Topology.Spectral.ConstructibleTopology
import Mathlib.Order.Filter.CountableInter
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.AlgebraicIndependent.Defs
import Mathlib.RingTheory.Idempotents
import Mathlib.Analysis.Convex.Independent
import Mathlib.Order.Defs.Unbundled
import Mathlib.Analysis.Meromorphic.NormalForm
import Mathlib.Analysis.Meromorphic.TrailingCoefficient
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Analytic.CPolynomialDef
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.RingTheory.Polynomial.Content
import Mathlib.RingTheory.Radical.Basic
import Mathlib.Order.WellFounded
import Mathlib.CategoryTheory.EpiMono
import Mathlib.CategoryTheory.Iso
import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.CategoryTheory.MarkovCategory.Positive
import Mathlib.AlgebraicTopology.ModelCategory.Basic
import Mathlib.AlgebraicTopology.ModelCategory.IsCofibrant
import Mathlib.CategoryTheory.FinCategory.Basic
import Mathlib.CategoryTheory.Abelian.NonPreadditive
import Mathlib.CategoryTheory.IsomorphismClasses
import Mathlib.CategoryTheory.Abelian.Projective.Dimension
import Mathlib.CategoryTheory.Abelian.Injective.Dimension
import Mathlib.CategoryTheory.Preadditive.HomOrthogonal
import Mathlib.CategoryTheory.Limits.WeakLimits.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Preorder.HasIterationOfShape
import Mathlib.Algebra.Homology.ShortComplex.Homology
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Basic
import Mathlib.CategoryTheory.Adhesive.Basic
import Mathlib.CategoryTheory.Countable
import Mathlib.CategoryTheory.Discrete.Basic
import Mathlib.CategoryTheory.Distributive.Cartesian
import Mathlib.CategoryTheory.Distributive.Monoidal
import Mathlib.CategoryTheory.EssentiallySmall
import Mathlib.CategoryTheory.Galois.Basic
import Mathlib.CategoryTheory.Galois.GaloisObjects
import Mathlib.CategoryTheory.Groupoid
import Mathlib.CategoryTheory.IsConnected
import Mathlib.CategoryTheory.Limits.Filtered
import Mathlib.CategoryTheory.Limits.FinallySmall
import Mathlib.CategoryTheory.Limits.MonoCoprod
import Mathlib.CategoryTheory.Limits.Shapes.BinaryBiproducts
import Mathlib.CategoryTheory.Limits.Shapes.Countable
import Mathlib.CategoryTheory.Limits.Shapes.DisjointCoproduct
import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal
import Mathlib.CategoryTheory.Limits.Shapes.NormalMono.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Products
import Mathlib.CategoryTheory.Limits.Shapes.Reflexive
import Mathlib.CategoryTheory.Limits.Shapes.RegularMono
import Mathlib.CategoryTheory.Limits.Shapes.StrictInitial
import Mathlib.CategoryTheory.Limits.Shapes.StrongEpi
import Mathlib.CategoryTheory.Limits.Shapes.WideEqualizers
import Mathlib.CategoryTheory.Limits.Shapes.WidePullbacks
import Mathlib.CategoryTheory.Limits.Sifted
import Mathlib.CategoryTheory.Limits.WeakLimits.WeakEqualizers
import Mathlib.CategoryTheory.Limits.WeakLimits.WeakKernels
import Mathlib.CategoryTheory.Limits.WeakLimits.WeakPullbacks
import Mathlib.CategoryTheory.Noetherian
import Mathlib.CategoryTheory.Preadditive.Injective.Resolution
import Mathlib.CategoryTheory.Preadditive.Projective.Internal
import Mathlib.CategoryTheory.Preadditive.Projective.Resolution
import Mathlib.CategoryTheory.Presentable.Basic
import Mathlib.CategoryTheory.Presentable.Finite
import Mathlib.CategoryTheory.Presentable.LocallyPresentable
import Mathlib.CategoryTheory.RegularCategory.Basic
import Mathlib.CategoryTheory.Skeletal
import Mathlib.CategoryTheory.Subobject.ArtinianObject
import Mathlib.CategoryTheory.Subobject.Classifier.Defs
import Mathlib.CategoryTheory.Subobject.NoetherianObject
import Mathlib.CategoryTheory.Subobject.WellPowered
import Mathlib.CategoryTheory.Subterminal
import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic
import Mathlib.CategoryTheory.Balanced
import Mathlib.CategoryTheory.Simple
import Mathlib.CategoryTheory.Extensive
import Mathlib.CategoryTheory.Generator.Basic
import Mathlib.CategoryTheory.Idempotents.Basic
import Mathlib.CategoryTheory.Preadditive.Injective.Basic
import Mathlib.CategoryTheory.Preadditive.Projective.Basic
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.CategoryTheory.Monoidal.Closed.Basic
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Sites.Coherent.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Images
import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.CategoryTheory.Filtered.Basic
import Mathlib.CategoryTheory.Limits.Shapes.FiniteLimits
import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers
import Mathlib.Analysis.Meromorphic.Basic
import Mathlib.Analysis.Calculus.DiffContOnCl
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Algebra.Group.Indicator
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Topology.LocallyFinite
import Mathlib.Topology.Bases
import Mathlib.MeasureTheory.PiSystem
import Mathlib.MeasureTheory.SetSemiring
import Mathlib.Order.SupIndep
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.GroupTheory.GroupAction.Period
-- (the imports of segment A are written above this line; nothing else is written here)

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
/-- The greatest common divisor and the least common multiple of two elements of a GCD monoid
(Mathlib's `gcd` and `lcm` take the monoid with zero as an implicit argument, not an instance:
the statements write out these abbreviations). -/
abbrev gcdOf [CommMonoidWithZero α] [GCDMonoid α] (x y : α) : α := gcd x y
abbrev lcmOf [CommMonoidWithZero α] [GCDMonoid α] (x y : α) : α := lcm x y
/-- An element of a ring with a star that is self-adjoint, and one that is normal (Mathlib's
`IsSelfAdjoint` and `IsStarNormal`, which ask for the star alone). -/
abbrev IsSelfAdjointOf [Ring α] [StarRing α] (x : α) : Prop := IsSelfAdjoint x
abbrev IsStarNormalOf [Ring α] [StarRing α] (x : α) : Prop := IsStarNormal x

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

/-! Subgroups, ideals and subrings are subsets, as subspaces are: a set of elements `H : Set
G` that is the set of a `Subgroup G` of Mathlib. So `x ∈ H`, `H ⊆ K`, `H ∩ K` and `φ(H)` are
said of it as of every set, and a proof takes Mathlib's subgroup out of the hypothesis
(`obtain ⟨K, rfl⟩ := h`). -/

/-- A subset that is a subgroup. -/
def IsSubgroup [Group α] (H : Set α) : Prop := ∃ K : Subgroup α, (K : Set α) = H
/-- `N` is a normal subgroup of `K`: a subgroup inside `K` that the conjugation by every
element of `K` keeps. Of the whole group it is a normal subgroup of Mathlib
(`isNormalIn_univ`). -/
def IsNormalIn [Group α] (K N : Set α) : Prop :=
  IsSubgroup N ∧ N ⊆ K ∧ ∀ k ∈ K, ∀ n ∈ N, k * n * k⁻¹ ∈ N
/-- The elements of a set that commute with all its elements: of the whole group, its centre
(the set of Mathlib's `Subgroup.center`), and of a subgroup, the centre of that subgroup. -/
def centerOf [Mul α] (S : Set α) : Set α := {z | z ∈ S ∧ ∀ g ∈ S, g * z = z * g}
/-- The number of elements of a set, `0` where it is infinite (Mathlib's `Set.ncard`): of the
whole type, its order (`Nat.card`). -/
noncomputable def cardOf (S : Set α) : ℝ := (S.ncard : ℝ)
/-- The order of an element, `0` where it is infinite (Mathlib's `orderOf`). -/
noncomputable def orderOfElt [Monoid α] (x : α) : ℝ := (orderOf x : ℝ)
/-- The index of the subgroup `H` in the subgroup `K` (in the whole group: Mathlib's
`Subgroup.index`), `0` where it is infinite. The claim asks that both are subgroups; the
subgroups are the ones that the sets generate, which are the sets themselves then. -/
noncomputable def indexIn [Group α] (K H : Set α) : ℝ :=
  ((Subgroup.closure H).relIndex (Subgroup.closure K) : ℝ)
/-- The subgroup that a set generates, as a set (Mathlib's `Subgroup.closure`). -/
def generatedBy [Group α] (S : Set α) : Set α := (Subgroup.closure S : Set α)
/-- The commutator of two elements of a group (Mathlib's `⁅g, h⁆`, which is this product
by definition, with `open scoped commutatorElement`). -/
abbrev commutatorOf [Group α] (g h : α) : α := g * h * g⁻¹ * h⁻¹
/-- `I` is an ideal of `S`: an additive subgroup inside `S` that the multiplication by every
element of `S`, from the left and from the right, keeps. Of the whole of a commutative ring
it is an `Ideal` of Mathlib (`isIdealOf_univ`). -/
def IsIdealOf [Ring α] (S I : Set α) : Prop :=
  (∃ J : AddSubgroup α, (J : Set α) = I) ∧ I ⊆ S ∧ ∀ s ∈ S, ∀ a ∈ I, s * a ∈ I ∧ a * s ∈ I
/-- A prime ideal of `S`, a commutative ring: not all of `S`, and with a product it has a
factor. -/
def IsPrimeIdealOf [CommRing α] (S I : Set α) : Prop :=
  IsIdealOf S I ∧ I ≠ S ∧ ∀ a ∈ S, ∀ b ∈ S, a * b ∈ I → a ∈ I ∨ b ∈ I
/-- A maximal ideal of `S`: not all of `S`, and no ideal of `S` lies strictly between. -/
def IsMaximalIdealOf [CommRing α] (S I : Set α) : Prop :=
  IsIdealOf S I ∧ I ≠ S ∧ ∀ J : Set α, IsIdealOf S J → I ⊆ J → J = I ∨ J = S
/-- The ideal that a set generates, as a set (Mathlib's `Ideal.span`). -/
def idealOf [CommRing α] (S : Set α) : Set α := (Ideal.span S : Set α)
/-- The radical of the ideal that a set generates, as a set (Mathlib's `Ideal.radical`). -/
def radicalOf [CommRing α] (S : Set α) : Set α := ((Ideal.span S).radical : Set α)
/-- The Jacobson radical of the ideal that a set generates, as a set (Mathlib's `Ideal.jacobson`). -/
def jacobsonOf [CommRing α] (S : Set α) : Set α := ((Ideal.span S).jacobson : Set α)
/-- The sum of the ideals that two sets generate, as a set (Mathlib's `⊔` of ideals). -/
def idealSumOf [CommRing α] (S T : Set α) : Set α := ((Ideal.span S ⊔ Ideal.span T : Ideal α) : Set α)
/-- The product of the ideals that two sets generate, as a set (Mathlib's `*` of ideals). -/
def idealProdOf [CommRing α] (S T : Set α) : Set α := ((Ideal.span S * Ideal.span T : Ideal α) : Set α)
/-- The orthogonal complement of the span of a set of a real inner product space, as a set
(Mathlib's `Kᗮ`). -/
def orthComplementOf {α : Type} [NormedAddCommGroup α] [InnerProductSpace ℝ α] (S : Set α) : Set α :=
  ((Submodule.span ℝ S)ᗮ : Submodule ℝ α)
/-- The symmetric difference of two sets (Mathlib's `symmDiff`). -/
def symmDiffOf {α : Type} (S T : Set α) : Set α := symmDiff S T
/-- Complements of sets (Mathlib's `IsCompl` of the lattice of sets). -/
def IsComplOf {α : Type} (S T : Set α) : Prop := IsCompl S T
/-- The complement of a set. -/
def complOf {α : Type} (S : Set α) : Set α := Sᶜ
/-- The normalizer of a set of a group: the elements that conjugate it into itself and back (Mathlib's
`Subgroup.normalizer` for a subgroup). -/
def normalizerOf {α : Type} [Group α] (S : Set α) : Set α := {g | ∀ h, h ∈ S ↔ g * h * g⁻¹ ∈ S}
/-- The conjugacy class of an element of a group, as a set (Mathlib's `IsConj`). -/
def conjClassOf {α : Type} [Group α] (g : α) : Set α := {x | IsConj g x}
/-- The subgroup that an element generates, as a set (Mathlib's `Subgroup.zpowers`). -/
def cyclicSubgroupOf {α : Type} [Group α] (g : α) : Set α := (Subgroup.zpowers g : Subgroup α)
/-- The ideal that an element generates, as a set (Mathlib's `Ideal.span {a}`). -/
def principalIdealOf {α : Type} [CommRing α] (a : α) : Set α := (Ideal.span ({a} : Set α) : Set α)
/-- A bounded set of a metric space (Mathlib's `Bornology.IsBounded`). -/
def IsBoundedSet {α : Type} [MetricSpace α] (S : Set α) : Prop := Bornology.IsBounded S
/-- The open ball of a metric space, as a set (Mathlib's `Metric.ball`). -/
def openBallOf {α : Type} [MetricSpace α] (x : α) (r : ℝ) : Set α := Metric.ball x r
/-- The closed ball of a metric space, as a set (Mathlib's `Metric.closedBall`). -/
def closedBallOf {α : Type} [MetricSpace α] (x : α) (r : ℝ) : Set α := Metric.closedBall x r
/-- A totally bounded set of a metric space (Mathlib's `TotallyBounded`). -/
def IsTotallyBoundedSet {α : Type} [MetricSpace α] (S : Set α) : Prop := TotallyBounded S
/-- A complete set of a metric space (Mathlib's `IsComplete`). -/
def IsCompleteSet {α : Type} [MetricSpace α] (S : Set α) : Prop := IsComplete S
/-- The set of the inverses of a set of a group (Mathlib's `Set.inv`, `S⁻¹`). -/
def invSetOf {α : Type} [Group α] (S : Set α) : Set α := S⁻¹
/-- The image of an element by an element of a group acting (Mathlib's `g • x`). -/
abbrev actOf {β : Type} [Group β] [MulAction β α] (g : β) (x : α) : α := g • x
/-- The orbit of an element under the action of a group (Mathlib's `MulAction.orbit`). -/
def orbitOf (β : Type) [Group β] [MulAction β α] (x : α) : Set α := MulAction.orbit β x
/-- The group elements that fix an element, as a set (Mathlib's `MulAction.stabilizer`). -/
def stabilizerOf (β : Type) [Group β] [MulAction β α] (x : α) : Set β := (MulAction.stabilizer β x : Subgroup β)
/-- The translate of a point of an affine space by a vector (Mathlib's `v +ᵥ p`). -/
abbrev vaddOf {β : Type} [AddGroup β] [AddTorsor β α] (v : β) (p : α) : α := v +ᵥ p
/-- The vector from a point to another (Mathlib's `p -ᵥ q`). -/
abbrev vsubOf {β : Type} [AddGroup β] [AddTorsor β α] (p q : α) : β := p -ᵥ q
/-- The diameter of a set of a metric space (Mathlib's `Metric.diam`). -/
noncomputable def diamOf {α : Type} [MetricSpace α] (S : Set α) : ℝ := Metric.diam S
/-- The centralizer of an element of a group, as a set (Mathlib's `Subgroup.centralizer {g}`). -/
def centralizerOf {α : Type} [Group α] (g : α) : Set α := (Subgroup.centralizer ({g} : Set α) : Subgroup α)
/-- Convex sets of a real normed space (Mathlib's `Convex ℝ`). -/
def IsConvexSet {α : Type} [NormedAddCommGroup α] [NormedSpace ℝ α] (S : Set α) : Prop := Convex ℝ S
/-- The extreme points of a set of a real normed space (Mathlib's `Set.extremePoints ℝ`). -/
def extremePointsOf {α : Type} [NormedAddCommGroup α] [NormedSpace ℝ α] (S : Set α) : Set α :=
  S.extremePoints ℝ
/-- The convex hull of a set of a real normed space (Mathlib's `convexHull ℝ`). -/
def convexHullOf {α : Type} [NormedAddCommGroup α] [NormedSpace ℝ α] (S : Set α) : Set α := convexHull ℝ S
/-- A subset of a ring that is a subring. -/
def IsSubring [Ring α] (S : Set α) : Prop := ∃ T : Subring α, (T : Set α) = S
/-- An element of a monoid with an inverse (Mathlib's `IsUnit`). -/
abbrev IsUnitOf [Monoid α] (x : α) : Prop := IsUnit x
/-- `x` is a unit of `S`: an element of `S` with an inverse in `S`. Of the whole monoid it is
Mathlib's `IsUnit` (`isUnitIn_univ`). -/
def IsUnitIn [Monoid α] (S : Set α) (x : α) : Prop := x ∈ S ∧ ∃ y ∈ S, x * y = 1 ∧ y * x = 1
/-- An element of a ring some power of which is `0` (Mathlib's `IsNilpotent`). -/
abbrev IsNilpotentOf [Ring α] (x : α) : Prop := IsNilpotent x
/-- An irreducible element of a monoid (Mathlib's `Irreducible`). -/
abbrev IsIrreducibleOf [Monoid α] (x : α) : Prop := Irreducible x
/-- A prime element of a commutative ring (Mathlib's `Prime`). -/
abbrev IsPrimeOf [CommRing α] (x : α) : Prop := Prime x

/-- A subset that is the subgroup that one element generates (Mathlib's `Subgroup.zpowers`): a
cyclic subgroup. -/
def IsCyclicSet [Group α] (H : Set α) : Prop := ∃ g : α, (Subgroup.zpowers g : Set α) = H
/-- A set with finitely many elements (Mathlib's `Set.Finite`). -/
abbrev IsFiniteSet (S : Set α) : Prop := S.Finite

variable {β : Type}

/-- The kernel of a map of groups: the elements that it sends to `1` (of a homomorphism, the
set of Mathlib's `MonoidHom.ker`). -/
def kerOf [Group α] [Group β] (f : α → β) : Set α := {x | f x = 1}
/-- The kernel of a map of additive groups (of rings, of modules): the elements that it sends
to `0` (the set of Mathlib's `RingHom.ker`, `LinearMap.ker`). -/
def kerZero [AddCommGroup α] [AddCommGroup β] (f : α → β) : Set α := {x | f x = 0}

/-- The characteristic of a ring (Mathlib's `ringChar`). The ring is written out, since no
argument names it. -/
noncomputable def charOf (α : Type) [Ring α] : ℝ := (ringChar α : ℝ)
/-- The characteristic of a subring, which is that of the ring: `\operatorname{char}(K)` of
the whole ring or of a subring of it. The claim asks that the set is a subring. -/
noncomputable def charOn [Ring α] (_ : Set α) : ℝ := (ringChar α : ℝ)
/-- The sums `a + b` of an element of the one set and an element of the other: `I + J` of two
ideals or subspaces (Mathlib's pointwise sum of sets). -/
def setAdd [Add α] (s t : Set α) : Set α := {x | ∃ a ∈ s, ∃ b ∈ t, a + b = x}
/-- The products `a * b` of an element of the one set and an element of the other: `HK` of two
subgroups (Mathlib's pointwise product of sets). -/
def setMul [Mul α] (s t : Set α) : Set α := {x | ∃ a ∈ s, ∃ b ∈ t, a * b = x}
/-- The elements of a subset of an inner product space are orthonormal (Mathlib's
`Orthonormal`, of the family of its elements). -/
def IsOrthonormalSet [NormedAddCommGroup α] [InnerProductSpace ℝ α] (s : Set α) : Prop :=
  Orthonormal ℝ (fun x : s => (x : α))
/-- A Lipschitz map of metric spaces: with some constant (Mathlib's `LipschitzWith`). -/
def IsLipschitz [MetricSpace α] [MetricSpace β] (f : α → β) : Prop := ∃ K : NNReal, LipschitzWith K f
/-- A contraction of metric spaces: Lipschitz with a constant less than `1`. -/
def IsContraction [MetricSpace α] [MetricSpace β] (f : α → β) : Prop :=
  ∃ K : NNReal, K < 1 ∧ LipschitzWith K f

/-- A type whose elements are objects of another type: its inclusion. A set of objects that
an article uses as a domain (`Let $f\colon A\to Y$ be a map`, for a subset `A`) is such a
type; Lean's subtype of the set is one, with `Subtype.val`. -/
class Incl (β : Type) (α : Type) where
  /-- The object that an element of the domain is. -/
  incl : α → β

/-- The inclusion of a domain into the type of its objects. -/
@[reducible] def inclOf {α β : Type} [Incl β α] : α → β := Incl.incl

/-- The type `α` with the map `ι` is the domain of the set `A`: every element of `A` is
`ι` of exactly one element of `α`, and of no other object. -/
def IsDomainOf {α β : Type} (ι : α → β) (A : Set β) : Prop := Function.Injective ι ∧ Set.range ι = A

/-- The elements of a set, as a type: Lean's subtype, with its inclusion (of a set `A`, the
type `↥A`; of a subgroup `H`, the type `↥H`). -/
@[reducible] instance subtypeIncl {β : Type} (p : β → Prop) : Incl β (Subtype p) := ⟨Subtype.val⟩

/-- Lean's subtype of a set is its domain: what the reading of a set as a domain binds. -/
theorem subtype_built {β : Type} (A : Set β) : IsDomainOf (inclOf : ↥A → β) A :=
  ⟨Subtype.val_injective, Subtype.range_val⟩

/-- A ring that is a field: Mathlib's `IsField`, as a class, so that it is said of a type
that was bound as a ring (`$R/I$ is a field`). -/
class IsAField (α : Type) [Ring α] : Prop where
  isField : IsField α

/-- The kernel of the map of a quotient group: `kerOf`, under the name that the reading of
`$G/N$` uses, so that the type which that reading binds is known from a type which a
sentence binds in words. -/
def quotKer [Group α] [Group β] (f : α → β) : Set α := kerOf f
/-- The kernel of the map of a quotient ring (`quotKer`). -/
def quotKerZero [CommRing α] [CommRing β] (f : α → β) : Set α := kerZero f

/-- Mathlib's quotient group with its map is a group with a surjective homomorphism whose
kernel is the subgroup: what the reading of `$G/N$` binds. -/
theorem quotientGroup_built [Group α] (K : Subgroup α) [K.Normal] :
    IsGroupHom (QuotientGroup.mk : α → α ⧸ K) ∧ Function.Surjective (QuotientGroup.mk : α → α ⧸ K) ∧
      quotKer (QuotientGroup.mk : α → α ⧸ K) = (K : Set α) :=
  ⟨⟨QuotientGroup.mk' K, rfl⟩, QuotientGroup.mk_surjective, by
    ext x; exact (QuotientGroup.eq_one_iff x)⟩

/-- Mathlib's quotient ring with its map, in the same way. -/
theorem quotientRing_built [CommRing α] (I : Ideal α) :
    IsRingHom (Ideal.Quotient.mk I : α → α ⧸ I) ∧ Function.Surjective (Ideal.Quotient.mk I : α → α ⧸ I) ∧
      quotKerZero (Ideal.Quotient.mk I : α → α ⧸ I) = (I : Set α) :=
  ⟨⟨Ideal.Quotient.mk I, rfl⟩, Ideal.Quotient.mk_surjective, by
    ext x; exact Ideal.Quotient.eq_zero_iff_mem⟩

/-- The structures of Lean's subtype are those from the type around it: the topology of a
subset is the one that its inclusion induces, its distances are those of the points, and a
subgroup or a subring has the operations of the group or the ring. What the reading of a set
as a domain says of the inclusion, for each structure that it binds the domain with. -/
theorem subtype_embedding {β : Type} [TopologicalSpace β] (p : β → Prop) :
    Topology.IsEmbedding (inclOf : Subtype p → β) := Topology.IsEmbedding.subtypeVal
theorem subtype_isometry {β : Type} [MetricSpace β] (p : β → Prop) :
    IsIsometry (inclOf : Subtype p → β) := isometry_subtype_coe
theorem subgroup_incl_hom {β : Type} [Group β] (H : Subgroup β) :
    IsGroupHom (inclOf : ↥H → β) := ⟨H.subtype, rfl⟩
theorem subring_incl_hom {β : Type} [Ring β] (S : Subring β) :
    IsRingHom (inclOf : ↥S → β) := ⟨S.subtype, rfl⟩

/-- A type whose elements are the pairs of an object of `α` and an object of `β`: its two
projections and its pairing. The product `$X\times Y$` of two types of an article is such a
type; Lean's `α × β` is one. -/
class Pairs (α β : Type) (γ : Type) where
  /-- The first component of a pair. -/
  fst : γ → α
  /-- The second component of a pair. -/
  snd : γ → β
  /-- The pair of two objects. -/
  pair : α → β → γ

/-- The first projection of a product. -/
@[reducible] def fstOf {γ α β : Type} [Pairs α β γ] : γ → α := Pairs.fst β
/-- The second projection of a product. -/
@[reducible] def sndOf {γ α β : Type} [Pairs α β γ] : γ → β := Pairs.snd α
/-- The pairing of a product. -/
@[reducible] def pairOf {γ α β : Type} [Pairs α β γ] : α → β → γ := Pairs.pair

/-- The type `γ` with the maps `p₁`, `p₂` and `m` is the product of `α` and `β`: a pair has
its two objects as components, and every element is the pair of its components. -/
def IsProductOf {γ α β : Type} (p₁ : γ → α) (p₂ : γ → β) (m : α → β → γ) : Prop :=
  (∀ a b, p₁ (m a b) = a) ∧ (∀ a b, p₂ (m a b) = b) ∧ ∀ c, m (p₁ c) (p₂ c) = c

/-- Lean's product of two types, with its projections and its pairs. -/
@[reducible] instance prodPairs (α β : Type) : Pairs α β (α × β) := ⟨Prod.fst, Prod.snd, Prod.mk⟩

theorem prod_built {α β : Type} :
    IsProductOf (fstOf (β := β) : α × β → α) (sndOf (α := α) : α × β → β) (pairOf : α → β → α × β) :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩

/-- The topology of a type with two projections is the product topology: the coarsest for
which both projections are continuous. -/
def IsProdTopology {γ α β : Type} [tγ : TopologicalSpace γ] [TopologicalSpace α] [TopologicalSpace β]
    (p₁ : γ → α) (p₂ : γ → β) : Prop :=
  tγ = TopologicalSpace.induced p₁ inferInstance ⊓ TopologicalSpace.induced p₂ inferInstance

/-- The structures of Lean's product are those of its factors: the product topology, and the
operations of two groups or two rings in each component (the projections are
homomorphisms). -/
theorem prod_topology {α β : Type} [TopologicalSpace α] [TopologicalSpace β] :
    IsProdTopology (fstOf (β := β) : α × β → α) (sndOf (α := α) : α × β → β) := rfl
theorem prod_fst_hom {α β : Type} [Group α] [Group β] :
    IsGroupHom (fstOf (β := β) : α × β → α) := ⟨MonoidHom.fst α β, rfl⟩
theorem prod_snd_hom {α β : Type} [Group α] [Group β] :
    IsGroupHom (sndOf (α := α) : α × β → β) := ⟨MonoidHom.snd α β, rfl⟩
theorem prod_fst_ringHom {α β : Type} [Ring α] [Ring β] :
    IsRingHom (fstOf (β := β) : α × β → α) := ⟨RingHom.fst α β, rfl⟩
theorem prod_snd_ringHom {α β : Type} [Ring α] [Ring β] :
    IsRingHom (sndOf (α := α) : α × β → β) := ⟨RingHom.snd α β, rfl⟩

/-- A relation that is a preorder, a partial order, a linear order or a strict partial order
(Mathlib's `IsPreorder`, `IsPartialOrder`, `IsLinearOrder`, `IsStrictOrder`). -/
abbrev IsPreorderRel (r : α → α → Prop) : Prop := IsPreorder α r
abbrev IsPartialOrderRel (r : α → α → Prop) : Prop := IsPartialOrder α r
abbrev IsLinearOrderRel (r : α → α → Prop) : Prop := IsLinearOrder α r
abbrev IsStrictOrderRel (r : α → α → Prop) : Prop := IsStrictOrder α r

/-- The sum of the real numbers `f x` over the elements `x` of a set (Mathlib's
`∑ᶠ x ∈ S, f x`). The reading asks that the set is finite. -/
noncomputable abbrev sumOver (S : Set α) (f : α → ℝ) : ℝ := ∑ᶠ x ∈ S, f x
/-- The product of the real numbers `f x` over the elements `x` of a set (Mathlib's
`∏ᶠ x ∈ S, f x`). The reading asks that the set is finite. -/
noncomputable abbrev prodOver (S : Set α) (f : α → ℝ) : ℝ := ∏ᶠ x ∈ S, f x

/-- The relation of a map: two elements have the same value. The reading of a quotient by
an equivalence relation says with it which relation the map of the quotient has. -/
def relKer {α β : Type} (f : α → β) : α → α → Prop := fun a b => f a = f b

/-- An equivalence relation is the relation of a `Setoid` of Lean. -/
theorem isEquivalence_iff {α : Type} {r : α → α → Prop} : Equivalence r ↔ ∃ s : Setoid α, s.r = r :=
  ⟨fun h => ⟨⟨r, h⟩, rfl⟩, fun ⟨s, h⟩ => h ▸ s.iseqv⟩

/-- Lean's quotient by an equivalence relation with its map: the map is onto, and two
elements have the same class where they are related. -/
theorem quotientSetoid_built {α : Type} (s : Setoid α) :
    Function.Surjective (Quotient.mk s) ∧ relKer (Quotient.mk s) = s.r :=
  ⟨fun q => Quot.exists_rep q,
   funext fun _ => funext fun _ => propext ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩⟩

/-- A relation that the article defines, where a quotient is taken by it: the relation
itself. The reading writes it with the condition that the relation is an equivalence
relation, which is then an obligation of the claim. -/
@[reducible] def relOf {α : Type} (r : α → α → Prop) : α → α → Prop := r

/-- Lean's quotient by a relation that is shown to be an equivalence relation. -/
theorem quotientRel_built {α : Type} {r : α → α → Prop} (h : Equivalence r) :
    Function.Surjective (Quotient.mk ⟨r, h⟩) ∧ relKer (Quotient.mk ⟨r, h⟩) = r :=
  quotientSetoid_built ⟨r, h⟩

/-! Of the whole type, these are Mathlib's notions. -/

theorem isSubgroup_iff [Group α] {H : Set α} : IsSubgroup H ↔ ∃ K : Subgroup α, (K : Set α) = H := Iff.rfl

theorem isSubring_iff [Ring α] {S : Set α} : IsSubring S ↔ ∃ T : Subring α, (T : Set α) = S := Iff.rfl

theorem isNormalIn_univ [Group α] {N : Set α} :
    IsNormalIn Set.univ N ↔ ∃ K : Subgroup α, K.Normal ∧ (K : Set α) = N := by
  constructor
  · rintro ⟨⟨K, rfl⟩, -, h⟩
    exact ⟨K, ⟨fun n hn g => h g (Set.mem_univ g) n hn⟩, rfl⟩
  · rintro ⟨K, hK, rfl⟩
    exact ⟨⟨K, rfl⟩, Set.subset_univ _, fun k _ n hn => hK.conj_mem n hn k⟩

theorem isUnitIn_univ [Monoid α] {x : α} : IsUnitIn Set.univ x ↔ IsUnit x := by
  constructor
  · rintro ⟨-, y, -, h1, h2⟩
    exact ⟨⟨x, y, h1, h2⟩, rfl⟩
  · rintro ⟨u, rfl⟩
    exact ⟨Set.mem_univ _, ↑u⁻¹, Set.mem_univ _, u.mul_inv, u.inv_mul⟩

theorem isIdealOf_univ [CommRing α] {I : Set α} :
    IsIdealOf Set.univ I ↔ ∃ J : Ideal α, (J : Set α) = I := by
  constructor
  · rintro ⟨⟨J, rfl⟩, -, h⟩
    exact ⟨{ carrier := J, add_mem' := J.add_mem, zero_mem' := J.zero_mem,
             smul_mem' := fun c x hx => (h c (Set.mem_univ c) x hx).1 }, rfl⟩
  · rintro ⟨J, rfl⟩
    exact ⟨⟨J.toAddSubgroup, rfl⟩, Set.subset_univ _,
      fun s _ a ha => ⟨J.mul_mem_left s ha, J.mul_mem_right s ha⟩⟩

theorem isPrimeIdealOf_univ [CommRing α] {I : Set α} :
    IsPrimeIdealOf Set.univ I ↔ ∃ J : Ideal α, J.IsPrime ∧ (J : Set α) = I := by
  constructor
  · rintro ⟨hI, hne, hmul⟩
    obtain ⟨J, rfl⟩ := isIdealOf_univ.mp hI
    exact ⟨J, Ideal.isPrime_iff.mpr ⟨fun h => hne (by rw [h]; rfl),
      fun {x y} h => hmul x (Set.mem_univ x) y (Set.mem_univ y) h⟩, rfl⟩
  · rintro ⟨J, hJ, rfl⟩
    exact ⟨isIdealOf_univ.mpr ⟨J, rfl⟩,
      fun h => hJ.ne_top ((Ideal.eq_top_iff_one J).mpr (show (1 : α) ∈ (J : Set α) from h ▸ Set.mem_univ 1)),
      fun a _ b _ h => hJ.mem_or_mem h⟩

theorem isMaximalIdealOf_univ [CommRing α] {I : Set α} :
    IsMaximalIdealOf Set.univ I ↔ ∃ J : Ideal α, J.IsMaximal ∧ (J : Set α) = I := by
  constructor
  · rintro ⟨hI, hne, hmax⟩
    obtain ⟨J, rfl⟩ := isIdealOf_univ.mp hI
    refine ⟨J, ?_, rfl⟩
    rw [Ideal.isMaximal_def]
    refine ⟨fun h => hne (by rw [h]; rfl), fun K hK => ?_⟩
    rcases hmax K (isIdealOf_univ.mpr ⟨K, rfl⟩) (SetLike.coe_subset_coe.mpr hK.le) with h | h
    · exact absurd (SetLike.coe_injective h) hK.ne'
    · exact SetLike.coe_injective (by rw [h]; rfl)
  · rintro ⟨J, hJ, rfl⟩
    refine ⟨isIdealOf_univ.mpr ⟨J, rfl⟩,
      fun h => hJ.ne_top ((Ideal.eq_top_iff_one J).mpr (show (1 : α) ∈ (J : Set α) from h ▸ Set.mem_univ 1)),
      fun S hS hle => ?_⟩
    obtain ⟨K, rfl⟩ := isIdealOf_univ.mp hS
    by_cases hK : K = ⊤
    · right
      rw [hK]
      rfl
    · left
      rw [hJ.eq_of_le hK (SetLike.coe_subset_coe.mp hle)]

/-- A subset of an ordered set is directed: every two elements have an upper bound in it. -/
abbrev IsDirectedSetOf [LE α] (s : α → Prop) : Prop := DirectedOn (· ≤ ·) s

/-- The support of a real function: where it is not zero (Mathlib's `Function.support`). -/
abbrev supportOf (f : α → ℝ) : α → Prop := Function.support f

/-- A set without three-term arithmetic progressions (Mathlib `ThreeAPFree`, for the additive
abelian groups of the field). -/
abbrev IsAddThreeAPFree {α : Type} [AddCommGroup α] (s : Set α) : Prop := ThreeAPFree s

/-- Strongly measurable, with the measurable space of the domain before the topology of the
codomain (Mathlib has the topology first). -/
abbrev IsStronglyMeasurableMap {α β : Type} [MeasurableSpace α] [TopologicalSpace β] (f : α → β) : Prop :=
  MeasureTheory.StronglyMeasurable f


/-! ### The least and the greatest element of an ordered set (batch 27) -/

abbrev botOf [LE α] [OrderBot α] : α := ⊥
abbrev topOf [LE α] [OrderTop α] : α := ⊤

/-! ### The floor, the ceiling and the fractional part in a floor ring (batch 29) -/

abbrev floorOf [Ring α] [LinearOrder α] [FloorRing α] (x : α) : ℝ := ((⌊x⌋ : ℤ) : ℝ)
abbrev ceilOf [Ring α] [LinearOrder α] [FloorRing α] (x : α) : ℝ := ((⌈x⌉ : ℤ) : ℝ)
abbrev fractOf [Ring α] [LinearOrder α] [FloorRing α] (x : α) : α := Int.fract x

/-! ### Polynomials over a ring of the article (batch 23) -/

abbrev IsMonicPoly [Ring α] (f : Polynomial α) : Prop := f.Monic
abbrev leadCoeffOf [Ring α] (f : Polynomial α) : α := f.leadingCoeff
noncomputable abbrev natDegreeOf [Ring α] (f : Polynomial α) : ℝ := (f.natDegree : ℝ)
noncomputable abbrev evalPoly [CommRing α] (f : Polynomial α) (a : α) : α := f.eval a
noncomputable abbrev compPoly [Ring α] (f g : Polynomial α) : Polynomial α := f.comp g
abbrev IsSeparablePoly [CommRing α] (f : Polynomial α) : Prop := f.Separable
abbrev IsSquarefreePoly [CommRing α] (f : Polynomial α) : Prop := Squarefree f
abbrev IsIrreduciblePoly [Ring α] (f : Polynomial α) : Prop := Irreducible f
abbrev SplitsPoly [Field α] (f : Polynomial α) : Prop := f.Splits
noncomputable abbrev addPoly [Ring α] (f g : Polynomial α) : Polynomial α := f + g
noncomputable abbrev subPoly [Ring α] (f g : Polynomial α) : Polynomial α := f - g
noncomputable abbrev mulPoly [Ring α] (f g : Polynomial α) : Polynomial α := f * g
noncomputable abbrev negPoly [Ring α] (f : Polynomial α) : Polynomial α := -f
noncomputable abbrev powPoly [Ring α] (f : Polynomial α) (n : ℝ) : Polynomial α := f ^ (⌊n⌋₊)
noncomputable abbrev natTrailingDegreeOf [Ring α] (f : Polynomial α) : ℝ := (f.natTrailingDegree : ℝ)
noncomputable abbrev reversePoly [Ring α] (f : Polynomial α) : Polynomial α := f.reverse
noncomputable abbrev mirrorPoly [Ring α] (f : Polynomial α) : Polynomial α := f.mirror
noncomputable abbrev modByMonicOf [Ring α] (f g : Polynomial α) : Polynomial α := f %ₘ g
noncomputable abbrev divByMonicOf [Ring α] (f g : Polynomial α) : Polynomial α := f /ₘ g
abbrev IsPrimitivePoly [CommRing α] (f : Polynomial α) : Prop := f.IsPrimitive
noncomputable abbrev nextCoeffOf [Ring α] (f : Polynomial α) : α := f.nextCoeff
abbrev IsMonicOfDegreePoly [Ring α] (f : Polynomial α) (n : ℝ) : Prop := f.IsMonicOfDegree ⌊n⌋₊
noncomputable abbrev natSepDegreeOf [Field α] (f : Polynomial α) : ℝ := (f.natSepDegree : ℝ)
noncomputable abbrev cyclotomicOf [Ring α] (n : ℝ) : Polynomial α := Polynomial.cyclotomic ⌊n⌋₊ α
noncomputable abbrev ascPochhammerOf [Ring α] (n : ℝ) : Polynomial α := ascPochhammer α ⌊n⌋₊
noncomputable abbrev descPochhammerOf [Ring α] (n : ℝ) : Polynomial α := descPochhammer α ⌊n⌋₊
noncomputable abbrev minpolyOf (β : Type) [CommRing β] [Ring α] [Algebra β α] (x : α) : Polynomial β := minpoly β x
abbrev IsRootPoly [CommRing α] (f : Polynomial α) (a : α) : Prop := f.IsRoot a
noncomputable abbrev derivPoly [Ring α] (f : Polynomial α) : Polynomial α := Polynomial.derivative f
noncomputable abbrev coeffOf [Ring α] (n : ℝ) (f : Polynomial α) : α := f.coeff ⌊n⌋₊

/-! ### Simple graphs on a type of the article (batch 24) -/

abbrev AdjOf (G : SimpleGraph α) (v w : α) : Prop := G.Adj v w
abbrev IsCliqueOf (G : SimpleGraph α) (s : α → Prop) : Prop := G.IsClique s
abbrev IsIndepSetOf (G : SimpleGraph α) (s : α → Prop) : Prop := G.IsIndepSet s
abbrev IsVertexCoverOf (G : SimpleGraph α) (s : α → Prop) : Prop := G.IsVertexCover s
abbrev PreconnectedOf (G : SimpleGraph α) : Prop := G.Preconnected
abbrev ConnectedOf (G : SimpleGraph α) : Prop := G.Connected
abbrev completeGraphOf : SimpleGraph α := SimpleGraph.completeGraph α
abbrev commonNeighborsOf (G : SimpleGraph α) (v w : α) : α → Prop := G.commonNeighbors v w
abbrev neighborSetOf (G : SimpleGraph α) (v : α) : α → Prop := G.neighborSet v
abbrev IsContainedIn (H G : SimpleGraph α) : Prop := H.IsContained G
abbrev FreeOf (H G : SimpleGraph α) : Prop := H.Free G
abbrev IsCompleteMultipartiteOf (G : SimpleGraph α) : Prop := G.IsCompleteMultipartite
abbrev IsBipartiteWithOf (G : SimpleGraph α) (s t : α → Prop) : Prop := G.IsBipartiteWith s t
abbrev starGraphOf (r : α) : SimpleGraph α := SimpleGraph.starGraph r
abbrev IsIsolatedOf (G : SimpleGraph α) (v : α) : Prop := G.IsIsolated v
abbrev IsUniversalOf (G : SimpleGraph α) (v : α) : Prop := G.IsUniversal v

/-! ### Square matrices over a ring of the article (batch 25) -/

/-- The square matrices over `α` indexed by `n` (Mathlib `Matrix n n α`). -/
abbrev SqMatrix (n α : Type) : Type := Matrix n n α

variable {β : Type}
abbrev detOf [CommRing α] [Fintype β] [DecidableEq β] (A : SqMatrix β α) : α := Matrix.det A
open Classical in
noncomputable abbrev adjMatrixOf [Ring α] [Fintype β] [DecidableEq β] (G : SimpleGraph β) : SqMatrix β α := G.adjMatrix α
abbrev traceOf [Ring α] [Fintype β] (A : SqMatrix β α) : α := Matrix.trace A
abbrev transposeOf (A : SqMatrix β α) : SqMatrix β α := Matrix.transpose A
abbrev mulMat [Ring α] [Fintype β] (A B : SqMatrix β α) : SqMatrix β α := A * B
abbrev addMat [Ring α] (A B : SqMatrix β α) : SqMatrix β α := A + B
abbrev entryOf (A : SqMatrix β α) (i j : β) : α := A i j
abbrev IsSymmMat (A : SqMatrix β α) : Prop := Matrix.IsSymm A
abbrev diagOf (A : SqMatrix β α) (i : β) : α := Matrix.diag A i
abbrev hadamardOf [Ring α] (A B : SqMatrix β α) : SqMatrix β α := Matrix.hadamard A B
abbrev conjTransposeOf [Ring α] [StarRing α] (A : SqMatrix β α) : SqMatrix β α := Matrix.conjTranspose A
abbrev IsHermitianMat [Ring α] [StarRing α] (A : SqMatrix β α) : Prop := Matrix.IsHermitian A
abbrev IsDiagMat [Ring α] (A : SqMatrix β α) : Prop := Matrix.IsDiag A
abbrev oneMat [Ring α] [DecidableEq β] : SqMatrix β α := (1 : Matrix β β α)
abbrev NondegenerateMat [CommRing α] [Fintype β] (A : SqMatrix β α) : Prop := Matrix.Nondegenerate A
abbrev IsUnitMat [CommRing α] [Fintype β] [DecidableEq β] (A : SqMatrix β α) : Prop := IsUnit (show Matrix β β α from A)
abbrev subMat [Ring α] (A B : SqMatrix β α) : SqMatrix β α := A - B
abbrev negMat [Ring α] (A : SqMatrix β α) : SqMatrix β α := -A
abbrev singleOf [Ring α] [DecidableEq β] (a : α) (i j : β) : SqMatrix β α := Matrix.single i j a
abbrev adjugateOf [CommRing α] [Fintype β] [DecidableEq β] (A : SqMatrix β α) : SqMatrix β α := Matrix.adjugate A
noncomputable abbrev charpolyOf [CommRing α] [Fintype β] [DecidableEq β] (A : SqMatrix β α) : Polynomial α := Matrix.charpoly A
noncomputable abbrev powMat [Ring α] [Fintype β] [DecidableEq β] (A : SqMatrix β α) (n : ℝ) : SqMatrix β α :=
  (show Matrix β β α from A) ^ ⌊n⌋₊

/-! ### Relations of elements of an ordered set and of a space, and of maps (batch 30) -/

abbrev CovByOf [LT α] (a b : α) : Prop := a ⋖ b
abbrev WCovByOf [Preorder α] (a b : α) : Prop := a ⩿ b
abbrev IsAtomOf [PartialOrder α] [OrderBot α] (a : α) : Prop := IsAtom a
abbrev IsCoatomOf [PartialOrder α] [OrderTop α] (a : α) : Prop := IsCoatom a
abbrev IsSuccLimitOf [Preorder α] (a : α) : Prop := Order.IsSuccLimit a
abbrev IsSuccPrelimitOf [Preorder α] (a : α) : Prop := Order.IsSuccPrelimit a
abbrev IsPredLimitOf [Preorder α] (a : α) : Prop := Order.IsPredLimit a
abbrev IsPredPrelimitOf [Preorder α] (a : α) : Prop := Order.IsPredPrelimit a
abbrev IsRegularElem [Mul α] (a : α) : Prop := _root_.IsRegular a
abbrev IsRelPrimeOf [Monoid α] (a b : α) : Prop := IsRelPrime a b
abbrev CodisjointOf [PartialOrder α] [OrderTop α] (a b : α) : Prop := Codisjoint a b
abbrev SpecializesOf [TopologicalSpace α] (x y : α) : Prop := x ⤳ y
abbrev InseparableOf [TopologicalSpace α] (x y : α) : Prop := Inseparable x y
abbrev IsAntichainLE [LE α] (s : Set α) : Prop := IsAntichain (· ≤ ·) s
abbrev HasDenseRange {α β : Type} [TopologicalSpace β] (f : α → β) : Prop := DenseRange f
abbrev IsUniformInducingOf {α β : Type} [UniformSpace α] [UniformSpace β] (f : α → β) : Prop := IsUniformInducing f
abbrev IsUniformEmbeddingOf {α β : Type} [UniformSpace α] [UniformSpace β] (f : α → β) : Prop := IsUniformEmbedding f
noncomputable abbrev thickeningOf [PseudoEMetricSpace α] (δ : ℝ) (A : Set α) : Set α := Metric.thickening δ A
noncomputable abbrev cthickeningOf [PseudoEMetricSpace α] (δ : ℝ) (A : Set α) : Set α := Metric.cthickening δ A

/-! ### Segments: the Lean meanings of entries added in parallel

Each segment of `Leanify.Library.Types` writes the meanings of its constants under its own
heading, so that no two segments write the same lines. -/

/-! #### Segment A -/
-- «SegA3: meanings» (after this line)
abbrev SupIrredOf [Lattice α] (a : α) : Prop := SupIrred a
abbrev InfIrredOf [Lattice α] (a : α) : Prop := InfIrred a
abbrev SupPrimeOf [Lattice α] (a : α) : Prop := SupPrime a
abbrev InfPrimeOf [Lattice α] (a : α) : Prop := InfPrime a
abbrev IsComplementedOf [Lattice α] [BoundedOrder α] (a : α) : Prop := IsComplemented a
abbrev IsSupClosed [Lattice α] (s : Set α) : Prop := SupClosed s
abbrev IsInfClosed [Lattice α] (s : Set α) : Prop := InfClosed s
abbrev IsSublatticeOf [Lattice α] (s : Set α) : Prop := IsSublattice s
abbrev IsOrderIdeal [LE α] (s : Set α) : Prop := Order.IsIdeal s
abbrev IsOrderFilter [Preorder α] (s : Set α) : Prop := Order.IsPFilter s
abbrev IsCofinalOf [LE α] (s : Set α) : Prop := IsCofinal s
abbrev IsCoinitialOf [LE α] (s : Set α) : Prop := IsCoinitial s
abbrev IsMaxChainLE [LE α] (s : Set α) : Prop := IsMaxChain (· ≤ ·) s
abbrev IsMaxAntichainLE [LE α] (s : Set α) : Prop := IsMaxAntichain (· ≤ ·) s
abbrev IsBotOf [LE α] (a : α) : Prop := IsBot a
abbrev IsTopOf [LE α] (a : α) : Prop := IsTop a
abbrev uIccOf [Lattice α] (a b : α) : Set α := Set.uIcc a b
abbrev uIooOf [LinearOrder α] (a b : α) : Set α := Set.uIoo a b
abbrev IsPWOOf [Preorder α] (s : Set α) : Prop := s.IsPWO
abbrev IsWFOf [LT α] (s : Set α) : Prop := s.IsWF
abbrev IsScottContinuous {α β : Type} [Preorder α] [Preorder β] (f : α → β) : Prop := ScottContinuous f
abbrev IsLeftOrdContinuous {α β : Type} [Preorder α] [Preorder β] (f : α → β) : Prop := LeftOrdContinuous f
abbrev IsRightOrdContinuous {α β : Type} [Preorder α] [Preorder β] (f : α → β) : Prop := RightOrdContinuous f
abbrev IsGaloisConnection {α β : Type} [Preorder α] [Preorder β] (l : α → β) (u : β → α) : Prop := GaloisConnection l u


/-! Round 2: types with one element or a code, circular orders, elements of Heyting algebras,
subsets of ordered sets, maps, and relations. -/

abbrev KrullDimLEOf [Preorder α] (n : ℝ) : Prop := Order.KrullDimLE ⌊n⌋₊ α
abbrev IsCompactElementOf [PartialOrder α] (a : α) : Prop := IsCompactElement a
abbrev coheytingBoundaryOf [CoheytingAlgebra α] (a : α) : α := Coheyting.boundary a
abbrev himpOf [HeytingAlgebra α] (a b : α) : α := a ⇨ b
abbrev bihimpOf [HeytingAlgebra α] (a b : α) : α := bihimp a b
abbrev hnotOf [CoheytingAlgebra α] (a : α) : α := ￢a
abbrev btwOf [CircularPreorder α] (a b c : α) : Prop := btw a b c
abbrev sbtwOf [CircularPreorder α] (a b c : α) : Prop := sbtw a b c
abbrev cIccOf [CircularPreorder α] (a b : α) : Set α := Set.cIcc a b
abbrev cIooOf [CircularPreorder α] (a b : α) : Set α := Set.cIoo a b
abbrev IsClubOf [LinearOrder α] (s : Set α) : Prop := IsClub s
abbrev IsStationaryOf [LinearOrder α] (s : Set α) : Prop := IsStationary s
abbrev DirSupClosedOf [Preorder α] (s : Set α) : Prop := DirSupClosed s
abbrev DirSupInaccOf [Preorder α] (s : Set α) : Prop := DirSupInacc s
abbrev CountableSupClosedOf [LE α] (s : Set α) : Prop := CountableSupClosed s
abbrev CountableInfClosedOf [LE α] (s : Set α) : Prop := CountableInfClosed s
abbrev sSupIndepOf [CompleteLattice α] (s : Set α) : Prop := sSupIndep s
abbrev IntersectingOf [Lattice α] [OrderBot α] (s : Set α) : Prop := s.Intersecting
abbrev IsStrongAntichainLE [LE α] (s : Set α) : Prop := IsStrongAntichain (· ≤ ·) s
abbrev ThreeGPFreeOf [Monoid α] (s : Set α) : Prop := ThreeGPFree s
abbrev AddDissociatedOf [AddCommGroup α] (s : Set α) : Prop := AddDissociated s
abbrev MulDissociatedOf [CommGroup α] (s : Set α) : Prop := MulDissociated s
abbrev IsCofinalForOf [LE α] (s t : Set α) : Prop := IsCofinalFor s t
abbrev IsCoinitialForOf [LE α] (s t : Set α) : Prop := IsCoinitialFor s t
abbrev IsRelLowerSetOf [LE α] (s t : Set α) : Prop := IsRelLowerSet s (· ∈ t)
abbrev IsRelUpperSetOf [LE α] (s t : Set α) : Prop := IsRelUpperSet s (· ∈ t)
abbrev ordConnectedComponentOf [LinearOrder α] (s : Set α) (x : α) : Set α := Set.ordConnectedComponent s x
abbrev IsNormalOf {α β : Type} [LinearOrder α] [LinearOrder β] (f : α → β) : Prop := Order.IsNormal f
abbrev omegaScottContinuousOf {α β : Type} [OmegaCompletePartialOrder α] [OmegaCompletePartialOrder β] (f : α → β) : Prop :=
  OmegaCompletePartialOrder.ωScottContinuous f
abbrev IsOrderRightAdjointOf {α β : Type} [Preorder α] [Preorder β] (f : β → α) (g : α → β) : Prop := IsOrderRightAdjoint f g
abbrev EquitableOnOf {α β : Type} [LE β] [Add β] [One β] (s : Set α) (f : α → β) : Prop := s.EquitableOn f
abbrev IsPowMulOf [Monoid α] (f : α → ℝ) : Prop := IsPowMul f
abbrev IsStrictTotalOrderRel (r : α → α → Prop) : Prop := IsStrictTotalOrder α r
abbrev IsStrictWeakOrderRel (r : α → α → Prop) : Prop := IsStrictWeakOrder α r
abbrev IsOrderConnectedRel (r : α → α → Prop) : Prop := IsOrderConnected α r
abbrev IsDirectedRel (r : α → α → Prop) : Prop := IsDirected α r

/-! Round 3: properties of maps (constant, finite-to-one, Northcott, inverse on sets, extrema
on a set), the join of a relation, chains, pointwise meets and joins of sets, codes, the
radical of an order, Jordan-Hölder lattices, coverings by translates and approximate
subgroups, compressions, transpositions and piecewise maps. -/

abbrev IsConstMap {α β : Type} (f : α → β) : Prop := Function.IsConst f
abbrev IsFiniteToOneOf {α β : Type} (f : α → β) : Prop := Filter.TendstoCofinite f
abbrev IsNorthcottOf {α β : Type} [LE β] (f : α → β) : Prop := Northcott f
abbrev LeftInvOnOf {α β : Type} (g : α → β) (f : β → α) (s : Set β) : Prop := Set.LeftInvOn g f s
abbrev RightInvOnOf {α β : Type} (g : α → β) (f : β → α) (t : Set α) : Prop := Set.RightInvOn g f t
abbrev InvOnOf {α β : Type} (g : α → β) (f : β → α) (s : Set β) (t : Set α) : Prop := Set.InvOn g f s t
abbrev kernImageOf {α β : Type} (f : α → β) (s : Set α) : Set β := Set.kernImage f s
abbrev IsExtrOnOf {α β : Type} [Preorder β] (f : α → β) (s : Set α) (a : α) : Prop := IsExtrOn f s a
abbrev IsSuperChainLE [LE α] (s t : Set α) : Prop := SuperChain (· ≤ ·) s t
noncomputable abbrev succChainLE [LE α] (s : Set α) : Set α := SuccChain (· ≤ ·) s
noncomputable abbrev maxChainLE [LE α] : Set α := maxChain (· ≤ ·)
abbrev ChainClosureLE [LE α] (s : Set α) : Prop := ChainClosure (· ≤ ·) s
/-- The meets and the joins of two sets (Mathlib's notation `s ⊼ t`, `s ⊻ t`, whose instances on
sets are scoped in `SetFamily`). -/
abbrev infsOf [Lattice α] (s t : Set α) : Set α := @HasInfs.infs (Set α) Set.hasInfs s t
abbrev supsOf [Lattice α] (s t : Set α) : Set α := @HasSups.sups (Set α) Set.hasSups s t
abbrev encodeOf [Encodable α] (x : α) : ℝ := (Encodable.encode x : ℝ)
noncomputable abbrev ofNatOf [Denumerable α] (n : ℝ) : α := Denumerable.ofNat α ⌊n⌋₊
abbrev orderRadicalOf [CompleteLattice α] : α := Order.radical α
abbrev IsMaximalJHOf [Lattice α] [JordanHolderLattice α] (x y : α) : Prop := JordanHolderLattice.IsMaximal x y
abbrev IsCovBySMulOf [Monoid α] (K : ℝ) (A B : Set α) : Prop := CovBySMul α K A B
abbrev IsCovByVAddOf [AddMonoid α] (K : ℝ) (A B : Set α) : Prop := CovByVAdd α K A B
abbrev IsApproximateSubgroupOf [Group α] (K : ℝ) (A : Set α) : Prop := IsApproximateSubgroup K A
noncomputable abbrev ruzsaSzemerediNumberOf [Fintype α] [DecidableEq α] : ℝ := (ruzsaSzemerediNumber α : ℝ)
/-- Mathlib's compression asks for decidable disjointness and order: they are classical here. -/
noncomputable abbrev uvCompressOf [GeneralizedBooleanAlgebra α] (u v a : α) : α := by
  classical exact UV.compress u v a
/-- The transposition of two elements, with classical decidable equality. -/
noncomputable abbrev swapOf (a b : α) : α → α := by
  classical exact ⇑(Equiv.swap a b)
/-- The piecewise map, with classical decidable membership. -/
noncomputable abbrev piecewiseOf {α β : Type} (s : Set α) (f g : α → β) : α → β := by
  classical exact s.piecewise f g
abbrev IsBooleanGeneratorsOf [CompleteLattice α] (s : Set α) : Prop := IsCompactlyGenerated.BooleanGenerators s
abbrev coequalizerRelOf {α β : Type} (f g : α → β) : β → β → Prop := Function.Coequalizer.Rel f g
/-- A bad sequence for `≤` in a set, of a sequence of the reader (a function of the numbers, meant
at the natural numbers). -/
abbrev IsBadSeqLE [LE α] (s : Set α) (x : ℝ → α) : Prop :=
  Set.PartiallyWellOrderedOn.IsBadSeq (· ≤ ·) s (fun n : ℕ => x n)

-- (end of segment A)

/-! #### Segment B -/
-- «SegB3: meanings» (after this line)

abbrev IsAddUnitOf {α : Type} [AddMonoid α] (a : α) : Prop := IsAddUnit a
abbrev IsLeftRegularOf {α : Type} [Mul α] (a : α) : Prop := IsLeftRegular a
abbrev IsRightRegularOf {α : Type} [Mul α] (a : α) : Prop := IsRightRegular a
abbrev IsAddRegularOf {α : Type} [Add α] (a : α) : Prop := IsAddRegular a
abbrev IsAddLeftRegularOf {α : Type} [Add α] (a : α) : Prop := IsAddLeftRegular a
abbrev IsAddRightRegularOf {α : Type} [Add α] (a : α) : Prop := IsAddRightRegular a
abbrev IsMulCentralOf {α : Type} [Mul α] (a : α) : Prop := IsMulCentral a
abbrev IsAddCentralOf {α : Type} [Add α] (a : α) : Prop := IsAddCentral a
abbrev IsSumSqOf {α : Type} [NonUnitalNonAssocSemiring α] (a : α) : Prop := IsSumSq a
abbrev IsSumNonzeroSqOf {α : Type} [NonUnitalNonAssocSemiring α] (a : α) : Prop := IsSumNonzeroSq a
abbrev IsPrimalOf {α : Type} [Monoid α] (a : α) : Prop := IsPrimal a
abbrev IsQuasiregularOf {α : Type} [NonUnitalSemiring α] (a : α) : Prop := IsQuasiregular a
abbrev associatorOf {α : Type} [NonUnitalNonAssocRing α] (a b c : α) : α := associator a b c
abbrev shelfActOf {α : Type} [Shelf α] (a b : α) : α := Shelf.act a b
abbrev rackInvActOf {α : Type} [Rack α] (a b : α) : α := Rack.invAct a b
abbrev IsInvolutoryRack {α : Type} [Rack α] : Prop := Rack.IsInvolutory α
abbrev NormalizerConditionOf {α : Type} [Group α] : Prop := NormalizerCondition α
abbrev setCentralizerOf {α : Type} [Mul α] (S : Set α) : Set α := Set.centralizer S
abbrev addCenterOf {α : Type} [Add α] : Set α := Set.addCenter α
abbrev addCentralizerOf {α : Type} [Add α] (S : Set α) : Set α := Set.addCentralizer S
abbrev spectrumOf {α : Type} (β : Type) [CommRing β] [Ring α] [Algebra β α] (a : α) : Set β := spectrum β a
abbrev quasispectrumOf {α : Type} (β : Type) [CommRing β] [Ring α] [Algebra β α] (a : α) : Set β := quasispectrum β a
abbrev resolventSetOf {α : Type} (β : Type) [CommRing β] [Ring α] [Algebra β α] (a : α) : Set β := resolventSet β a
noncomputable abbrev trailingCoeffOf {α : Type} [Ring α] (f : Polynomial α) : α := f.trailingCoeff
noncomputable abbrev signVariationsOf {α : Type} [Ring α] [LinearOrder α] (f : Polynomial α) : ℝ := (f.signVariations : ℝ)
abbrev discrimOf {α : Type} [Ring α] (a b c : α) : α := discrim a b c
abbrev HasExpChar {α : Type} [Ring α] (p : ℝ) : Prop := ∃ n : ℕ, (n : ℝ) = p ∧ ExpChar α n
noncomputable abbrev ringExpCharOf {α : Type} [Ring α] : ℝ := (ringExpChar α : ℝ)


/-! ##### Segment B, round 2: elements of monoids, maps, lattice-ordered groups, euclidean domains -/

abbrev IsConjOf {α : Type} [Monoid α] (a b : α) : Prop := IsConj a b
abbrev IsAddConjOf {α : Type} [AddMonoid α] (a b : α) : Prop := IsAddConj a b
abbrev conjugatesOfElt {α : Type} [Monoid α] (a : α) : Set α := conjugatesOf a
abbrev addConjugatesOfElt {α : Type} [AddMonoid α] (a : α) : Set α := addConjugatesOf a
abbrev conjugatesOfSetOf {α : Type} [Group α] (s : Set α) : Set α := Group.conjugatesOfSet s
abbrev addConjugatesOfSetOf {α : Type} [AddGroup α] (s : Set α) : Set α := AddGroup.addConjugatesOfSet s
abbrev IsSelfInvOf {α : Type} [Inv α] (a : α) : Prop := IsSelfInv a
abbrev IsSelfNegOf {α : Type} [Neg α] (a : α) : Prop := IsSelfNeg a
abbrev IsStarProjectionOf {α : Type} [Mul α] [Star α] (p : α) : Prop := IsStarProjection p
abbrev IsAddIrreducibleOf {α : Type} [AddMonoid α] (p : α) : Prop := AddIrreducible p
abbrev DvdNotUnitOf {α : Type} [CommMonoidWithZero α] (a b : α) : Prop := DvdNotUnit a b
abbrev IsOddMap {α β : Type} [Neg α] [Neg β] (f : α → β) : Prop := Function.Odd f
abbrev IsEvenMap {α β : Type} [Neg α] (f : α → β) : Prop := Function.Even f
abbrev IsAntiperiodicMap {α β : Type} [Add α] [Neg β] (f : α → β) (c : α) : Prop := Function.Antiperiodic f c
abbrev mulSupportOf {α β : Type} [One β] (f : α → β) : Set α := Function.mulSupport f
abbrev HasFiniteSupportMap {α β : Type} [Zero β] (f : α → β) : Prop := Function.HasFiniteSupport f
abbrev HasFiniteMulSupportMap {α β : Type} [One β] (f : α → β) : Prop := Function.HasFiniteMulSupport f
abbrev IsNonarchimedeanMap {α β : Type} [Add α] [LinearOrder β] (f : α → β) : Prop := IsNonarchimedean f
abbrev IsAbsoluteValueMap {α β : Type} [Semiring α] [Semiring β] [PartialOrder β] (f : α → β) : Prop := IsAbsoluteValue f
abbrev IsSolidSet {α : Type} [Lattice α] [AddCommGroup α] (s : Set α) : Prop := LatticeOrderedAddCommGroup.IsSolid s
abbrev solidClosureOf {α : Type} [Lattice α] [AddCommGroup α] (s : Set α) : Set α := LatticeOrderedAddCommGroup.solidClosure s
abbrev posPartOf {α : Type} [Lattice α] [AddGroup α] (a : α) : α := a⁺
abbrev negPartOf {α : Type} [Lattice α] [AddGroup α] (a : α) : α := a⁻
abbrev roundOf {α : Type} [Ring α] [LinearOrder α] [FloorRing α] (x : α) : ℝ := ((round x : ℤ) : ℝ)
abbrev natFloorOf {α : Type} [Semiring α] [PartialOrder α] [FloorSemiring α] (x : α) : ℝ := ((⌊x⌋₊ : ℕ) : ℝ)
abbrev natCeilOf {α : Type} [Semiring α] [PartialOrder α] [FloorSemiring α] (x : α) : ℝ := ((⌈x⌉₊ : ℕ) : ℝ)
open Classical in
noncomputable abbrev euclGcdOf {α : Type} [EuclideanDomain α] (a b : α) : α := EuclideanDomain.gcd a b
open Classical in
noncomputable abbrev euclLcmOf {α : Type} [EuclideanDomain α] (a b : α) : α := EuclideanDomain.lcm a b
abbrev euclQuotOf {α : Type} [EuclideanDomain α] (a b : α) : α := a / b
abbrev euclRemOf {α : Type} [EuclideanDomain α] (a b : α) : α := a % b
abbrev normalizeOf {α : Type} [MonoidWithZero α] [NormalizationMonoid α] (a : α) : α := normalize a
abbrev HasMixedCharZero {α : Type} [CommRing α] (p : ℝ) : Prop := ∃ n : ℕ, (n : ℝ) = p ∧ MixedCharZero α n
abbrev kstarOf {α : Type} [KleeneAlgebra α] (a : α) : α := KStar.kstar a


/-! ##### Segment B, round 3: ordered monoids and modules, residuations, interval reductions -/

abbrev IsAddLECancellableOf {α : Type} [Add α] [LE α] (a : α) : Prop := AddLECancellable a
abbrev IsMulLECancellableOf {α : Type} [Mul α] [LE α] (a : α) : Prop := MulLECancellable a
open Classical in
noncomputable abbrev euclGcdAOf {α : Type} [EuclideanDomain α] (a b : α) : α := EuclideanDomain.gcdA a b
open Classical in
noncomputable abbrev euclGcdBOf {α : Type} [EuclideanDomain α] (a b : α) : α := EuclideanDomain.gcdB a b
noncomputable abbrev leftMulResiduationOf {α : Type} [Semigroup α] [CompleteLattice α] (x y : α) : α :=
  Quantale.leftMulResiduation x y
noncomputable abbrev rightMulResiduationOf {α : Type} [Semigroup α] [CompleteLattice α] (x y : α) : α :=
  Quantale.rightMulResiduation x y
noncomputable abbrev leftAddResiduationOf {α : Type} [AddSemigroup α] [CompleteLattice α] (x y : α) : α :=
  AddQuantale.leftAddResiduation x y
noncomputable abbrev rightAddResiduationOf {α : Type} [AddSemigroup α] [CompleteLattice α] (x y : α) : α :=
  AddQuantale.rightAddResiduation x y
abbrev IsRightDvdOf {α : Type} [Semigroup α] (a b : α) : Prop := RightDvd a b
abbrev pointReflectionOf {α : Type} (β : Type) [AddGroup β] [AddTorsor β α] (x y : α) : α :=
  @Equiv.pointReflection β α _ _ x y
-- (`toIcoMod` and the others are stated in an archimedean linearly ordered additive abelian
-- group with a period `p > 0`: these two properties of the order decide the value, and where
-- one fails the value is `b`, or `0`)
open Classical in
noncomputable abbrev icoReductionOf {α : Type} [AddCommGroup α] [LinearOrder α] (b p a : α) : α :=
  if h : IsOrderedAddMonoid α ∧ Archimedean α ∧ 0 < p then
    haveI := h.1; haveI := h.2.1; toIcoMod h.2.2 a b else b
open Classical in
noncomputable abbrev iocReductionOf {α : Type} [AddCommGroup α] [LinearOrder α] (b p a : α) : α :=
  if h : IsOrderedAddMonoid α ∧ Archimedean α ∧ 0 < p then
    haveI := h.1; haveI := h.2.1; toIocMod h.2.2 a b else b
open Classical in
noncomputable abbrev icoQuotientOf {α : Type} [AddCommGroup α] [LinearOrder α] (b p a : α) : ℝ :=
  if h : IsOrderedAddMonoid α ∧ Archimedean α ∧ 0 < p then
    haveI := h.1; haveI := h.2.1; ((toIcoDiv h.2.2 a b : ℤ) : ℝ) else 0
open Classical in
noncomputable abbrev iocQuotientOf {α : Type} [AddCommGroup α] [LinearOrder α] (b p a : α) : ℝ :=
  if h : IsOrderedAddMonoid α ∧ Archimedean α ∧ 0 < p then
    haveI := h.1; haveI := h.2.1; ((toIocDiv h.2.2 a b : ℤ) : ℝ) else 0
abbrev floorDivOf {α β : Type} [Ring β] [PartialOrder β] [AddCommGroup α] [PartialOrder α] [Module β α]
    [FloorDiv β α] (b : α) (a : β) : α := b ⌊/⌋ a
abbrev ceilDivOf {α β : Type} [Ring β] [PartialOrder β] [AddCommGroup α] [PartialOrder α] [Module β α]
    [CeilDiv β α] (b : α) (a : β) : α := b ⌈/⌉ a
noncomputable abbrev affineAddMonoidDimOf {α : Type} [AddCancelCommMonoid α] : ℝ :=
  ((AffineAddMonoid.dim α : ℕ) : ℝ)

-- (end of segment B)

/-! #### Segment C -/
-- «SegC3: meanings» (after this line)

-- (subsets and points of a space)
abbrev IsDiscreteSet [TopologicalSpace α] (s : Set α) : Prop := IsDiscrete s
abbrev IsPreirreducibleSet [TopologicalSpace α] (s : Set α) : Prop := IsPreirreducible s
abbrev IsSeparableSet [TopologicalSpace α] (s : Set α) : Prop := TopologicalSpace.IsSeparable s
abbrev IsCountablyCompactSet [TopologicalSpace α] (s : Set α) : Prop := IsCountablyCompact s
abbrev IsSeqCompactSet [TopologicalSpace α] (s : Set α) : Prop := IsSeqCompact s
abbrev IsCompleteIn [UniformSpace α] (s : Set α) : Prop := IsComplete s
abbrev IsConstructibleSet [TopologicalSpace α] (s : Set α) : Prop := Topology.IsConstructible s
abbrev IsRetrocompactSet [TopologicalSpace α] (s : Set α) : Prop := IsRetrocompact s
abbrev IsStableUnderSpecialization [TopologicalSpace α] (s : Set α) : Prop := StableUnderSpecialization s
abbrev IsStableUnderGeneralization [TopologicalSpace α] (s : Set α) : Prop := StableUnderGeneralization s
abbrev JoinedOf [TopologicalSpace α] (x y : α) : Prop := Joined x y
abbrev IsGenericPointOf [TopologicalSpace α] (x : α) (s : Set α) : Prop := IsGenericPoint x s
abbrev pathComponentOf [TopologicalSpace α] (x : α) : Set α := pathComponent x
abbrev nhdsKerOf [TopologicalSpace α] (s : Set α) : Set α := nhdsKer s
abbrev measurableAtomOf [MeasurableSpace α] (x : α) : Set α := measurableAtom x
noncomputable abbrev hausdorffDistOf [PseudoMetricSpace α] (s t : Set α) : ℝ := Metric.hausdorffDist s t
-- (maps between spaces)
abbrev ContinuousWithinAtOf {α β : Type} [TopologicalSpace α] [TopologicalSpace β] (f : α → β) (s : Set α) (x : α) : Prop :=
  ContinuousWithinAt f s x
abbrev IsLowerSemicontinuous {α β : Type} [TopologicalSpace α] [Preorder β] (f : α → β) : Prop := LowerSemicontinuous f
abbrev IsUpperSemicontinuous {α β : Type} [TopologicalSpace α] [Preorder β] (f : α → β) : Prop := UpperSemicontinuous f
abbrev IsLocallyConstantMap {α β : Type} [TopologicalSpace α] (f : α → β) : Prop := IsLocallyConstant f
abbrev IsOpenQuotientMapOf {α β : Type} [TopologicalSpace α] [TopologicalSpace β] (f : α → β) : Prop := IsOpenQuotientMap f
abbrev IsCoveringMapOf {α β : Type} [TopologicalSpace α] [TopologicalSpace β] (f : α → β) : Prop := IsCoveringMap f
abbrev IsDenseInducingOf {α β : Type} [TopologicalSpace α] [TopologicalSpace β] (f : α → β) : Prop := IsDenseInducing f
abbrev IsDenseEmbeddingOf {α β : Type} [TopologicalSpace α] [TopologicalSpace β] (f : α → β) : Prop := IsDenseEmbedding f
abbrev IsCoinducingOf {α β : Type} [TopologicalSpace α] [TopologicalSpace β] (f : α → β) : Prop := Topology.IsCoinducing f
abbrev IsLocallyLipschitz {α β : Type} [PseudoEMetricSpace α] [PseudoEMetricSpace β] (f : α → β) : Prop := LocallyLipschitz f
abbrev IsSpectralMapOf {α β : Type} [TopologicalSpace α] [TopologicalSpace β] (f : α → β) : Prop := IsSpectralMap f
abbrev IsSpecializingMap {α β : Type} [TopologicalSpace α] [TopologicalSpace β] (f : α → β) : Prop := SpecializingMap f
abbrev IsGeneralizingMap {α β : Type} [TopologicalSpace α] [TopologicalSpace β] (f : α → β) : Prop := GeneralizingMap f
-- (round 2: subsets, points and maps of spaces; sets of a real normed space)
abbrev IsCoboundedSet [Bornology α] (s : Set α) : Prop := Bornology.IsCobounded s
abbrev IsQuasiSeparatedSet [TopologicalSpace α] (s : Set α) : Prop := IsQuasiSeparated s
abbrev IsPreperfectSet [TopologicalSpace α] (s : Set α) : Prop := Preperfect s
abbrev SeparatedNhdsOf [TopologicalSpace α] (s t : Set α) : Prop := SeparatedNhds s t
abbrev IsSeqClosedSet [TopologicalSpace α] (s : Set α) : Prop := IsSeqClosed s
abbrev seqClosureOf [TopologicalSpace α] (s : Set α) : Set α := seqClosure s
abbrev AreMetricSeparated [PseudoEMetricSpace α] (s t : Set α) : Prop := Metric.AreSeparated s t
abbrev coborderOf [TopologicalSpace α] (s : Set α) : Set α := coborder s
abbrev irreducibleComponentOf [TopologicalSpace α] (x : α) : Set α := irreducibleComponent x
abbrev JoinedInOf [TopologicalSpace α] (s : Set α) (x y : α) : Prop := JoinedIn s x y
abbrev pathComponentInOf [TopologicalSpace α] (s : Set α) (x : α) : Set α := pathComponentIn s x
abbrev IsTopologicallyNilpotentElem [Ring α] [TopologicalSpace α] (a : α) : Prop := IsTopologicallyNilpotent a
abbrev IsStrictMapOf {α β : Type} [TopologicalSpace α] [TopologicalSpace β] (f : α → β) : Prop := Topology.IsStrictMap f
abbrev IsSeparatedMapOf {α β : Type} [TopologicalSpace α] (f : α → β) : Prop := IsSeparatedMap f
abbrev IsLocallyInjectiveMap {α β : Type} [TopologicalSpace α] (f : α → β) : Prop := IsLocallyInjective f
abbrev LowerSemicontinuousAtOf {α β : Type} [TopologicalSpace α] [Preorder β] (f : α → β) (x : α) : Prop := LowerSemicontinuousAt f x
abbrev UpperSemicontinuousAtOf {α β : Type} [TopologicalSpace α] [Preorder β] (f : α → β) (x : α) : Prop := UpperSemicontinuousAt f x
abbrev genericPointsOf [TopologicalSpace α] : Set α := genericPoints α
abbrev IsBaireMeasurableSet [TopologicalSpace α] (s : Set α) : Prop := BaireMeasurableSet s
abbrev IsStarConvexAt [NormedAddCommGroup α] [NormedSpace ℝ α] (x : α) (s : Set α) : Prop := StarConvex ℝ x s
abbrev IsStrictConvexSet [NormedAddCommGroup α] [NormedSpace ℝ α] (s : Set α) : Prop := StrictConvex ℝ s
abbrev IsBalancedSet [NormedAddCommGroup α] [NormedSpace ℝ α] (s : Set α) : Prop := Balanced ℝ s
abbrev IsAbsorbentSet [NormedAddCommGroup α] [NormedSpace ℝ α] (s : Set α) : Prop := Absorbent ℝ s
noncomputable abbrev gaugeOf [NormedAddCommGroup α] [NormedSpace ℝ α] (s : Set α) (x : α) : ℝ := gauge s x
-- (round 3: maps, subsets and points of spaces, numbers of spaces, and properties of spaces
-- that Mathlib states as definitions or with a universe for other types, as classes)
abbrev LowerSemicontinuousWithinAtOf {α β : Type} [TopologicalSpace α] [Preorder β] (f : α → β) (s : Set α) (x : α) : Prop :=
  LowerSemicontinuousWithinAt f s x
abbrev UpperSemicontinuousWithinAtOf {α β : Type} [TopologicalSpace α] [Preorder β] (f : α → β) (s : Set α) (x : α) : Prop :=
  UpperSemicontinuousWithinAt f s x
abbrev IsRightContinuousMap {α β : Type} [TopologicalSpace α] [Preorder α] [TopologicalSpace β] (f : α → β) : Prop :=
  IsRightContinuous f
abbrev IsLeftContinuousMap {α β : Type} [TopologicalSpace α] [Preorder α] [TopologicalSpace β] (f : α → β) : Prop :=
  IsLeftContinuous f
abbrev IsCadlagMap {α β : Type} [TopologicalSpace α] [Preorder α] [TopologicalSpace β] (f : α → β) : Prop := IsCadlag f
abbrev IsCagladMap {α β : Type} [TopologicalSpace α] [Preorder α] [TopologicalSpace β] (f : α → β) : Prop := IsCaglad f
abbrev IsLocallyConstructibleSet [TopologicalSpace α] (s : Set α) : Prop := Topology.IsLocallyConstructible s
abbrev IsClopenableSet [TopologicalSpace α] (s : Set α) : Prop := PolishSpace.IsClopenable s
abbrev IsSeqContinuousMap {α β : Type} [TopologicalSpace α] [TopologicalSpace β] (f : α → β) : Prop := SeqContinuous f
abbrev LocallyLipschitzOnOf {α β : Type} [PseudoEMetricSpace α] [PseudoEMetricSpace β] (f : α → β) (s : Set α) : Prop :=
  LocallyLipschitzOn s f
abbrev HasCompactMulSupportOf {α β : Type} [TopologicalSpace α] [One β] (f : α → β) : Prop := HasCompactMulSupport f
abbrev mulTSupportOf {α β : Type} [TopologicalSpace α] [One β] (f : α → β) : Set α := mulTSupport f
abbrev perfectKernelOf [TopologicalSpace α] (s : Set α) : Set α := CantorBendixson.perfectKernel s
abbrev closedPointsOf [TopologicalSpace α] : Set α := closedPoints α
noncomputable abbrev variationOnFromToOf {α β : Type} [LinearOrder α] [PseudoEMetricSpace β] (f : α → β) (s : Set α)
    (a b : α) : ℝ :=
  variationOnFromTo f s a b
abbrev IsHereditarilyLindelofSet [TopologicalSpace α] (s : Set α) : Prop := IsHereditarilyLindelof s
abbrev IsScottOpenSet [OmegaCompletePartialOrder α] (s : Set α) : Prop := Scott.IsOpen α s
abbrev HasLocallyFiniteSupport {α β : Type} [TopologicalSpace α] [Zero β] (f : α → β) : Prop := LocallyFiniteSupport f
noncomputable abbrev infsepOf [PseudoEMetricSpace α] (s : Set α) : ℝ := Set.infsep s
noncomputable abbrev leftLimOf {α β : Type} [LinearOrder α] [TopologicalSpace β] (f : α → β) (a : α) : β :=
  Function.leftLim f a
noncomputable abbrev rightLimOf {α β : Type} [LinearOrder α] [TopologicalSpace β] (f : α → β) (a : α) : β :=
  Function.rightLim f a
abbrev LocallyBoundedVariationOnOf {α β : Type} [LinearOrder α] [PseudoEMetricSpace β] (f : α → β) (s : Set α) : Prop :=
  LocallyBoundedVariationOn f s
abbrev AbsorbsOf [NormedAddCommGroup α] [NormedSpace ℝ α] (s t : Set α) : Prop := Absorbs ℝ s t
abbrev IsLocalExtrOf {α β : Type} [TopologicalSpace α] [Preorder β] (f : α → β) (a : α) : Prop := IsLocalExtr f a
abbrev IsLocalMaxOnOf {α β : Type} [TopologicalSpace α] [Preorder β] (f : α → β) (s : Set α) (a : α) : Prop :=
  IsLocalMaxOn f s a
abbrev IsLocalMinOnOf {α β : Type} [TopologicalSpace α] [Preorder β] (f : α → β) (s : Set α) (a : α) : Prop :=
  IsLocalMinOn f s a
abbrev IsLocalExtrOnOf {α β : Type} [TopologicalSpace α] [Preorder β] (f : α → β) (s : Set α) (a : α) : Prop :=
  IsLocalExtrOn f s a
abbrev IsLocallyClosedAtOf [TopologicalSpace α] (s : Set α) (x : α) : Prop := IsLocallyClosedAt s x
abbrev HasSeparatingCoverOf [TopologicalSpace α] (s t : Set α) : Prop := HasSeparatingCover s t
abbrev IsOrderGeneratingSet [CompleteLattice α] (s : Set α) : Prop := PrimitiveSpectrum.OrderGenerates s
abbrev SmallInductiveDimLTOf (α : Type) [TopologicalSpace α] (n : ℝ) : Prop := HasSmallInductiveDimensionLT α ⌊n⌋₊
abbrev SmallInductiveDimLEOf (α : Type) [TopologicalSpace α] (n : ℝ) : Prop := HasSmallInductiveDimensionLE α ⌊n⌋₊
class HasTietzeExtension (α : Type) [TopologicalSpace α] : Prop where out : TietzeExtension.{0} α
class IsLocallyContractibleSpace (α : Type) [TopologicalSpace α] : Prop where out : LocallyContractibleSpace α
class IsDeltaGeneratedSpace (α : Type) [TopologicalSpace α] : Prop where out : DeltaGeneratedSpace α
class IsScottTopology (α : Type) [Preorder α] [TopologicalSpace α] : Prop where out : Topology.IsScott α Set.univ
class IsCompactT2Projective (α : Type) [TopologicalSpace α] : Prop where out : CompactT2.Projective α
class IsScottHausdorffTopology (α : Type) [Preorder α] [TopologicalSpace α] : Prop where
  out : Topology.IsScottHausdorff α Set.univ
/-- Topological torsors over a group of the article, with the group named (Mathlib leaves it
implicit). -/
class IsTopologicalAddTorsorOver (β α : Type) [AddGroup β] [TopologicalSpace β] [AddTorsor β α] [TopologicalSpace α] :
    Prop where
  out : IsTopologicalAddTorsor (V := β) α
class IsTopologicalTorsorOver (β α : Type) [Group β] [TopologicalSpace β] [Torsor β α] [TopologicalSpace α] : Prop where
  out : IsTopologicalTorsor (V := β) α

-- (end of segment C)

/-! #### Segment D -/
-- «SegD3: meanings» (after this line)

/-- An element of an algebra that is integral, or separable, over the ring of its scalars. -/
abbrev IsIntegralOver {α : Type} (β : Type) [CommRing β] [Ring α] [Algebra β α] (x : α) : Prop := IsIntegral β x
abbrev IsSeparableOver {α : Type} (β : Type) [CommRing β] [Ring α] [Algebra β α] (x : α) : Prop := IsSeparable β x
/-- The separable and the inseparable degree of an extension of fields, as real numbers. -/
noncomputable abbrev finSepDegreeOf (α β : Type) [Field β] [Field α] [Algebra β α] : ℝ := (Field.finSepDegree β α : ℝ)
noncomputable abbrev finInsepDegreeOf (α β : Type) [Field β] [Field α] [Algebra β α] : ℝ := (Field.finInsepDegree β α : ℝ)
/-- A group-like element of a coalgebra. -/
abbrev IsGroupLikeOver {α : Type} (β : Type) [CommRing β] [AddCommGroup α] [Module β α] [Coalgebra β α] (a : α) : Prop :=
  IsGroupLikeElem β a

/-- `f(x + y) - f(x) - f(y)` of a map between additive abelian groups. -/
abbrev polarOf {α β : Type} [AddCommGroup α] [AddCommGroup β] (f : α → β) (x y : α) : β := QuadraticMap.polar f x y
/-- The permanent of a square matrix. -/
abbrev permanentOf {α β : Type} [CommRing α] [Fintype β] [DecidableEq β] (A : SqMatrix β α) : α := Matrix.permanent A
noncomputable abbrev wronskianOf {α : Type} [CommRing α] (f g : Polynomial α) : Polynomial α := Polynomial.wronskian f g
noncomputable abbrev scaleRootsOf {α : Type} [Ring α] (f : Polynomial α) (s : α) : Polynomial α := Polynomial.scaleRoots f s
noncomputable abbrev integralNormalizationOf {α : Type} [Ring α] (f : Polynomial α) : Polynomial α :=
  Polynomial.integralNormalization f
/-- Numbers of a group or a monoid, as real numbers. -/
noncomputable abbrev nilpotencyClassOf (α : Type) [Group α] : ℝ := (Group.nilpotencyClass α : ℝ)
noncomputable abbrev addNilpotencyClassOf (α : Type) [AddGroup α] : ℝ := (AddGroup.nilpotencyClass α : ℝ)
noncomputable abbrev exponentOf (α : Type) [Monoid α] : ℝ := (Monoid.exponent α : ℝ)
noncomputable abbrev addExponentOf (α : Type) [AddMonoid α] : ℝ := (AddMonoid.exponent α : ℝ)
noncomputable abbrev addOrderOfElem {α : Type} [AddMonoid α] (x : α) : ℝ := (addOrderOf x : ℝ)
abbrev IsOfFinAddOrderElem {α : Type} [AddMonoid α] (x : α) : Prop := IsOfFinAddOrder x
noncomputable abbrev multiplicityOf {α : Type} [Monoid α] (a b : α) : ℝ := (multiplicity a b : ℝ)
abbrev FiniteMultiplicityOf {α : Type} [Monoid α] (a b : α) : Prop := FiniteMultiplicity a b
abbrev commutatorSetOf (α : Type) [Group α] : Set α := commutatorSet α
abbrev addCommutatorSetOf (α : Type) [AddGroup α] : Set α := addCommutatorSet α
abbrev nonunitsOf (α : Type) [Monoid α] : Set α := nonunits α
/-- A block, and the fixed points, of an action of a group on a set. -/
abbrev IsBlockOf {α : Type} (β : Type) [Group β] [MulAction β α] (B : Set α) : Prop := MulAction.IsBlock β B
abbrev fixedPointsOf (α β : Type) [Group β] [MulAction β α] : Set α := MulAction.fixedPoints β α


/-! (round 2) Elements of an algebra over the ring of its scalars. -/
abbrev IsConjRootOver {α : Type} (β : Type) [CommRing β] [Ring α] [Algebra β α] (x y : α) : Prop := IsConjRoot β x y
abbrev IsStronglyTranscendentalOver {α : Type} (β : Type) [CommRing β] [CommRing α] [Algebra β α] (x : α) : Prop :=
  IsStronglyTranscendental β x
abbrev IsAlmostIntegralOver {α : Type} (β : Type) [CommRing β] [CommRing α] [Algebra β α] (x : α) : Prop := IsAlmostIntegral β x
abbrev IsPrimitiveElemOver {α : Type} (β : Type) [CommRing β] [Ring α] [Bialgebra β α] (a : α) : Prop :=
  Bialgebra.IsPrimitiveElem β a
noncomputable abbrev logDerivOf {α : Type} [Field α] [Differential α] (a : α) : α := Differential.logDeriv a
abbrev RingKrullDimLEOf (α : Type) [CommRing α] (n : ℝ) : Prop := Ring.KrullDimLE ⌊n⌋₊ α
/-- Properties of a type that Mathlib states as definitions, not classes, as classes (a class
of the vocabulary is a class of Lean), and the rank-nullity theorem for the modules in the
universe of the article's types. -/
class IsMulTorsionType (α : Type) [Monoid α] : Prop where out : IsMulTorsion α
class IsAddTorsionType (α : Type) [AddMonoid α] : Prop where out : IsAddTorsion α
class IsVirtuallyNilpotentGroup (α : Type) [Group α] : Prop where out : Group.IsVirtuallyNilpotent α
class IsVirtuallyNilpotentAddGroup (α : Type) [AddGroup α] : Prop where
  out : AddGroup.IsVirtuallyNilpotent α
class HasFiniteExponent (α : Type) [Monoid α] : Prop where out : Monoid.ExponentExists α
class HasFiniteAddExponent (α : Type) [AddMonoid α] : Prop where out : AddMonoid.ExponentExists α
class IsFiniteLengthModule (β α : Type) [Ring β] [AddCommGroup α] [Module β α] : Prop where
  out : IsFiniteLength β α
class IsIsotypicModule (β α : Type) [Ring β] [AddCommGroup α] [Module β α] : Prop where
  out : IsIsotypic β α
class IsLaskerModule (β α : Type) [CommRing β] [AddCommGroup α] [Module β α] : Prop where
  out : IsLasker β α
class HasRankNullityType (α : Type) [Ring α] : Prop where out : HasRankNullity.{0, 0} α
/-- Numbers of a number field, as real numbers; `0` for a field that is no number field (a
property of a type is no class that a constant of the vocabulary can ask for). -/
noncomputable abbrev nfDiscrOf (α : Type) [Field α] : ℝ :=
  open Classical in if h : NumberField α then ((@NumberField.discr α _ h : ℤ) : ℝ) else 0
noncomputable abbrev nfUnitRankOf (α : Type) [Field α] : ℝ :=
  open Classical in if h : NumberField α then ((@NumberField.Units.rank α _ h : ℕ) : ℝ) else 0
noncomputable abbrev nfRealPlacesOf (α : Type) [Field α] : ℝ :=
  open Classical in if h : NumberField α then ((@NumberField.InfinitePlace.nrRealPlaces α _ h : ℕ) : ℝ) else 0
noncomputable abbrev nfComplexPlacesOf (α : Type) [Field α] : ℝ :=
  open Classical in if h : NumberField α then ((@NumberField.InfinitePlace.nrComplexPlaces α _ h : ℕ) : ℝ) else 0
noncomputable abbrev nfRegulatorOf (α : Type) [Field α] : ℝ :=
  open Classical in if h : NumberField α then @NumberField.Units.regulator α _ h else 0
noncomputable abbrev nfTorsionOrderOf (α : Type) [Field α] : ℝ :=
  open Classical in if NumberField α then ((NumberField.Units.torsionOrder α : ℕ) : ℝ) else 0
noncomputable abbrev nfHouseOf {α : Type} [Field α] (x : α) : ℝ :=
  open Classical in if h : NumberField α then @NumberField.house α _ h x else 0
noncomputable abbrev nfClassNumberOf (α : Type) [Field α] : ℝ :=
  open Classical in if h : NumberField α then ((@NumberField.classNumber α _ h : ℕ) : ℝ) else 0
noncomputable abbrev nilpotencyIndexOf {α : Type} [Monoid α] [Zero α] (x : α) : ℝ := (nilpotencyClass x : ℝ)
abbrev IsRadicalElem {α : Type} [Monoid α] (y : α) : Prop := IsRadical y
/-- Subsets of a group, cosets, and numbers of a group. -/
abbrev IsComplementOf {α : Type} [Group α] (S T : Set α) : Prop := Subgroup.IsComplement S T
abbrev IsAddComplementOf {α : Type} [AddGroup α] (S T : Set α) : Prop := AddSubgroup.IsComplement S T
abbrev doubleCosetOf {α : Type} [Mul α] (a : α) (s t : Set α) : Set α := DoubleCoset.doubleCoset a s t
abbrev LeftCosetEquivalenceOf {α : Type} [Mul α] (s : Set α) (a b : α) : Prop := LeftCosetEquivalence s a b
abbrev RightCosetEquivalenceOf {α : Type} [Mul α] (s : Set α) (a b : α) : Prop := RightCosetEquivalence s a b
noncomputable abbrev commProbOf (α : Type) [Mul α] : ℝ := (commProb α : ℝ)
noncomputable abbrev freeRankOf (α : Type) [CommGroup α] : ℝ :=
  open Classical in if h : Group.FG α then ((@CommGroup.freeRank α _ h : ℕ) : ℝ) else 0
abbrev IsSemilinearSetOf {α : Type} [AddCommMonoid α] (s : Set α) : Prop := IsSemilinearSet s
/-- Blocks and fixed points of an action. -/
abbrev IsTrivialBlockOf {α : Type} (B : Set α) : Prop := MulAction.IsTrivialBlock B
abbrev IsFixedBlockOf {α : Type} (β : Type) [Group β] [MulAction β α] (B : Set α) : Prop := MulAction.IsFixedBlock β B
abbrev IsInvariantBlockOf {α : Type} (β : Type) [Group β] [MulAction β α] (B : Set α) : Prop := MulAction.IsInvariantBlock β B
abbrev addFixedPointsOf (α β : Type) [AddMonoid β] [AddAction β α] : Set α := AddAction.fixedPoints β α
abbrev IsAddFixedBlockOf {α : Type} (β : Type) [AddMonoid β] [AddAction β α] (B : Set α) : Prop := AddAction.IsFixedBlock β B
abbrev IsAddInvariantBlockOf {α : Type} (β : Type) [AddMonoid β] [AddAction β α] (B : Set α) : Prop :=
  AddAction.IsInvariantBlock β B
/-- A commutative ring that is integrally closed in a commutative algebra over it. -/
abbrev IsIntegrallyClosedInOf (α β : Type) [CommRing α] [CommRing β] [Algebra α β] : Prop := IsIntegrallyClosedIn α β

/-! (round 3) Valuative relations, racks, divisible groups, modules and algebras. -/
abbrev VLeOf {α : Type} [CommRing α] [ValuativeRel α] (x y : α) : Prop := ValuativeRel.vle x y
abbrev VLtOf {α : Type} [CommRing α] [ValuativeRel α] (x y : α) : Prop := ValuativeRel.vlt x y
abbrev VEqOf {α : Type} [CommRing α] [ValuativeRel α] (x y : α) : Prop := ValuativeRel.veq x y
/-- Properties and structures that Mathlib states as definitions, or with a second parameter
that the vocabulary fixes (the integers), as classes of one type. -/
class IsAbelianRackType (α : Type) [Rack α] : Prop where out : Rack.IsAbelian α
abbrev DivisibleByInt (α : Type) [AddGroup α] : Type := DivisibleBy α ℤ
abbrev RootableByInt (α : Type) [Group α] : Type := RootableBy α ℤ
class IsTorsionModule (β α : Type) [Ring β] [AddCommGroup α] [Module β α] : Prop where
  out : Module.IsTorsion β α
class IsBaerModule (β α : Type) [Ring β] [AddCommGroup α] [Module β α] : Prop where
  out : Module.Baer β α
abbrev LeftAddCosetEquivalenceOf {α : Type} [Add α] (s : Set α) (a b : α) : Prop := LeftAddCosetEquivalence s a b
abbrev RightAddCosetEquivalenceOf {α : Type} [Add α] (s : Set α) (a b : α) : Prop := RightAddCosetEquivalence s a b
noncomputable abbrev addFreeRankOf (α : Type) [AddCommGroup α] : ℝ :=
  open Classical in if h : AddGroup.FG α then ((@AddCommGroup.freeRank α _ h : ℕ) : ℝ) else 0
abbrev IsLinearSetOf {α : Type} [AddCommMonoid α] (s : Set α) : Prop := IsLinearSet s
abbrev IsProperLinearSetOf {α : Type} [AddCommMonoid α] (s : Set α) : Prop := IsProperLinearSet s
abbrev IsProperSemilinearSetOf {α : Type} [AddCommMonoid α] (s : Set α) : Prop := IsProperSemilinearSet s
/-- Numbers of a binomial ring, the resolvent of an element of an algebra, polynomials of a field. -/
noncomputable abbrev ringChooseOf {α : Type} [CommRing α] [BinomialRing α] (r : α) (n : ℝ) : α := Ring.choose r ⌊n⌋₊
noncomputable abbrev ringMultichooseOf {α : Type} [CommRing α] [BinomialRing α] (r : α) (n : ℝ) : α := Ring.multichoose r ⌊n⌋₊
noncomputable abbrev resolventOf {α : Type} {β : Type} [CommRing β] [Ring α] [Algebra β α] (a : α) (r : β) : α :=
  resolvent a r
abbrev HasEnoughRootsOfUnityOf (α : Type) [CommRing α] (n : ℝ) : Prop := HasEnoughRootsOfUnity α ⌊n⌋₊
abbrev quadAlgDiscrOf {α : Type} [CommRing α] (a b : α) : α := QuadraticAlgebra.discr a b
noncomputable abbrev basisDivisorOf {α : Type} [Field α] (x y : α) : Polynomial α := Lagrange.basisDivisor x y
abbrev IsAlgIndepSetOver {α : Type} (β : Type) [CommRing β] [CommRing α] [Algebra β α] (s : Set α) : Prop :=
  AlgebraicIndepOn β id s
/-- Lie algebras: Engel's property (for the Lie modules in the universe of the article's types),
and the derived length, as a real number. -/
class IsEngelianLieAlgebra (β α : Type) [CommRing β] [LieRing α] [LieAlgebra β α] : Prop where
  out : LieAlgebra.IsEngelian.{0, 0, 0} β α
noncomputable abbrev lieDerivedLengthOf (α β : Type) [CommRing β] [LieRing α] [LieAlgebra β α] : ℝ :=
  (LieAlgebra.derivedLength β α : ℝ)
/-- Elements of a coalgebra, two modules, purely inseparable and standard smooth algebras,
vectors of a module over an ordered ring. -/
abbrev IsSkewPrimitiveOver {α : Type} (β : Type) [CommRing β] [AddCommGroup α] [Module β α] [Coalgebra β α]
    (g h a : α) : Prop := Coalgebra.IsSkewPrimitiveElem β g h a
abbrev IsIsotypicOfTypeOf (α β γ : Type) [Ring γ] [AddCommGroup α] [Module γ α] [AddCommGroup β] [Module γ β] : Prop :=
  IsIsotypicOfType γ α β
noncomputable abbrev pinsExponentOf (α β : Type) [CommRing β] [Ring α] [Algebra β α] : ℝ :=
  open Classical in if h : IsPurelyInseparable.HasExponent β α then (haveI := h; (IsPurelyInseparable.exponent β α : ℝ)) else 0
noncomputable abbrev pinsElemExponentOf {α : Type} (β : Type) [Field β] [Field α] [Algebra β α] (a : α) : ℝ :=
  open Classical in if h : IsPurelyInseparable β α then (haveI := h; (IsPurelyInseparable.elemExponent β a : ℝ)) else 0
noncomputable abbrev stdSmoothRelDimOf (α β : Type) [CommRing β] [CommRing α] [Algebra β α] : ℝ :=
  open Classical in if h : Algebra.IsStandardSmooth β α then
    (haveI := h; (Algebra.IsStandardSmooth.relativeDimension β α : ℝ)) else 0
abbrev SameRayReal {α : Type} [AddCommGroup α] [Module ℝ α] (x y : α) : Prop := SameRay ℝ x y

-- (end of segment D)

/-! #### Segment E -/
-- «SegE3: meanings» (after this line)

/-! Simple graphs on a type of the article (segment E, round 2). -/

abbrev graphSupportOf (G : SimpleGraph α) : α → Prop := G.support
abbrev edgeGraphOf (s t : α) : SimpleGraph α := SimpleGraph.edge s t
abbrev emptyGraphOf : SimpleGraph α := SimpleGraph.emptyGraph α
abbrev hasseOf [Preorder α] : SimpleGraph α := SimpleGraph.hasse α
abbrev mulCayleyOf [Mul α] (s : α → Prop) : SimpleGraph α := SimpleGraph.mulCayley s
abbrev addCayleyOf [Add α] (s : α → Prop) : SimpleGraph α := SimpleGraph.addCayley s
abbrev circulantGraphOf [AddGroup α] (s : α → Prop) : SimpleGraph α := SimpleGraph.circulantGraph s
open Classical in
noncomputable abbrev lapMatrixOf [Ring α] [Fintype β] [DecidableEq β] (G : SimpleGraph β) : SqMatrix β α := G.lapMatrix α
open Classical in
noncomputable abbrev degMatrixOf [Ring α] [Fintype β] [DecidableEq β] (G : SimpleGraph β) : SqMatrix β α := G.degMatrix α
abbrev IsCompleteBetweenOf (G : SimpleGraph α) (s t : α → Prop) : Prop := G.IsCompleteBetween s t
abbrev betweenOf (G : SimpleGraph α) (s t : α → Prop) : SimpleGraph α := G.between s t
abbrev deleteIncidenceSetOf (G : SimpleGraph α) (x : α) : SimpleGraph α := G.deleteIncidenceSet x
abbrev LocallyLinearOf (G : SimpleGraph α) : Prop := G.LocallyLinear
abbrev EdgeDisjointTrianglesOf (G : SimpleGraph α) : Prop := G.EdgeDisjointTriangles
abbrev IsEdgeConnectedOf (G : SimpleGraph α) (k : ℝ) : Prop := G.IsEdgeConnected ⌊k⌋₊
abbrev IsEdgeReachableOf (G : SimpleGraph α) (k : ℝ) (u v : α) : Prop := G.IsEdgeReachable ⌊k⌋₊ u v
abbrev universalVertsOf (G : SimpleGraph α) : α → Prop := G.universalVerts
noncomputable abbrev graphCenterOf (G : SimpleGraph α) : α → Prop := G.center
abbrev comapGraphOf (f : α → β) (G : SimpleGraph β) : SimpleGraph α := G.comap f

/-! Square matrices over a ring, indexed by a finite index set (segment E, round 2). -/

abbrev IsAdjMatrixOf [Ring α] (A : SqMatrix β α) : Prop := Matrix.IsAdjMatrix A
open Classical in
noncomputable abbrev complMatOf [Ring α] (A : SqMatrix β α) : SqMatrix β α := Matrix.compl A
noncomputable abbrev charpolyRevOf [CommRing α] [Fintype β] [DecidableEq β] (A : SqMatrix β α) : Polynomial α := Matrix.charpolyRev A
noncomputable abbrev discrMatOf [CommRing α] [Fintype β] [DecidableEq β] (A : SqMatrix β α) : α := Matrix.discr A
abbrev IsHadamardMat [Ring α] [StarRing α] [Fintype β] [DecidableEq β] (A : SqMatrix β α) : Prop := Matrix.IsHadamard A
abbrev IsTotallyUnimodularMat [CommRing α] (A : SqMatrix β α) : Prop := Matrix.IsTotallyUnimodular A
abbrev IsIrreducibleMat [Ring α] [LinearOrder α] (A : SqMatrix β α) : Prop := Matrix.IsIrreducible A
abbrev IsPrimitiveMat [Ring α] [LinearOrder α] [Fintype β] [DecidableEq β] (A : SqMatrix β α) : Prop := Matrix.IsPrimitive A
abbrev HasOrthogonalRowsMat [Ring α] [Fintype β] (A : SqMatrix β α) : Prop := Matrix.HasOrthogonalRows A
abbrev HasOrthogonalColsMat [Ring α] [Fintype β] (A : SqMatrix β α) : Prop := Matrix.HasOrthogonalCols A
abbrev swapMatOf [Ring α] [DecidableEq β] (i j : β) : SqMatrix β α := Matrix.swap α i j
abbrev SeparatingLeftMat [Ring α] [Fintype β] (A : SqMatrix β α) : Prop := Matrix.SeparatingLeft A
abbrev SeparatingRightMat [Ring α] [Fintype β] (A : SqMatrix β α) : Prop := Matrix.SeparatingRight A
abbrev transvectionOf [CommRing α] [DecidableEq β] (c : α) (i j : β) : SqMatrix β α := Matrix.transvection i j c

/-! Polynomials over a ring (segment E, round 2). -/

noncomputable abbrev eraseLeadOf [Ring α] (f : Polynomial α) : Polynomial α := f.eraseLead
noncomputable abbrev divXOf [Ring α] (f : Polynomial α) : Polynomial α := f.divX
noncomputable abbrev erasePolyOf [Ring α] (f : Polynomial α) (n : ℝ) : Polynomial α := f.erase ⌊n⌋₊
noncomputable abbrev updatePolyOf [Ring α] (f : Polynomial α) (n : ℝ) (a : α) : Polynomial α := f.update ⌊n⌋₊ a
noncomputable abbrev reflectPolyOf [Ring α] (f : Polynomial α) (n : ℝ) : Polynomial α := Polynomial.reflect ⌊n⌋₊ f
noncomputable abbrev contractPolyOf [CommRing α] (f : Polynomial α) (p : ℝ) : Polynomial α := Polynomial.contract ⌊p⌋₊ f
abbrev IsTrailingMonicPoly [Ring α] (f : Polynomial α) : Prop := f.TrailingMonic
noncomputable abbrev nextCoeffUpOf [Ring α] (f : Polynomial α) : α := f.nextCoeffUp
noncomputable abbrev cancelLeadsOf [Ring α] (f g : Polynomial α) : Polynomial α := f.cancelLeads g
noncomputable abbrev discrPolyOf [CommRing α] (f : Polynomial α) : α := f.discr
noncomputable abbrev rootSetOf (β : Type) [CommRing β] [Field α] [Algebra β α] (f : Polynomial β) : α → Prop := f.rootSet α
noncomputable abbrev annIdealGeneratorOf (β : Type) [Field β] [Ring α] [Algebra β α] (a : α) : Polynomial β :=
  Polynomial.annIdealGenerator β a
noncomputable abbrev factorPolyOf [Field α] (f : Polynomial α) : Polynomial α := Polynomial.factor f
noncomputable abbrev nthRootsSetOf [Field α] (n : ℝ) (a : α) : α → Prop :=
  fun x => x ∈ Polynomial.nthRootsFinset ⌊n⌋₊ a
noncomputable abbrev coeffsSetOf [Ring α] (f : Polynomial α) : α → Prop := fun a => a ∈ f.coeffs
noncomputable abbrev supNormPolyOf [SeminormedRing α] (f : Polynomial α) : ℝ := f.supNorm
noncomputable abbrev bernsteinOf [CommRing α] (n k : ℝ) : Polynomial α := bernsteinPolynomial α ⌊n⌋₊ ⌊k⌋₊
noncomputable abbrev vietaLucasOf [CommRing α] (n : ℝ) : Polynomial α := Polynomial.Chebyshev.C α ⌊n⌋
noncomputable abbrev vietaFibonacciOf [CommRing α] (n : ℝ) : Polynomial α := Polynomial.Chebyshev.S α ⌊n⌋
noncomputable abbrev dicksonOf [CommRing α] (n k : ℝ) (a : α) : Polynomial α := Polynomial.dickson ⌊k⌋₊ a ⌊n⌋₊
noncomputable abbrev fieldDivPolyOf [Field α] (f g : Polynomial α) : Polynomial α := f / g
noncomputable abbrev fieldModPolyOf [Field α] (f g : Polynomial α) : Polynomial α := f % g

/-! Simple graphs on a type of the article (segment E, round 3). -/

abbrev CliqueFreeOnOf (G : SimpleGraph α) (s : α → Prop) (n : ℝ) : Prop := G.CliqueFreeOn s ⌊n⌋₊
abbrev IndepSetFreeOnOf (G : SimpleGraph α) (s : α → Prop) (n : ℝ) : Prop := G.IndepSetFreeOn s ⌊n⌋₊
abbrev IndepSetFreeOf (G : SimpleGraph α) (n : ℝ) : Prop := G.IndepSetFree ⌊n⌋₊
abbrev IsCyclesOf (G : SimpleGraph α) : Prop := G.IsCycles
abbrev IsMatchingFreeOf (G : SimpleGraph α) : Prop := G.IsMatchingFree
abbrev IsTutteViolatorOf (G : SimpleGraph α) (s : α → Prop) : Prop := G.IsTutteViolator s
abbrev IsAlternatingOf (G H : SimpleGraph α) : Prop := G.IsAlternating H
abbrev PartitionableOf (G : SimpleGraph α) (n : ℝ) : Prop := G.Partitionable ⌊n⌋₊
abbrev IsIndContainedIn (H G : SimpleGraph α) : Prop := H.IsIndContained G
noncomputable abbrev killCopiesOf (G H : SimpleGraph α) : SimpleGraph α := G.killCopies H
noncomputable abbrev copyCountOf [Fintype α] (G H : SimpleGraph α) : ℝ := (G.copyCount H : ℝ)
noncomputable abbrev labelledCopyCountOf [Fintype α] (G H : SimpleGraph α) : ℝ := (G.labelledCopyCount H : ℝ)
open Classical in
noncomputable abbrev replaceVertexOf (G : SimpleGraph α) (t s : α) : SimpleGraph α := G.replaceVertex s t
noncomputable abbrev extremalNumberOf (n : ℝ) (H : SimpleGraph α) : ℝ := (SimpleGraph.extremalNumber ⌊n⌋₊ H : ℝ)
noncomputable abbrev turanDensityOf (H : SimpleGraph α) : ℝ := SimpleGraph.turanDensity H
open Classical in
abbrev IsTuranMaximalOf [Fintype α] (G : SimpleGraph α) (r : ℝ) : Prop := G.IsTuranMaximal ⌊r⌋₊
open Classical in
abbrev FarFromTriangleFreeOf [Fintype α] (G : SimpleGraph α) (ε : ℝ) : Prop := G.FarFromTriangleFree ε
abbrev IsMaximumCliqueOf [Fintype α] (G : SimpleGraph α) (s : α → Prop) : Prop :=
  ∃ t : Finset α, (↑t : Set α) = s ∧ G.IsMaximumClique t
abbrev IsMaximumIndepSetOf [Fintype α] (G : SimpleGraph α) (s : α → Prop) : Prop :=
  ∃ t : Finset α, (↑t : Set α) = s ∧ G.IsMaximumIndepSet t

/-! Square matrices over a ring, indexed by a finite index set (segment E, round 3). -/

abbrev IsBlockTriangularMat [Ring α] (A : SqMatrix β α) (b : β → ℝ) : Prop := Matrix.BlockTriangular A b
abbrev updateRowOf [DecidableEq β] (A : SqMatrix β α) (i : β) (v : β → α) : SqMatrix β α := Matrix.updateRow A i v
abbrev updateColOf [DecidableEq β] (A : SqMatrix β α) (j : β) (v : β → α) : SqMatrix β α := Matrix.updateCol A j v
abbrev vecMulVecOf [Ring α] (v w : β → α) : SqMatrix β α := Matrix.vecMulVec v w
abbrev RowEquivalentMat [CommRing α] [Fintype β] [DecidableEq β] (A B : SqMatrix β α) : Prop := Matrix.RowEquivalent A B
abbrev rowScaleOf [Ring α] [DecidableEq β] (i : β) (c : α) : SqMatrix β α := Matrix.rowScale i c
abbrev HasEntriesInMat (A : SqMatrix β α) (s : α → Prop) : Prop := A ∈ Set.matrix s
abbrev IsSkewAdjointMat [CommRing α] [Fintype β] (J A : SqMatrix β α) : Prop := Matrix.IsSkewAdjoint J A
abbrev IsAdjointPairMat [CommRing α] [Fintype β] (J J' A A' : SqMatrix β α) : Prop := Matrix.IsAdjointPair J J' A A'

/-! Polynomials over a ring (segment E, round 3). -/

noncomputable abbrev cyclotomicPrimOf [CommRing α] [IsDomain α] (n : ℝ) : Polynomial α := Polynomial.cyclotomic' ⌊n⌋₊ α
noncomputable abbrev hilbertPolyOf [Field α] (f : Polynomial α) (d : ℝ) : Polynomial α := Polynomial.hilbertPoly f ⌊d⌋₊
noncomputable abbrev newtonMapOf [CommRing α] (f : Polynomial α) (x : α) : α := f.newtonMap x
abbrev HasSeparableContractionPoly [CommRing α] (f : Polynomial α) (q : ℝ) : Prop := Polynomial.HasSeparableContraction ⌊q⌋₊ f
noncomputable abbrev trinomialOf [Ring α] (u v w : α) (k m n : ℝ) : Polynomial α :=
  Polynomial.trinomial ⌊k⌋₊ ⌊m⌋₊ ⌊n⌋₊ u v w
noncomputable abbrev preHilbertPolyOf [Field α] (d k : ℝ) : Polynomial α := Polynomial.preHilbertPoly α ⌊d⌋₊ ⌊k⌋₊

/-! More of graphs, and of matrices indexed by an ordered set (segment E, round 3). -/

open Classical in
abbrev IsExtremalFreeOf [Fintype α] (G H : SimpleGraph α) : Prop := G.IsExtremal H.Free
abbrev IsTotallyNonnegMat [CommRing α] [PartialOrder α] [PartialOrder β] (A : SqMatrix β α) : Prop :=
  Matrix.IsTotallyNonneg A
abbrev IsRowEchelonMat [Ring α] [LT β] (A : SqMatrix β α) : Prop := Matrix.IsRowEchelon A
abbrev IsReducedRowEchelonMat [Ring α] [LT β] (A : SqMatrix β α) : Prop := Matrix.IsReducedRowEchelon A
noncomputable abbrev smevalOf (β : Type) [CommRing β] [Ring α] [Algebra β α] (f : Polynomial β) (x : α) : α :=
  f.smeval x
abbrev circulantOf [Sub β] (v : β → α) : SqMatrix β α := Matrix.circulant v

-- (end of segment E)

/-! #### Segment F -/
-- «SegF3: meanings» (after this line)

/-! Round 3: sets of metric spaces and of real normed spaces, points between points, maps
between real normed spaces and between diffeological spaces. -/

abbrev IsCosphericalSet [MetricSpace α] (s : Set α) : Prop := EuclideanGeometry.Cospherical s
abbrev IsConcyclicSet [NormedAddCommGroup α] [NormedSpace ℝ α] (s : Set α) : Prop := EuclideanGeometry.Concyclic s
abbrev WbtwOf [NormedAddCommGroup α] [NormedSpace ℝ α] (x y z : α) : Prop := Wbtw ℝ x y z
abbrev SbtwOf [NormedAddCommGroup α] [NormedSpace ℝ α] (x y z : α) : Prop := Sbtw ℝ x y z
abbrev IsCompactOperatorMap {α β : Type} [Zero α] [TopologicalSpace α] [TopologicalSpace β] (f : α → β) : Prop :=
  IsCompactOperator f
abbrev IsAbsConvexSet [NormedAddCommGroup α] [NormedSpace ℝ α] (s : Set α) : Prop := AbsConvex ℝ s
abbrev IsVonNBoundedSet [NormedAddCommGroup α] [NormedSpace ℝ α] (s : Set α) : Prop := Bornology.IsVonNBounded ℝ s
abbrev IsAnalyticSet [TopologicalSpace α] (s : Set α) : Prop := MeasureTheory.AnalyticSet s
abbrev IsAmpleSet [NormedAddCommGroup α] [NormedSpace ℝ α] (s : Set α) : Prop := AmpleSet s
abbrev convexJoinOf [NormedAddCommGroup α] [NormedSpace ℝ α] (s t : Set α) : Set α := convexJoin ℝ s t
abbrev balancedCoreOf [NormedAddCommGroup α] [NormedSpace ℝ α] (s : Set α) : Set α := balancedCore ℝ s
abbrev balancedHullOf [NormedAddCommGroup α] [NormedSpace ℝ α] (s : Set α) : Set α := balancedHull ℝ s
abbrev intrinsicInteriorOf [NormedAddCommGroup α] [NormedSpace ℝ α] (s : Set α) : Set α := intrinsicInterior ℝ s
abbrev intrinsicClosureOf [NormedAddCommGroup α] [NormedSpace ℝ α] (s : Set α) : Set α := intrinsicClosure ℝ s
abbrev intrinsicFrontierOf [NormedAddCommGroup α] [NormedSpace ℝ α] (s : Set α) : Set α := intrinsicFrontier ℝ s
abbrev exposedPointsOf [NormedAddCommGroup α] [NormedSpace ℝ α] (s : Set α) : Set α := s.exposedPoints ℝ
abbrev IsExtremeIn [NormedAddCommGroup α] [NormedSpace ℝ α] (s t : Set α) : Prop := IsExtreme ℝ s t
noncomputable abbrev normalizeVecOf [NormedAddCommGroup α] [NormedSpace ℝ α] (x : α) : α := NormedSpace.normalize x
abbrev tangentConeAtOf [NormedAddCommGroup α] [NormedSpace ℝ α] (s : Set α) (x : α) : Set α := tangentConeAt ℝ s x
abbrev posTangentConeAtOf [NormedAddCommGroup α] [NormedSpace ℝ α] (s : Set α) (x : α) : Set α := posTangentConeAt s x
abbrev affineSegmentOf [NormedAddCommGroup α] [NormedSpace ℝ α] (x y : α) : Set α := affineSegment ℝ x y
abbrev MeasurablySeparableOf [MeasurableSpace α] (s t : Set α) : Prop := MeasureTheory.MeasurablySeparable s t
abbrev IsConformalOf {α β : Type} [NormedAddCommGroup α] [NormedSpace ℝ α] [NormedAddCommGroup β] [NormedSpace ℝ β]
    (f : α → β) : Prop := Conformal f
abbrev ConformalAtOf {α β : Type} [NormedAddCommGroup α] [NormedSpace ℝ α] [NormedAddCommGroup β] [NormedSpace ℝ β]
    (f : α → β) (x : α) : Prop := ConformalAt f x
abbrev HasTemperateGrowthMap {α β : Type} [NormedAddCommGroup α] [NormedSpace ℝ α] [NormedAddCommGroup β]
    [NormedSpace ℝ β] (f : α → β) : Prop := Function.HasTemperateGrowth f
abbrev IsDSmoothMap {α β : Type} [DiffeologicalSpace α] [DiffeologicalSpace β] (f : α → β) : Prop := Diffeology.DSmooth f
noncomputable abbrev inversionOf [NormedAddCommGroup α] [InnerProductSpace ℝ α] (c : α) (R : ℝ) (x : α) : α :=
  EuclideanGeometry.inversion c R x
noncomputable abbrev gaugeRescaleOf [NormedAddCommGroup α] [NormedSpace ℝ α] (s t : Set α) (x : α) : α := gaugeRescale s t x
noncomputable abbrev ringExpOf [NormedRing α] (x : α) : α := NormedSpace.exp x
abbrev rclikeIOf [RCLike α] : α := RCLike.I

-- (end of segment F)

-- «SegA: meanings» (after this line)

noncomputable abbrev contentOf [CommRing α] [NormalizedGCDMonoid α] (f : Polynomial α) : α := f.content
noncomputable abbrev primPartOf [CommRing α] [NormalizedGCDMonoid α] (f : Polynomial α) : Polynomial α := f.primPart
noncomputable abbrev elemRadicalOf [CommRing α] [NormalizationMonoid α] [UniqueFactorizationMonoid α] (a : α) : α := UniqueFactorizationMonoid.radical a
noncomputable abbrev periodOf {α β : Type} [Group β] [MulAction β α] (g : β) (x : α) : ℝ := (MulAction.period g x : ℝ)
noncomputable abbrev invFunOnOf {α β : Type} [Nonempty α] (y : β) (f : α → β) (s : Set α) : α := Function.invFunOn f s y
noncomputable abbrev bezoutGcdOf [CommRing α] [IsBezout α] (x y : α) : α := IsBezout.gcd x y
abbrev PairwiseDisjointFam {ι α : Type} (A : ι → Set α) : Prop := (Set.univ : Set ι).PairwiseDisjoint A
abbrev LocallyFiniteFam {ι α : Type} [TopologicalSpace α] (A : ι → Set α) : Prop := LocallyFinite A
abbrev DirectedFam {ι α : Type} [Preorder α] (f : ι → α) : Prop := Directed (· ≤ ·) f
abbrev SupIndepFam {ι α : Type} [CompleteLattice α] (f : ι → α) : Prop := iSupIndep f
abbrev IsTopologicalBasisOf {α : Type} [TopologicalSpace α] (B : Set (Set α)) : Prop := TopologicalSpace.IsTopologicalBasis B
abbrev IsPiSystemOf {α : Type} (C : Set (Set α)) : Prop := IsPiSystem C
abbrev powersetOf {α : Type} (s : Set α) : Set (Set α) := Set.powerset s
abbrev IsSetSemiringOf {α : Type} (C : Set (Set α)) : Prop := MeasureTheory.IsSetSemiring C
abbrev IsSetRingOf {α : Type} (C : Set (Set α)) : Prop := MeasureTheory.IsSetRing C
abbrev dvdOf {α : Type} [Monoid α] (a b : α) : Prop := a ∣ b
abbrev commuteOf {α : Type} [Mul α] (a b : α) : Prop := Commute a b
abbrev mapsToOf {α β : Type} (A : Set α) (B : Set β) (f : α → β) : Prop := Set.MapsTo f A B
abbrev IsScalarTowerOf (M A R : Type) [CommRing R] [Ring A] [Algebra R A] [AddCommGroup M] [Module A M] [Module R M] : Prop :=
  IsScalarTower R A M
abbrev SMulCommOf (M A R : Type) [CommRing R] [Ring A] [Algebra R A] [AddCommGroup M] [Module A M] [Module R M] : Prop :=
  SMulCommClass R A M
abbrev DiffAtOf (E F K : Type) [NontriviallyNormedField K] [NormedAddCommGroup E] [NormedSpace K E] [NormedAddCommGroup F] [NormedSpace K F] (f : E → F) (x : E) : Prop := DifferentiableAt K f x
abbrev DiffWithinAtOf (E F K : Type) [NontriviallyNormedField K] [NormedAddCommGroup E] [NormedSpace K E] [NormedAddCommGroup F] [NormedSpace K F] (f : E → F) (s : Set E) (x : E) : Prop := DifferentiableWithinAt K f s x
abbrev DiffOnOf (E F K : Type) [NontriviallyNormedField K] [NormedAddCommGroup E] [NormedSpace K E] [NormedAddCommGroup F] [NormedSpace K F] (f : E → F) (s : Set E) : Prop := DifferentiableOn K f s
abbrev AnalyticAtOf (E F K : Type) [NontriviallyNormedField K] [NormedAddCommGroup E] [NormedSpace K E] [NormedAddCommGroup F] [NormedSpace K F] (f : E → F) (x : E) : Prop := AnalyticAt K f x
abbrev AnalyticWithinAtOf (E F K : Type) [NontriviallyNormedField K] [NormedAddCommGroup E] [NormedSpace K E] [NormedAddCommGroup F] [NormedSpace K F] (f : E → F) (s : Set E) (x : E) : Prop := AnalyticWithinAt K f s x
abbrev DiffOf (E F K : Type) [NontriviallyNormedField K] [NormedAddCommGroup E] [NormedSpace K E] [NormedAddCommGroup F] [NormedSpace K F] (f : E → F) : Prop := Differentiable K f
abbrev eqOnOf {α β : Type} (f g : α → β) (s : Set α) : Prop := Set.EqOn f g s
noncomputable abbrev indicatorOf {α β : Type} [Zero β] (f : α → β) (s : Set α) (x : α) : β := Set.indicator s f x
noncomputable abbrev mulIndicatorOf {α β : Type} [One β] (f : α → β) (s : Set α) (x : α) : β := Set.mulIndicator s f x
abbrev MeromorphicAtOf {K E : Type} [NontriviallyNormedField K] [NormedAddCommGroup E] [NormedSpace K E] (f : K → E) (x : K) : Prop := MeromorphicAt f x
abbrev MeromorphicOnOf {K E : Type} [NontriviallyNormedField K] [NormedAddCommGroup E] [NormedSpace K E] (f : K → E) (s : Set K) : Prop := MeromorphicOn f s
abbrev MeromorphicOf {K E : Type} [NontriviallyNormedField K] [NormedAddCommGroup E] [NormedSpace K E] (f : K → E) : Prop := Meromorphic f
noncomputable abbrev derivWithinOf {K E : Type} [NontriviallyNormedField K] [NormedAddCommGroup E] [NormedSpace K E] (f : K → E) (s : Set K) (x : K) : E := derivWithin f s x
abbrev HasStrictDerivAtOf {K E : Type} [NontriviallyNormedField K] [NormedAddCommGroup E] [NormedSpace K E] (f : K → E) (d : E) (x : K) : Prop := HasStrictDerivAt f d x
abbrev DiffContOnClOf (E F K : Type) [NontriviallyNormedField K] [NormedAddCommGroup E] [NormedSpace K E] [NormedAddCommGroup F] [NormedSpace K F] (f : E → F) (s : Set E) : Prop := DiffContOnCl K f s
abbrev LinIndepFam (ι M R : Type) [Ring R] [AddCommGroup M] [Module R M] (v : ι → M) : Prop := LinearIndependent R v
abbrev LinIndepOnFam (ι M R : Type) [Ring R] [AddCommGroup M] [Module R M] (v : ι → M) (s : Set ι) : Prop := LinearIndepOn R v s
abbrev addCommuteOf {α : Type} [Add α] (a b : α) : Prop := AddCommute a b
/-- A category of the article: its morphisms in `Type`, its objects in `Type` (a category that
the article binds) or in a higher universe (a category of the vocabulary built from types:
`ModuleCat R`, schemes, in `Type 1`). -/
class SmallCategory.{u} (C : Type u) extends CategoryTheory.Category.{0, u} C
/-- The morphisms of a category as one type: the type of a morphism before its source and
target are said. A claim binds a morphism at `HomOf C X Y`. -/
def ArrowsOf.{u} (C : Type u) [SmallCategory C] : Type u := Σ X Y : C, (X ⟶ Y)
/-- The sort of the morphisms from `X` to `Y`. -/
abbrev HomOf.{u} (C : Type u) [SmallCategory C] (X Y : C) : Type := X ⟶ Y
abbrev compOf.{u} {C : Type u} [SmallCategory C] {X Y Z : C} (g : Y ⟶ Z) (f : X ⟶ Y) : X ⟶ Z := CategoryTheory.CategoryStruct.comp f g
abbrev idOf.{u} (C : Type u) [SmallCategory C] (X : C) : X ⟶ X := CategoryTheory.CategoryStruct.id X
abbrev MonoOf.{u} {C : Type u} [SmallCategory C] {X Y : C} (f : X ⟶ Y) : Prop := CategoryTheory.Mono f
abbrev EpiOf.{u} {C : Type u} [SmallCategory C] {X Y : C} (f : X ⟶ Y) : Prop := CategoryTheory.Epi f
abbrev IsIsoOf.{u} {C : Type u} [SmallCategory C] {X Y : C} (f : X ⟶ Y) : Prop := CategoryTheory.IsIso f
noncomputable abbrev prodObjOf {C : Type} [SmallCategory C] [CategoryTheory.Limits.HasBinaryProducts C] (X Y : C) : C := CategoryTheory.Limits.prod X Y
noncomputable abbrev coprodObjOf {C : Type} [SmallCategory C] [CategoryTheory.Limits.HasBinaryCoproducts C] (X Y : C) : C := CategoryTheory.Limits.coprod X Y
noncomputable abbrev biprodObjOf {C : Type} [SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C] [CategoryTheory.Limits.HasBinaryBiproducts C] (X Y : C) : C := CategoryTheory.Limits.biprod X Y
abbrev tensorObjOf {C : Type} [SmallCategory C] [CategoryTheory.MonoidalCategory C] (X Y : C) : C := CategoryTheory.MonoidalCategoryStruct.tensorObj X Y
abbrev tensorUnitOf {C : Type} [SmallCategory C] [CategoryTheory.MonoidalCategory C] (_ : Set C) : C := CategoryTheory.MonoidalCategoryStruct.tensorUnit C
noncomputable abbrev terminalObjOf {C : Type} [SmallCategory C] [CategoryTheory.Limits.HasTerminal C] (_ : Set C) : C := CategoryTheory.Limits.terminal C
noncomputable abbrev initialObjOf {C : Type} [SmallCategory C] [CategoryTheory.Limits.HasInitial C] (_ : Set C) : C := CategoryTheory.Limits.initial C
abbrev IsZeroObj {C : Type} [SmallCategory C] (X : C) : Prop := CategoryTheory.Limits.IsZero X
abbrev ProjectiveObj {C : Type} [SmallCategory C] (X : C) : Prop := CategoryTheory.Projective X
abbrev InjectiveObj {C : Type} [SmallCategory C] (X : C) : Prop := CategoryTheory.Injective X
abbrev SimpleObj {C : Type} [SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C] (X : C) : Prop := CategoryTheory.Simple X
abbrev IsSeparatorObj {C : Type} [SmallCategory C] (X : C) : Prop := CategoryTheory.IsSeparator X
abbrev IsCoseparatorObj {C : Type} [SmallCategory C] (X : C) : Prop := CategoryTheory.IsCoseparator X
abbrev LocallySmallOf (C : Type) [SmallCategory C]  : Prop := CategoryTheory.LocallySmall.{0, 0, 0} C
abbrev HasCoproductsOf (C : Type) [SmallCategory C]  : Prop := CategoryTheory.Limits.HasCoproducts.{0, 0, 0} C
abbrev HasProductsOf (C : Type) [SmallCategory C]  : Prop := CategoryTheory.Limits.HasProducts.{0, 0, 0} C
abbrev InitiallySmallOf (C : Type) [SmallCategory C]  : Prop := CategoryTheory.InitiallySmall.{0, 0, 0} C
abbrev EssentiallySmallOf (C : Type) [SmallCategory C]  : Prop := CategoryTheory.EssentiallySmall.{0, 0, 0} C
abbrev IsGrothendieckAbelianOf (C : Type) [SmallCategory C] [CategoryTheory.Abelian C] : Prop := CategoryTheory.IsGrothendieckAbelian.{0, 0, 0} C
abbrev FinallySmallOf (C : Type) [SmallCategory C]  : Prop := CategoryTheory.FinallySmall.{0, 0, 0} C
abbrev IsAccessibleCategoryOf (C : Type) [SmallCategory C]  : Prop := CategoryTheory.IsAccessibleCategory.{0, 0, 0} C
abbrev HasWidePullbacksOf (C : Type) [SmallCategory C]  : Prop := CategoryTheory.Limits.HasWidePullbacks.{0, 0, 0} C
abbrev IsLocallyPresentableOf (C : Type) [SmallCategory C]  : Prop := CategoryTheory.IsLocallyPresentable.{0, 0, 0} C
abbrev IsFinitelyAccessibleCategoryOf (C : Type) [SmallCategory C]  : Prop := CategoryTheory.IsFinitelyAccessibleCategory.{0, 0, 0} C
abbrev HasWidePushoutsOf (C : Type) [SmallCategory C]  : Prop := CategoryTheory.Limits.HasWidePushouts.{0, 0, 0} C
abbrev ArtinianOf (C : Type) [SmallCategory C]  : Prop := CategoryTheory.Artinian.{0, 0, 0} C
abbrev NoetherianOf (C : Type) [SmallCategory C]  : Prop := CategoryTheory.Noetherian.{0, 0, 0} C
abbrev HasWideEqualizersOf (C : Type) [SmallCategory C]  : Prop := CategoryTheory.Limits.HasWideEqualizers.{0, 0, 0} C
abbrev HasWideCoequalizersOf (C : Type) [SmallCategory C]  : Prop := CategoryTheory.Limits.HasWideCoequalizers.{0, 0, 0} C
abbrev IsLocallyFinitelyPresentableOf (C : Type) [SmallCategory C]  : Prop := CategoryTheory.IsLocallyFinitelyPresentable.{0, 0, 0} C
abbrev WellPoweredOf (C : Type) [SmallCategory C] [Leanify.Types.LocallySmallOf C] : Prop := CategoryTheory.WellPowered.{0, 0, 0} C
abbrev AB4Of (C : Type) [SmallCategory C] [Leanify.Types.HasCoproductsOf C] : Prop := CategoryTheory.AB4 C
abbrev AB4StarOf (C : Type) [SmallCategory C] [Leanify.Types.HasProductsOf C] : Prop := CategoryTheory.AB4Star C
abbrev PreGaloisIsConnectedObj {C : Type} [SmallCategory C]  (X : C) : Prop := CategoryTheory.PreGaloisCategory.IsConnected X
abbrev IsSubterminalObj {C : Type} [SmallCategory C]  (X : C) : Prop := CategoryTheory.IsSubterminal X
abbrev IsFinitelyPresentableObj {C : Type} [SmallCategory C]  (X : C) : Prop := CategoryTheory.IsFinitelyPresentable.{0, 0, 0} X
abbrev IsArtinianObjectObj {C : Type} [SmallCategory C]  (X : C) : Prop := CategoryTheory.IsArtinianObject X
abbrev IsDetectorObj {C : Type} [SmallCategory C]  (X : C) : Prop := CategoryTheory.IsDetector X
abbrev IsCodetectorObj {C : Type} [SmallCategory C]  (X : C) : Prop := CategoryTheory.IsCodetector X
abbrev IsNoetherianObjectObj {C : Type} [SmallCategory C]  (X : C) : Prop := CategoryTheory.IsNoetherianObject X
abbrev InternallyProjectiveObj {C : Type} [SmallCategory C] [CategoryTheory.MonoidalCategory C] [CategoryTheory.MonoidalClosed C] (X : C) : Prop := CategoryTheory.InternallyProjective X
abbrev IsPresentableObj {C : Type} [SmallCategory C]  (X : C) : Prop := CategoryTheory.IsPresentable.{0, 0, 0} X
abbrev PreGaloisIsGaloisObj {C : Type} [SmallCategory C] [CategoryTheory.GaloisCategory C] (X : C) : Prop := CategoryTheory.PreGaloisCategory.IsGalois X
abbrev HasInjectiveResolutionObj {C : Type} [SmallCategory C] [CategoryTheory.Limits.HasZeroObject C] [CategoryTheory.Limits.HasZeroMorphisms C] (X : C) : Prop := CategoryTheory.HasInjectiveResolution X
abbrev HasProjectiveResolutionObj {C : Type} [SmallCategory C] [CategoryTheory.Limits.HasZeroObject C] [CategoryTheory.Limits.HasZeroMorphisms C] (X : C) : Prop := CategoryTheory.HasProjectiveResolution X
abbrev IndecomposableObj {C : Type} [SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C] [CategoryTheory.Limits.HasBinaryBiproducts C] (X : C) : Prop := CategoryTheory.Indecomposable X
/-- A skeletal category, as a class (Mathlib's `CategoryTheory.Skeletal` is a definition). -/
class SkeletalOf (C : Type) [SmallCategory C] : Prop where
  out : CategoryTheory.Skeletal C
/-- A small groupoid: a small category whose morphisms are invertible (Mathlib `CategoryTheory.Groupoid`). -/
class SmallGroupoid (C : Type) extends CategoryTheory.Groupoid.{0, 0} C
instance (C : Type) [SmallGroupoid C] : SmallCategory C where
abbrev IsFibrantObj {C : Type} [SmallCategory C] [HomotopicalAlgebra.CategoryWithFibrations C] [CategoryTheory.Limits.HasTerminal C] (X : C) : Prop := HomotopicalAlgebra.IsFibrant X
abbrev IsCofibrantObj {C : Type} [SmallCategory C] [HomotopicalAlgebra.CategoryWithCofibrations C] [CategoryTheory.Limits.HasInitial C] (X : C) : Prop := HomotopicalAlgebra.IsCofibrant X
abbrev IsIsomorphicObj {C : Type} [SmallCategory C]  (X Y : C) : Prop := CategoryTheory.IsIsomorphic X Y
abbrev ZagObj {C : Type} [SmallCategory C]  (X Y : C) : Prop := CategoryTheory.Zag X Y
abbrev ZigzagObj {C : Type} [SmallCategory C]  (X Y : C) : Prop := CategoryTheory.Zigzag X Y
abbrev HasBinaryProductObj {C : Type} [SmallCategory C]  (X Y : C) : Prop := CategoryTheory.Limits.HasBinaryProduct X Y
abbrev HasBinaryCoproductObj {C : Type} [SmallCategory C]  (X Y : C) : Prop := CategoryTheory.Limits.HasBinaryCoproduct X Y
abbrev HasBinaryBiproductObj {C : Type} [SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C] (X Y : C) : Prop := CategoryTheory.Limits.HasBinaryBiproduct X Y
abbrev BinaryCoproductDisjointObj {C : Type} [SmallCategory C]  (X Y : C) : Prop := CategoryTheory.Limits.BinaryCoproductDisjoint X Y
abbrev ProjDimLTObj {C : Type} [SmallCategory C] [CategoryTheory.Abelian C] (n : ℝ) (X : C) : Prop := CategoryTheory.HasProjectiveDimensionLT X ⌊n⌋₊
abbrev ProjDimLEObj {C : Type} [SmallCategory C] [CategoryTheory.Abelian C] (n : ℝ) (X : C) : Prop := CategoryTheory.HasProjectiveDimensionLE X ⌊n⌋₊
abbrev InjDimLTObj {C : Type} [SmallCategory C] [CategoryTheory.Abelian C] (n : ℝ) (X : C) : Prop := CategoryTheory.HasInjectiveDimensionLT X ⌊n⌋₊
abbrev InjDimLEObj {C : Type} [SmallCategory C] [CategoryTheory.Abelian C] (n : ℝ) (X : C) : Prop := CategoryTheory.HasInjectiveDimensionLE X ⌊n⌋₊
noncomputable abbrev separatorOf {C : Type} [SmallCategory C] [CategoryTheory.HasSeparator C] (_ : Set C) : C := CategoryTheory.separator C
noncomputable abbrev coseparatorOf {C : Type} [SmallCategory C] [CategoryTheory.HasCoseparator C] (_ : Set C) : C := CategoryTheory.coseparator C
noncomputable abbrev detectorOf {C : Type} [SmallCategory C] [CategoryTheory.HasDetector C] (_ : Set C) : C := CategoryTheory.detector C
noncomputable abbrev codetectorOf {C : Type} [SmallCategory C] [CategoryTheory.HasCodetector C] (_ : Set C) : C := CategoryTheory.codetector C
noncomputable abbrev omegaOf {C : Type} [SmallCategory C] [CategoryTheory.HasSubobjectClassifier C] (_ : Set C) : C := CategoryTheory.HasSubobjectClassifier.Ω C
noncomputable abbrev omega0Of {C : Type} [SmallCategory C] [CategoryTheory.HasSubobjectClassifier C] (_ : Set C) : C := CategoryTheory.HasSubobjectClassifier.Ω₀ C
noncomputable abbrev filteredMaxOf {C : Type} [SmallCategory C] [CategoryTheory.IsFilteredOrEmpty C] (X Y : C) : C := CategoryTheory.IsFiltered.max X Y
noncomputable abbrev cofilteredMinOf {C : Type} [SmallCategory C] [CategoryTheory.IsCofilteredOrEmpty C] (X Y : C) : C := CategoryTheory.IsCofiltered.min X Y
noncomputable abbrev filteredMax3Of {C : Type} [SmallCategory C] [CategoryTheory.IsFilteredOrEmpty C] (X Y Z : C) : C := CategoryTheory.IsFiltered.max₃ X Y Z
noncomputable abbrev injectiveUnderOf {C : Type} [SmallCategory C] [CategoryTheory.EnoughInjectives C] (X : C) : C := CategoryTheory.Injective.under X
noncomputable abbrev projectiveOverOf {C : Type} [SmallCategory C] [CategoryTheory.EnoughProjectives C] (X : C) : C := CategoryTheory.Projective.over X
noncomputable abbrev sigmaObjOf {ι C : Type} [SmallCategory C] [HasCoproductsOf C] (X : ι → C) : C := CategoryTheory.Limits.sigmaObj X
noncomputable abbrev piObjOf {ι C : Type} [SmallCategory C] [HasProductsOf C] (X : ι → C) : C := CategoryTheory.Limits.piObj X
noncomputable abbrev biproductObjOf {ι C : Type} [SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C] [CategoryTheory.Limits.HasFiniteBiproducts C] [Finite ι] (X : ι → C) : C := CategoryTheory.Limits.biproduct X
abbrev HasCoproductFam {ι C : Type} [SmallCategory C]  (X : ι → C) : Prop := CategoryTheory.Limits.HasCoproduct X
abbrev HasProductFam {ι C : Type} [SmallCategory C]  (X : ι → C) : Prop := CategoryTheory.Limits.HasProduct X
abbrev HasBiproductFam {ι C : Type} [SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C] (X : ι → C) : Prop := CategoryTheory.Limits.HasBiproduct X
abbrev CoproductDisjointFam {ι C : Type} [SmallCategory C]  (X : ι → C) : Prop := CategoryTheory.Limits.CoproductDisjoint X
abbrev HomOrthogonalFam {ι C : Type} [SmallCategory C]  (X : ι → C) : Prop := CategoryTheory.HomOrthogonal X
abbrev HasLimitsOfShapeRel (C J : Type) [SmallCategory C] [SmallCategory J] : Prop := CategoryTheory.Limits.HasLimitsOfShape J C
abbrev HasColimitsOfShapeRel (C J : Type) [SmallCategory C] [SmallCategory J] : Prop := CategoryTheory.Limits.HasColimitsOfShape J C
abbrev HasWeakLimitsOfShapeRel (C J : Type) [SmallCategory C] [SmallCategory J] : Prop := CategoryTheory.Limits.HasWeakLimitsOfShape J C
abbrev HasProductsOfShapeRel (C J : Type) [SmallCategory C]  (_ : Set J) : Prop := CategoryTheory.Limits.HasProductsOfShape J C
abbrev HasCoproductsOfShapeRel (C J : Type) [SmallCategory C]  (_ : Set J) : Prop := CategoryTheory.Limits.HasCoproductsOfShape J C
abbrev HasBiproductsOfShapeRel (C J : Type) [SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C] (_ : Set J) : Prop := CategoryTheory.Limits.HasBiproductsOfShape J C
abbrev CoproductsOfShapeDisjointRel (C J : Type) [SmallCategory C]  (_ : Set J) : Prop := CategoryTheory.Limits.CoproductsOfShapeDisjoint C J
abbrev HasIterationOfShapeRel (C J : Type) [SmallCategory C] [LinearOrder J] : Prop := CategoryTheory.Limits.HasIterationOfShape J C
abbrev MeromorphicNFAtOf {K E : Type} [NontriviallyNormedField K] [NormedAddCommGroup E] [NormedSpace K E] (f : K → E) (x : K) : Prop := MeromorphicNFAt f x
abbrev MeromorphicNFOnOf {K E : Type} [NontriviallyNormedField K] [NormedAddCommGroup E] [NormedSpace K E] (f : K → E) (s : Set K) : Prop := MeromorphicNFOn f s
noncomputable abbrev trailingCoeffAtOf {K E : Type} [NontriviallyNormedField K] [NormedAddCommGroup E] [NormedSpace K E] (f : K → E) (x : K) : E := meromorphicTrailingCoeffAt f x
noncomputable abbrev dslopeOf {K E : Type} [NontriviallyNormedField K] [NormedAddCommGroup E] [NormedSpace K E] (f : K → E) (a b : K) : E := dslope f a b
noncomputable abbrev analyticOrderNatAtOf {K E : Type} [NontriviallyNormedField K] [NormedAddCommGroup E] [NormedSpace K E] (f : K → E) (x : K) : ℝ := (analyticOrderNatAt f x : ℝ)
noncomputable abbrev toMeromorphicNFAtOf {K E : Type} [NontriviallyNormedField K] [NormedAddCommGroup E] [NormedSpace K E] (z : K) (f : K → E) (x : K) : E := toMeromorphicNFAt f x z
noncomputable abbrev toMeromorphicNFOnOf {K E : Type} [NontriviallyNormedField K] [NormedAddCommGroup E] [NormedSpace K E] (z : K) (f : K → E) (s : Set K) : E := toMeromorphicNFOn f s z
abbrev CPolyAtOf (E F K : Type) [NontriviallyNormedField K] [NormedAddCommGroup E] [NormedSpace K E] [NormedAddCommGroup F] [NormedSpace K F] (f : E → F) (x : E) : Prop := CPolynomialAt K f x
abbrev CPolyOnOf (E F K : Type) [NontriviallyNormedField K] [NormedAddCommGroup E] [NormedSpace K E] [NormedAddCommGroup F] [NormedSpace K F] (f : E → F) (s : Set E) : Prop := CPolynomialOn K f s
abbrev SymmSndAtOf (E F K : Type) [NontriviallyNormedField K] [NormedAddCommGroup E] [NormedSpace K E] [NormedAddCommGroup F] [NormedSpace K F] (f : E → F) (x : E) : Prop := IsSymmSndFDerivAt K f x
abbrev SymmSndWithinAtOf (E F K : Type) [NontriviallyNormedField K] [NormedAddCommGroup E] [NormedSpace K E] [NormedAddCommGroup F] [NormedSpace K F] (f : E → F) (s : Set E) (x : E) : Prop := IsSymmSndFDerivWithinAt K f s x
abbrev LineDiffAtOf (E F K : Type) [NontriviallyNormedField K] [NormedAddCommGroup E] [NormedSpace K E] [NormedAddCommGroup F] [NormedSpace K F] (f : E → F) (x v : E) : Prop := LineDifferentiableAt K f x v
abbrev LineDiffWithinAtOf (E F K : Type) [NontriviallyNormedField K] [NormedAddCommGroup E] [NormedSpace K E] [NormedAddCommGroup F] [NormedSpace K F] (f : E → F) (s : Set E) (x v : E) : Prop := LineDifferentiableWithinAt K f s x v
abbrev HasLineDerivAtOf (E F K : Type) [NontriviallyNormedField K] [NormedAddCommGroup E] [NormedSpace K E] [NormedAddCommGroup F] [NormedSpace K F] (f : E → F) (d : F) (x v : E) : Prop := HasLineDerivAt K f d x v
abbrev HasLineDerivWithinAtOf (E F K : Type) [NontriviallyNormedField K] [NormedAddCommGroup E] [NormedSpace K E] [NormedAddCommGroup F] [NormedSpace K F] (f : E → F) (d : F) (s : Set E) (x v : E) : Prop := HasLineDerivWithinAt K f d s x v
noncomputable abbrev lineDerivWithinOf (E F K : Type) [NontriviallyNormedField K] [NormedAddCommGroup E] [NormedSpace K E] [NormedAddCommGroup F] [NormedSpace K F] (f : E → F) (s : Set E) (x v : E) : F := lineDerivWithin K f s x v
abbrev AlgIndepFam (ι A R : Type) [CommRing R] [CommRing A] [Algebra R A] (x : ι → A) : Prop := AlgebraicIndependent R x
abbrev TranscBasisFam (ι A R : Type) [CommRing R] [CommRing A] [Algebra R A] (x : ι → A) : Prop := IsTranscendenceBasis R x
abbrev OrthIdemFam {ι R : Type} [Ring R] (e : ι → R) : Prop := OrthogonalIdempotents e
abbrev ComplOrthIdemFam {ι R : Type} [Ring R] [Finite ι] (e : ι → R) : Prop := letI := Fintype.ofFinite ι; CompleteOrthogonalIdempotents e
abbrev ConvexIndepFam {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (p : ι → E) : Prop := ConvexIndependent ℝ p
abbrev MinimalForOf {ι α : Type} [LE α] (f : ι → α) (s : Set ι) (i : ι) : Prop := MinimalFor (· ∈ s) f i
abbrev MaximalForOf {ι α : Type} [LE α] (f : ι → α) (s : Set ι) (i : ι) : Prop := MaximalFor (· ∈ s) f i
abbrev IsPartitionOf {α : Type}  (C : Set (Set α)) : Prop := Setoid.IsPartition C
abbrev IsSetAlgebraOf {α : Type}  (C : Set (Set α)) : Prop := MeasureTheory.IsSetAlgebra C
abbrev IsCompactSystemOf {α : Type}  (C : Set (Set α)) : Prop := IsCompactSystem C
abbrev IsCountablySpanningOf {α : Type}  (C : Set (Set α)) : Prop := IsCountablySpanning C
abbrev FiniteInterOf {α : Type}  (C : Set (Set α)) : Prop := FiniteInter C
abbrev IsOfFiniteCharacterOf {α : Type}  (C : Set (Set α)) : Prop := Order.IsOfFiniteCharacter C
abbrev IsCoherentWithOf {α : Type} [TopologicalSpace α] (C : Set (Set α)) : Prop := Topology.IsCoherentWith C
abbrev GenerateMeasurableOf {α : Type}  (C : Set (Set α)) (s : Set α) : Prop := MeasurableSpace.GenerateMeasurable C s
abbrev GenerateOpenOf {α : Type}  (C : Set (Set α)) (s : Set α) : Prop := TopologicalSpace.GenerateOpen C s
abbrev GenerateHasOf {α : Type}  (C : Set (Set α)) (s : Set α) : Prop := MeasurableSpace.DynkinSystem.GenerateHas C s
abbrev GenerateSetsOf {α : Type}  (C : Set (Set α)) (s : Set α) : Prop := Filter.GenerateSets C s
abbrev CountableGenerateSetsOf {α : Type}  (C : Set (Set α)) (s : Set α) : Prop := Filter.CountableGenerateSets C s
abbrev DirSupClosedOnOf {α : Type} [Preorder α] (C : Set (Set α)) (s : Set α) : Prop := DirSupClosedOn C s
abbrev DirSupInaccOnOf {α : Type} [Preorder α] (C : Set (Set α)) (s : Set α) : Prop := DirSupInaccOn C s
abbrev irreducibleComponentsOf {α : Type} [TopologicalSpace α] (_ : Set α) : Set (Set α) := irreducibleComponents α
abbrev constructibleSubbasisOf {α : Type} [TopologicalSpace α] (_ : Set α) : Set (Set α) := constructibleTopologySubbasis α
/-- The finite set of the elements of a subset, empty where the subset is infinite: a finite subset of an article as a `Finset` of Mathlib. -/
noncomputable def finsetOf {α : Type} (s : Set α) : Finset α := by classical exact if h : s.Finite then h.toFinset else ∅
noncomputable abbrev finInfOf {ι α : Type} [SemilatticeInf α] [OrderTop α] (f : ι → α) (s : Set ι) : α := (finsetOf s).inf f
noncomputable abbrev finSupOf {ι α : Type} [SemilatticeSup α] [Nonempty α] (f : ι → α) (s : Set ι) : α := if h : (finsetOf s).Nonempty then (finsetOf s).sup' h f else Classical.arbitrary α
noncomputable abbrev finInf1Of {ι α : Type} [SemilatticeInf α] [Nonempty α] (f : ι → α) (s : Set ι) : α := if h : (finsetOf s).Nonempty then (finsetOf s).inf' h f else Classical.arbitrary α
noncomputable abbrev finGcdOf {ι α : Type} [CommRing α] [NormalizedGCDMonoid α] (f : ι → α) (s : Set ι) : α := (finsetOf s).gcd f
noncomputable abbrev finLcmOf {ι α : Type} [CommRing α] [NormalizedGCDMonoid α] (f : ι → α) (s : Set ι) : α := (finsetOf s).lcm f
abbrev finSupIndepOf {ι α : Type} [Lattice α] [OrderBot α] (f : ι → α) (s : Set ι) : Prop := (finsetOf s).SupIndep f
open Classical in
noncomputable abbrev mulEnergyOf {α : Type} [Mul α] (s t : Set α) : ℝ := ((Finset.mulEnergy (finsetOf s) (finsetOf t) : ℕ) : ℝ)
open Classical in
noncomputable abbrev addEnergyOf {α : Type} [Add α] (s t : Set α) : ℝ := ((Finset.addEnergy (finsetOf s) (finsetOf t) : ℕ) : ℝ)
open Classical in
noncomputable abbrev convolutionOf {α : Type} [Group α] (x : α) (s t : Set α) : ℝ := ((Finset.convolution (finsetOf s) (finsetOf t) x : ℕ) : ℝ)
open Classical in
noncomputable abbrev addConvolutionOf {α : Type} [AddGroup α] (x : α) (s t : Set α) : ℝ := ((Finset.addConvolution (finsetOf s) (finsetOf t) x : ℕ) : ℝ)
noncomputable abbrev finMaxOf {α : Type} [LinearOrder α] [Nonempty α] (s : Set α) : α := if h : (finsetOf s).Nonempty then (finsetOf s).max' h else Classical.arbitrary α
noncomputable abbrev finMinOf {α : Type} [LinearOrder α] [Nonempty α] (s : Set α) : α := if h : (finsetOf s).Nonempty then (finsetOf s).min' h else Classical.arbitrary α
abbrev SetPairwiseOf {α : Type} (s : Set α) (r : α → α → Prop) : Prop := s.Pairwise r
abbrev SetBoundedOf {α : Type} (s : Set α) (r : α → α → Prop) : Prop := Set.Bounded r s
abbrev SetUnboundedOf {α : Type} (s : Set α) (r : α → α → Prop) : Prop := Set.Unbounded r s
abbrev SetWellFoundedOnOf {α : Type} (s : Set α) (r : α → α → Prop) : Prop := s.WellFoundedOn r
abbrev SetPWOOnOf {α : Type} (s : Set α) (r : α → α → Prop) : Prop := s.PartiallyWellOrderedOn r
abbrev SemiconjByOf {α : Type} [Mul α] (a x y : α) : Prop := SemiconjBy a x y
abbrev AddSemiconjByOf {α : Type} [Add α] (a x y : α) : Prop := AddSemiconjBy a x y
abbrev FunCommuteOf {α : Type} (f g : α → α) : Prop := Function.Commute f g
abbrev FunSemiconjOf {α β : Type} (f : α → β) (ga : α → α) (gb : β → β) : Prop := Function.Semiconj f ga gb
abbrev UpperHemiOf {α β : Type} [TopologicalSpace α] [TopologicalSpace β] (f : α → Set β)  : Prop := UpperHemicontinuous f
abbrev UpperHemiAtOf {α β : Type} [TopologicalSpace α] [TopologicalSpace β] (f : α → Set β) (x : α) : Prop := UpperHemicontinuousAt f x
abbrev UpperHemiOnOf {α β : Type} [TopologicalSpace α] [TopologicalSpace β] (f : α → Set β) (s : Set α) : Prop := UpperHemicontinuousOn f s
abbrev UpperHemiWithinAtOf {α β : Type} [TopologicalSpace α] [TopologicalSpace β] (f : α → Set β) (s : Set α) (x : α) : Prop := UpperHemicontinuousWithinAt f s x
abbrev LowerHemiOf {α β : Type} [TopologicalSpace α] [TopologicalSpace β] (f : α → Set β)  : Prop := LowerHemicontinuous f
abbrev LowerHemiAtOf {α β : Type} [TopologicalSpace α] [TopologicalSpace β] (f : α → Set β) (x : α) : Prop := LowerHemicontinuousAt f x
abbrev LowerHemiOnOf {α β : Type} [TopologicalSpace α] [TopologicalSpace β] (f : α → Set β) (s : Set α) : Prop := LowerHemicontinuousOn f s
abbrev LowerHemiWithinAtOf {α β : Type} [TopologicalSpace α] [TopologicalSpace β] (f : α → Set β) (s : Set α) (x : α) : Prop := LowerHemicontinuousWithinAt f s x
abbrev mabsOf {α : Type} [Lattice α] [Group α] (a : α) : α := mabs a
noncomputable abbrev logDerivMapOf {K : Type} [NontriviallyNormedField K] (f : K → K) (x : K) : K := logDeriv f x
abbrev MonovaryOf (ι α β : Type) [Preorder α] [Preorder β] (f : ι → α) (g : ι → β) : Prop := Monovary f g
abbrev AntivaryOf (ι α β : Type) [Preorder α] [Preorder β] (f : ι → α) (g : ι → β) : Prop := Antivary f g
abbrev MonovaryOnOf (ι α β : Type) [Preorder α] [Preorder β] (f : ι → α) (g : ι → β) (s : Set ι) : Prop := MonovaryOn f g s
abbrev AntivaryOnOf (ι α β : Type) [Preorder α] [Preorder β] (f : ι → α) (g : ι → β) (s : Set ι) : Prop := AntivaryOn f g s
abbrev FactorsThroughOf (α γ β : Type) (g : α → γ) (f : α → β) : Prop := Function.FactorsThrough g f
noncomputable abbrev lineDerivAtOf (E F K : Type) [NontriviallyNormedField K] [NormedAddCommGroup E] [NormedSpace K E] [NormedAddCommGroup F] [NormedSpace K F] (f : E → F) (x v : E) : F := lineDeriv K f x v
abbrev IsNCliqueOf {α : Type} (G : SimpleGraph α) (n : ℝ) (s : Set α) : Prop := G.IsNClique ⌊n⌋₊ (finsetOf s)
abbrev IsNIndepSetOf {α : Type} (G : SimpleGraph α) (n : ℝ) (s : Set α) : Prop := G.IsNIndepSet ⌊n⌋₊ (finsetOf s)
abbrev UniqueMulOf {α : Type} [Mul α] (s t : Set α) (a b : α) : Prop := UniqueMul (finsetOf s) (finsetOf t) a b
abbrev UniqueAddOf {α : Type} [Add α] (s t : Set α) (a b : α) : Prop := UniqueAdd (finsetOf s) (finsetOf t) a b
abbrev polySupportOf {α : Type} [Ring α] (f : Polynomial α) : ℝ → Prop := fun x => ∃ n ∈ f.support, (n : ℝ) = x
noncomputable abbrev birkhoffSumOf {α M : Type} [AddCommMonoid M] (f : α → α) (g : α → M) (n : ℝ) (x : α) : M := birkhoffSum f g ⌊n⌋₊ x
abbrev gradeOf {α β : Type} [Preorder α] [Preorder β] [GradeOrder β α] (a : α) : β := grade β a
abbrev HasShiftBy (A C : Type) [AddMonoid A] [SmallCategory C] : Type := CategoryTheory.HasShift C A
abbrev HasGradientAtOf {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] (f : F → ℝ) (g x : F) : Prop := HasGradientAt f g x
abbrev HasGradientWithinAtOf {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] (f : F → ℝ) (g : F) (s : Set F) (x : F) : Prop := HasGradientWithinAt f g s x
noncomputable abbrev gradientOf {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] (f : F → ℝ) (x : F) : F := gradient f x
noncomputable abbrev gradientWithinOf {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] (f : F → ℝ) (s : Set F) (x : F) : F := gradientWithin f s x
/-- A small quiver: arrows between two vertices are a type (Mathlib `Quiver`). -/
class SmallQuiver (V : Type) extends Quiver.{1} V
/-- A thin quiver, as a class (Mathlib's `Quiver.IsThin` is an abbreviation). -/
class ThinQuiver (V : Type) [SmallQuiver V] : Prop where
  out : Quiver.IsThin V
/-- A strongly connected quiver, as a class. -/
class StronglyConnectedQuiver (V : Type) [SmallQuiver V] : Prop where
  out : Quiver.IsStronglyConnected V
/-- A quiver with a path of positive length between every two vertices, as a class. -/
class SStronglyConnectedQuiver (V : Type) [SmallQuiver V] : Prop where
  out : Quiver.IsSStronglyConnected V
abbrev QuiverReachableOf {V : Type} [SmallQuiver V] (a b : V) : Prop := Quiver.Reachable a b
abbrev RootedConnectedOf {V : Type} [SmallQuiver V] (r : V) : Prop := Quiver.RootedConnected r
abbrev quiverRootOf {V : Type} [SmallQuiver V] [Quiver.Arborescence V] (_ : Set V) : V := Quiver.root V
abbrev PerfectRingOf (R : Type) [CommRing R] (n : ℝ) : Prop := PerfectRing R ⌊n⌋₊
abbrev FLTWithOf (R : Type) [Ring R] (n : ℝ) : Prop := FermatLastTheoremWith R ⌊n⌋₊
abbrev FLTWith1Of (R : Type) [CommRing R] (n : ℝ) : Prop := FermatLastTheoremWith' R ⌊n⌋₊
abbrev ConvAffineMapOf {X Y : Type} [Convexity.ConvexSpace ℝ X] [Convexity.ConvexSpace ℝ Y] (f : X → Y) : Prop := Convexity.IsAffineMap ℝ f
open Classical in
noncomputable abbrev convexCombOf {X : Type} [Convexity.ConvexSpace ℝ X] (x y : X) (t : ℝ) : X := if h : 0 ≤ t ∧ t ≤ 1 then Convexity.convexCombPair (1 - t) t (by linarith [h.2]) h.1 (by ring) x y else x
abbrev ConvStarConvexOf {X : Type} [Convexity.ConvexSpace ℝ X] (x : X) (s : Set X) : Prop := Convexity.IsStarConvexSet ℝ x s
abbrev IsSl2TripleOf {L : Type} [LieRing L] (h e f : L) : Prop := IsSl2Triple h e f
abbrev RingQuotRelOf {α : Type} [Ring α] (r : α → α → Prop) (a b : α) : Prop := RingQuot.Rel r a b
abbrev RingConGenRelOf {α : Type} [Ring α] (r : α → α → Prop) (a b : α) : Prop := RingConGen.Rel r a b
abbrev ConGenRelOf {α : Type} [Mul α] (r : α → α → Prop) (a b : α) : Prop := ConGen.Rel r a b
abbrev AddConGenRelOf {α : Type} [Add α] (r : α → α → Prop) (a b : α) : Prop := AddConGen.Rel r a b
abbrev fwdDiffOf {M G : Type} [AddCommMonoid M] [AddCommGroup G] (f : M → G) (h x : M) : G := fwdDiff h f x
abbrev translateOf {G α : Type} [AddCommGroup G] (f : G → α) (a x : G) : α := translate a f x
abbrev conjnegOf {G R : Type} [AddGroup G] [CommRing R] [StarRing R] (f : G → R) (x : G) : R := conjneg f x
noncomputable abbrev addPeriodOf {α β : Type} [AddMonoid β] [AddAction β α] (g : β) (x : α) : ℝ := (AddAction.period g x : ℝ)
abbrev IsDvdSequenceOf {α β : Type} [Monoid α] [Monoid β] (f : α → β) : Prop := IsDvdSequence f
abbrev SimilarFamOf (ι α β : Type) [PseudoMetricSpace α] [PseudoMetricSpace β] (v : ι → α) (w : ι → β) : Prop := Similar v w
abbrev CongruentFamOf (ι α β : Type) [PseudoMetricSpace α] [PseudoMetricSpace β] (v : ι → α) (w : ι → β) : Prop := Congruent v w
abbrev ptsOfPeriodOf {α : Type} (f : α → α) (n : ℝ) : Set α := Function.ptsOfPeriod f ⌊n⌋₊
abbrev fixedByOf {α G : Type} [Group G] [MulAction G α] (g : G) (_ : Set α) : Set α := MulAction.fixedBy α g
abbrev MultiplyPretransitiveOf (α G : Type) [Group G] [MulAction G α] (n : ℝ) : Prop := MulAction.IsMultiplyPretransitive G α ⌊n⌋₊
abbrev StrongConcaveOnOf {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → ℝ) (s : Set E) (m : ℝ) : Prop := StrongConcaveOn s m f
abbrev MonObjOn {C : Type} [SmallCategory C] [CategoryTheory.MonoidalCategory C] (X : C) : Prop := Nonempty (CategoryTheory.MonObj X)
abbrev AddMonObjOn {C : Type} [SmallCategory C] [CategoryTheory.MonoidalCategory C] (X : C) : Prop := Nonempty (CategoryTheory.AddMonObj X)
abbrev ComonObjOn {C : Type} [SmallCategory C] [CategoryTheory.MonoidalCategory C] (X : C) : Prop := Nonempty (CategoryTheory.ComonObj X)
abbrev GrpObjOn {C : Type} [SmallCategory C] [CategoryTheory.CartesianMonoidalCategory C] (X : C) : Prop := Nonempty (CategoryTheory.GrpObj X)
abbrev AddGrpObjOn {C : Type} [SmallCategory C] [CategoryTheory.CartesianMonoidalCategory C] (X : C) : Prop := Nonempty (CategoryTheory.AddGrpObj X)
abbrev BimonObjOn {C : Type} [SmallCategory C] [CategoryTheory.MonoidalCategory C] [CategoryTheory.BraidedCategory C] (X : C) : Prop := Nonempty (CategoryTheory.BimonObj X)
abbrev HopfObjOn {C : Type} [SmallCategory C] [CategoryTheory.MonoidalCategory C] [CategoryTheory.BraidedCategory C] (X : C) : Prop := Nonempty (CategoryTheory.HopfObj X)
abbrev HasRightDualOn {C : Type} [SmallCategory C] [CategoryTheory.MonoidalCategory C] (X : C) : Prop := Nonempty (CategoryTheory.HasRightDual X)
abbrev HasLeftDualOn {C : Type} [SmallCategory C] [CategoryTheory.MonoidalCategory C] (X : C) : Prop := Nonempty (CategoryTheory.HasLeftDual X)
abbrev ClosedOn {C : Type} [SmallCategory C] [CategoryTheory.MonoidalCategory C] (X : C) : Prop := Nonempty (CategoryTheory.Closed X)
abbrev RingObjOn {C : Type} [SmallCategory C] [CategoryTheory.CartesianMonoidalCategory C] [CategoryTheory.BraidedCategory C] (X : C) : Prop := Nonempty (CategoryTheory.RingObj X)
abbrev CommRingObjOn {C : Type} [SmallCategory C] [CategoryTheory.CartesianMonoidalCategory C] [CategoryTheory.BraidedCategory C] (X : C) : Prop := Nonempty (CategoryTheory.CommRingObj X)
abbrev CommGrpObjOn {C : Type} [SmallCategory C] [CategoryTheory.CartesianMonoidalCategory C] [CategoryTheory.BraidedCategory C] (X : C) : Prop := Nonempty (CategoryTheory.CommGrpObj X)
abbrev ExactPairingOn {C : Type} [SmallCategory C] [CategoryTheory.MonoidalCategory C] (X Y : C) : Prop := Nonempty (CategoryTheory.ExactPairing X Y)
abbrev OverClassOn {C : Type} [SmallCategory C]  (X Y : C) : Prop := Nonempty (CategoryTheory.OverClass X Y)
/-- A small bicategory (Mathlib `CategoryTheory.Bicategory`, objects, 1-morphisms and 2-morphisms in `Type`). -/
class SmallBicategory (B : Type) extends CategoryTheory.Bicategory.{0, 0} B
/-- A locally groupoidal bicategory, as a class. -/
class LocallyGroupoidBicategory (B : Type) [SmallBicategory B] : Prop where
  out : CategoryTheory.Bicategory.IsLocallyGroupoid B
/-- A locally discrete bicategory, as a class. -/
class LocallyDiscreteBicategory (B : Type) [SmallBicategory B] : Prop where
  out : CategoryTheory.Bicategory.IsLocallyDiscrete B
abbrev GradedMonoidFam {ι R : Type} [AddMonoid ι] [Ring R] (A : ι → Set R) : Prop := ∃ 𝒜 : ι → AddSubmonoid R, (∀ i, (𝒜 i : Set R) = A i) ∧ SetLike.GradedMonoid 𝒜
abbrev GradedOneFam {ι R : Type} [AddMonoid ι] [Ring R] (A : ι → Set R) : Prop := ∃ 𝒜 : ι → AddSubmonoid R, (∀ i, (𝒜 i : Set R) = A i) ∧ SetLike.GradedOne 𝒜
abbrev GradedMulFam {ι R : Type} [AddMonoid ι] [Ring R] (A : ι → Set R) : Prop := ∃ 𝒜 : ι → AddSubmonoid R, (∀ i, (𝒜 i : Set R) = A i) ∧ SetLike.GradedMul 𝒜
open Classical in
abbrev GradedRingFam {ι R : Type} [AddMonoid ι] [Ring R] (A : ι → Set R) : Prop := ∃ 𝒜 : ι → AddSubmonoid R, (∀ i, (𝒜 i : Set R) = A i) ∧ Nonempty (GradedRing 𝒜)
open Classical in
abbrev DecompositionFam {ι R : Type} [AddCommGroup R] (A : ι → Set R) : Prop := ∃ 𝒜 : ι → AddSubmonoid R, (∀ i, (𝒜 i : Set R) = A i) ∧ Nonempty (DirectSum.Decomposition 𝒜)
abbrev HomogeneousElemFam {ι R : Type} [Ring R] (A : ι → Set R) (a : R) : Prop := ∃ 𝒜 : ι → AddSubmonoid R, (∀ i, (𝒜 i : Set R) = A i) ∧ SetLike.IsHomogeneousElem 𝒜 a
abbrev InSetPiOf {ι α : Type} (f : ι → α) (t : ι → Set α) (s : Set ι) : Prop := f ∈ Set.pi s t
abbrev StrongLTOf {ι α : Type} [LT α] (f g : ι → α) : Prop := StrongLT f g
abbrev offDiagRelOf {α : Type} (s : Set α) : α → α → Prop := fun a b => (a, b) ∈ s.offDiag
abbrev entourageBallOf {α : Type} (x : α) (r : α → α → Prop) : Set α := UniformSpace.ball x {p | r p.1 p.2}
abbrev CornerFreeRelOf {G : Type} [AddCommMonoid G] (r : G → G → Prop) : Prop := IsCornerFree {p : G × G | r p.1 p.2}
abbrev mulAntidiagRelOf {α : Type} [Mul α] (s t : Set α) (a : α) : α → α → Prop := fun x y => (x, y) ∈ Set.mulAntidiagonal s t a
abbrev addAntidiagRelOf {α : Type} [Add α] (s t : Set α) (a : α) : α → α → Prop := fun x y => (x, y) ∈ Set.antidiagonal s t a
abbrev LeftTotalRelOf {α β : Type} (r : α → β → Prop) : Prop := Relator.LeftTotal r
abbrev RightTotalRelOf {α β : Type} (r : α → β → Prop) : Prop := Relator.RightTotal r
abbrev BiTotalRelOf {α β : Type} (r : α → β → Prop) : Prop := Relator.BiTotal r
abbrev LeftUniqueRelOf {α β : Type} (r : α → β → Prop) : Prop := Relator.LeftUnique r
abbrev RightUniqueRelOf {α β : Type} (r : α → β → Prop) : Prop := Relator.RightUnique r
abbrev BiUniqueRelOf {α β : Type} (r : α → β → Prop) : Prop := Relator.BiUnique r
abbrev upperPolarOf {α β : Type} (r : α → β → Prop) (s : Set α) : Set β := upperPolar r s
abbrev lowerPolarOf {α β : Type} (r : α → β → Prop) (t : Set β) : Set α := lowerPolar r t
abbrev IsExtentOf {α β : Type} (r : α → β → Prop) (s : Set α) : Prop := Order.IsExtent r s
abbrev IsIntentOf {α β : Type} (r : α → β → Prop) (t : Set β) : Prop := Order.IsIntent r t
abbrev SemicontRelOf {α β : Type} [TopologicalSpace α] (r : α → β → Prop)  : Prop := Semicontinuous r
abbrev SemicontRelAtOf {α β : Type} [TopologicalSpace α] (r : α → β → Prop) (x : α) : Prop := SemicontinuousAt r x
abbrev SemicontRelOnOf {α β : Type} [TopologicalSpace α] (r : α → β → Prop) (s : Set α) : Prop := SemicontinuousOn r s
abbrev SemicontRelWithinAtOf {α β : Type} [TopologicalSpace α] (r : α → β → Prop) (s : Set α) (x : α) : Prop := SemicontinuousWithinAt r s x
/-- The permutation that a bijective map of a type to itself is, the identity for other maps: a bijection of an article as an `Equiv.Perm` of Mathlib. -/
noncomputable def permOf {α : Type} (f : α → α) : Equiv.Perm α := by classical exact if h : Function.Bijective f then Equiv.ofBijective f h else Equiv.refl α
abbrev FunCommute2Of {α : Type} (f g : α → α) : Prop := Function.Commute f g
abbrev SameCycleOf {α : Type} (f : α → α) (x y : α) : Prop := (permOf f).SameCycle x y
abbrev PermDisjointOf {α : Type} (f g : α → α) : Prop := (permOf f).Disjoint (permOf g)
abbrev IsCycleOnOf {α : Type} (f : α → α) (s : Set α) : Prop := (permOf f).IsCycleOn s
open Classical in
noncomputable abbrev IsThreeCycleOf {α : Type} [Finite α] (f : α → α) : Prop := letI := Fintype.ofFinite α; (permOf f).IsThreeCycle
open Classical in
noncomputable abbrev permSupportOf {α : Type} [Finite α] (f : α → α) : Set α := letI := Fintype.ofFinite α; ((permOf f).support : Set α)
abbrev EquicontFamOf (ι X α : Type) [TopologicalSpace X] [UniformSpace α] (F : ι → X → α)  : Prop := Equicontinuous F
abbrev EquicontAtFamOf (ι X α : Type) [TopologicalSpace X] [UniformSpace α] (F : ι → X → α) (x : X) : Prop := EquicontinuousAt F x
abbrev EquicontOnFamOf (ι X α : Type) [TopologicalSpace X] [UniformSpace α] (F : ι → X → α) (s : Set X) : Prop := EquicontinuousOn F s
abbrev EquicontWithinAtFamOf (ι X α : Type) [TopologicalSpace X] [UniformSpace α] (F : ι → X → α) (s : Set X) (x : X) : Prop := EquicontinuousWithinAt F s x
abbrev UnifEquicontFamOf (ι X α : Type) [UniformSpace X] [UniformSpace α] (F : ι → X → α)  : Prop := UniformEquicontinuous F
abbrev UnifEquicontOnFamOf (ι X α : Type) [UniformSpace X] [UniformSpace α] (F : ι → X → α) (s : Set X) : Prop := UniformEquicontinuousOn F s
abbrev HasSumUniformlyOnFamOf (ι X α : Type) [AddCommMonoid α] [UniformSpace α] (F : ι → X → α) (g : X → α) (s : Set X) : Prop := HasSumUniformlyOn F g s
abbrev HasSumUniformlyFamOf (ι X α : Type) [AddCommMonoid α] [UniformSpace α] (F : ι → X → α) (g : X → α) : Prop := HasSumUniformly F g
abbrev SummableUniformlyOnFamOf (ι X α : Type) [AddCommMonoid α] [UniformSpace α] (F : ι → X → α) (s : Set X) : Prop := SummableUniformlyOn F s
abbrev HasSumLocallyUniformlyOnFamOf (ι X α : Type) [TopologicalSpace X] [AddCommMonoid α] [UniformSpace α] (F : ι → X → α) (g : X → α) (s : Set X) : Prop := HasSumLocallyUniformlyOn F g s
abbrev HasSumLocallyUniformlyFamOf (ι X α : Type) [TopologicalSpace X] [AddCommMonoid α] [UniformSpace α] (F : ι → X → α) (g : X → α) : Prop := HasSumLocallyUniformly F g
abbrev SummableLocallyUniformlyOnFamOf (ι X α : Type) [TopologicalSpace X] [AddCommMonoid α] [UniformSpace α] (F : ι → X → α) (s : Set X) : Prop := SummableLocallyUniformlyOn F s
abbrev HasProdUniformlyOnFamOf (ι X α : Type) [CommRing α] [UniformSpace α] (F : ι → X → α) (g : X → α) (s : Set X) : Prop := HasProdUniformlyOn F g s
abbrev HasProdUniformlyFamOf (ι X α : Type) [CommRing α] [UniformSpace α] (F : ι → X → α) (g : X → α) : Prop := HasProdUniformly F g
abbrev MultipliableUniformlyOnFamOf (ι X α : Type) [CommRing α] [UniformSpace α] (F : ι → X → α) (s : Set X) : Prop := MultipliableUniformlyOn F s
abbrev HasProdLocallyUniformlyOnFamOf (ι X α : Type) [TopologicalSpace X] [CommRing α] [UniformSpace α] (F : ι → X → α) (g : X → α) (s : Set X) : Prop := HasProdLocallyUniformlyOn F g s
abbrev HasProdLocallyUniformlyFamOf (ι X α : Type) [TopologicalSpace X] [CommRing α] [UniformSpace α] (F : ι → X → α) (g : X → α) : Prop := HasProdLocallyUniformly F g
abbrev MultipliableLocallyUniformlyOnFamOf (ι X α : Type) [TopologicalSpace X] [CommRing α] [UniformSpace α] (F : ι → X → α) (s : Set X) : Prop := MultipliableLocallyUniformlyOn F s
abbrev PrimrecMapOf {α β : Type} [Primcodable α] [Primcodable β] (f : α → β) : Prop := Primrec f
abbrev ComputableMapOf {α β : Type} [Primcodable α] [Primcodable β] (f : α → β) : Prop := Computable f
abbrev PrimrecPredSetOf {α : Type} [Primcodable α] (s : Set α) : Prop := PrimrecPred (· ∈ s)
abbrev ComputablePredSetOf {α : Type} [Primcodable α] (s : Set α) : Prop := ComputablePred (· ∈ s)
abbrev Primrec2FamOf (α β σ : Type) [Primcodable α] [Primcodable β] [Primcodable σ] (f : α → β → σ) : Prop := Primrec₂ f
abbrev Computable2FamOf (α β σ : Type) [Primcodable α] [Primcodable β] [Primcodable σ] (f : α → β → σ) : Prop := Computable₂ f
abbrev PrimrecRelOf {α β : Type} [Primcodable α] [Primcodable β] (r : α → β → Prop) : Prop := PrimrecRel r
abbrev Injective2FamOf (α β γ : Type) (f : α → β → γ) : Prop := Function.Injective2 f
abbrev image2FamOf (α β γ : Type) (f : α → β → γ) (s : Set α) (t : Set β) : Set γ := Set.image2 f s t
abbrev UniformContinuous2FamOf (α β γ : Type) [UniformSpace α] [UniformSpace β] [UniformSpace γ] (f : α → β → γ) : Prop := UniformContinuous₂ f
abbrev ExactPairOf (α β γ : Type) [Zero γ] (f : α → β) (g : β → γ) : Prop := Function.Exact f g
abbrev MulExactPairOf (α β γ : Type) [One γ] (f : α → β) (g : β → γ) : Prop := Function.MulExact f g
noncomputable abbrev truncationOf {α : Type} (f : α → ℝ) (A : ℝ) (x : α) : ℝ := ProbabilityTheory.truncation f A x
noncomputable abbrev haarIndexOf {α : Type} [Group α] (K V : Set α) : ℝ := (MeasureTheory.Measure.haar.index K V : ℝ)
noncomputable abbrev haarAddIndexOf {α : Type} [AddGroup α] (K V : Set α) : ℝ := (MeasureTheory.Measure.haar.addIndex K V : ℝ)
/-- The finite set of the finite sets whose elements form a member of a set of subsets (empty where there are infinitely many): a set of finite subsets of an article as a `Finset (Finset α)` of Mathlib. -/
noncomputable def finsetsOf {α : Type} (C : Set (Set α)) : Finset (Finset α) := finsetOf {t : Finset α | (t : Set α) ∈ C}
/-- The set of subsets that the members of a finite set of finite sets are. -/
def setsOf {α : Type} (F : Finset (Finset α)) : Set (Set α) := {s | ∃ t ∈ F, (t : Set α) = s}
open Classical in
noncomputable abbrev shadowOf {α : Type} [Finite α] (C : Set (Set α)) : Set (Set α) := letI := Fintype.ofFinite α; setsOf (Finset.shadow (finsetsOf C))
open Classical in
noncomputable abbrev upShadowOf {α : Type} [Finite α] (C : Set (Set α)) : Set (Set α) := letI := Fintype.ofFinite α; setsOf (Finset.upShadow (finsetsOf C))
open Classical in
noncomputable abbrev shattererOf {α : Type} [Finite α] (C : Set (Set α)) : Set (Set α) := letI := Fintype.ofFinite α; setsOf (Finset.shatterer (finsetsOf C))
open Classical in
noncomputable abbrev sliceOf {α : Type} [Finite α] (C : Set (Set α)) (n : ℝ) : Set (Set α) := letI := Fintype.ofFinite α; setsOf (Finset.slice (finsetsOf C) ⌊n⌋₊)
open Classical in
noncomputable abbrev memberSubfamilyOf {α : Type} [Finite α] (C : Set (Set α)) (a : α) : Set (Set α) := letI := Fintype.ofFinite α; setsOf (Finset.memberSubfamily a (finsetsOf C))
open Classical in
noncomputable abbrev nonMemberSubfamilyOf {α : Type} [Finite α] (C : Set (Set α)) (a : α) : Set (Set α) := letI := Fintype.ofFinite α; setsOf (Finset.nonMemberSubfamily a (finsetsOf C))
open Classical in
noncomputable abbrev ShattersOf {α : Type} [Finite α] (C : Set (Set α)) (s : Set α) : Prop := letI := Fintype.ofFinite α; Finset.Shatters (finsetsOf C) (finsetOf s)
noncomputable abbrev powersetCardOf {α : Type} (n : ℝ) (s : Set α) : Set (Set α) := setsOf (Finset.powersetCard ⌊n⌋₊ (finsetOf s))
noncomputable abbrev centerMassOf {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (z : ι → E) (w : ι → ℝ) (s : Set ι) : E := (finsetOf s).centerMass w z
noncomputable abbrev nodalOf {ι R : Type} [CommRing R] (v : ι → R) (s : Set ι) : Polynomial R := Lagrange.nodal (finsetOf s) v
open Classical in
noncomputable abbrev edgeDensityOf {α : Type} (G : SimpleGraph α) (s t : Set α) : ℝ := ((G.edgeDensity (finsetOf s) (finsetOf t) : ℚ) : ℝ)
open Classical in
noncomputable abbrev someOfSet {α : Type} [Nonempty α] (s : Set α) : α := if h : s.Nonempty then h.some else Classical.arbitrary α
open Classical in
noncomputable abbrev wfMinOf {α : Type} [Preorder α] [Nonempty α] (s : Set α) : α := if h : s.IsWF ∧ s.Nonempty then h.1.min h.2 else Classical.arbitrary α
open Classical in
noncomputable abbrev surjInvOf {α β : Type} [Nonempty α] (y : β) (f : α → β) : α := if h : Function.Surjective f then Function.surjInv h y else Classical.arbitrary α
open Classical in
noncomputable abbrev argminOnOf {α β : Type} [Nonempty α] [LT β] [WellFoundedLT β] (f : α → β) (s : Set α) : α := if h : s.Nonempty then Function.argminOn f s h else Classical.arbitrary α
open Classical in
noncomputable abbrev contractionFixedPointOf {α : Type} [MetricSpace α] [CompleteSpace α] [Nonempty α] (f : α → α) : α := if h : ∃ K, ContractingWith K f then ContractingWith.fixedPoint f h.choose_spec else Classical.arbitrary α
open Classical in
noncomputable abbrev parallelepipedOf {ι E : Type} [Finite ι] [NormedAddCommGroup E] [NormedSpace ℝ E] (v : ι → E) : Set E := letI := Fintype.ofFinite ι; parallelepiped v
noncomputable abbrev seminormFromBoundedOf {R : Type} [CommRing R] (f : R → ℝ) (x : R) : ℝ := seminormFromBounded' f x
open Classical in
noncomputable abbrev hammingNormOf {ι β : Type} [Finite ι] [Zero β] (f : ι → β) : ℝ := letI := Fintype.ofFinite ι; ((hammingNorm f : ℕ) : ℝ)
abbrev SetEquicontinuousOf {X α : Type} [TopologicalSpace X] [UniformSpace α] (H : Set (X → α)) : Prop := H.Equicontinuous
abbrev SetEquicontinuousAtOf {X α : Type} [TopologicalSpace X] [UniformSpace α] (H : Set (X → α)) (x : X) : Prop := H.EquicontinuousAt x
abbrev SetEquicontinuousOnOf {X α : Type} [TopologicalSpace X] [UniformSpace α] (H : Set (X → α)) (S : Set X) : Prop := H.EquicontinuousOn S
abbrev SetEquicontinuousWithinAtOf {X α : Type} [TopologicalSpace X] [UniformSpace α] (H : Set (X → α)) (x : X) (S : Set X) : Prop := H.EquicontinuousWithinAt S x
abbrev SetUniformEquicontinuousOf {X α : Type} [UniformSpace X] [UniformSpace α] (H : Set (X → α)) : Prop := H.UniformEquicontinuous
abbrev SetUniformEquicontinuousOnOf {X α : Type} [UniformSpace X] [UniformSpace α] (H : Set (X → α)) (S : Set X) : Prop := H.UniformEquicontinuousOn S
abbrev SetSeparatesPointsOf {X α : Type}  (H : Set (X → α)) : Prop := H.SeparatesPoints
abbrev setSeqOf {X α : Type} (H : Set (X → α)) (S : Set X) : Set α := Set.seq H S
abbrev IsBlockSystemOf {α G : Type} [Group G] [MulAction G α] (C : Set (Set α)) : Prop := MulAction.IsBlockSystem G C
abbrev HasCountableSeparatingOnOf {α : Type} (p : Set (Set α)) (t : Set α) : Prop := HasCountableSeparatingOn α (· ∈ p) t
abbrev ScottContinuousOnOf {α β : Type} [Preorder α] [Preorder β] (D : Set (Set α)) (f : α → β) : Prop := ScottContinuousOn D f
abbrev cliqueSetOf {α : Type} (n : ℝ) (G : SimpleGraph α) : Set (Set α) := {s | ∃ t ∈ G.cliqueSet ⌊n⌋₊, (t : Set α) = s}
abbrev indepSetSetOf {α : Type} (n : ℝ) (G : SimpleGraph α) : Set (Set α) := {s | ∃ t ∈ G.indepSetSet ⌊n⌋₊, (t : Set α) = s}
abbrev IsEllipticSequenceOf {R : Type} [CommRing R] (W : ℝ → R) : Prop := IsEllipticSequence fun n : ℤ => W n
abbrev IsEllipticDvdSequenceOf {R : Type} [CommRing R] (W : ℝ → R) : Prop := IsEllipticDvdSequence fun n : ℤ => W n
noncomputable abbrev normEDSOf {R : Type} [CommRing R] (b c d : R) (n : ℝ) : R := normEDS b c d ⌊n⌋
noncomputable abbrev preNormEDSOf {R : Type} [CommRing R] (b c d : R) (n : ℝ) : R := preNormEDS b c d ⌊n⌋
abbrev fundamentalInteriorOf {α G : Type} [Group G] [MulAction G α] (s : Set α) : Set α := MeasureTheory.fundamentalInterior G s
abbrev fundamentalFrontierOf {α G : Type} [Group G] [MulAction G α] (s : Set α) : Set α := MeasureTheory.fundamentalFrontier G s
abbrev addFundamentalInteriorOf {α G : Type} [AddGroup G] [AddAction G α] (s : Set α) : Set α := MeasureTheory.addFundamentalInterior G s
abbrev addFundamentalFrontierOf {α G : Type} [AddGroup G] [AddAction G α] (s : Set α) : Set α := MeasureTheory.addFundamentalFrontier G s
noncomputable abbrev unitPartitionIndexOf {ι : Type} (n : ℝ) (x : ι → ℝ) (i : ι) : ℝ := (BoxIntegral.unitPartition.index ⌊n⌋₊ x i : ℤ)
noncomputable abbrev unitPartitionTagOf {ι : Type} (n : ℝ) (x : ι → ℝ) (i : ι) : ℝ := BoxIntegral.unitPartition.tag ⌊n⌋₊ (fun j => ⌊x j⌋) i
abbrev notConvergentSeqFamOf (ι α β : Type) [Preorder ι] [PseudoEMetricSpace β] (f : ι → α → β) (g : α → β) (n : ℝ) (j : ι) : Set α := MeasureTheory.Egorov.notConvergentSeq f g ⌊n⌋₊ j
open Classical in
noncomputable abbrev aemeasurableMkOf {α β : Type} [MeasureTheory.MeasureSpace α] [MeasurableSpace β] (f : α → β) (x : α) : β :=
  if h : AEMeasurable f MeasureTheory.volume then h.mk f x else f x
open Classical in
noncomputable abbrev aestronglyMeasurableMkOf {α β : Type} [MeasureTheory.MeasureSpace α] [TopologicalSpace β] (f : α → β) (x : α) : β :=
  if h : MeasureTheory.AEStronglyMeasurable f MeasureTheory.volume then h.mk f x else f x
open Classical in
noncomputable abbrev aefinStronglyMeasurableMkOf {α β : Type} [MeasureTheory.MeasureSpace α] [TopologicalSpace β] [Zero β] (f : α → β) (x : α) : β :=
  if h : MeasureTheory.AEFinStronglyMeasurable f MeasureTheory.volume then h.mk f x else f x
open Classical in
noncomputable abbrev singularNullSetOf {α : Type} [MeasurableSpace α] (μ ν : MeasureTheory.Measure α) : Set α :=
  if h : μ.MutuallySingular ν then h.nullSet else ∅
open Classical in
noncomputable abbrev aemeasurableMkUnderOf {α β : Type} [MeasurableSpace α] [MeasurableSpace β] (f : α → β) (μ : MeasureTheory.Measure α) (x : α) : β :=
  if h : AEMeasurable f μ then h.mk f x else f x
open Classical in
noncomputable abbrev aestronglyMeasurableMkUnderOf {α β : Type} [MeasurableSpace α] [TopologicalSpace β] (f : α → β) (μ : MeasureTheory.Measure α) (x : α) : β :=
  if h : MeasureTheory.AEStronglyMeasurable f μ then h.mk f x else f x
open Classical in
noncomputable abbrev aefinStronglyMeasurableMkUnderOf {α β : Type} [MeasurableSpace α] [TopologicalSpace β] [Zero β] (f : α → β) (μ : MeasureTheory.Measure α) (x : α) : β :=
  if h : MeasureTheory.AEFinStronglyMeasurable f μ then h.mk f x else f x
open Classical in
noncomputable abbrev wfRelMinOf {α : Type} [Nonempty α] (r : α → α → Prop) (s : Set α) : α := if h : WellFounded r ∧ s.Nonempty then h.1.min s h.2 else Classical.arbitrary α
open Classical in
noncomputable abbrev wfRelSupOf {α : Type} [Nonempty α] (r : α → α → Prop) (s : Set α) : α := if h : WellFounded r ∧ Set.Bounded r s then h.1.sup s h.2 else Classical.arbitrary α
open Classical in
noncomputable abbrev wfLTMinOf {α : Type} [LT α] [WellFoundedLT α] [Nonempty α] (s : Set α) : α := if h : s.Nonempty then WellFoundedLT.min s h else Classical.arbitrary α
open Classical in
noncomputable abbrev wfGTMaxOf {α : Type} [LT α] [WellFoundedGT α] [Nonempty α] (s : Set α) : α := if h : s.Nonempty then WellFoundedGT.max s h else Classical.arbitrary α
open Classical in
noncomputable abbrev argmaxOnOf {α β : Type} [Nonempty α] [LT β] [WellFoundedGT β] (f : α → β) (s : Set α) : α := if h : s.Nonempty then Function.argmaxOn f s h else Classical.arbitrary α
open Classical in
noncomputable abbrev enumerateCountableOf {α : Type} (s : Set α) (a : α) (n : ℝ) : α := if h : s.Countable then Set.enumerateCountable h a ⌊n⌋₊ else a
open Classical in
noncomputable abbrev uniqueMemberOf {α : Type} [Finite α] [Nonempty α] (s : Set α) : α := letI := Fintype.ofFinite α; if h : ∃! a, a ∈ s then Fintype.choose (· ∈ s) h else Classical.arbitrary α
abbrev FinsetNontrivialOf {α : Type} (s : Set α) : Prop := (finsetOf s).Nontrivial
noncomputable abbrev expectOf {ι : Type} (f : ι → ℝ) (s : Set ι) : ℝ := (finsetOf s).expect f
open Classical in
noncomputable abbrev diffsOf {α : Type} [GeneralizedBooleanAlgebra α] (s t : Set α) : Set α := ↑(Finset.diffs (finsetOf s) (finsetOf t))
open Classical in
noncomputable abbrev disjSupsOf {α : Type} [GeneralizedBooleanAlgebra α] (s t : Set α) : Set α := ↑(Finset.disjSups (finsetOf s) (finsetOf t))
open Classical in
noncomputable abbrev complsOf {α : Type} [BooleanAlgebra α] (s : Set α) : Set α := ↑(Finset.compls (finsetOf s))
open Classical in
noncomputable abbrev truncatedSupOf {α : Type} [Lattice α] [BoundedOrder α] (s : Set α) (a : α) : α := Finset.truncatedSup (finsetOf s) a
open Classical in
noncomputable abbrev truncatedInfOf {α : Type} [Lattice α] [BoundedOrder α] (s : Set α) (a : α) : α := Finset.truncatedInf (finsetOf s) a
open Classical in
noncomputable abbrev uvCompressionOf {α : Type} [GeneralizedBooleanAlgebra α] (u v : α) (s : Set α) : Set α := ↑(UV.compression u v (finsetOf s))
open Classical in
noncomputable abbrev IsUVCompressedOf {α : Type} [GeneralizedBooleanAlgebra α] (u v : α) (s : Set α) : Prop := UV.IsCompressed u v (finsetOf s)
open Classical in
noncomputable abbrev downCompressionOf {α : Type} [Finite α] (a : α) (C : Set (Set α)) : Set (Set α) := setsOf (Down.compression a (finsetsOf C))
open Classical in
noncomputable abbrev fallingOf {α : Type} [Finite α] (C : Set (Set α)) (k : ℝ) : Set (Set α) := setsOf (Finset.falling ⌊k⌋₊ (finsetsOf C))
noncomputable abbrev IsColexInitSegOf {α : Type} [LinearOrder α] [Finite α] (C : Set (Set α)) (r : ℝ) : Prop := Finset.Colex.IsInitSeg (finsetsOf C) ⌊r⌋₊
noncomputable abbrev colexInitSegOf {α : Type} [LinearOrder α] [Finite α] (s : Set α) : Set (Set α) := letI := Fintype.ofFinite α; setsOf (Finset.Colex.initSeg (finsetOf s))
open Classical in
noncomputable abbrev vcDimOf {α : Type} [Finite α] (C : Set (Set α)) : ℝ := ((Finset.vcDim (finsetsOf C) : ℕ) : ℝ)
open Classical in
noncomputable abbrev azSupSumOf {α : Type} [Finite α] (C : Set (Set α)) : ℝ := letI := Fintype.ofFinite α; ((AhlswedeZhang.supSum (finsetsOf C) : ℚ) : ℝ)
open Classical in
noncomputable abbrev azInfSumOf {α : Type} [Finite α] (C : Set (Set α)) : ℝ := letI := Fintype.ofFinite α; ((AhlswedeZhang.infSum (finsetsOf C) : ℚ) : ℝ)
open Classical in
noncomputable abbrev ssubsetsOf {α : Type} (s : Set α) : Set (Set α) := setsOf (Finset.ssubsets (finsetOf s))
open Classical in
noncomputable abbrev interedgesRelOf {α : Type} (G : SimpleGraph α) (s t : Set α) : α → α → Prop := fun a b => (a, b) ∈ G.interedges (finsetOf s) (finsetOf t)
open Classical in
noncomputable abbrev IsUniformGraphOf {α : Type} (G : SimpleGraph α) (ε : ℝ) (s t : Set α) : Prop := G.IsUniform ε (finsetOf s) (finsetOf t)
open Classical in
noncomputable abbrev nonuniformWitnessOf {α : Type} (G : SimpleGraph α) (ε : ℝ) (s t : Set α) : Set α := ↑(G.nonuniformWitness ε (finsetOf s) (finsetOf t))
open Classical in
noncomputable abbrev relInteredgesOf {α β : Type} (r : α → β → Prop) (s : Set α) (t : Set β) : α → β → Prop := fun a b => (a, b) ∈ Rel.interedges r (finsetOf s) (finsetOf t)
open Classical in
noncomputable abbrev relEdgeDensityOf {α β : Type} (r : α → β → Prop) (s : Set α) (t : Set β) : ℝ := ((Rel.edgeDensity r (finsetOf s) (finsetOf t) : ℚ) : ℝ)
open Classical in
noncomputable abbrev bipartiteBelowOf {α β : Type} (r : α → β → Prop) (s : Set α) (b : β) : Set α := ↑((finsetOf s).bipartiteBelow r b)
open Classical in
noncomputable abbrev bipartiteAboveOf {α β : Type} (r : α → β → Prop) (t : Set β) (a : α) : Set β := ↑((finsetOf t).bipartiteAbove r a)
abbrev finsetDiagRelOf {α : Type} (s : Set α) : α → α → Prop := fun a b => (a, b) ∈ (finsetOf s).diag
noncomputable abbrev centroidOf {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (p : ι → E) (s : Set ι) : E := (finsetOf s).centroid ℝ p
open Classical in
noncomputable abbrev lagrangeBasisOf {ι F : Type} [Field F] (v : ι → F) (s : Set ι) (i : ι) : Polynomial F := Lagrange.basis (finsetOf s) v i
open Classical in
noncomputable abbrev nodalWeightOf {ι F : Type} [Field F] (v : ι → F) (s : Set ι) (i : ι) : F := Lagrange.nodalWeight (finsetOf s) v i
abbrev IsDecompOnOf {X G : Type} [Group G] [MulAction G X] (f : X → X) (A : Set X) (S : Set G) : Prop := Equidecomp.IsDecompOn f A (finsetOf S)
abbrev NonTorsionWeightOf (σ M R : Type) [Ring R] [AddCommGroup M] [Module R M] (w : σ → M) : Prop := Finsupp.NonTorsionWeight R w
abbrev antidiagRelOf {A : Type} [Add A] [Finset.HasAntidiagonal A] (n : A) : A → A → Prop := fun a b => (a, b) ∈ Finset.antidiagonal n
abbrev mulAntidiagFinRelOf {A : Type} [Mul A] [Finset.HasMulAntidiagonal A] (n : A) : A → A → Prop := fun a b => (a, b) ∈ Finset.mulAntidiagonal n
noncomputable abbrev slopeOf {K E : Type} [Field K] [AddCommGroup E] [Module K E] (f : K → E) (a b : K) : E := slope f a b
abbrev CollinearOf {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (s : Set E) : Prop := Collinear ℝ s
abbrev CoplanarOf {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (s : Set E) : Prop := Coplanar ℝ s
abbrev spanPointsOf {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (s : Set E) : Set E := spanPoints ℝ s
abbrev asymptoticConeOf {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (s : Set E) : Set E := asymptoticCone ℝ s
abbrev IsIntegralClosureOf (B A R : Type) [CommRing R] [CommRing A] [CommRing B] [Algebra A B] [Algebra R B] : Prop := IsIntegralClosure A R B
abbrev IsNormalClosureOf (L K F : Type) [Field F] [Field K] [Algebra F K] [Field L] [Algebra F L] : Prop := IsNormalClosure F K L
abbrev VAddCommClassOf (α M N : Type) [AddMonoid N] [AddMonoid M] [AddAction M α] [AddAction N α] : Prop := VAddCommClass M N α
abbrev VAddAssocClassOf (α N M : Type) [AddMonoid M] [AddMonoid N] [AddAction M N] [AddAction N α] [AddAction M α] : Prop := VAddAssocClass M N α
open Classical in
noncomputable abbrev denseExtendOf {α β γ : Type} [TopologicalSpace α] [TopologicalSpace β] [TopologicalSpace γ] [Nonempty γ] (f : α → γ) (i : α → β) (y : β) : γ := if h : IsDenseInducing i then h.extend f y else Classical.arbitrary γ
noncomputable abbrev lieNilpotencyLengthOf (M L : Type) [LieRing L] [AddCommGroup M] [LieRingModule L M] : ℝ := ((LieModule.nilpotencyLength L M : ℕ) : ℝ)
open Classical in
noncomputable abbrev quadraticCharFunOf {α : Type} [MonoidWithZero α] (a : α) : ℝ := ((quadraticCharFun α a : ℤ) : ℝ)
abbrev approxAddOrderOfOf {A : Type} [SeminormedAddGroup A] (n δ : ℝ) : Set A := approxAddOrderOf A ⌊n⌋₊ δ
abbrev approxOrderOfOf {A : Type} [SeminormedGroup A] (n δ : ℝ) : Set A := approxOrderOf A ⌊n⌋₊ δ
abbrev addWellApproximableOf {A : Type} [SeminormedAddGroup A] (δ : ℝ → ℝ) : Set A := addWellApproximable A fun n : ℕ => δ n
abbrev wellApproximableOf {A : Type} [SeminormedGroup A] (δ : ℝ → ℝ) : Set A := wellApproximable A fun n : ℕ => δ n
noncomputable abbrev dedekindZetaResidueOf (K : Type) [Field K] [NumberField K] : ℝ := NumberField.dedekindZeta_residue K
noncomputable abbrev indexRealUnitsOf (K : Type) [Field K] : ℝ := ((NumberField.IsCMField.indexRealUnits K : ℕ) : ℝ)
noncomputable abbrev cfcLogOf {A : Type} [CStarAlgebra A] (a : A) : A := CFC.log a
noncomputable abbrev cfcAbsOf {A : Type} [CStarAlgebra A] (a : A) : A := letI := CStarAlgebra.spectralOrder A; letI := CStarAlgebra.spectralOrderedRing A; CFC.abs a
noncomputable abbrev cfcRpowOf {A : Type} [CStarAlgebra A] (a : A) (y : ℝ) : A := letI := CStarAlgebra.spectralOrder A; letI := CStarAlgebra.spectralOrderedRing A; CFC.rpow a y
noncomputable abbrev vfLieBracketOf {E K : Type} [NontriviallyNormedField K] [NormedAddCommGroup E] [NormedSpace K E] (V W : E → E) (x : E) : E := VectorField.lieBracket K V W x
noncomputable abbrev vfLieBracketWithinOf {E K : Type} [NontriviallyNormedField K] [NormedAddCommGroup E] [NormedSpace K E] (V W : E → E) (s : Set E) (x : E) : E := VectorField.lieBracketWithin K V W s x
noncomputable abbrev vfPullbackOf (E F K : Type) [NontriviallyNormedField K] [NormedAddCommGroup E] [NormedSpace K E] [NormedAddCommGroup F] [NormedSpace K F] (f : E → F) (V : F → F) (x : E) : E := VectorField.pullback K f V x
noncomputable abbrev vfPullbackWithinOf (E F K : Type) [NontriviallyNormedField K] [NormedAddCommGroup E] [NormedSpace K E] [NormedAddCommGroup F] [NormedSpace K F] (f : E → F) (V : F → F) (s : Set E) (x : E) : E := VectorField.pullbackWithin K f V s x
abbrev HarmonicAtOf {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) (x : E) : Prop := ∃ _ : FiniteDimensional ℝ E, InnerProductSpace.HarmonicAt f x
abbrev HarmonicOnNhdOf {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) (s : Set E) : Prop := ∃ _ : FiniteDimensional ℝ E, InnerProductSpace.HarmonicOnNhd f s
abbrev HarmonicContOnClOf {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) (s : Set E) : Prop := ∃ _ : FiniteDimensional ℝ E, InnerProductSpace.HarmonicContOnCl f s
open Classical in
noncomputable abbrev laplacianWithinOf {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) (s : Set E) (x : E) : F := if _h : FiniteDimensional ℝ E then InnerProductSpace.laplacianWithin f s x else 0
noncomputable abbrev gramSchmidtOf {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (f : ℝ → E) (n : ℝ) : E := InnerProductSpace.gramSchmidt ℝ (fun k : ℕ => f k) ⌊n⌋₊
noncomputable abbrev gramSchmidtNormedOf {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (f : ℝ → E) (n : ℝ) : E := InnerProductSpace.gramSchmidtNormed ℝ (fun k : ℕ => f k) ⌊n⌋₊
/-- A pretriangulated category: a preadditive category with a zero object, an additive shift by the integers and distinguished triangles (Mathlib `CategoryTheory.Pretriangulated`, with the shift it is stated for). -/
class PretriangulatedCat (C : Type) [SmallCategory C] [CategoryTheory.Preadditive C] [CategoryTheory.Limits.HasZeroObject C] where
  [shift : CategoryTheory.HasShift C ℤ]
  [additive : ∀ n : ℤ, (CategoryTheory.shiftFunctor C n).Additive]
  [pretriangulated : CategoryTheory.Pretriangulated C]
attribute [instance_reducible, instance] PretriangulatedCat.shift PretriangulatedCat.pretriangulated
attribute [instance] PretriangulatedCat.additive
/-- A triangulated category: a pretriangulated category with the octahedron axiom (Mathlib `CategoryTheory.IsTriangulated`). -/
class TriangulatedCat (C : Type) [SmallCategory C] [CategoryTheory.Preadditive C] [CategoryTheory.Limits.HasZeroObject C] extends PretriangulatedCat C where
  [triangulated : CategoryTheory.IsTriangulated C]
attribute [instance] TriangulatedCat.triangulated
/-- A concrete category: types of bundled maps for the morphisms and underlying types for the objects (Mathlib `CategoryTheory.ConcreteCategory`, with its out-parameters in `Type`). -/
class SmallConcreteCategory (C : Type) [SmallCategory C] where
  FC : C → C → Type
  CC : C → Type
  [funLike : ∀ X Y : C, FunLike (FC X Y) (CC X) (CC Y)]
  [concrete : CategoryTheory.ConcreteCategory C FC]
attribute [instance_reducible, instance] SmallConcreteCategory.funLike SmallConcreteCategory.concrete
/-- Surjective-injective factorisations in a concrete category, as a class. -/
class SurjInjFactorizationCat (C : Type) [SmallCategory C] [SmallConcreteCategory C] : Prop where
  out : CategoryTheory.ConcreteCategory.HasSurjectiveInjectiveFactorization C
/-- Functorial surjective-injective factorisations in a concrete category, as a class. -/
class FunctorialSurjInjFactorizationCat (C : Type) [SmallCategory C] [SmallConcreteCategory C] : Prop where
  out : CategoryTheory.ConcreteCategory.HasFunctorialSurjectiveInjectiveFactorization C
abbrev HasForget2Rel (C D : Type) [SmallCategory C] [SmallConcreteCategory C] [SmallCategory D] [SmallConcreteCategory D] : Prop := Nonempty (CategoryTheory.HasForget₂ C D)
/-- A quiver with a chosen loop at every vertex (Mathlib `CategoryTheory.ReflQuiver`, on a quiver of the article). -/
class ReflQuiverOn (V : Type) [SmallQuiver V] where
  id : ∀ X : V, X ⟶ X
instance (V : Type) [SmallQuiver V] [ReflQuiverOn V] : CategoryTheory.ReflQuiver V where
  id := ReflQuiverOn.id
abbrev IsCommMonObjOn {C : Type} [SmallCategory C] [CategoryTheory.MonoidalCategory C] [CategoryTheory.BraidedCategory C] (X : C) : Prop := ∃ _ : CategoryTheory.MonObj X, CategoryTheory.IsCommMonObj X
abbrev IsCommAddMonObjOn {C : Type} [SmallCategory C] [CategoryTheory.MonoidalCategory C] [CategoryTheory.BraidedCategory C] (X : C) : Prop := ∃ _ : CategoryTheory.AddMonObj X, CategoryTheory.IsCommAddMonObj X
abbrev IsCommComonObjOn {C : Type} [SmallCategory C] [CategoryTheory.MonoidalCategory C] [CategoryTheory.BraidedCategory C] (X : C) : Prop := ∃ _ : CategoryTheory.ComonObj X, CategoryTheory.IsCommComonObj X
abbrev leftActionObjOf {D C : Type} [SmallCategory D] [SmallCategory C] [CategoryTheory.MonoidalCategory C] [CategoryTheory.MonoidalCategory.MonoidalLeftAction C D] (c : C) (d : D) : D := CategoryTheory.MonoidalCategory.MonoidalLeftActionStruct.actionObj c d
abbrev rightActionObjOf {D C : Type} [SmallCategory D] [SmallCategory C] [CategoryTheory.MonoidalCategory C] [CategoryTheory.MonoidalCategory.MonoidalRightAction C D] (c : C) (d : D) : D := CategoryTheory.MonoidalCategory.MonoidalRightActionStruct.actionObj d c
abbrev ModObjOn {D C : Type} [SmallCategory D] [SmallCategory C] [CategoryTheory.MonoidalCategory C] [CategoryTheory.MonoidalCategory.MonoidalLeftAction C D] (M : C) (X : D) : Prop := ∃ _ : CategoryTheory.MonObj M, Nonempty (CategoryTheory.ModObj M X)
abbrev AddModObjOn {D C : Type} [SmallCategory D] [SmallCategory C] [CategoryTheory.MonoidalCategory C] [CategoryTheory.MonoidalCategory.MonoidalLeftAction C D] (M : C) (X : D) : Prop := ∃ _ : CategoryTheory.AddMonObj M, Nonempty (CategoryTheory.AddModObj M X)
abbrev enrichedHomOf {C V : Type} [SmallCategory V] [CategoryTheory.MonoidalCategory V] [CategoryTheory.EnrichedCategory V C] (X Y : C) : V := CategoryTheory.EnrichedCategory.Hom X Y
abbrev rightDualOf {C : Type} [SmallCategory C] [CategoryTheory.MonoidalCategory C] [CategoryTheory.RightRigidCategory C] (X : C) : C := CategoryTheory.HasRightDual.rightDual X
abbrev leftDualOf {C : Type} [SmallCategory C] [CategoryTheory.MonoidalCategory C] [CategoryTheory.LeftRigidCategory C] (X : C) : C := CategoryTheory.HasLeftDual.leftDual X
abbrev HasExactColimitsOfShapeRel (C J : Type) [SmallCategory C] [SmallCategory J] : Prop := ∃ _ : CategoryTheory.Limits.HasColimitsOfShape J C, CategoryTheory.HasExactColimitsOfShape J C
abbrev HasExactLimitsOfShapeRel (C J : Type) [SmallCategory C] [SmallCategory J] : Prop := ∃ _ : CategoryTheory.Limits.HasLimitsOfShape J C, CategoryTheory.HasExactLimitsOfShape J C
abbrev ChosenEndsOfShapeRel (C J : Type) [SmallCategory C] [SmallCategory J] : Prop := Nonempty (CategoryTheory.Limits.ChosenEndsOfShape J C)
abbrev ChosenCoendsOfShapeRel (C J : Type) [SmallCategory C] [SmallCategory J] : Prop := Nonempty (CategoryTheory.Limits.ChosenCoendsOfShape J C)
/-- A totally disconnected groupoid, as a class. -/
class TotallyDisconnectedGroupoid (C : Type) [SmallGroupoid C] : Prop where
  out : CategoryTheory.Groupoid.IsTotallyDisconnected C
abbrev IsIPCOf (C : Type) [SmallCategory C] [HasProductsOf C] [CategoryTheory.Limits.HasFilteredColimits C] : Prop := CategoryTheory.Limits.IsIPC.{0} C
abbrev IsIPCOfShapeRel (C J : Type) [SmallCategory C] (_ : Set J) : Prop := ∃ _ : CategoryTheory.Limits.HasProductsOfShape J C, CategoryTheory.Limits.IsIPCOfShape.{0} J C
noncomputable abbrev fibrantResolutionOf {C : Type} [SmallCategory C] [HomotopicalAlgebra.ModelCategory C] (X : C) : C := HomotopicalAlgebra.FibrantObject.HoCat.resolutionObj X
noncomputable abbrev cofibrantResolutionOf {C : Type} [SmallCategory C] [HomotopicalAlgebra.ModelCategory C] (X : C) : C := HomotopicalAlgebra.CofibrantObject.HoCat.resolutionObj X
abbrev FunctorialOf {C D : Type} [SmallCategory C] [SmallCategory D] (F : C → D) : Prop := Nonempty (CategoryTheory.Functorial F)
abbrev HasConicalLimitsOf (V C : Type) [SmallCategory V] [CategoryTheory.MonoidalCategory V] [SmallCategory C] [CategoryTheory.EnrichedOrdinaryCategory V C] : Prop := CategoryTheory.Enriched.HasConicalLimits V C
abbrev HasConicalProductsOf (V C : Type) [SmallCategory V] [CategoryTheory.MonoidalCategory V] [SmallCategory C] [CategoryTheory.EnrichedOrdinaryCategory V C] : Prop := CategoryTheory.Enriched.HasConicalProducts.{0} V C
abbrev HasConicalTerminalOf (V C : Type) [SmallCategory V] [CategoryTheory.MonoidalCategory V] [SmallCategory C] [CategoryTheory.EnrichedOrdinaryCategory V C] : Prop := CategoryTheory.Enriched.HasConicalTerminal V C
abbrev HasConicalPullbacksOf (V C : Type) [SmallCategory V] [CategoryTheory.MonoidalCategory V] [SmallCategory C] [CategoryTheory.EnrichedOrdinaryCategory V C] : Prop := CategoryTheory.Enriched.HasConicalPullbacks V C
abbrev HasConicalProductFam {ι C V : Type} [SmallCategory V] [CategoryTheory.MonoidalCategory V] [SmallCategory C] [CategoryTheory.EnrichedOrdinaryCategory V C] (f : ι → C) : Prop := CategoryTheory.Enriched.HasConicalProduct V f
abbrev CanonicallyOverClassOn {C : Type} [SmallCategory C] (X Y : C) : Prop := Nonempty (CategoryTheory.CanonicallyOverClass X Y)
abbrev IsOverTowerOn {C : Type} [SmallCategory C] (X Y S : C) : Prop := ∃ (_ : CategoryTheory.OverClass X S) (_ : CategoryTheory.OverClass Y S) (_ : CategoryTheory.OverClass X Y), CategoryTheory.IsOverTower X Y S
/-- A universally exact category: every equivalence relation is universally effective (Mathlib `CategoryTheory.IsUniversallyEffectiveEquivalenceRelationCategory`, for all its pairs of objects). -/
class UniversallyExactCat (C : Type) [SmallCategory C] : Prop where
  out : ∀ R A : C, @CategoryTheory.IsUniversallyEffectiveEquivalenceRelationCategory C _ R A
/-- The right Ore condition, as a class. -/
class RightOreCat (C : Type) [SmallCategory C] : Prop where
  out : CategoryTheory.GrothendieckTopology.RightOreCondition C
abbrev SummableUniformlyFamOf (ι X α : Type) [AddCommMonoid α] [UniformSpace α] (F : ι → X → α) : Prop := SummableUniformly F
abbrev SummableLocallyUniformlyFamOf (ι X α : Type) [TopologicalSpace X] [AddCommMonoid α] [UniformSpace α] (F : ι → X → α) : Prop := SummableLocallyUniformly F
abbrev MultipliableUniformlyFamOf (ι X α : Type) [CommRing α] [UniformSpace α] (F : ι → X → α) : Prop := MultipliableUniformly F
abbrev MultipliableLocallyUniformlyFamOf (ι X α : Type) [TopologicalSpace X] [CommRing α] [UniformSpace α] (F : ι → X → α) : Prop := MultipliableLocallyUniformly F
abbrev CompactOpenCoveredFamOf (ι X S : Type) [TopologicalSpace X] (f : ι → X → S) (U : Set S) : Prop := IsCompactOpenCovered f U
noncomputable abbrev hittingBtwnFamOf (ι Ω β : Type) [ConditionallyCompleteLinearOrder ι] (u : ι → Ω → β) (s : Set β) (n m : ι) (ω : Ω) : ι := MeasureTheory.hittingBtwn u s n m ω
abbrev HasEvalFam {σ S : Type} [CommRing S] [TopologicalSpace S] (a : σ → S) : Prop := MvPowerSeries.HasEval a
abbrev NonTorsionWeightFam {σ M : Type} [AddCommMonoid M] (w : σ → M) : Prop := MvPolynomial.NonTorsionWeight w
abbrev MulIndecomposableFam {ι M : Type} [Monoid M] (v : ι → M) (s : Set ι) (i : ι) : Prop := IsMulIndecomposable v s i
abbrev AddIndecomposableFam {ι M : Type} [AddMonoid M] (v : ι → M) (s : Set ι) (i : ι) : Prop := IsAddIndecomposable v s i
abbrev MaxLinIndepFam (ι M R : Type) [Ring R] [AddCommGroup M] [Module R M] (v : ι → M) : Prop := ∃ h : LinearIndependent R v, h.Maximal
open Classical in
noncomputable abbrev discrFam (ι B A : Type) [CommRing A] [CommRing B] [Algebra A B] [Finite ι] (b : ι → B) : A := letI := Fintype.ofFinite ι; Algebra.discr A b
noncomputable abbrev traceEntryFam (ι B A : Type) [CommRing A] [CommRing B] [Algebra A B] (b : ι → B) (i j : ι) : A := Algebra.traceMatrix A b i j
abbrev TrivialRelationFam (ι R M : Type) [CommRing R] [AddCommGroup M] [Module R M] [Finite ι] (f : ι → R) (x : ι → M) : Prop := letI := Fintype.ofFinite ι; Module.IsTrivialRelation f x
abbrev PiLexOf {ι β : Type} [LT ι] [LT β] (x y : ι → β) : Prop := Pi.Lex (· < ·) (fun {_} => (· < ·)) x y
open Classical in
noncomputable abbrev mulSingleFam {ι M : Type} [One M] (i : ι) (x : M) (j : ι) : M := Pi.mulSingle (M := fun _ => M) i x j
open Classical in
noncomputable abbrev tendstoCofiniteMapDomainOf (α β M : Type) [AddCommMonoid M] (f : α → β) (v : α → M) (b : β) : M := if _h : Filter.TendstoCofinite f then Filter.TendstoCofinite.mapDomain f v b else 0
abbrev fullShiftOf {G A : Type} [AddMonoid G] (x : G → A) (g h : G) : A := SymbolicDynamics.FullShift.shift g x h
abbrev fullMulShiftOf {G A : Type} [Monoid G] (x : G → A) (g h : G) : A := SymbolicDynamics.FullShift.mulShift g x h
abbrev InFullShiftCylinderOf {G A : Type} (x : G → A) (U : Set G) (y : G → A) : Prop := y ∈ SymbolicDynamics.FullShift.cylinder (finsetOf U) x
open Classical in
abbrev IsInternalFam {ι M : Type} [AddCommMonoid M] (A : ι → Set M) : Prop := ∃ 𝒜 : ι → AddSubmonoid M, (∀ i, (𝒜 i : Set M) = A i) ∧ DirectSum.IsInternal 𝒜
open Classical in
abbrev HomogeneousSubFam {ι M : Type} [AddCommMonoid M] (A : ι → Set M) (p : Set M) : Prop := ∃ 𝒜 : ι → AddSubmonoid M, (∀ i, (𝒜 i : Set M) = A i) ∧ ∃ _ : DirectSum.Decomposition 𝒜, ∃ p' : AddSubmonoid M, (p' : Set M) = p ∧ DirectSum.SetLike.IsHomogeneous 𝒜 p'
abbrev accumulateFam {α β : Type} [LE α] (s : α → Set β) (x : α) : Set β := Set.accumulate s x
abbrev dissipateFam {α β : Type} [LE α] (s : α → Set β) (x : α) : Set β := Set.dissipate s x
abbrev IsBasisFam {ι α : Type} (A : ι → Set α) (J : Set ι) : Prop := Filter.IsBasis (· ∈ J) A
abbrev IsCountableBasisFam {ι α : Type} (A : ι → Set α) (J : Set ι) : Prop := Filter.IsCountableBasis (· ∈ J) A
abbrev IsAntitoneBasisFam {ι α : Type} [Preorder ι] (A : ι → Set α) : Prop := Filter.IsAntitoneBasis A
abbrev IsFiltrationFam {ι A : Type} [Preorder ι] (F F' : ι → Set A) : Prop := IsFiltration F F'
abbrev IsRingFiltrationFam {ι R : Type} [AddMonoid ι] [PartialOrder ι] [Ring R] (F F' : ι → Set R) : Prop := ∃ 𝒜 𝒜' : ι → AddSubmonoid R, (∀ i, (𝒜 i : Set R) = F i) ∧ (∀ i, (𝒜' i : Set R) = F' i) ∧ IsRingFiltration 𝒜 𝒜'
abbrev HasOpenLowerSectionsOf {α β : Type} [TopologicalSpace α] (f : α → Set β) : Prop := HasOpenLowerSections f
abbrev HasOpenLowerSectionsOnOf {α β : Type} [TopologicalSpace α] (f : α → Set β) (s : Set α) : Prop := HasOpenLowerSectionsOn f s
abbrev HasOpenCGraphOf {α β : Type} [TopologicalSpace α] [TopologicalSpace β] (f : α → Set β) : Prop := HasOpenCGraph f
abbrev disjointedSeq {α : Type} (A : ℝ → Set α) (n : ℝ) : Set α := disjointed (fun k : ℕ => A k) ⌊n⌋₊
abbrev memPartitionSeq {α : Type} (A : ℝ → Set α) (n : ℝ) : Set (Set α) := memPartition (fun k : ℕ => A k) ⌊n⌋₊
abbrev memPartitionSetSeq {α : Type} (A : ℝ → Set α) (n : ℝ) (a : α) : Set α := memPartitionSet (fun k : ℕ => A k) ⌊n⌋₊ a
noncomputable abbrev firstDiffSeq {E : Type} (x y : ℝ → E) : ℝ := PiNat.firstDiff (E := fun _ => E) (fun n : ℕ => x n) (fun n : ℕ => y n)
abbrev InPiNatCylinderSeq {E : Type} (x : ℝ → E) (n : ℝ) (y : ℝ → E) : Prop := (fun k : ℕ => y k) ∈ PiNat.cylinder (E := fun _ => E) (fun k : ℕ => x k) ⌊n⌋₊
noncomputable abbrev arithGeomOf {R : Type} [Mul R] [Add R] (a b u : R) (n : ℝ) : R := arithGeom a b u ⌊n⌋₊
abbrev IsEllipticNetOf {R : Type} [CommRing R] (W : ℝ → R) : Prop := IsEllipticNet fun n : ℤ => W n
abbrev HasUnitSpeedOnOf {E : Type} [PseudoEMetricSpace E] (f : ℝ → E) (s : Set ℝ) : Prop := HasUnitSpeedOn f s
noncomputable abbrev naturalParameterizationOf {α E : Type} [LinearOrder α] [PseudoEMetricSpace E] (f : α → E) (s : Set α) (a : α) (t : ℝ) : E := naturalParameterization f s a t
noncomputable abbrev extendFromOf {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : X → Y) (A : Set X) (x : X) : Y := extendFrom A f x
abbrev IsAddBlockSystemOf {α G : Type} [AddGroup G] [AddAction G α] (C : Set (Set α)) : Prop := AddAction.IsBlockSystem G C
abbrev IsGroupFilterBasisOf {G : Type} [Group G] (C : Set (Set G)) : Prop := ∃ B : GroupFilterBasis G, B.sets = C
abbrev IsAddGroupFilterBasisOf {G : Type} [AddGroup G] (C : Set (Set G)) : Prop := ∃ B : AddGroupFilterBasis G, B.sets = C
abbrev IsRingFilterBasisOf {G : Type} [Ring G] (C : Set (Set G)) : Prop := ∃ B : RingFilterBasis G, B.sets = C
noncomputable abbrev countableBasisOf {α : Type} [TopologicalSpace α] [SecondCountableTopology α] (_ : Set α) : Set (Set α) := TopologicalSpace.countableBasis α
noncomputable abbrev countableGeneratingSetOf {α : Type} [MeasurableSpace α] [MeasurableSpace.CountablyGenerated α] (_ : Set α) : Set (Set α) := MeasurableSpace.countableGeneratingSet α
noncomputable abbrev natGeneratingSequenceOf {α : Type} [MeasurableSpace α] [MeasurableSpace.CountablyGenerated α] (_ : Set α) (n : ℝ) : Set α := MeasurableSpace.natGeneratingSequence α ⌊n⌋₊
noncomputable abbrev countablePartitionOf {α : Type} [MeasurableSpace α] [MeasurableSpace.CountablyGenerated α] (_ : Set α) (n : ℝ) : Set (Set α) := MeasurableSpace.countablePartition α ⌊n⌋₊
noncomputable abbrev countablePartitionSetOf {α : Type} [MeasurableSpace α] [MeasurableSpace.CountablyGenerated α] (a : α) (n : ℝ) : Set α := MeasurableSpace.countablePartitionSet ⌊n⌋₊ a
noncomputable abbrev countablyGeneratedAtomOf {α : Type} [MeasurableSpace α] [MeasurableSpace.CountablyGenerated α] (_ : Set α) (p : Set ℝ) : Set α := MeasurableSpace.countablyGeneratedAtom α (fun n : ℕ => (n : ℝ) ∈ p)
abbrev upperBasisOf {α : Type} [Preorder α] (_ : Set α) : Set (Set α) := Topology.IsUpper.upperBasis α
abbrev lowerBasisOf {α : Type} [Preorder α] (_ : Set α) : Set (Set α) := Topology.IsLower.lowerBasis α
abbrev lawsonBasisOf {α : Type} [Preorder α] (_ : Set α) : Set (Set α) := Topology.IsLawson.lawsonBasis α
abbrev FixedPointFreeOf {G : Type} [One G] (φ : G → G) : Prop := MonoidHom.FixedPointFree φ
abbrev commutatorMapOf {G : Type} [Group G] (φ : G → G) (g : G) : G := MonoidHom.commutatorMap φ g
abbrev SupportsOf (β α G : Type) [Group G] [MulAction G β] [MulAction G α] (s : Set α) (b : β) : Prop := MulAction.Supports G s b
abbrev AddSupportsOf (β α G : Type) [AddMonoid G] [AddAction G β] [AddAction G α] (s : Set α) (b : β) : Prop := AddAction.Supports G s b
open Classical in
noncomputable abbrev groupRankOf (G : Type) [Group G] : ℝ := if h : Group.FG G then ((@Group.rank G _ h : ℕ) : ℝ) else 0
open Classical in
noncomputable abbrev addGroupRankOf (G : Type) [AddGroup G] : ℝ := if h : AddGroup.FG G then ((@AddGroup.rank G _ h : ℕ) : ℝ) else 0
abbrev IsParabolicOf {α β : Type} [CommRing α] [Fintype β] [DecidableEq β] (A : SqMatrix β α) : Prop := ∃ e : β ≃ Fin 2, (Matrix.reindex e e A).IsParabolic
abbrev IsEllipticOf {α β : Type} [CommRing α] [Preorder α] [Fintype β] [DecidableEq β] (A : SqMatrix β α) : Prop := ∃ e : β ≃ Fin 2, (Matrix.reindex e e A).IsElliptic
abbrev IsHyperbolicOf {α β : Type} [CommRing α] [Preorder α] [Fintype β] [DecidableEq β] (A : SqMatrix β α) : Prop := ∃ e : β ≃ Fin 2, (Matrix.reindex e e A).IsHyperbolic
open Classical in
noncomputable abbrev parabolicEigenvalueOf {α β : Type} [Field α] [Fintype β] [DecidableEq β] (A : SqMatrix β α) : α := if h : Nonempty (β ≃ Fin 2) then (Matrix.reindex h.some h.some A).parabolicEigenvalue else 0
noncomputable abbrev permMatrixOf {α β : Type} [Ring α] [Fintype β] [DecidableEq β] (f : β → β) : SqMatrix β α := Equiv.Perm.permMatrix α (permOf f)
abbrev Semiconj2Of {α β : Type} (f : α → β) (ga : α → α → α) (gb : β → β → β) : Prop := Function.Semiconj₂ f ga gb
abbrev FibrationOf {α β : Type} (rα : α → α → Prop) (rβ : β → β → Prop) (f : α → β) : Prop := Relation.Fibration rα rβ f
abbrev preimageRelOf {α β : Type} (s : β → β → Prop) (f : α → β) : α → α → Prop := Order.Preimage f s
abbrev SaddlePointOnFamOf (E F β : Type) [Preorder β] (f : E → F → β) (X : Set E) (Y : Set F) (a : E) (b : F) : Prop := IsSaddlePointOn X Y f a b
noncomputable abbrev argmaxOf {α β : Type} [Nonempty α] [LT β] [WellFoundedGT β] (f : α → β) : α := Function.argmax f
/-- A complete lattice in which every subset has a finite subset with the same supremum, as a class (Mathlib `IsSupFiniteCompact`). -/
class SupFiniteCompactLattice (α : Type) [CompleteLattice α] : Prop where out : IsSupFiniteCompact α
/-- A complete lattice in which every nonempty sup-closed subset contains its supremum, as a class (Mathlib `IsSupClosedCompact`). -/
class SupClosedCompactLattice (α : Type) [CompleteLattice α] : Prop where out : IsSupClosedCompact α
open Classical in
noncomputable abbrev hollowBoxOf (α : Type) [Ring α] [PartialOrder α] [LocallyFiniteOrder α] (n : ℝ) : Set α := ((Finset.box ⌊n⌋₊ : Finset α) : Set α)
open Classical in
noncomputable abbrev aefinSigmaFiniteSetOf {α β : Type} [MeasurableSpace α] [TopologicalSpace β] [Zero β] [T2Space β] (f : α → β) (μ : MeasureTheory.Measure α) : Set α :=
  if h : MeasureTheory.AEFinStronglyMeasurable f μ then h.sigmaFiniteSet else ∅
/-- A monoid with a sigma-algebra in which `(x, n) ↦ x ^ n` is measurable, for the natural numbers as exponents (Mathlib `MeasurablePow β ℕ`). -/
class MeasurableNatPow (β : Type) [Monoid β] [MeasurableSpace β] : Prop where out : MeasurablePow β ℕ
attribute [instance] MeasurableNatPow.out
/-- (No phrase yet: the relation to a second type without classes is not read.) -/
abbrev CountableOrCountablyGeneratedOf {β α : Type} [MeasurableSpace β] (_ : Set α) : Prop := MeasurableSpace.CountableOrCountablyGenerated α β
noncomputable abbrev bernoulliPolyOf {K : Type} [Field K] [CharZero K] (n : ℝ) : Polynomial K := (Polynomial.bernoulli ⌊n⌋₊).map (algebraMap ℚ K)
noncomputable abbrev dedekindZetaRealOf (K : Type) [Field K] [NumberField K] (s : ℝ) : ℝ := (NumberField.dedekindZeta K (s : ℂ)).re
abbrev IsCocycle1Of {G A : Type} [Group G] [AddCommGroup A] [MulAction G A] (f : G → A) : Prop := groupCohomology.IsCocycle₁ f
abbrev IsCoboundary1Of {G A : Type} [Group G] [AddCommGroup A] [MulAction G A] (f : G → A) : Prop := groupCohomology.IsCoboundary₁ f
abbrev IsMulCocycle1Of {G A : Type} [Group G] [CommGroup A] [MulAction G A] (f : G → A) : Prop := groupCohomology.IsMulCocycle₁ f
abbrev IsMulCoboundary1Of {G A : Type} [Group G] [CommGroup A] [MulAction G A] (f : G → A) : Prop := groupCohomology.IsMulCoboundary₁ f
abbrev IsBoundary0Of {A G : Type} [AddCommGroup A] [Group G] [MulAction G A] (a : A) : Prop := groupHomology.IsBoundary₀ G a
abbrev IsAwayOf {R S : Type} [CommRing R] [CommRing S] [Algebra R S] (x : R) : Prop := IsLocalization.Away x S
open Classical in
noncomputable abbrev awayInvSelfOf {R S : Type} [CommRing R] [CommRing S] [Algebra R S] (x : R) : S := if h : IsLocalization.Away x S then (haveI := h; IsLocalization.Away.invSelf x) else 0
open Classical in
noncomputable abbrev awaySelfZPowOf {R S : Type} [CommRing R] [CommRing S] [Algebra R S] (x : R) (m : ℝ) : S := if h : IsLocalization.Away x S then (haveI := h; selfZPow x S ⌊m⌋) else 0
noncomputable abbrev gaussNormOf {R : Type} [Ring R] (p : Polynomial R) (v : R → ℝ) (c : ℝ) : ℝ :=
  letI : FunLike (R → ℝ) R ℝ := ⟨id, fun _ _ h => h⟩; Polynomial.gaussNorm v c p
abbrev IsSeparableContractionOf {F : Type} [CommRing F] (f : Polynomial F) (q : ℝ) (g : Polynomial F) : Prop := Polynomial.IsSeparableContraction ⌊q⌋₊ f g
open Classical in
noncomputable abbrev separableContractionDegreeOf {F : Type} [CommRing F] (f : Polynomial F) (q : ℝ) : ℝ := if h : Polynomial.HasSeparableContraction ⌊q⌋₊ f then (h.degree : ℝ) else 0
noncomputable abbrev divRadicalOf {E : Type} [EuclideanDomain E] [NormalizationMonoid E] (a : E) : E := EuclideanDomain.divRadical a
noncomputable abbrev ufmMoebiusOf {α : Type} [CommRing α] [UniqueFactorizationMonoid α] (a : α) : ℝ := ((UniqueFactorizationMonoid.moebius a : ℤ) : ℝ)
noncomputable abbrev ringConvolutionOf {M R : Type} [Monoid M] [Ring R] [TopologicalSpace R] (f g : M → R) (x : M) : R := DiscreteConvolution.ringConvolution f g x
noncomputable abbrev addRingConvolutionOf {M R : Type} [AddMonoid M] [Ring R] [TopologicalSpace R] (f g : M → R) (x : M) : R := DiscreteConvolution.addRingConvolution f g x
abbrev mulFiberRelOf {M : Type} [Monoid M] (x : M) : M → M → Prop := fun a b => (a, b) ∈ DiscreteConvolution.mulFiber x
abbrev addFiberRelOf {M : Type} [AddMonoid M] (x : M) : M → M → Prop := fun a b => (a, b) ∈ DiscreteConvolution.addFiber x
/-- A valued ring with its value group named first: `ValuedOver Γ R` is Mathlib's `Valued R Γ`. -/
abbrev ValuedOver (Γ R : Type) [LinearOrderedCommGroupWithZero Γ] [Ring R] : Type := Valued R Γ
noncomputable abbrev denseSeqOf (α : Type) [TopologicalSpace α] [TopologicalSpace.SeparableSpace α] [Nonempty α] (n : ℝ) : α := TopologicalSpace.denseSeq α ⌊n⌋₊
abbrev IsCWComplexOf {X : Type} [TopologicalSpace X] (C : Set X) : Prop := Nonempty (Topology.CWComplex C)
abbrev IsRelCWComplexOf {X : Type} [TopologicalSpace X] (C D : Set X) : Prop := Nonempty (Topology.RelCWComplex C D)
abbrev IsFiniteRelCWComplexOf {X : Type} [TopologicalSpace X] (C D : Set X) : Prop := ∃ _ : Topology.RelCWComplex C D, Topology.RelCWComplex.Finite C
abbrev IsFiniteTypeRelCWComplexOf {X : Type} [TopologicalSpace X] (C D : Set X) : Prop := ∃ _ : Topology.RelCWComplex C D, Topology.RelCWComplex.FiniteType C
abbrev IsFiniteDimensionalRelCWComplexOf {X : Type} [TopologicalSpace X] (C D : Set X) : Prop := ∃ _ : Topology.RelCWComplex C D, Topology.RelCWComplex.FiniteDimensional C
abbrev compactCoveringOf (X : Type) [TopologicalSpace X] [SigmaCompactSpace X] (n : ℝ) : Set X := compactCovering X ⌊n⌋₊
abbrev IsCoveringMapOnOf {E X : Type} [TopologicalSpace E] [TopologicalSpace X] (f : E → X) (s : Set X) : Prop := IsCoveringMapOn f s
abbrev IsLocalHomeomorphOnOf {E X : Type} [TopologicalSpace E] [TopologicalSpace X] (f : E → X) (s : Set E) : Prop := IsLocalHomeomorphOn f s
abbrev IsEvenlyCoveredOf {X E : Type} [TopologicalSpace X] [TopologicalSpace E] (f : E → X) (x : X) : Prop := IsEvenlyCovered f x (f ⁻¹' {x})
abbrev IsQuotientCoveringMapOf (E X G : Type) [TopologicalSpace E] [TopologicalSpace X] [Group G] [MulAction G E] (f : E → X) : Prop := IsQuotientCoveringMap f G
abbrev IsAddQuotientCoveringMapOf (E X G : Type) [TopologicalSpace E] [TopologicalSpace X] [AddGroup G] [AddAction G E] (f : E → X) : Prop := IsAddQuotientCoveringMap f G
abbrev LocallyCompactPairOf (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] : Prop := LocallyCompactPair X Y
abbrev IsHomeomorphicTrivialFiberBundleOf (Z B F : Type) [TopologicalSpace Z] [TopologicalSpace B] [TopologicalSpace F] (proj : Z → B) : Prop := IsHomeomorphicTrivialFiberBundle F proj
abbrev hspaceUnitOf (X : Type) [TopologicalSpace X] [HSpace X] : X := HSpace.e
open Classical in
noncomputable abbrev efixedPointOf {α : Type} [EMetricSpace α] (f : α → α) (x : α) : α :=
  if hc : CompleteSpace α then if hK : ∃ K, ContractingWith K f then if hx : edist x (f x) ≠ ⊤ then (haveI := hc; ContractingWith.efixedPoint f hK.choose_spec x hx) else x else x else x
open Classical in
noncomputable abbrev efixedPointOnOf {α : Type} [EMetricSpace α] (f : α → α) (s : Set α) (x : α) : α :=
  if hs : IsComplete s then if hsf : Set.MapsTo f s s then if hK : ∃ K, ContractingWith K (hsf.restrict f s s) then
    if hx : x ∈ s ∧ edist x (f x) ≠ ⊤ then ContractingWith.efixedPoint' f hs hsf hK.choose_spec x hx.1 hx.2 else x else x else x else x
noncomputable abbrev genericPointOf (α : Type) [TopologicalSpace α] [QuasiSober α] [IrreducibleSpace α] : α := genericPoint α
open Classical in
noncomputable abbrev irreducibleGenericPointOf {α : Type} [TopologicalSpace α] [QuasiSober α] [Nonempty α] (S : Set α) : α := if h : IsIrreducible S then h.genericPoint else Classical.arbitrary α
/-- A commutative ring with an irreducible element of which every nonzero element is a unit times a power, as a class (Mathlib `IsDiscreteValuationRing.HasUnitMulPowIrreducibleFactorization`). -/
class UnitMulPowIrreducibleFactorizationRing (R : Type) [CommRing R] : Prop where out : IsDiscreteValuationRing.HasUnitMulPowIrreducibleFactorization R
open Classical in
noncomputable abbrev lieAlgebraRankOf (L R : Type) [LieRing L] [CommRing R] [LieAlgebra R L] : ℝ := if h : Module.Finite R L ∧ Module.Free R L then (haveI := h.1; haveI := h.2; ((LieAlgebra.rank R L : ℕ) : ℝ)) else 0
abbrev LieIsRegularOf (L R : Type) [LieRing L] [CommRing R] [LieAlgebra R L] (x : L) : Prop := ∃ (_ : Module.Finite R L) (_ : Module.Free R L), LieAlgebra.IsRegular R x
noncomputable abbrev rclikeSqrtOf {K : Type} [RCLike K] (a : K) : K := RCLike.sqrt a
abbrev VisibleOf {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (s : Set E) (x y : E) : Prop := IsVisible ℝ s x y
abbrev FieldFGOf (K : Type) [Field K] : Prop := Field.FG K
abbrev RingActionOf (G R : Type) [Monoid G] [Ring R] : Type := MulSemiringAction G R
noncomputable abbrev prodXSubSMulOf {R G : Type} [Group G] [Finite G] [CommRing R] [MulSemiringAction G R] (x : R) : Polynomial R := letI := Fintype.ofFinite G; prodXSubSMul G R x
noncomputable abbrev pointCountOf {L P : Type} [Membership P L] (l : L) : ℝ := Configuration.pointCount P l
noncomputable abbrev lineCountOf {L P : Type} [Membership P L] (p : P) (_ : Set L) : ℝ := Configuration.lineCount L p
open Classical in
noncomputable abbrev meetPointOf {L P : Type} [Nonempty P] [Membership P L] [Configuration.HasPoints P L] (l₁ l₂ : L) : P := if h : l₁ ≠ l₂ then Configuration.HasPoints.mkPoint h else Classical.arbitrary P
open Classical in
noncomputable abbrev joinLineOf {L P : Type} [Nonempty L] [Membership P L] [Configuration.HasLines P L] (p₁ p₂ : P) : L := if h : p₁ ≠ p₂ then Configuration.HasLines.mkLine h else Classical.arbitrary L
abbrev IsLprojectionOf {M X : Type} [Ring M] [NormedAddCommGroup X] [Module M X] (p : M) (_ : Set X) : Prop := IsLprojection X p
abbrev IsMprojectionOf {M X : Type} [Ring M] [NormedAddCommGroup X] [Module M X] (p : M) (_ : Set X) : Prop := IsMprojection X p
abbrev IsSMulRegularOf {R M : Type} [Ring R] [AddCommGroup M] [Module R M] (c : R) (_ : Set M) : Prop := IsSMulRegular M c
abbrev IsTorsionByOf {R M : Type} [Ring R] [AddCommGroup M] [Module R M] (a : R) (_ : Set M) : Prop := Module.IsTorsionBy R M a
abbrev IsTorsionBySetOf {R M : Type} [Ring R] [AddCommGroup M] [Module R M] (s : Set R) (_ : Set M) : Prop := Module.IsTorsionBySet R M s
abbrev IsVAddRegularOf {R M : Type} [AddMonoid R] [AddAction R M] (c : R) (_ : Set M) : Prop := IsVAddRegular M c
abbrev IsSplittingFieldOf {K L : Type} [Field K] [Field L] [Algebra K L] (f : Polynomial K) (_ : Set L) : Prop := Polynomial.IsSplittingField K L f
open Classical in
noncomputable abbrev invOfOf {α : Type} [Monoid α] (a : α) : α := if h : Nonempty (Invertible a) then @Invertible.invOf α _ _ a h.some else 1
abbrev HasMemOrNegMemOf {G : Type} [AddGroup G] (s : Set G) : Prop := ∃ H : AddSubmonoid G, (H : Set G) = s ∧ HasMemOrNegMem H
abbrev HasMemOrInvMemOf {G : Type} [Group G] (s : Set G) : Prop := ∃ H : Submonoid G, (H : Set G) = s ∧ HasMemOrInvMem H
abbrev IsLocalHomOf {R S : Type} [Monoid R] [Monoid S] (f : R → S) : Prop := ∃ g : R →* S, (g : R → S) = f ∧ IsLocalHom g
abbrev CauSeqIsCompleteOf {β α : Type} [Ring β] [Field α] [LinearOrder α] (abv : β → α) : Prop := ∃ _ : IsStrictOrderedRing α, ∃ h : IsAbsoluteValue abv, @CauSeq.IsComplete α _ _ _ β _ abv h
open Classical in
noncomputable abbrev rootOfSplitsOf {R : Type} [CommRing R] (f : Polynomial R) : R := if h : f.Splits ∧ f.degree ≠ 0 then Polynomial.rootOfSplits h.1 h.2 else 0
noncomputable abbrev linePolynomialOf {R : Type} [CommRing R] (x y l : R) : Polynomial R := WeierstrassCurve.Affine.linePolynomial x y l
noncomputable abbrev balanceOf {ι K : Type} [Finite ι] [Field K] [CharZero K] (f : ι → K) (i : ι) : K := letI := Fintype.ofFinite ι; Fintype.balance f i
noncomputable abbrev partialProdOf {M : Type} [Monoid M] (n : ℝ) (f : ℝ → M) : M := Fin.partialProd (fun i : Fin ⌊n⌋₊ => f i) (Fin.last _)
noncomputable abbrev partialSumOf {M : Type} [AddMonoid M] (n : ℝ) (f : ℝ → M) : M := Fin.partialSum (fun i : Fin ⌊n⌋₊ => f i) (Fin.last _)
abbrev UniqueDiffOnOf {E 𝕜 : Type} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] (s : Set E) : Prop := UniqueDiffOn 𝕜 s
abbrev UniqueDiffWithinAtOf {E 𝕜 : Type} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] (s : Set E) (x : E) : Prop := UniqueDiffWithinAt 𝕜 s x
noncomputable abbrev taylorCoeffWithinOf {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ → E) (k : ℝ) (s : Set ℝ) (x : ℝ) : E := taylorCoeffWithin f ⌊k⌋₊ s x
abbrev IsIntegralCurveOf {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (γ : ℝ → E) (v : E → E) : Prop := IsIntegralCurve γ (fun _ => v)
abbrev IsIntegralCurveOnOf {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (γ : ℝ → E) (v : E → E) (s : Set ℝ) : Prop := IsIntegralCurveOn γ (fun _ => v) s
abbrev IsIntegralCurveAtOf {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (γ : ℝ → E) (v : E → E) (t : ℝ) : Prop := IsIntegralCurveAt γ (fun _ => v) t
noncomputable abbrev fourierCoeffOnOf {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (f : ℝ → E) (n a b : ℝ) : E := if h : a < b then fourierCoeffOn h f ⌊n⌋ else 0
abbrev UniformConvexOnOf {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → ℝ) (s : Set E) (φ : ℝ → ℝ) : Prop := UniformConvexOn s φ f
abbrev UniformConcaveOnOf {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → ℝ) (s : Set E) (φ : ℝ → ℝ) : Prop := UniformConcaveOn s φ f
abbrev IsApproximateAddSubgroupOf {α : Type} [AddGroup α] (K : ℝ) (A : Set α) : Prop := IsApproximateAddSubgroup K A
open Classical in
noncomputable abbrev addSpanOf {α : Type} [AddCommGroup α] [Finite α] (s : Set α) : Set α := letI := Fintype.ofFinite α; ((finsetOf s).addSpan : Set α)
open Classical in
noncomputable abbrev mulSpanOf {α : Type} [CommGroup α] [Finite α] (s : Set α) : Set α := letI := Fintype.ofFinite α; ((finsetOf s).mulSpan : Set α)
abbrev IsAddFreimanHomOf {α β : Type} [AddCommMonoid α] [AddCommMonoid β] (f : α → β) (n : ℝ) (A : Set α) (B : Set β) : Prop := IsAddFreimanHom ⌊n⌋₊ A B f
abbrev IsAddFreimanIsoOf {α β : Type} [AddCommMonoid α] [AddCommMonoid β] (f : α → β) (n : ℝ) (A : Set α) (B : Set β) : Prop := IsAddFreimanIso ⌊n⌋₊ A B f
abbrev IsMulFreimanHomOf {α β : Type} [CommMonoid α] [CommMonoid β] (f : α → β) (n : ℝ) (A : Set α) (B : Set β) : Prop := IsMulFreimanHom ⌊n⌋₊ A B f
abbrev IsMulFreimanIsoOf {α β : Type} [CommMonoid α] [CommMonoid β] (f : α → β) (n : ℝ) (A : Set α) (B : Set β) : Prop := IsMulFreimanIso ⌊n⌋₊ A B f
abbrev ExchangePropertyOf {α : Type} (C : Set (Set α)) : Prop := Matroid.ExchangeProperty (· ∈ C)
abbrev ExistsMaximalSubsetPropertyOf {α : Type} (C : Set (Set α)) (X : Set α) : Prop := Matroid.ExistsMaximalSubsetProperty (· ∈ C) X
abbrev SizedOf {α : Type} (C : Set (Set α)) (n : ℝ) : Prop := (∀ s ∈ C, s.Finite) ∧ Set.Sized ⌊n⌋₊ {t : Finset α | (t : Set α) ∈ C}
open Classical in
abbrev IsIntersectingOfOf {α : Type} (C : Set (Set α)) (L : Set ℝ) : Prop := (∀ s ∈ C, s.Finite) ∧ Set.IsIntersectingOf {n : ℕ | (n : ℝ) ∈ L} {t : Finset α | (t : Set α) ∈ C}
abbrev setPowersetCardOf {α : Type} (n : ℝ) (_ : Set α) : Set (Set α) := {s | ∃ t ∈ Set.powersetCard α ⌊n⌋₊, (t : Set α) = s}
open Classical in
noncomputable abbrev adjToGraphOf {α β : Type} [Ring α] [Nontrivial α] (A : SqMatrix β α) : SimpleGraph β := if h : Matrix.IsAdjMatrix A then h.toGraph else ⊥
abbrev mapGraphOf {V W : Type} (G : SimpleGraph V) (f : V → W) : SimpleGraph W := G.map f
abbrev ManyOneReducibleOf {α β : Type} [Primcodable α] [Primcodable β] (p : Set α) (q : Set β) : Prop := ManyOneReducible (· ∈ p) (· ∈ q)
abbrev ManyOneEquivOf {α β : Type} [Primcodable α] [Primcodable β] (p : Set α) (q : Set β) : Prop := ManyOneEquiv (· ∈ p) (· ∈ q)
abbrev OneOneReducibleOf {α β : Type} [Primcodable α] [Primcodable β] (p : Set α) (q : Set β) : Prop := OneOneReducible (· ∈ p) (· ∈ q)
abbrev OneOneEquivOf {α β : Type} [Primcodable α] [Primcodable β] (p : Set α) (q : Set β) : Prop := OneOneEquiv (· ∈ p) (· ∈ q)
abbrev REPredSetOf {α : Type} [Primcodable α] (s : Set α) : Prop := REPred (· ∈ s)
abbrev PrimrecBoundedOf {α β : Type} [Primcodable α] [Primcodable β] (f : α → β) : Prop := Primrec.PrimrecBounded f
abbrev vecMulOf {α β : Type} [Ring α] [Fintype β] (v : β → α) (A : SqMatrix β α) (j : β) : α := Matrix.vecMul v A j
abbrev setProdRelOf {α β : Type} (s : Set α) (t : Set β) : α → β → Prop := fun a b => (a, b) ∈ s ×ˢ t
abbrev smulAntidiagonalRelOf {P G : Type} [Group G] [MulAction G P] (s : Set G) (t : Set P) (a : P) : G → P → Prop := fun g p => (g, p) ∈ Set.smulAntidiagonal s t a
abbrev vaddAntidiagonalRelOf {P G : Type} [AddMonoid G] [AddAction G P] (s : Set G) (t : Set P) (a : P) : G → P → Prop := fun g p => (g, p) ∈ Set.vaddAntidiagonal s t a
noncomputable abbrev birkhoffAverageOf {α M : Type} [AddCommGroup M] [Module ℝ M] (f : α → α) (g : α → M) (n : ℝ) (x : α) : M := birkhoffAverage ℝ f g ⌊n⌋₊ x
abbrev LieModuleOf (M L R : Type) [CommRing R] [LieRing L] [LieAlgebra R L] [AddCommGroup M] [Module R M] [LieRingModule L M] : Prop := LieModule R L M
abbrev LieModuleIsTriangularizableOf (M L R : Type) [CommRing R] [LieRing L] [LieAlgebra R L] [AddCommGroup M] [Module R M] [LieRingModule L M] : Prop := ∃ _ : LieModule R L M, LieModule.IsTriangularizable R L M
abbrev LieModuleLinearWeightsOf (M L R : Type) [CommRing R] [LieRing L] [LieAlgebra R L] [AddCommGroup M] [Module R M] [LieRingModule L M] : Prop := ∃ (_ : LieModule R L M) (_ : LieRing.IsNilpotent L), LieModule.LinearWeights R L M
abbrev LieModuleIsFaithfulOf (M L R : Type) [CommRing R] [LieRing L] [LieAlgebra R L] [AddCommGroup M] [Module R M] [LieRingModule L M] : Prop := ∃ _ : LieModule R L M, LieModule.IsFaithful R L M
abbrev LieModuleIsIrreducibleOf (M L R : Type) [CommRing R] [LieRing L] [AddCommGroup M] [Module R M] [LieRingModule L M] : Prop := LieModule.IsIrreducible R L M
noncomputable abbrev lieModuleRankOf (M L R : Type) [CommRing R] [LieRing L] [LieAlgebra R L] [AddCommGroup M] [Module R M] [LieRingModule L M] : ℝ := open Classical in if h : LieModule R L M ∧ Module.Finite R L ∧ Module.Free R L ∧ Module.Finite R M ∧ Module.Free R M then (haveI := h.1; haveI := h.2.1; haveI := h.2.2.1; haveI := h.2.2.2.1; haveI := h.2.2.2.2; ((LieModule.rank R L M : ℕ) : ℝ)) else 0
abbrev LieModuleIsRegularOf (M L R : Type) [CommRing R] [LieRing L] [LieAlgebra R L] [AddCommGroup M] [Module R M] [LieRingModule L M] (x : L) : Prop := ∃ (_ : LieModule R L M) (_ : Module.Finite R L) (_ : Module.Free R L) (_ : Module.Finite R M) (_ : Module.Free R M), LieModule.IsRegular R M x
abbrev HasPrimitiveVectorWithOf {M L R : Type} [CommRing R] [LieRing L] [AddCommGroup M] [Module R M] [LieRingModule L M] (h e f : L) (m : M) (μ : R) : Prop := ∃ t : IsSl2Triple h e f, t.HasPrimitiveVectorWith m μ
abbrev IsLieTowerOf (M L K : Type) [LieRing K] [LieRing L] [LieRingModule K L] [AddCommGroup M] [LieRingModule K M] [LieRingModule L M] : Prop := IsLieTower K L M
abbrev IsGaloisGroupOf (B G A : Type) [CommRing A] [Group G] [Ring B] [Algebra A B] [RingActionOf G B] : Prop := IsGaloisGroup G A B
abbrev AlgebraIsInvariantOf (B G A : Type) [CommRing A] [Group G] [Ring B] [Algebra A B] [RingActionOf G B] : Prop := Algebra.IsInvariant A B G
/-- The continuous functional calculus of the self-adjoint elements: Mathlib's class `ContinuousFunctionalCalculus R A p`
at the predicate `p = IsSelfAdjoint` (the class of the calculus over `ℝ`; its predicate is an `outParam`). -/
abbrev SelfAdjointCFC (R A : Type) [CommSemiring R] [StarRing R] [MetricSpace R] [IsTopologicalSemiring R] [ContinuousStar R] [Ring A] [StarRing A] [TopologicalSpace A] [Algebra R A] : Prop := ContinuousFunctionalCalculus R A IsSelfAdjoint
abbrev SelfAdjointIsometricCFC (R A : Type) [CommSemiring R] [StarRing R] [MetricSpace R] [IsTopologicalSemiring R] [ContinuousStar R] [Ring A] [StarRing A] [MetricSpace A] [Algebra R A] : Prop := IsometricContinuousFunctionalCalculus R A IsSelfAdjoint
abbrev SelfAdjointClosedEmbeddingCFC (R A : Type) [CommSemiring R] [StarRing R] [MetricSpace R] [IsTopologicalSemiring R] [ContinuousStar R] [Ring A] [StarRing A] [TopologicalSpace A] [Algebra R A] : Prop := ClosedEmbeddingContinuousFunctionalCalculus R A IsSelfAdjoint
abbrev SelfAdjointNonUnitalCFC (R A : Type) [CommSemiring R] [Nontrivial R] [StarRing R] [MetricSpace R] [IsTopologicalSemiring R] [ContinuousStar R] [NonUnitalRing A] [StarRing A] [TopologicalSpace A] [Module R A] [IsScalarTower R A A] [SMulCommClass R A A] : Prop := NonUnitalContinuousFunctionalCalculus R A IsSelfAdjoint
abbrev SelfAdjointNonUnitalIsometricCFC (R A : Type) [CommSemiring R] [Nontrivial R] [StarRing R] [MetricSpace R] [IsTopologicalSemiring R] [ContinuousStar R] [NonUnitalRing A] [StarRing A] [MetricSpace A] [Module R A] [IsScalarTower R A A] [SMulCommClass R A A] : Prop := NonUnitalIsometricContinuousFunctionalCalculus R A IsSelfAdjoint
abbrev SelfAdjointNonUnitalClosedEmbeddingCFC (R A : Type) [CommSemiring R] [Nontrivial R] [StarRing R] [MetricSpace R] [IsTopologicalSemiring R] [ContinuousStar R] [NonUnitalRing A] [StarRing A] [TopologicalSpace A] [Module R A] [IsScalarTower R A A] [SMulCommClass R A A] : Prop := NonUnitalClosedEmbeddingContinuousFunctionalCalculus R A IsSelfAdjoint
noncomputable abbrev cfcRealOf {A : Type} [Ring A] [StarRing A] [TopologicalSpace A] [Algebra ℝ A] [SelfAdjointCFC ℝ A] (f : ℝ → ℝ) (a : A) : A := cfc f a
noncomputable abbrev cfcnRealOf {A : Type} [NonUnitalCStarAlgebra A] [SelfAdjointNonUnitalCFC ℝ A] (f : ℝ → ℝ) (a : A) : A := cfcₙ f a
/-- An action of the opposite of a monoid (a right action), as a class over the monoid itself. -/
abbrev OpMulAction (M α : Type) [Monoid M] : Type := MulAction Mᵐᵒᵖ α
/-- An action of the opposite of an additive monoid, as a class over the additive monoid itself. -/
abbrev OpAddAction (M α : Type) [AddMonoid M] : Type := AddAction Mᵃᵒᵖ α
abbrev MultiplyPreprimitiveOf (α G : Type) [Group G] [MulAction G α] (n : ℝ) : Prop := MulAction.IsMultiplyPreprimitive G α ⌊n⌋₊
abbrev AddMultiplyPreprimitiveOf (α G : Type) [AddGroup G] [AddAction G α] (n : ℝ) : Prop := AddAction.IsMultiplyPreprimitive G α ⌊n⌋₊
abbrev IsBoundedBilinearFamOf (E F G : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] (f : E → F → G) : Prop := IsBoundedBilinearMap ℝ (fun p : E × F => f p.1 p.2)
abbrev IsInvariantFamOf {τ α : Type} (ϕ : τ → α → α) (s : Set α) : Prop := IsInvariant ϕ s
abbrev IsForwardInvariantFamOf {τ α : Type} [Preorder τ] [Zero τ] (ϕ : τ → α → α) (s : Set α) : Prop := IsForwardInvariant ϕ s
noncomputable abbrev ofScalarsSumOf {E K : Type} [NormedField K] [NormedRing E] [NormedAlgebra K E] (c : ℝ → K) (x : E) : E := FormalMultilinearSeries.ofScalarsSum (fun n : ℕ => c n) x
abbrev SpectrumRestrictsRealOf {A : Type} [NormedRing A] [NormedAlgebra ℂ A] (a : A) : Prop := SpectrumRestricts a Complex.re
abbrev QuasispectrumRestrictsRealOf {A : Type} [NormedRing A] [NormedAlgebra ℂ A] (a : A) : Prop := QuasispectrumRestricts a Complex.re
abbrev IsCHSHTupleOf {R : Type} [Monoid R] [StarMul R] (a b c d : R) : Prop := IsCHSHTuple a b c d
abbrev IsCornerRelOf {G : Type} [AddCommMonoid G] (r : G → G → Prop) (x₁ y₁ x₂ y₂ : G) : Prop := IsCorner {p : G × G | r p.1 p.2} x₁ y₁ x₂ y₂
open Classical in
noncomputable abbrev IsSRGWithOf {V : Type} [Finite V] (G : SimpleGraph V) (n k l m : ℝ) : Prop := letI := Fintype.ofFinite V; G.IsSRGWith ⌊n⌋₊ ⌊k⌋₊ ⌊l⌋₊ ⌊m⌋₊
abbrev NonemptyDiffeomorphSphereOf (M : Type) [TopologicalSpace M] (n : ℝ) : Prop := ContinuousMap.HomotopyEquiv.NonemptyDiffeomorphSphere M ⌊n⌋₊
open Classical in
noncomputable abbrev DeleteFarOf {V : Type} [Finite V] (G : SimpleGraph V) (p : Set (SimpleGraph V)) (r : ℝ) : Prop := letI := Fintype.ofFinite V; G.DeleteFar (· ∈ p) r
noncomputable abbrev gramEntryOf {n E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (v : n → E) (i j : n) : ℝ := Matrix.gram ℝ v i j
/-- A complex vector space, as a class of the type alone (a need of a class over another type, whose `needs` are read over that type). -/
abbrev ComplexModule (E : Type) [AddCommGroup E] : Type := Module ℂ E
/-- Powers by the positive natural numbers, as a class of the type. -/
abbrev PNatPow (M : Type) : Type := Pow M ℕ+
abbrev xorPermOf {α : Type} [Zero α] [XorOp α] [LawfulXor α] (a : α) : α → α := ⇑(Equiv.xor a)
abbrev HasConicalLimitsOfShapeOf (C J V : Type) [SmallCategory C] [SmallCategory J] [SmallCategory V] [CategoryTheory.MonoidalCategory V] [CategoryTheory.EnrichedOrdinaryCategory V C] : Prop := CategoryTheory.Enriched.HasConicalLimitsOfShape J V C
/-- The action of a Lie ring on a commutative ring over which it is a module (the anchor of a Lie-Rinehart pair), as a class of the Lie ring over the ring. -/
abbrev AnchorAction (A L : Type) [CommRing A] [LieRing L] : Type := LieRingModule L A
/-- (The property `LieRinehartRing A L` is a part of the statement: a relation of types is read from the structures of the types, `Elab.typeRel`.) -/
abbrev LieRinehartAlgebraOf (L A R : Type) [CommRing R] [CommRing A] [Algebra R A] [LieRing L] [LieAlgebra R L] [Module A L] [AnchorAction A L] : Prop := ∃ _ : LieRinehartRing A L, LieRinehartAlgebra R A L
/-- A real Hilbert space of real functions on `X` with continuous point evaluations: Mathlib's `RKHS 𝕜 H X V` at the real numbers as scalars and as values. -/
abbrev RealRKHS (X H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] : Type := RKHS ℝ H X ℝ
noncomputable abbrev extendOf {α β γ : Type} (f : α → β) (g : α → γ) (e : β → γ) (y : β) : γ := Function.extend f g e y
abbrev MapFactorsThroughOf {α β γ : Type} (g : α → γ) (f : α → β) : Prop := Function.FactorsThrough g f
abbrev relCompOf {α β γ : Type} (r : α → β → Prop) (s : β → γ → Prop) : α → γ → Prop := Relation.Comp r s
noncomputable abbrev transfiniteIterateOf {J I : Type} [LinearOrder J] [WellFoundedLT J] [CompleteLattice I] (φ : I → I) (j : J) (i : I) : I := letI := SuccOrder.ofLinearWellFoundedLT J; transfiniteIterate φ j i
abbrev IsWeakAntichainOf {ι α : Type} [Preorder α] (s : Set (ι → α)) : Prop := IsWeakAntichain s
noncomputable abbrev ghDistOf {X Y : Type} [MetricSpace X] [Nonempty X] [CompactSpace X] [MetricSpace Y] [Nonempty Y] [CompactSpace Y] (_ : Set X) (_ : Set Y) : ℝ := GromovHausdorff.ghDist X Y
noncomputable abbrev upperCrossingTimeOf {ι Ω : Type} [ConditionallyCompleteLinearOrderBot ι] (a b : ℝ) (f : ι → Ω → ℝ) (N : ι) (n : ℝ) (ω : Ω) : ι := MeasureTheory.upperCrossingTime a b f N ⌊n⌋₊ ω
noncomputable abbrev lowerCrossingTimeOf {ι Ω : Type} [ConditionallyCompleteLinearOrderBot ι] (a b : ℝ) (f : ι → Ω → ℝ) (N : ι) (n : ℝ) (ω : Ω) : ι := MeasureTheory.lowerCrossingTime a b f N ⌊n⌋₊ ω
noncomputable abbrev upcrossingsBeforeOf {ι Ω : Type} [ConditionallyCompleteLinearOrderBot ι] (a b : ℝ) (f : ι → Ω → ℝ) (N : ι) (ω : Ω) : ℝ := ((MeasureTheory.upcrossingsBefore a b f N ω : ℕ) : ℝ)
noncomputable abbrev stoppedAboveOf {ι Ω β : Type} [ConditionallyCompleteLinearOrderBot ι] [Preorder β] (f : ι → Ω → β) (r : β) (i : ι) (ω : Ω) : β := MeasureTheory.stoppedAbove f r i ω
abbrev DiophOf {α : Type} (S : Set (α → ℝ)) : Prop := Dioph {v : α → ℕ | (fun i => ((v i : ℕ) : ℝ)) ∈ S}
abbrev IsCyclotomicLevelOf {B A : Type} [CommRing B] [CommRing A] [Algebra A B] (n : ℝ) : Prop := IsCyclotomicExtension {⌊n⌋₊} A B
abbrev IsStandardSmoothOfRelDimOf {S R : Type} [CommRing S] [CommRing R] [Algebra R S] (n : ℝ) : Prop := Algebra.IsStandardSmoothOfRelativeDimension ⌊n⌋₊ R S
abbrev AddIsMultiplyPretransitiveOf {α G : Type} [AddGroup G] [AddAction G α] (n : ℝ) : Prop := AddAction.IsMultiplyPretransitive G α ⌊n⌋₊
noncomputable abbrev charmatrixOf {R ι : Type} [CommRing R] [Fintype ι] [DecidableEq ι] (A : SqMatrix ι R) : SqMatrix ι (Polynomial R) := Matrix.charmatrix A
abbrev IsLeadingEntryOf {R ι : Type} [Zero R] [LT ι] (A : SqMatrix ι R) (i c : ι) : Prop := Matrix.IsLeadingEntry A i c
abbrev IsLocIntegerOf {S R : Type} [CommRing S] [CommRing R] [Algebra R S] (a : S) : Prop := IsLocalization.IsInteger R a
noncomputable abbrev minpolyDivOf {S R : Type} [CommRing S] [CommRing R] [Algebra R S] (x : S) : Polynomial S := minpolyDiv R x
noncomputable abbrev spectralNormOf {L K : Type} [Field L] [NormedField K] [Algebra K L] (y : L) : ℝ := spectralNorm K L y
noncomputable abbrev spectralValueOf {R : Type} [SeminormedRing R] (p : Polynomial R) : ℝ := spectralValue p
abbrev IsCauSeqOf {β α : Type} [Ring β] [Field α] [LinearOrder α] (abv : β → α) (f : ℝ → β) : Prop := ∃ _ : IsStrictOrderedRing α, IsCauSeq abv (fun n : ℕ => f n)
noncomputable abbrev inducedMapOf {α β : Type} [Field α] [LinearOrder α] [Field β] [ConditionallyCompleteLinearOrder β] (x : α) : β := ConditionallyCompleteLinearOrderedField.inducedMap α β x
open Classical in
noncomputable abbrev actionCharpolyOf {B G : Type} [CommRing B] [Group G] [Finite G] [RingActionOf G B] (x : B) : Polynomial B := letI := Fintype.ofFinite G; MulSemiringAction.charpoly G x
noncomputable abbrev embeddingRealOf {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] (x : Ω) : ℝ := MeasureTheory.embeddingReal Ω x
noncomputable abbrev hypergeometricCoeffOf {K : Type} [Field K] (a b c : K) (n : ℝ) : K := ordinaryHypergeometricCoefficient a b c ⌊n⌋₊
/-- A commutative group with an order for which multiplication is monotone: Mathlib's `IsOrderedMonoid`, said of a commutative group (the vocabulary's class of that name is said of a commutative monoid). -/
abbrev IsOrderedCommGroupOf (G : Type) [CommGroup G] [PartialOrder G] : Prop := IsOrderedMonoid G
noncomputable abbrev genLTOneOf {G : Type} [CommGroup G] [LinearOrder G] [IsOrderedCommGroupOf G] [Nontrivial G] [IsCyclic G] (_ : Set G) : G := LinearOrderedCommGroup.genLTOne G
noncomputable abbrev negGenOf {G : Type} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G] [Nontrivial G] [IsAddCyclic G] (_ : Set G) : G := LinearOrderedAddCommGroup.negGen G
abbrev IsMoritaEquivalentOf (A B R : Type) [CommRing R] [Ring A] [Ring B] [Algebra R A] [Algebra R B] : Prop := IsMoritaEquivalent R A B
abbrev AlgebraIsEffectiveOf (S R : Type) [Ring S] [CommRing R] [Algebra R S] : Prop := Algebra.IsEffective R S
noncomputable abbrev klFunOf (x : ℝ) : ℝ := InformationTheory.klFun x
noncomputable abbrev betaRealOf (a c : ℝ) : ℝ := ProbabilityTheory.beta a c
noncomputable abbrev betaPDFRealOf (a c x : ℝ) : ℝ := ProbabilityTheory.betaPDFReal a c x
noncomputable abbrev paretoPDFRealOf (t r x : ℝ) : ℝ := ProbabilityTheory.paretoPDFReal t r x
noncomputable abbrev trapezoidalIntegralOf (f : ℝ → ℝ) (n a c : ℝ) : ℝ := trapezoidal_integral f ⌊n⌋₊ a c
noncomputable abbrev trapezoidalErrorOf (f : ℝ → ℝ) (n a c : ℝ) : ℝ := trapezoidal_error f ⌊n⌋₊ a c
noncomputable abbrev ruzsaSzemerediNumberNatOf (n : ℝ) : ℝ := ((ruzsaSzemerediNumberNat ⌊n⌋₊ : ℕ) : ℝ)
noncomputable abbrev fastGrowingEps0Of (n : ℝ) : ℝ := ((ONote.fastGrowingε₀ ⌊n⌋₊ : ℕ) : ℝ)
noncomputable abbrev intMultichooseOf (n k : ℝ) : ℝ := ((Int.multichoose ⌊n⌋ ⌊k⌋₊ : ℤ) : ℝ)
noncomputable abbrev setGcdOf (s : Set ℝ) : ℝ := ((Nat.setGcd {n : ℕ | (n : ℝ) ∈ s} : ℕ) : ℝ)
abbrev FrobeniusNumberOf (n : ℝ) (s : Set ℝ) : Prop := FrobeniusNumber ⌊n⌋₊ {k : ℕ | (k : ℝ) ∈ s}
abbrev PythagoreanTripleOf (x y z : ℝ) : Prop := PythagoreanTriple ⌊x⌋ ⌊y⌋ ⌊z⌋
abbrev Fermat42Of (a c z : ℝ) : Prop := Fermat42 ⌊a⌋ ⌊c⌋ ⌊z⌋
abbrev Fermat42MinimalOf (a c z : ℝ) : Prop := Fermat42.Minimal ⌊a⌋ ⌊c⌋ ⌊z⌋
abbrev divisorsAntidiagonalOf (x y n : ℝ) : Prop := ∃ a c : ℕ, (a : ℝ) = x ∧ (c : ℝ) = y ∧ (a, c) ∈ Nat.divisorsAntidiagonal ⌊n⌋₊
abbrev intDivisorsAntidiagOf (x y n : ℝ) : Prop := ∃ a c : ℤ, (a : ℝ) = x ∧ (c : ℝ) = y ∧ (a, c) ∈ Int.divisorsAntidiag ⌊n⌋
open Classical in
noncomputable abbrev factoredNumbersOf (m : ℝ) (s : Set ℝ) : Prop := ∃ k : ℕ, (k : ℝ) = m ∧ k ∈ Nat.factoredNumbers (finsetOf {p : ℕ | (p : ℝ) ∈ s})
abbrev IsStrongDvdSequenceOf (f : ℝ → ℝ) : Prop := ∃ g : ℕ → ℕ, (∀ n : ℕ, (g n : ℝ) = f n) ∧ Nat.IsStrongDvdSequence g
abbrev FermatLastTheoremForOf (n : ℝ) : Prop := FermatLastTheoremFor ⌊n⌋₊
abbrev LucasLehmerTestOf (p : ℝ) : Prop := LucasLehmer.LucasLehmerTest ⌊p⌋₊
noncomputable abbrev LSeriesOf (f : ℝ → ℂ) (s : ℂ) : ℂ := LSeries (fun n : ℕ => f n) s
noncomputable abbrev LSeriesTermOf (f : ℝ → ℂ) (s : ℂ) (n : ℝ) : ℂ := LSeries.term (fun n : ℕ => f n) s ⌊n⌋₊
noncomputable abbrev LSeriesDeltaOf (n : ℝ) : ℂ := LSeries.delta ⌊n⌋₊
noncomputable abbrev LSeriesLogMulOf (f : ℝ → ℂ) (n : ℝ) : ℂ := LSeries.logMul (fun n : ℕ => f n) ⌊n⌋₊
abbrev LSeriesSummableOf (f : ℝ → ℂ) (s : ℂ) : Prop := LSeriesSummable (fun n : ℕ => f n) s
abbrev LSeriesHasSumOf (f : ℝ → ℂ) (s a : ℂ) : Prop := LSeriesHasSum (fun n : ℕ => f n) s a
noncomputable abbrev dedekindEtaOf (z : ℂ) : ℂ := ModularForm.eta z
noncomputable abbrev regularizedGaussHGFunOf (a c d z : ℂ) : ℂ := Complex.regularizedGaussHGFun a c d z
noncomputable abbrev circleAverageOf {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℂ → E) (c : ℂ) (R : ℝ) : E := Real.circleAverage f c R
abbrev CircleIntegrableOf {E : Type} [NormedAddCommGroup E] (f : ℂ → E) (c : ℂ) (R : ℝ) : Prop := CircleIntegrable f c R
noncomputable abbrev circleIntegralOf {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (f : ℂ → E) (c : ℂ) (R : ℝ) : E := circleIntegral f c R
open Classical in
noncomputable abbrev fractionNumOf {K A : Type} [Field K] [CommRing A] [UniqueFactorizationMonoid A] [Algebra A K] [IsFractionRing A K] (x : K) : A := if h : IsDomain A then (haveI := h; IsFractionRing.num A x) else 0
noncomputable abbrev rclikeOfRealOf {K : Type} [RCLike K] (r : ℝ) (_ : Set K) : K := RCLike.ofReal r
/-- A ring with a scalar multiplication by the rational numbers (the rational numbers are no type of an article): Mathlib's `Module ℚ A`. -/
abbrev RatModuleOf (A : Type) [Ring A] : Type := Module ℚ A
noncomputable abbrev nilpotentExpOf {A : Type} [Ring A] [RatModuleOf A] (a : A) : A := IsNilpotent.exp a
noncomputable abbrev euclideanDistOf {E : Type} [AddCommGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E] [T2Space E] [Module ℝ E] [ContinuousSMul ℝ E] [FiniteDimensional ℝ E] (x y : E) : ℝ := Euclidean.dist x y
abbrev euclideanBallOf {E : Type} [AddCommGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E] [T2Space E] [Module ℝ E] [ContinuousSMul ℝ E] [FiniteDimensional ℝ E] (x : E) (r : ℝ) : Set E := Euclidean.ball x r
abbrev euclideanClosedBallOf {E : Type} [AddCommGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E] [T2Space E] [Module ℝ E] [ContinuousSMul ℝ E] [FiniteDimensional ℝ E] (x : E) (r : ℝ) : Set E := Euclidean.closedBall x r
noncomputable abbrev cartanEEntryOf (n i j : ℝ) : ℝ := if h : ⌊i⌋₊ < ⌊n⌋₊ ∧ ⌊j⌋₊ < ⌊n⌋₊ then ((CartanMatrix.E ⌊n⌋₊ ⟨⌊i⌋₊, h.1⟩ ⟨⌊j⌋₊, h.2⟩ : ℤ) : ℝ) else 0
noncomputable abbrev cartanAEntryOf (n i j : ℝ) : ℝ := if h : ⌊i⌋₊ < ⌊n⌋₊ ∧ ⌊j⌋₊ < ⌊n⌋₊ then ((CartanMatrix.A ⌊n⌋₊ ⟨⌊i⌋₊, h.1⟩ ⟨⌊j⌋₊, h.2⟩ : ℤ) : ℝ) else 0
noncomputable abbrev cartanBEntryOf (n i j : ℝ) : ℝ := if h : ⌊i⌋₊ < ⌊n⌋₊ ∧ ⌊j⌋₊ < ⌊n⌋₊ then ((CartanMatrix.B ⌊n⌋₊ ⟨⌊i⌋₊, h.1⟩ ⟨⌊j⌋₊, h.2⟩ : ℤ) : ℝ) else 0
noncomputable abbrev cartanCEntryOf (n i j : ℝ) : ℝ := if h : ⌊i⌋₊ < ⌊n⌋₊ ∧ ⌊j⌋₊ < ⌊n⌋₊ then ((CartanMatrix.C ⌊n⌋₊ ⟨⌊i⌋₊, h.1⟩ ⟨⌊j⌋₊, h.2⟩ : ℤ) : ℝ) else 0
noncomputable abbrev cartanDEntryOf (n i j : ℝ) : ℝ := if h : ⌊i⌋₊ < ⌊n⌋₊ ∧ ⌊j⌋₊ < ⌊n⌋₊ then ((CartanMatrix.D ⌊n⌋₊ ⟨⌊i⌋₊, h.1⟩ ⟨⌊j⌋₊, h.2⟩ : ℤ) : ℝ) else 0
noncomputable abbrev cartanF4EntryOf (i j : ℝ) : ℝ := if h : ⌊i⌋₊ < 4 ∧ ⌊j⌋₊ < 4 then ((CartanMatrix.F₄ ⟨⌊i⌋₊, h.1⟩ ⟨⌊j⌋₊, h.2⟩ : ℤ) : ℝ) else 0
noncomputable abbrev cartanG2EntryOf (i j : ℝ) : ℝ := if h : ⌊i⌋₊ < 2 ∧ ⌊j⌋₊ < 2 then ((CartanMatrix.G₂ ⟨⌊i⌋₊, h.1⟩ ⟨⌊j⌋₊, h.2⟩ : ℤ) : ℝ) else 0
abbrev matrixMapOf {R ι S : Type} (A : SqMatrix ι R) (f : R → S) : SqMatrix ι S := Matrix.map A f
abbrev squareSubmatrixOf {R ι κ : Type} (A : SqMatrix ι R) (e : κ → ι) : SqMatrix κ R := Matrix.submatrix A e e
abbrev relMapOf {α γ β δ : Type} (r : α → β → Prop) (f : α → γ) (g : β → δ) : γ → δ → Prop := Relation.Map r f g
abbrev LiftFunOf {α γ β δ : Type} (R : α → β → Prop) (S : γ → δ → Prop) (f : α → γ) (g : β → δ) : Prop := Relator.LiftFun R S f g
abbrev GradedSMulFam {ιA R ιB M : Type} [AddMonoid ιA] [Ring R] [AddAction ιA ιB] [AddCommGroup M] [Module R M] (A : ιA → Set R) (B : ιB → Set M) : Prop := ∃ (𝒜 : ιA → AddSubmonoid R) (ℳ : ιB → AddSubmonoid M), (∀ i, (𝒜 i : Set R) = A i) ∧ (∀ j, (ℳ j : Set M) = B j) ∧ SetLike.GradedSMul 𝒜 ℳ
abbrev GradedBracketFam {ι L κ M : Type} [AddMonoid ι] [LieRing L] [AddAction ι κ] [AddCommGroup M] [LieRingModule L M] (A : ι → Set L) (B : κ → Set M) : Prop := ∃ (𝒜 : ι → AddSubmonoid L) (ℳ : κ → AddSubmonoid M), (∀ i, (𝒜 i : Set L) = A i) ∧ (∀ j, (ℳ j : Set M) = B j) ∧ SetLike.GradedBracket 𝒜 ℳ
abbrev IsModuleFiltrationFam {ι R ιM M : Type} [AddMonoid ι] [PartialOrder ι] [Ring R] [PartialOrder ιM] [AddAction ι ιM] [AddCommGroup M] [Module R M] (F F_lt : ι → Set R) (G G_lt : ιM → Set M) : Prop := ∃ (𝒜 𝒜' : ι → AddSubmonoid R) (ℳ ℳ' : ιM → AddSubmonoid M) (_ : IsRingFiltration 𝒜 𝒜'), (∀ i, (𝒜 i : Set R) = F i) ∧ (∀ i, (𝒜' i : Set R) = F_lt i) ∧ (∀ j, (ℳ j : Set M) = G j) ∧ (∀ j, (ℳ' j : Set M) = G_lt j) ∧ IsModuleFiltration 𝒜 𝒜' ℳ ℳ'
abbrev VanishesTriviallyOf {ι M N R : Type} [Fintype ι] [AddCommGroup M] [AddCommGroup N] [CommRing R] [Module R M] [Module R N] (m : ι → M) (n : ι → N) : Prop := TensorProduct.VanishesTrivially R m n
abbrev IsBilinearMapOf {E F G R : Type} [AddCommGroup E] [AddCommGroup F] [AddCommGroup G] [CommRing R] [Module R E] [Module R F] [Module R G] (f : E → F → G) : Prop := IsBilinearMap R f
abbrev HasLiftOf {C : Type} [SmallCategory C] {A B X Y : C} (f : A ⟶ X) (i : A ⟶ B) (p : X ⟶ Y) (g : B ⟶ Y) : Prop := ∃ sq : CategoryTheory.CommSq f i p g, sq.HasLift
abbrev IsVanKampenOf {C : Type} [SmallCategory C] {W X Y Z : C} (f : W ⟶ X) (g : W ⟶ Y) (h : X ⟶ Z) (i : Y ⟶ Z) : Prop := ∃ H : CategoryTheory.IsPushout f g h i, H.IsVanKampen
abbrev slashOf {α G β : Type} [Monoid G] [AddMonoid α] [SlashAction β G α] (k : β) (g : G) (a : α) : α := SlashAction.map k g a
abbrev boxAdjOf {γ α β : Type} [Pairs α β γ] (G : SimpleGraph α) (H : SimpleGraph β) (p q : γ) : Prop := (SimpleGraph.boxProd G H).Adj (@fstOf γ α β _ p, @sndOf γ α β _ p) (@fstOf γ α β _ q, @sndOf γ α β _ q)
abbrev gameAddOf {γ α β : Type} [Pairs α β γ] (r : α → α → Prop) (s : β → β → Prop) : γ → γ → Prop := fun p q => Prod.GameAdd r s (@fstOf γ α β _ p, @sndOf γ α β _ p) (@fstOf γ α β _ q, @sndOf γ α β _ q)
abbrev jordanHolderIsoOf {γ X : Type} [Pairs X X γ] [Lattice X] [JordanHolderLattice X] (p q : γ) : Prop := JordanHolderLattice.Iso (@fstOf γ X X _ p, @sndOf γ X X _ p) (@fstOf γ X X _ q, @sndOf γ X X _ q)
abbrev IsCocycle2Of {π A G : Type} [Pairs G G π] [Group G] [AddCommGroup A] [MulAction G A] (f : π → A) : Prop := groupCohomology.IsCocycle₂ (fun p : G × G => f (pairOf p.1 p.2))
abbrev IsCoboundary2Of {π A G : Type} [Pairs G G π] [Group G] [AddCommGroup A] [MulAction G A] (f : π → A) : Prop := groupCohomology.IsCoboundary₂ (fun p : G × G => f (pairOf p.1 p.2))
abbrev IsMulCocycle2Of {π A G : Type} [Pairs G G π] [Group G] [CommGroup A] [MulAction G A] (f : π → A) : Prop := groupCohomology.IsMulCocycle₂ (fun p : G × G => f (pairOf p.1 p.2))
abbrev IsMulCoboundary2Of {π A G : Type} [Pairs G G π] [Group G] [CommGroup A] [MulAction G A] (f : π → A) : Prop := groupCohomology.IsMulCoboundary₂ (fun p : G × G => f (pairOf p.1 p.2))
noncomputable abbrev prodExtendRightOf {γ α β : Type} [Pairs α β γ] (a : α) (e : β → β) (c : γ) : γ := by classical exact pairOf (Equiv.Perm.prodExtendRight a (permOf e) (@fstOf γ α β _ c, @sndOf γ α β _ c)).1 (Equiv.Perm.prodExtendRight a (permOf e) (@fstOf γ α β _ c, @sndOf γ α β _ c)).2
abbrev MulticoequalizerDiagramOf {π ι T : Type} [Pairs ι ι π] [CompleteLattice T] (x : T) (u : ι → T) (v : π → T) : Prop := CompleteLattice.MulticoequalizerDiagram x u (fun i j => v (pairOf i j))
abbrev piiUnionInterOf {ι α : Type} (π : ι → Set (Set α)) (S : Set ι) : Set (Set α) := piiUnionInter π S
noncomputable abbrev upcrossingStratOf {Ω : Type} (a b : ℝ) (f : ℝ → Ω → ℝ) (N n : ℝ) (ω : Ω) : ℝ := MeasureTheory.upcrossingStrat a b (fun k : ℕ => f k) ⌊N⌋₊ ⌊n⌋₊ ω
abbrev IsMeasurableRatCDFOf {π α : Type} [Pairs α ℝ π] [MeasurableSpace α] (f : π → ℝ) : Prop := ProbabilityTheory.IsMeasurableRatCDF (fun (a : α) (q : ℚ) => f (pairOf a (q : ℝ)))
abbrev IsRatStieltjesPointOf {π α : Type} [Pairs α ℝ π] (f : π → ℝ) (a : α) : Prop := ProbabilityTheory.IsRatStieltjesPoint (fun (a : α) (q : ℚ) => f (pairOf a (q : ℝ))) a
noncomputable abbrev linearGrowthInfOf (u : ℝ → ℝ) : ℝ := (LinearGrowth.linearGrowthInf (fun n : ℕ => ((u n : ℝ) : EReal))).toReal
noncomputable abbrev linearGrowthSupOf (u : ℝ → ℝ) : ℝ := (LinearGrowth.linearGrowthSup (fun n : ℕ => ((u n : ℝ) : EReal))).toReal
noncomputable abbrev polySumOf {R S : Type} [Ring R] [AddCommGroup S] (p : Polynomial R) (f : ℝ → R → S) : S := p.sum (fun n : ℕ => f n)
noncomputable abbrev picardOf {π E : Type} [Pairs ℝ E π] [NormedAddCommGroup E] [NormedSpace ℝ E] (f : π → E) (t₀ : ℝ) (x₀ : E) (α : ℝ → E) (t : ℝ) : E := ODE.picard (fun t x => f (pairOf t x)) t₀ x₀ α t
abbrev AbsolutelyContinuousOnIntervalOf {X : Type} [PseudoMetricSpace X] (f : ℝ → X) (a b : ℝ) : Prop := AbsolutelyContinuousOnInterval f a b
abbrev IsIndecomposableMat {α β : Type} [Zero α] (A : SqMatrix β α) : Prop := Matrix.IsIndecomposable A
abbrev replicateRowOf {ι n α : Type} (v : n → α) : ι → n → α := Matrix.replicateRow ι v
abbrev replicateColOf {m ι α : Type} (w : m → α) : m → ι → α := Matrix.replicateCol ι w
noncomputable abbrev rectVandermondeOf {α J R : Type} [Fintype J] [LinearOrder J] [CommRing R] (v w : α → R) : α → J → R := fun i j => Matrix.rectVandermonde v w (Fintype.card J) i ((Fintype.orderIsoFinOfCardEq J rfl).symm j)
noncomputable abbrev vandermondeOf {R ι : Type} [CommRing R] [Fintype ι] [LinearOrder ι] (v : ι → R) : SqMatrix ι R := Matrix.reindex (Fintype.orderIsoFinOfCardEq ι rfl).toEquiv (Fintype.orderIsoFinOfCardEq ι rfl).toEquiv (Matrix.vandermonde (fun k => v ((Fintype.orderIsoFinOfCardEq ι rfl) k)))
noncomputable abbrev projVandermondeOf {R ι : Type} [CommRing R] [Fintype ι] [LinearOrder ι] (v w : ι → R) : SqMatrix ι R := Matrix.reindex (Fintype.orderIsoFinOfCardEq ι rfl).toEquiv (Fintype.orderIsoFinOfCardEq ι rfl).toEquiv (Matrix.projVandermonde (fun k => v ((Fintype.orderIsoFinOfCardEq ι rfl) k)) (fun k => w ((Fintype.orderIsoFinOfCardEq ι rfl) k)))
noncomputable abbrev sylvesterOf {R ι : Type} [Ring R] [Fintype ι] [LinearOrder ι] (f g : Polynomial R) (m n : ℝ) : SqMatrix ι R := if h : Fintype.card ι = ⌊m⌋₊ + ⌊n⌋₊ then Matrix.reindex (Fintype.orderIsoFinOfCardEq ι h).toEquiv (Fintype.orderIsoFinOfCardEq ι h).toEquiv (Polynomial.sylvester f g ⌊m⌋₊ ⌊n⌋₊) else 0
noncomputable abbrev sylvesterDerivOf {R ι : Type} [Ring R] [Fintype ι] [LinearOrder ι] (f : Polynomial R) : SqMatrix ι R := if h : Fintype.card ι = f.natDegree - 1 + f.natDegree then Matrix.reindex (Fintype.orderIsoFinOfCardEq ι h).toEquiv (Fintype.orderIsoFinOfCardEq ι h).toEquiv (Polynomial.sylvesterDeriv f) else 0
abbrev IsIndecomposableMatB {R ι : Type} [Zero R] (A : SqMatrix ι R) : Prop := Matrix.IsIndecomposable A
open Classical in
noncomputable abbrev hermitianCfcOf {𝕜 n : Type} [RCLike 𝕜] [Fintype n] [DecidableEq n] (A : SqMatrix n 𝕜) (f : ℝ → ℝ) : SqMatrix n 𝕜 := if h : Matrix.IsHermitian A then h.cfc f else 0
abbrev IsFiniteCartanOf {ι : Type} [Fintype ι] [DecidableEq ι] (A : ι → ι → ℝ) : Prop := ∃ B : Matrix ι ι ℤ, (∀ i j, ((B i j : ℤ) : ℝ) = A i j) ∧ B.IsFiniteCartan
abbrev IsSimplyLacedOf {ι : Type} (A : ι → ι → ℝ) : Prop := ∃ B : Matrix ι ι ℤ, (∀ i j, ((B i j : ℤ) : ℝ) = A i j) ∧ B.IsSimplyLaced
open Classical in
noncomputable abbrev matDenOf {m n : Type} [Fintype m] [Fintype n] (A : m → n → ℝ) : ℝ := if h : ∃ B : Matrix m n ℚ, ∀ i j, ((B i j : ℚ) : ℝ) = A i j then ((Matrix.den h.choose : ℕ) : ℝ) else 0
open Classical in
noncomputable abbrev matNumOf {m n : Type} [Fintype m] [Fintype n] (A : m → n → ℝ) : m → n → ℝ := if h : ∃ B : Matrix m n ℚ, ∀ i j, ((B i j : ℚ) : ℝ) = A i j then fun i j => ((Matrix.num h.choose i j : ℤ) : ℝ) else 0
noncomputable abbrev IsAntidiagTupleOf {ι : Type} [Fintype ι] (x : ι → ℝ) (n : ℝ) : Prop := ∃ f ∈ Finset.Nat.antidiagonalTuple (Fintype.card ι) ⌊n⌋₊, ∀ i, x i = ((f ((Fintype.equivFin ι) i) : ℕ) : ℝ)
noncomputable abbrev IsMulAntidiagTupleOf {ι : Type} [Fintype ι] (x : ι → ℝ) (n : ℝ) : Prop := ∃ f ∈ Nat.finMulAntidiag (Fintype.card ι) ⌊n⌋₊, ∀ i, x i = ((f ((Fintype.equivFin ι) i) : ℕ) : ℝ)
noncomputable abbrev IsInBehrendBoxOf {ι : Type} [Fintype ι] (x : ι → ℝ) (d : ℝ) : Prop := ∃ f ∈ Behrend.box (Fintype.card ι) ⌊d⌋₊, ∀ i, x i = ((f ((Fintype.equivFin ι) i) : ℕ) : ℝ)
noncomputable abbrev IsOnBehrendSphereOf {ι : Type} [Fintype ι] (x : ι → ℝ) (d : ℝ) (k : ℝ) : Prop := ∃ f ∈ Behrend.sphere (Fintype.card ι) ⌊d⌋₊ ⌊k⌋₊, ∀ i, x i = ((f ((Fintype.equivFin ι) i) : ℕ) : ℝ)
abbrev HasMaxCutPropertyAtOf {D C : Type} [PartialOrder C] (f : D → D → C) (a b : D) : Prop := Function.HasMaxCutPropertyAt (fun x : Fin 2 → D => f (x 0) (x 1)) a b
abbrev HasMaxCutPropertyOf {D C : Type} [PartialOrder C] (f : D → D → C) : Prop := Function.HasMaxCutProperty (fun x : Fin 2 → D => f (x 0) (x 1))
open Classical in
noncomputable abbrev ofDigitsOf (d : ℝ → ℝ) (b : ℝ) : ℝ := if h : 0 < ⌊b⌋₊ then Real.ofDigits (b := ⌊b⌋₊) (fun n => ⟨⌊d n⌋₊ % ⌊b⌋₊, Nat.mod_lt _ h⟩) else 0
open Classical in
noncomputable abbrev ofDigitsTermOf (d : ℝ → ℝ) (b : ℝ) (n : ℝ) : ℝ := if h : 0 < ⌊b⌋₊ then Real.ofDigitsTerm (b := ⌊b⌋₊) (fun n => ⟨⌊d n⌋₊ % ⌊b⌋₊, Nat.mod_lt _ h⟩) ⌊n⌋₊ else 0
open Classical in
noncomputable abbrev realDigitOf (x : ℝ) (b : ℝ) (n : ℝ) : ℝ := if h : ⌊b⌋₊ ≠ 0 then haveI : NeZero ⌊b⌋₊ := ⟨h⟩; (((Real.digits x ⌊b⌋₊ ⌊n⌋₊ : Fin ⌊b⌋₊) : ℕ) : ℝ) else 0
abbrev IsHolderTripleOf (p q r : ℝ) : Prop := Real.HolderTriple p q r
abbrev IsUnitTrinomialOf {R : Type} [Ring R] (p : Polynomial R) : Prop := ∃ q : Polynomial ℤ, q.IsUnitTrinomial ∧ q.map (Int.castRingHom R) = p
noncomputable abbrev mahlerMeasureOf (p : Polynomial ℂ) : ℝ := p.mahlerMeasure
noncomputable abbrev logMahlerMeasureOf (p : Polynomial ℂ) : ℝ := p.logMahlerMeasure
noncomputable abbrev derivRootWeightOf (p : Polynomial ℂ) (z w : ℂ) : ℝ := Polynomial.derivRootWeight p z w
noncomputable abbrev torusMapOf {ι : Type} [Fintype ι] (c : ι → ℂ) (R θ : ι → ℝ) (i : ι) : ℂ := torusMap (fun k => c ((Fintype.equivFin ι).symm k)) (fun k => R ((Fintype.equivFin ι).symm k)) (fun k => θ ((Fintype.equivFin ι).symm k)) ((Fintype.equivFin ι) i)
/-- A family of types indexed by `ι`, given as one type `E`: the family `fam` and an identification of `E` with
its disjoint union. Every family `A : ι → Type` is one (`sigmaTypeFamily`, with `fam = A` by definition), so a
statement about every type with this class is a statement about every family of types. -/
class TypeFamilyOf (ι E : Type) where
  /-- The family. -/
  fam : ι → Type
  /-- The type is the disjoint union of the family. -/
  equiv : E ≃ (Σ i, fam i)
/-- The family of types of which `E` is the disjoint union. -/
abbrev famOf (ι E : Type) [TypeFamilyOf ι E] : ι → Type := TypeFamilyOf.fam (ι := ι) (E := E)
/-- `E` as Mathlib's type of the homogeneous elements of the family (`GradedMonoid A`, which is `Σ i, A i`). -/
noncomputable abbrev famEquivOf (ι E : Type) [TypeFamilyOf ι E] : E ≃ GradedMonoid (famOf ι E) := TypeFamilyOf.equiv
instance sigmaTypeFamily {ι : Type} (A : ι → Type) : TypeFamilyOf ι (Σ i, A i) := ⟨A, Equiv.refl _⟩
/-- `AddCommMonoid ·` at every index of the family. -/
class AddCommMonoidFamilyOf (ι E : Type) [TypeFamilyOf ι E] where
  str : ∀ i, AddCommMonoid (famOf ι E i)
instance AddCommMonoidFamilyOf.inst {ι E : Type} [TypeFamilyOf ι E] [AddCommMonoidFamilyOf ι E] (i : ι) : AddCommMonoid (famOf ι E i) := AddCommMonoidFamilyOf.str i
/-- `AddCommGroup ·` at every index of the family. -/
class AddCommGroupFamilyOf (ι E : Type) [TypeFamilyOf ι E] where
  str : ∀ i, AddCommGroup (famOf ι E i)
instance AddCommGroupFamilyOf.inst {ι E : Type} [TypeFamilyOf ι E] [AddCommGroupFamilyOf ι E] (i : ι) : AddCommGroup (famOf ι E i) := AddCommGroupFamilyOf.str i
instance AddCommGroupFamilyOf.toMonoidFamily {ι E : Type} [TypeFamilyOf ι E] [AddCommGroupFamilyOf ι E] : AddCommMonoidFamilyOf ι E := ⟨fun i => (AddCommGroupFamilyOf.str (ι := ι) (E := E) i).toAddCommMonoid⟩
/-- `TopologicalSpace ·` at every index of the family. -/
class TopFamilyOf (ι E : Type) [TypeFamilyOf ι E] where
  str : ∀ i, TopologicalSpace (famOf ι E i)
instance TopFamilyOf.inst {ι E : Type} [TypeFamilyOf ι E] [TopFamilyOf ι E] (i : ι) : TopologicalSpace (famOf ι E i) := TopFamilyOf.str i
/-- `Module ℝ ·` at every index of the family. -/
class RealModuleFamilyOf (ι E : Type) [TypeFamilyOf ι E] [AddCommMonoidFamilyOf ι E] where
  str : ∀ i, Module ℝ (famOf ι E i)
instance RealModuleFamilyOf.inst {ι E : Type} [TypeFamilyOf ι E] [AddCommMonoidFamilyOf ι E] [RealModuleFamilyOf ι E] (i : ι) : Module ℝ (famOf ι E i) := RealModuleFamilyOf.str i
/-- The index of an element of the disjoint union of a family. -/
noncomputable abbrev fibreIndexOf {E ι : Type} [TypeFamilyOf ι E] (x : E) : ι := (famEquivOf ι E x).1
/-- The elements of a set of elements of a family that lie over the index `i`. -/
noncomputable abbrev fibreSetOf {E ι : Type} [TypeFamilyOf ι E] (s : Set E) (i : ι) : Set E := {x | x ∈ s ∧ fibreIndexOf x = i}
/-- Mathlib's `GradedMonoid.GMul` of the family of which `E` is the disjoint union. -/
class GMulOf (ι E : Type) [Add ι] [TypeFamilyOf ι E] where
  str : GradedMonoid.GMul (famOf ι E)
instance GMulOf.inst {ι E : Type} [Add ι] [TypeFamilyOf ι E] [GMulOf ι E] : GradedMonoid.GMul (famOf ι E) := GMulOf.str
/-- Mathlib's `GradedMonoid.GOne` of the family of which `E` is the disjoint union. -/
class GOneOf (ι E : Type) [Zero ι] [TypeFamilyOf ι E] where
  str : GradedMonoid.GOne (famOf ι E)
instance GOneOf.inst {ι E : Type} [Zero ι] [TypeFamilyOf ι E] [GOneOf ι E] : GradedMonoid.GOne (famOf ι E) := GOneOf.str
/-- Mathlib's `GradedMonoid.GMonoid` of the family of which `E` is the disjoint union. -/
class GMonoidOf (ι E : Type) [AddMonoid ι] [TypeFamilyOf ι E] where
  str : GradedMonoid.GMonoid (famOf ι E)
instance GMonoidOf.inst {ι E : Type} [AddMonoid ι] [TypeFamilyOf ι E] [GMonoidOf ι E] : GradedMonoid.GMonoid (famOf ι E) := GMonoidOf.str
/-- Mathlib's `GradedMonoid.GCommMonoid` of the family of which `E` is the disjoint union. -/
class GCommMonoidOf (ι E : Type) [AddCommMonoid ι] [TypeFamilyOf ι E] where
  str : GradedMonoid.GCommMonoid (famOf ι E)
instance GCommMonoidOf.inst {ι E : Type} [AddCommMonoid ι] [TypeFamilyOf ι E] [GCommMonoidOf ι E] : GradedMonoid.GCommMonoid (famOf ι E) := GCommMonoidOf.str
/-- Mathlib's `DirectSum.GNonUnitalNonAssocSemiring` of the family of which `E` is the disjoint union. -/
class GNonUnitalNonAssocSemiringOf (ι E : Type) [Add ι] [TypeFamilyOf ι E] [AddCommMonoidFamilyOf ι E] where
  str : DirectSum.GNonUnitalNonAssocSemiring (famOf ι E)
instance GNonUnitalNonAssocSemiringOf.inst {ι E : Type} [Add ι] [TypeFamilyOf ι E] [AddCommMonoidFamilyOf ι E] [GNonUnitalNonAssocSemiringOf ι E] : DirectSum.GNonUnitalNonAssocSemiring (famOf ι E) := GNonUnitalNonAssocSemiringOf.str
/-- Mathlib's `DirectSum.GSemiring` of the family of which `E` is the disjoint union. -/
class GSemiringOf (ι E : Type) [AddMonoid ι] [TypeFamilyOf ι E] [AddCommMonoidFamilyOf ι E] where
  str : DirectSum.GSemiring (famOf ι E)
instance GSemiringOf.inst {ι E : Type} [AddMonoid ι] [TypeFamilyOf ι E] [AddCommMonoidFamilyOf ι E] [GSemiringOf ι E] : DirectSum.GSemiring (famOf ι E) := GSemiringOf.str
/-- Mathlib's `DirectSum.GCommSemiring` of the family of which `E` is the disjoint union. -/
class GCommSemiringOf (ι E : Type) [AddCommMonoid ι] [TypeFamilyOf ι E] [AddCommMonoidFamilyOf ι E] where
  str : DirectSum.GCommSemiring (famOf ι E)
instance GCommSemiringOf.inst {ι E : Type} [AddCommMonoid ι] [TypeFamilyOf ι E] [AddCommMonoidFamilyOf ι E] [GCommSemiringOf ι E] : DirectSum.GCommSemiring (famOf ι E) := GCommSemiringOf.str
/-- Mathlib's `DirectSum.GRing` of the family of which `E` is the disjoint union. -/
class GRingOf (ι E : Type) [AddMonoid ι] [TypeFamilyOf ι E] [AddCommGroupFamilyOf ι E] where
  str : DirectSum.GRing (famOf ι E)
instance GRingOf.inst {ι E : Type} [AddMonoid ι] [TypeFamilyOf ι E] [AddCommGroupFamilyOf ι E] [GRingOf ι E] : DirectSum.GRing (famOf ι E) := GRingOf.str
/-- Mathlib's `DirectSum.GCommRing` of the family of which `E` is the disjoint union. -/
class GCommRingOf (ι E : Type) [AddCommMonoid ι] [TypeFamilyOf ι E] [AddCommGroupFamilyOf ι E] where
  str : DirectSum.GCommRing (famOf ι E)
instance GCommRingOf.inst {ι E : Type} [AddCommMonoid ι] [TypeFamilyOf ι E] [AddCommGroupFamilyOf ι E] [GCommRingOf ι E] : DirectSum.GCommRing (famOf ι E) := GCommRingOf.str
instance GMonoidOf.toGMulOf {ι E : Type} [AddMonoid ι] [TypeFamilyOf ι E] [GMonoidOf ι E] : GMulOf ι E := ⟨inferInstance⟩
instance GMonoidOf.toGOneOf {ι E : Type} [AddMonoid ι] [TypeFamilyOf ι E] [GMonoidOf ι E] : GOneOf ι E := ⟨inferInstance⟩
instance GCommMonoidOf.toGMonoidOf {ι E : Type} [AddCommMonoid ι] [TypeFamilyOf ι E] [GCommMonoidOf ι E] : GMonoidOf ι E := ⟨inferInstance⟩
instance GNonUnitalNonAssocSemiringOf.toGMulOf {ι E : Type} [Add ι] [TypeFamilyOf ι E] [AddCommMonoidFamilyOf ι E] [GNonUnitalNonAssocSemiringOf ι E] : GMulOf ι E := ⟨inferInstance⟩
instance GSemiringOf.toGNonUnitalNonAssocSemiringOf {ι E : Type} [AddMonoid ι] [TypeFamilyOf ι E] [AddCommMonoidFamilyOf ι E] [GSemiringOf ι E] : GNonUnitalNonAssocSemiringOf ι E := ⟨inferInstance⟩
instance GSemiringOf.toGMonoidOf {ι E : Type} [AddMonoid ι] [TypeFamilyOf ι E] [AddCommMonoidFamilyOf ι E] [GSemiringOf ι E] : GMonoidOf ι E := ⟨inferInstance⟩
instance GCommSemiringOf.toGSemiringOf {ι E : Type} [AddCommMonoid ι] [TypeFamilyOf ι E] [AddCommMonoidFamilyOf ι E] [GCommSemiringOf ι E] : GSemiringOf ι E := ⟨inferInstance⟩
instance GCommSemiringOf.toGCommMonoidOf {ι E : Type} [AddCommMonoid ι] [TypeFamilyOf ι E] [AddCommMonoidFamilyOf ι E] [GCommSemiringOf ι E] : GCommMonoidOf ι E := ⟨inferInstance⟩
instance GRingOf.toGSemiringOf {ι E : Type} [AddMonoid ι] [TypeFamilyOf ι E] [AddCommGroupFamilyOf ι E] [GRingOf ι E] : GSemiringOf ι E := ⟨inferInstance⟩
instance GCommRingOf.toGRingOf {ι E : Type} [AddCommMonoid ι] [TypeFamilyOf ι E] [AddCommGroupFamilyOf ι E] [GCommRingOf ι E] : GRingOf ι E := ⟨inferInstance⟩
instance GCommRingOf.toGCommSemiringOf {ι E : Type} [AddCommMonoid ι] [TypeFamilyOf ι E] [AddCommGroupFamilyOf ι E] [GCommRingOf ι E] : GCommSemiringOf ι E := ⟨inferInstance⟩
noncomputable abbrev gMulOf {E ι : Type} [Add ι] [TypeFamilyOf ι E] [GMulOf ι E] (x y : E) : E := (famEquivOf ι E).symm (famEquivOf ι E x * famEquivOf ι E y)
noncomputable abbrev gOneOf {E ι : Type} [Zero ι] [TypeFamilyOf ι E] [GOneOf ι E] (_ : Set E) : E := (famEquivOf ι E).symm 1
noncomputable abbrev gNPowOf {E ι : Type} [AddMonoid ι] [TypeFamilyOf ι E] [GMonoidOf ι E] (x : E) (n : ℝ) : E := (famEquivOf ι E).symm (famEquivOf ι E x ^ ⌊n⌋₊)
noncomputable abbrev gNatCastOf {E ι : Type} [AddMonoid ι] [TypeFamilyOf ι E] [AddCommMonoidFamilyOf ι E] [GSemiringOf ι E] (n : ℝ) (_ : Set E) : E := (famEquivOf ι E).symm (GradedMonoid.mk 0 (DirectSum.GSemiring.natCast ⌊n⌋₊))
noncomputable abbrev gIntCastOf {E ι : Type} [AddMonoid ι] [TypeFamilyOf ι E] [AddCommGroupFamilyOf ι E] [GRingOf ι E] (n : ℝ) (_ : Set E) : E := (famEquivOf ι E).symm (GradedMonoid.mk 0 (DirectSum.GRing.intCast ⌊n⌋))
abbrev HasGSMulOf {M A ι : Type} [Add ι] [TypeFamilyOf ι M] [TypeFamilyOf ι A] : Prop := Nonempty (GradedMonoid.GSMul (famOf ι A) (famOf ι M))
abbrev HasGMulActionOf {M A ι : Type} [AddMonoid ι] [TypeFamilyOf ι M] [TypeFamilyOf ι A] [GMonoidOf ι A] : Prop := Nonempty (GradedMonoid.GMulAction (famOf ι A) (famOf ι M))
abbrev HasGAlgebraOf {A R ι : Type} [AddMonoid ι] [CommSemiring R] [TypeFamilyOf ι A] [AddCommMonoidFamilyOf ι A] [GSemiringOf ι A] : Prop := ∃ _ : ∀ i, Module R (famOf ι A i), Nonempty (DirectSum.GAlgebra R (famOf ι A))
/-- The total space of the family of which `T` is the disjoint union, as Mathlib's `Bundle.TotalSpace F`, is `T`. -/
noncomputable abbrev totalSpaceEquivOf (F B T : Type) [TypeFamilyOf B T] : Bundle.TotalSpace F (famOf B T) ≃ T :=
  (Equiv.mk (fun p => (⟨p.proj, p.snd⟩ : Σ b, famOf B T b)) (fun s => ⟨s.1, s.2⟩) (fun _ => rfl) (fun _ => rfl)).trans (TypeFamilyOf.equiv (ι := B) (E := T)).symm
/-- The topology of `T` on Mathlib's total space of the family. -/
noncomputable abbrev totalSpaceTopologyOf (F B T : Type) [TopologicalSpace T] [TypeFamilyOf B T] : TopologicalSpace (Bundle.TotalSpace F (famOf B T)) :=
  TopologicalSpace.induced (totalSpaceEquivOf F B T) inferInstance
abbrev IsFiberBundleOf {T F B : Type} [TopologicalSpace T] [TopologicalSpace F] [TopologicalSpace B] [TypeFamilyOf B T] [TopFamilyOf B T] : Prop := Nonempty (@FiberBundle B F _ _ (famOf B T) (totalSpaceTopologyOf F B T) _)
abbrev IsVectorBundleOf {T F B : Type} [TopologicalSpace T] [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace B] [TypeFamilyOf B T] [TopFamilyOf B T] [AddCommMonoidFamilyOf B T] [RealModuleFamilyOf B T] : Prop := letI := totalSpaceTopologyOf F B T; ∃ _ : FiberBundle F (famOf B T), VectorBundle ℝ F (famOf B T)
abbrev IsGeneratedByFamilyOf {X Y ι : Type} [TypeFamilyOf ι X] [TopFamilyOf ι X] [TopologicalSpace Y] : Prop := Topology.IsGeneratedBy (famOf ι X) Y
abbrev HasGDistribMulActionOf {M A ι : Type} [AddMonoid ι] [TypeFamilyOf ι M] [AddCommMonoidFamilyOf ι M] [TypeFamilyOf ι A] [GMonoidOf ι A] : Prop := Nonempty (DirectSum.GdistribMulAction (famOf ι A) (famOf ι M))
abbrev HasGModuleOf {M A ι : Type} [AddMonoid ι] [TypeFamilyOf ι M] [AddCommMonoidFamilyOf ι M] [TypeFamilyOf ι A] [AddCommMonoidFamilyOf ι A] [GSemiringOf ι A] : Prop := Nonempty (DirectSum.Gmodule (famOf ι A) (famOf ι M))
/-- Mathlib's `Bundle.RiemannianBundle` of the family of which `E` is the disjoint union. -/
class RiemannianBundleOf (ι E : Type) [TypeFamilyOf ι E] [TopFamilyOf ι E] [AddCommGroupFamilyOf ι E] [RealModuleFamilyOf ι E] where
  str : Bundle.RiemannianBundle (famOf ι E)
instance RiemannianBundleOf.inst {ι E : Type} [TypeFamilyOf ι E] [TopFamilyOf ι E] [AddCommGroupFamilyOf ι E] [RealModuleFamilyOf ι E] [RiemannianBundleOf ι E] : Bundle.RiemannianBundle (famOf ι E) := RiemannianBundleOf.str
/-- An inner product space structure at every index of the family (Mathlib `∀ b, NormedAddCommGroup (E b)`, `∀ b, InnerProductSpace ℝ (E b)`). -/
class InnerProductFamilyOf (ι E : Type) [TypeFamilyOf ι E] where
  normed : ∀ i, NormedAddCommGroup (famOf ι E i)
  inner : ∀ i, InnerProductSpace ℝ (famOf ι E i)
instance InnerProductFamilyOf.instNormed {ι E : Type} [TypeFamilyOf ι E] [InnerProductFamilyOf ι E] (i : ι) : NormedAddCommGroup (famOf ι E i) := InnerProductFamilyOf.normed i
instance InnerProductFamilyOf.instInner {ι E : Type} [TypeFamilyOf ι E] [InnerProductFamilyOf ι E] (i : ι) : InnerProductSpace ℝ (famOf ι E i) := InnerProductFamilyOf.inner i
abbrev IsContinuousRiemannianBundleOf {T F B : Type} [TopologicalSpace T] [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace B] [TypeFamilyOf B T] [InnerProductFamilyOf B T] : Prop := letI := totalSpaceTopologyOf F B T; ∃ _ : FiberBundle F (famOf B T), ∃ _ : VectorBundle ℝ F (famOf B T), IsContinuousRiemannianBundle F (famOf B T)
/-- A map from the indices into the disjoint union of a family that takes every index `i` into the member at `i`: an element of the product `Π i, A i` of the family. -/
abbrev IsFamilySectionOf {ι E : Type} [TypeFamilyOf ι E] (s : ι → E) : Prop := ∀ i, fibreIndexOf (s i) = i
abbrev GradedSMulFamB {ι M R : Type} [AddMonoid ι] [AddCommGroup M] [Ring R] [Module R M] (A : ι → Set R) (B : ι → Set M) : Prop := ∃ 𝒜 : ι → AddSubmonoid R, (∀ i, (𝒜 i : Set R) = A i) ∧ ∃ ℬ : ι → AddSubmonoid M, (∀ i, (ℬ i : Set M) = B i) ∧ SetLike.GradedSMul 𝒜 ℬ
open Classical in
noncomputable abbrev PNatCountOf (s : Set ℝ) (n : ℝ) : ℝ := ((Nat.count (fun k : ℕ => (k : ℝ) ∈ s) ⌊n⌋₊ : ℕ) : ℝ)
open Classical in
noncomputable abbrev PNatFindGreatestOf (s : Set ℝ) (n : ℝ) : ℝ := ((Nat.findGreatest (fun k : ℕ => (k : ℝ) ∈ s) ⌊n⌋₊ : ℕ) : ℝ)
noncomputable abbrev PSchnirelmannDensityOf (s : Set ℝ) : ℝ := @schnirelmannDensity {n : ℕ | (n : ℝ) ∈ s} (Classical.decPred _)
abbrev PNatPrimrecOf (f : ℝ → ℝ) : Prop := ∃ g : ℕ → ℕ, (∀ n : ℕ, (g n : ℝ) = f n) ∧ Nat.Primrec g
abbrev PSuccDiffBoundedOf (f : ℝ → ℝ) (c : ℝ) : Prop := ∃ u : ℕ → ℕ, (∀ n : ℕ, (u n : ℝ) = f n) ∧ SuccDiffBounded ⌊c⌋₊ u
open Classical in
noncomputable abbrev PSubadditiveLimOf (f : ℝ → ℝ) : ℝ := if h : Subadditive (fun n : ℕ => f n) then h.lim else 0
noncomputable abbrev PGronwallBoundOf (d k e x : ℝ) : ℝ := gronwallBound d k e x
noncomputable abbrev PChudnovskyNumOf (n : ℝ) : ℝ := ((chudnovskyNum ⌊n⌋₊ : ℤ) : ℝ)
noncomputable abbrev PChudnovskyDenomOf (n : ℝ) : ℝ := ((chudnovskyDenom ⌊n⌋₊ : ℕ) : ℝ)
noncomputable abbrev PChudnovskyTermOf (n : ℝ) : ℝ := ((chudnovskyTerm ⌊n⌋₊ : ℚ) : ℝ)
noncomputable abbrev PChudnovskySumOf : ℝ := chudnovskySum
/-- The bounding sieves of Mathlib (a finite support of natural numbers with nonnegative real weights, a squarefree product of primes, a total mass and a multiplicative density), as a constructor at a type, which the vocabulary uses at the real numbers (the values of the weights): `Let $s$ be a bounding sieve.` is a variable of `PBoundingSieveAt ℝ`, which is `BoundingSieve`. -/
abbrev PBoundingSieveAt (_ : Type) : Type := BoundingSieve
noncomputable abbrev PSiftedSumOf (s : BoundingSieve) : ℝ := s.siftedSum
noncomputable abbrev PMultSumOf (s : BoundingSieve) (d : ℝ) : ℝ := s.multSum ⌊d⌋₊
noncomputable abbrev PSieveRemOf (s : BoundingSieve) (d : ℝ) : ℝ := s.rem ⌊d⌋₊
noncomputable abbrev PSieveTotalMassOf (s : BoundingSieve) : ℝ := s.totalMass
noncomputable abbrev PMainSumOf (s : BoundingSieve) (f : ℝ → ℝ) : ℝ := s.mainSum (fun n : ℕ => f n)
noncomputable abbrev PErrSumOf (s : BoundingSieve) (f : ℝ → ℝ) : ℝ := s.errSum (fun n : ℕ => f n)
abbrev PIsUpperMoebiusOf (f : ℝ → ℝ) : Prop := BoundingSieve.IsUpperMoebius (fun n : ℕ => f n)
noncomputable abbrev PLambdaSquaredOf (f : ℝ → ℝ) (d : ℝ) : ℝ := BoundingSieve.lambdaSquared (fun n : ℕ => f n) ⌊d⌋₊
noncomputable abbrev PShortestPrefixDiffOf {α : Type} (x : ℝ → α) (s : Set (ℝ → α)) : ℝ := ((PiNat.shortestPrefixDiff (E := fun _ : ℕ => α) (fun n : ℕ => x n) {y | ∃ z ∈ s, ∀ n : ℕ, z n = y n} : ℕ) : ℝ)
noncomputable abbrev PLongestPrefixOf {α : Type} (x : ℝ → α) (s : Set (ℝ → α)) : ℝ := ((PiNat.longestPrefix (E := fun _ : ℕ => α) (fun n : ℕ => x n) {y | ∃ z ∈ s, ∀ n : ℕ, z n = y n} : ℕ) : ℝ)
open Classical in
noncomputable abbrev PEulerCharOf {α : Type} [Finite α] [PartialOrder α] [BoundedOrder α] (_ : Set α) : ℝ :=
  letI := Fintype.ofFinite α; letI : LocallyFiniteOrder α := Fintype.toLocallyFiniteOrder; ((IncidenceAlgebra.eulerChar ℤ α : ℤ) : ℝ)
abbrev PQuasilinearOnOf {E β : Type} [AddCommGroup E] [Module ℝ E] [LE β] (f : E → β) (s : Set E) : Prop := QuasilinearOn ℝ s f
noncomputable abbrev PEvalEvalOf {R : Type} [Ring R] (x y : R) (p : Polynomial (Polynomial R)) : R := Polynomial.evalEval x y p
noncomputable abbrev PBivariateCCOf {R : Type} [Ring R] (r : R) : Polynomial (Polynomial R) := Polynomial.CC r
abbrev PDiophFnOf {α : Type} (F : (α → ℝ) → ℝ) : Prop := ∃ g : (α → ℕ) → ℕ, (∀ v : α → ℕ, (g v : ℝ) = F (fun i => (v i : ℝ))) ∧ Dioph.DiophFn g
abbrev PIsPolyOf {α : Type} (F : (α → ℝ) → ℝ) : Prop := ∃ g : (α → ℕ) → ℤ, (∀ v : α → ℕ, (g v : ℝ) = F (fun i => (v i : ℝ))) ∧ IsPoly g
open Classical in
noncomputable abbrev PArgminEstimatorOf {Θ X Y : Type} [MeasurableSpace Θ] [StandardBorelSpace Θ] [Nonempty Θ] [MeasurableSpace X]
    [MeasurableSpace Y] [Nonempty Y] (l : Θ → Y → ℝ) (κ : Θ → MeasureTheory.Measure X) (π : MeasureTheory.Measure Θ) (x : X) : Y :=
  if h : ∃ (hκ : Measurable κ) (_ : ProbabilityTheory.IsFiniteKernel (⟨κ, hκ⟩ : ProbabilityTheory.Kernel Θ X))
      (_ : MeasureTheory.IsFiniteMeasure π),
      ProbabilityTheory.HasArgminEstimator (fun θ y => ENNReal.ofReal (l θ y)) (⟨κ, hκ⟩ : ProbabilityTheory.Kernel Θ X) π
  then
    haveI := h.choose_spec.choose
    haveI := h.choose_spec.choose_spec.choose
    h.choose_spec.choose_spec.choose_spec.argminEstimator x
  else Classical.arbitrary Y
noncomputable abbrev PLFunctionTrivCharOf (N : ℝ) (s : ℂ) : ℂ := if h : ⌊N⌋₊ = 0 then 0 else haveI : NeZero ⌊N⌋₊ := ⟨h⟩; DirichletCharacter.LFunctionTrivChar ⌊N⌋₊ s
noncomputable abbrev PLFunctionTrivCharOneOf (N : ℝ) (s : ℂ) : ℂ := if h : ⌊N⌋₊ = 0 then 0 else haveI : NeZero ⌊N⌋₊ := ⟨h⟩; DirichletCharacter.LFunctionTrivChar₁ ⌊N⌋₊ s
abbrev PMellinConvergentOf {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (f : ℝ → E) (s : ℂ) : Prop := MellinConvergent f s
abbrev PHasMellinOf {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (f : ℝ → E) (s : ℂ) (m : E) : Prop := HasMellin f s m
noncomputable abbrev PMellinInvOf {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (f : ℂ → E) (σ x : ℝ) : E := mellinInv σ f x
abbrev PIsConservativeOnOf {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (f : ℂ → E) (U : Set ℂ) : Prop := Complex.IsConservativeOn f U
abbrev PIsExactOnOf {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (f : ℂ → E) (U : Set ℂ) : Prop := Complex.IsExactOn f U
noncomputable abbrev PTorusIntegralOf {ι E : Type} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℂ E] (f : (ι → ℂ) → E) (c : ι → ℂ) (R : ι → ℝ) : E :=
  torusIntegral (fun z : Fin (Fintype.card ι) → ℂ => f (fun i => z (Fintype.equivFin ι i))) (fun k => c ((Fintype.equivFin ι).symm k)) (fun k => R ((Fintype.equivFin ι).symm k))
abbrev PTorusIntegrableOf {ι E : Type} [Fintype ι] [NormedAddCommGroup E] (f : (ι → ℂ) → E) (c : ι → ℂ) (R : ι → ℝ) : Prop :=
  TorusIntegrable (fun z : Fin (Fintype.card ι) → ℂ => f (fun i => z (Fintype.equivFin ι i))) (fun k => c ((Fintype.equivFin ι).symm k)) (fun k => R ((Fintype.equivFin ι).symm k))
/-- The finite type structure of a type with two projections is that of the product of the two
finite types: it has as many elements as the product. -/
abbrev IsProdFintypeOf {γ α β : Type} [Fintype γ] [Fintype α] [Fintype β] (_p₁ : γ → α) (_p₂ : γ → β) : Prop :=
  Fintype.card γ = Fintype.card α * Fintype.card β
theorem prod_fintype {α β : Type} [Fintype α] [Fintype β] :
    IsProdFintypeOf (fstOf (β := β) : α × β → α) (sndOf (α := α) : α × β → β) := Fintype.card_prod α β
/-- The decidable equality of a type with two projections is that of the pairs: two elements are
equal exactly where both components are. -/
abbrev IsProdDecEqOf {γ α β : Type} [DecidableEq γ] [DecidableEq α] [DecidableEq β] (p₁ : γ → α) (p₂ : γ → β) : Prop :=
  ∀ x y : γ, decide (x = y) = (decide (p₁ x = p₁ y) && decide (p₂ x = p₂ y))
theorem prod_decEq {α β : Type} [DecidableEq α] [DecidableEq β] :
    IsProdDecEqOf (fstOf (β := β) : α × β → α) (sndOf (α := α) : α × β → β) := by
  intro x y
  show decide (x = y) = (decide (x.1 = y.1) && decide (x.2 = y.2))
  simp [Prod.ext_iff]
abbrev kroneckerOf {γ α β R : Type} [Pairs α β γ] [Mul R] (A : SqMatrix α R) (B : SqMatrix β R) : SqMatrix γ R :=
  fun p q => Matrix.kronecker A B (@fstOf γ α β _ p, @sndOf γ α β _ p) (@fstOf γ α β _ q, @sndOf γ α β _ q)
abbrev kroneckerMapOf {γ α β R : Type} [Pairs α β γ] (f : R → R → R) (A : SqMatrix α R) (B : SqMatrix β R) : SqMatrix γ R :=
  fun p q => Matrix.kroneckerMap f A B (@fstOf γ α β _ p, @sndOf γ α β _ p) (@fstOf γ α β _ q, @sndOf γ α β _ q)
abbrev matVecOf {γ β α R : Type} [Pairs β α γ] (A : α → β → R) : γ → R :=
  fun p => Matrix.vec (Matrix.of A) (@fstOf γ β α _ p, @sndOf γ β α _ p)
abbrev blockDiagOf {γ α β R : Type} [Pairs α β γ] (C : SqMatrix γ R) (k : β) : SqMatrix α R :=
  Matrix.blockDiag (fun (p q : α × β) => C (@pairOf γ α β _ p.1 p.2) (@pairOf γ α β _ q.1 q.2)) k
abbrev IsBlockDiagonalOf {γ α β R : Type} [Pairs α β γ] [Zero R] [DecidableEq β] (C : SqMatrix γ R) : Prop :=
  ∀ p q : γ, C p q = Matrix.blockDiagonal (fun (k : β) (i j : α) => C (@pairOf γ α β _ i k) (@pairOf γ α β _ j k))
    (@fstOf γ α β _ p, @sndOf γ α β _ p) (@fstOf γ α β _ q, @sndOf γ α β _ q)
noncomputable abbrev equipartiteAdjOf {γ α β : Type} [Pairs α β γ] [Fintype α] [Fintype β] (p q : γ) : Prop :=
  (SimpleGraph.completeEquipartiteGraph (Fintype.card α) (Fintype.card β)).Adj
    (Fintype.equivFin α (@fstOf γ α β _ p), Fintype.equivFin β (@sndOf γ α β _ p))
    (Fintype.equivFin α (@fstOf γ α β _ q), Fintype.equivFin β (@sndOf γ α β _ q))
/-- A module `M` over an ordered commutative ring `R` with a chosen orientation for the index type
`ι` (Mathlib `Module.Oriented R M ι`), with `M` last. -/
abbrev ROrientedOf (ι R M : Type) [CommRing R] [PartialOrder R] [IsStrictOrderedRing R] [AddCommGroup M] [Module R M] : Type :=
  Module.Oriented R M ι
noncomputable abbrev IsPosOrientedOf {ι M R : Type} [Fintype ι] [DecidableEq ι] [CommRing R] [PartialOrder R] [IsStrictOrderedRing R]
    [AddCommGroup M] [Module R M] [ROrientedOf ι R M] (e : ι → M) : Prop :=
  ∃ h : LinearIndependent R e ∧ ⊤ ≤ Submodule.span R (Set.range e),
    (Module.Basis.mk h.1 h.2).orientation = Module.Oriented.positiveOrientation
/-- Four maps of commutative rings, `f : R → S`, `g : R → R'`, `h : S → S'` and `k : R' → S'`, are ring
homomorphisms with `h ∘ f = k ∘ g`, and with the algebras that they make the square is a pushout:
`S'` is the tensor product of `S` and `R'` over `R` (Mathlib `Algebra.IsPushout R S R' S'`). -/
abbrev IsAlgPushoutOf {R S R' S' : Type} [CommRing R] [CommRing S] [CommRing R'] [CommRing S']
    (f : R → S) (g : R → R') (h : S → S') (k : R' → S') : Prop :=
  ∃ (f' : R →+* S) (g' : R →+* R') (h' : S →+* S') (k' : R' →+* S') (_ : ⇑f' = f) (_ : ⇑g' = g) (_ : ⇑h' = h) (_ : ⇑k' = k)
    (hc : h'.comp f' = k'.comp g'),
    letI := f'.toAlgebra; letI := g'.toAlgebra; letI := h'.toAlgebra; letI := k'.toAlgebra
    letI : Algebra R S' := (k'.comp g').toAlgebra
    haveI : IsScalarTower R R' S' := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    haveI : IsScalarTower R S S' := IsScalarTower.of_algebraMap_eq (fun x => (RingHom.congr_fun hc x).symm)
    Algebra.IsPushout R S R' S'
abbrev ENormSMulOf (E K : Type) [NormedField K] [SeminormedAddCommGroup E] [Module K E] : Prop := ENormSMulClass K E
abbrev IsRegularNormedOf (R K : Type) [NontriviallyNormedField K] [NonUnitalNormedRing R] [NormedSpace K R] : Prop :=
  ∃ (_ : IsScalarTower K R R) (_ : SMulCommClass K R R), RegularNormedAlgebra K R
abbrev IsNondegQuadOf {M P R : Type} [CommRing R] [AddCommGroup M] [AddCommGroup P] [Module R M] [Module R P] (q : M → P) : Prop :=
  ∃ Q : QuadraticMap R M P, ⇑Q = q ∧ Q.Nondegenerate
abbrev CardGenSetsOf {κ α : Type} (S : Set κ) (g : Set (Set α)) (s : Set α) : Prop :=
  Filter.CardinalGenerateSets (c := Cardinal.mk S) g s
/-- The choosing map of a family given as one type that an element of the product of the members is
(Lean's dependent function): its value at `i` is the element of the member at `i`. -/
noncomputable abbrev famSectionOf {ι E : Type} [TypeFamilyOf ι E] (x : (i : ι) → famOf ι E i) : ι → E :=
  fun i => (famEquivOf ι E).symm ⟨i, x i⟩
class RMeasFamilyOf (ι E : Type) [TypeFamilyOf ι E] where
  str : ∀ i, MeasurableSpace (famOf ι E i)
instance RMeasFamilyOf.inst {ι E : Type} [TypeFamilyOf ι E] [RMeasFamilyOf ι E] (i : ι) : MeasurableSpace (famOf ι E i) :=
  RMeasFamilyOf.str i
abbrev IsMeasCylinderOf {ι E : Type} [TypeFamilyOf ι E] [RMeasFamilyOf ι E] (S : Set (ι → E)) : Prop :=
  {x : (i : ι) → famOf ι E i | famSectionOf x ∈ S} ∈ MeasureTheory.measurableCylinders (famOf ι E)
abbrev IsClosedCompactCylinderOf {ι E : Type} [TypeFamilyOf ι E] [TopFamilyOf ι E] (S : Set (ι → E)) : Prop :=
  {x : (i : ι) → famOf ι E i | famSectionOf x ∈ S} ∈ MeasureTheory.closedCompactCylinders (famOf ι E)
abbrev IsSquareCylinderOf {ι E : Type} [TypeFamilyOf ι E] (C : ι → Set (Set E)) (S : Set (ι → E)) : Prop :=
  {x : (i : ι) → famOf ι E i | famSectionOf x ∈ S} ∈
    MeasureTheory.squareCylinders (fun i => {A : Set (famOf ι E i) | (fun a => (famEquivOf ι E).symm ⟨i, a⟩) '' A ∈ C i})
abbrev DependsOnFamOf {ι E : Type} [TypeFamilyOf ι E] (S : Set (ι → E)) (J : Set ι) : Prop :=
  DependsOn (fun x : (i : ι) → famOf ι E i => famSectionOf x ∈ S) J
abbrev famPairingOf {γ M N ι : Type} [Pairs M N γ] (f : ι → M) (g : ι → N) : ι → γ :=
  fun i => @pairOf γ M N _ (Function.prod f g i).1 (Function.prod f g i).2
abbrev ContGenByOf {Y Z X ι : Type} [TopologicalSpace Y] [TopologicalSpace Z] [TypeFamilyOf ι X] [TopFamilyOf ι X]
    (S : Set X) (f : Y → Z) : Prop :=
  Topology.ContinuousGeneratedBy (fun i : {i : ι // ∃ x ∈ S, fibreIndexOf x = i} => famOf ι X i.1) f
/-- A type `F` whose elements are maps from `X` to `Y` (Mathlib `FunLike F X Y`), with `F` last. -/
abbrev RFunLikeOf (Y X F : Type) : Type := FunLike F X Y
abbrev ContinuousEvalOf {F X Y : Type} [RFunLikeOf Y X F] [TopologicalSpace F] [TopologicalSpace X] [TopologicalSpace Y] : Prop :=
  ContinuousEval F X Y
abbrev ContinuousEvalConstOf {F X Y : Type} [RFunLikeOf Y X F] [TopologicalSpace F] [TopologicalSpace Y] : Prop :=
  ContinuousEvalConst F X Y
/-- The partial order of a non-unital C*-algebra is a star order: the nonnegative elements are the
closure of the sums of elements `a^* a` (Mathlib `StarOrderedRing A`), as a property of the order. -/
class RStarOrderedOf (A : Type) [NonUnitalCStarAlgebra A] [PartialOrder A] : Prop where
  out : StarOrderedRing A
instance RStarOrderedOf.inst {A : Type} [NonUnitalCStarAlgebra A] [PartialOrder A] [h : RStarOrderedOf A] : StarOrderedRing A := h.out
abbrev CPMapClassOf {F A B : Type} [RFunLikeOf B A F] [NonUnitalCStarAlgebra A] [PartialOrder A] [RStarOrderedOf A]
    [NonUnitalCStarAlgebra B] [PartialOrder B] [RStarOrderedOf B] : Prop :=
  Nonempty (CompletelyPositiveMapClass F A B)
/-- A family of topological spaces over a topological space `B`, given as one topological type `E`, with a
chosen structure of a fibre bundle of fibre `F` (Mathlib `FiberBundle F E`, the topology of the total space
being that of `E`), with `E` last. -/
class RFiberBundleOf (F B E : Type) [TopologicalSpace F] [TopologicalSpace B] [TopologicalSpace E] [TypeFamilyOf B E] [TopFamilyOf B E] where
  str : @FiberBundle B F _ _ (famOf B E) (totalSpaceTopologyOf F B E) _
noncomputable abbrev bundleExtendOf {E B F : Type} [TopologicalSpace F] [TopologicalSpace B] [TopologicalSpace E] [TypeFamilyOf B E]
    [TopFamilyOf B E] [AddCommMonoidFamilyOf B E] [RFiberBundleOf F B E] (v : E) : B → E :=
  letI := totalSpaceTopologyOf F B E
  haveI : FiberBundle F (famOf B E) := RFiberBundleOf.str
  fun x' => (famEquivOf B E).symm ⟨x', FiberBundle.extend F (famEquivOf B E v).2 x'⟩
/-- A family of types `M` over a set `ι` with an addition, given as one type, with a chosen graded scalar
multiplication `A i → M j → M (i + j)` by another such family `A` (Mathlib `GradedMonoid.GSMul A M`), with
`M` last. -/
class RGSMulOf (A ι M : Type) [Add ι] [TypeFamilyOf ι A] [TypeFamilyOf ι M] where
  str : GradedMonoid.GSMul (famOf ι A) (famOf ι M)
noncomputable abbrev gsmulOf {M ι A : Type} [Add ι] [TypeFamilyOf ι A] [TypeFamilyOf ι M] [RGSMulOf A ι M] (m : M) (a : A) : M :=
  (famEquivOf ι M).symm ⟨(famEquivOf ι A a).1 +ᵥ (famEquivOf ι M m).1,
    @GradedMonoid.GSMul.smul ι ι (famOf ι A) (famOf ι M) _ RGSMulOf.str _ _ (famEquivOf ι A a).2 (famEquivOf ι M m).2⟩
/-- A topological space `H` with a chosen model with corners on the real normed space `E` (Mathlib `ModelWithCorners ℝ E H`, a structure, as the class of the model space over the space of its vectors: a statement about every `H` with the class is one about every model with corners). -/
class QCornerModel (E H : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] where
  model : ModelWithCorners ℝ E H
abbrev QManifoldBoundaryOf {M H E : Type} [TopologicalSpace M] [TopologicalSpace H] [ChartedSpace H M] [NormedAddCommGroup E] [NormedSpace ℝ E] [QCornerModel E H] : Set M := (QCornerModel.model (E := E) (H := H)).boundary M
abbrev QManifoldInteriorOf {M H E : Type} [TopologicalSpace M] [TopologicalSpace H] [ChartedSpace H M] [NormedAddCommGroup E] [NormedSpace ℝ E] [QCornerModel E H] : Set M := (QCornerModel.model (E := E) (H := H)).interior M
abbrev QLiftPropWithinAtOf {M N H : Type} [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace H] [ChartedSpace H M] [ChartedSpace H N] (P : (H → H) → Set H → H → Prop) (f : M → N) (s : Set M) (x : M) : Prop := ChartedSpace.LiftPropWithinAt P f s x
abbrev QLiftPropOnOf {M N H : Type} [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace H] [ChartedSpace H M] [ChartedSpace H N] (P : (H → H) → Set H → H → Prop) (f : M → N) (s : Set M) : Prop := ChartedSpace.LiftPropOn P f s
abbrev QLiftPropAtOf {M N H : Type} [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace H] [ChartedSpace H M] [ChartedSpace H N] (P : (H → H) → Set H → H → Prop) (f : M → N) (x : M) : Prop := ChartedSpace.LiftPropAt P f x
abbrev QLiftPropOf {M N H : Type} [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace H] [ChartedSpace H M] [ChartedSpace H N] (P : (H → H) → Set H → H → Prop) (f : M → N) : Prop := ChartedSpace.LiftProp P f
/-- A real normed space of finite dimension (Mathlib `FiniteDimensional ℝ E`), as a property of the normed space. -/
abbrev QFiniteDimReal (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] : Prop := FiniteDimensional ℝ E
noncomputable abbrev QIsPlotOf {E X : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [QFiniteDimReal E] [DiffeologicalSpace X] (p : E → X) : Prop := Diffeology.IsPlot (p ∘ (stdOrthonormalBasis ℝ E).repr.symm)
/-- A structure for the first-order language of graphs, with one binary relation (Mathlib `FirstOrder.Language.graph.Structure V`). -/
abbrev QGraphLangStructure (V : Type) : Type := FirstOrder.Language.graph.Structure V
/-- A structure for the language of graphs that is a model of the theory of simple graphs (Mathlib `V ⊨ FirstOrder.Language.Theory.simpleGraph`). -/
abbrev QSimpleGraphModel (V : Type) [QGraphLangStructure V] : Prop := FirstOrder.Language.Theory.Model V FirstOrder.Language.Theory.simpleGraph
abbrev QSimpleGraphOfStructure {V : Type} [QGraphLangStructure V] [QSimpleGraphModel V] : SimpleGraph V := FirstOrder.Language.simpleGraphOfStructure V
/-- A type with a structure for some first-order language (Mathlib `L.Structure M` for a language `L : FirstOrder.Language`, both chosen: a statement about every type with the class is one about every structure of every language, in the lowest universe). -/
class QFirstOrderStructure (M : Type) where
  lang : FirstOrder.Language.{0, 0}
  [str : lang.Structure M]
abbrev QMeetsDefinableOf {M : Type} [QFirstOrderStructure M] (s : Set M) : Prop := letI := QFirstOrderStructure.str (M := M); (QFirstOrderStructure.lang M).MeetsDefinable s
abbrev QIsocrystalOver {V k : Type} [AddCommGroup V] [CommRing k] : Prop := ∃ (p : ℕ) (_ : Fact p.Prime) (_ : CharP k p) (_ : PerfectRing k p), Nonempty (WittVector.Isocrystal p k V)
open Classical in
noncomputable abbrev QWittNthRemainderOf {k : Type} [CommRing k] (x y : ℝ → k) (n : ℝ) : k :=
  if h : (ringChar k).Prime then haveI := Fact.mk h; WittVector.nthRemainder (ringChar k) ⌊n⌋₊ (fun i => x i) (fun i => y i) else 0
open Classical in
noncomputable abbrev QFrobeniusRotationCoeffOf {k : Type} [Field k] [IsAlgClosed k] (x y : ℝ → k) (n : ℝ) : k :=
  if h : (ringChar k).Prime ∧ x 0 ≠ 0 ∧ y 0 ≠ 0 then haveI := Fact.mk h.1
    WittVector.frobeniusRotationCoeff (ringChar k) (a₁ := WittVector.mk (ringChar k) fun i => x i) (a₂ := WittVector.mk (ringChar k) fun i => y i) (by simpa using h.2.1) (by simpa using h.2.2) ⌊n⌋₊ else 0
open Classical in
noncomputable abbrev QChainTopCoeffOf {ι M R : Type} [AddCommGroup M] [CommRing R] [Module R M] (a : ι → M) (i j : ι) : ℝ :=
  if h : Finite ι ∧ CharZero R ∧ IsDomain R ∧ ∃ P : RootPairing ι R M (Module.Dual R M), P.IsCrystallographic ∧ ⇑P.root = a then
    haveI := h.1; haveI := h.2.1; haveI := h.2.2.1; haveI := h.2.2.2.choose_spec.1
    (h.2.2.2.choose.chainTopCoeff i j : ℝ) else 0
open Classical in
noncomputable abbrev QChainBotCoeffOf {ι M R : Type} [AddCommGroup M] [CommRing R] [Module R M] (a : ι → M) (i j : ι) : ℝ :=
  if h : Finite ι ∧ CharZero R ∧ IsDomain R ∧ ∃ P : RootPairing ι R M (Module.Dual R M), P.IsCrystallographic ∧ ⇑P.root = a then
    haveI := h.1; haveI := h.2.1; haveI := h.2.2.1; haveI := h.2.2.2.choose_spec.1
    (h.2.2.2.choose.chainBotCoeff i j : ℝ) else 0
open Classical in
noncomputable abbrev QChainTopIdxOf {ι M R : Type} [AddCommGroup M] [CommRing R] [Module R M] (a : ι → M) (i j : ι) : ι :=
  if h : Finite ι ∧ CharZero R ∧ IsDomain R ∧ ∃ P : RootPairing ι R M (Module.Dual R M), P.IsCrystallographic ∧ ⇑P.root = a then
    haveI := h.1; haveI := h.2.1; haveI := h.2.2.1; haveI := h.2.2.2.choose_spec.1
    h.2.2.2.choose.chainTopIdx i j else j
open Classical in
noncomputable abbrev QChainBotIdxOf {ι M R : Type} [AddCommGroup M] [CommRing R] [Module R M] (a : ι → M) (i j : ι) : ι :=
  if h : Finite ι ∧ CharZero R ∧ IsDomain R ∧ ∃ P : RootPairing ι R M (Module.Dual R M), P.IsCrystallographic ∧ ⇑P.root = a then
    haveI := h.1; haveI := h.2.1; haveI := h.2.2.1; haveI := h.2.2.2.choose_spec.1
    h.2.2.2.choose.chainBotIdx i j else j
/-- A type `E` of edge labels with a chosen multigraph on the vertices `V` (Mathlib `Graph V E`, a structure, as the class of the edges over the vertices: a statement about every `E` with the class is one about every multigraph). -/
class QMultigraphOver (V E : Type) where
  graph : Graph V E
abbrev QIncidenceSetOf {E V : Type} [QMultigraphOver V E] (x : V) : Set E := (QMultigraphOver.graph (V := V) (E := E)).incidenceSet x
abbrev QLoopSetOf {E V : Type} [QMultigraphOver V E] (x : V) : Set E := (QMultigraphOver.graph (V := V) (E := E)).loopSet x
open Classical in
noncomputable abbrev QIncOtherOf {E V : Type} [QMultigraphOver V E] (e : E) (x : V) : V :=
  if h : (QMultigraphOver.graph (V := V) (E := E)).Inc e x then h.other else x
/-- A type `W` identified with the type `α` with a zero adjoined (Mathlib `WithZero α`): every `WithZero α` is one, by the identity. -/
class QWithZeroOver (α W : Type) where
  equiv : W ≃ WithZero α
open Classical in
noncomputable abbrev QUnzeroOf {W α : Type} [QWithZeroOver α W] [Nonempty α] (x : W) : α :=
  if h : QWithZeroOver.equiv (α := α) x ≠ 0 then WithZero.unzero h else Classical.arbitrary α
abbrev QWithZeroCoeOf {W α : Type} [QWithZeroOver α W] (a : α) : W := (QWithZeroOver.equiv (α := α)).symm (a : WithZero α)
/-- A type `W` identified with the type `α` with a one adjoined (Mathlib `WithOne α`): every `WithOne α` is one, by the identity. -/
class QWithOneOver (α W : Type) where
  equiv : W ≃ WithOne α
open Classical in
noncomputable abbrev QUnoneOf {W α : Type} [QWithOneOver α W] [Nonempty α] (x : W) : α :=
  if h : QWithOneOver.equiv (α := α) x ≠ 1 then WithOne.unone h else Classical.arbitrary α
abbrev QWithOneCoeOf {W α : Type} [QWithOneOver α W] (a : α) : W := (QWithOneOver.equiv (α := α)).symm (a : WithOne α)
abbrev QOrthocentricSystemOf {P V : Type} [MetricSpace P] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddTorsor V P] (s : Set P) : Prop := EuclideanGeometry.OrthocentricSystem s
abbrev QConvexCombCommOf {X S R : Type} [Ring S] [PartialOrder S] [IsStrictOrderedRing S] [Ring R] [PartialOrder R] [IsStrictOrderedRing R] [Convexity.ConvexSpace S X] [Convexity.ConvexSpace R X] : Prop := Convexity.IsConvexCombComm R S X
abbrev QAffineConvexOf {P V R : Type} [Ring R] [PartialOrder R] [IsStrictOrderedRing R] [AddCommGroup V] [Module R V] [AddTorsor V P] [Convexity.ConvexSpace R P] : Prop := Convexity.IsAffineConvexSpace R V P
abbrev VTorsorQuotOf {α β : Type} [Group β] [Torsor β α] (p q : α) : β := p /ₛ q
abbrev VTorsorActOf {α β : Type} [Group β] [Torsor β α] (g : β) (p : α) : α := g • p
abbrev VAddOrbitOf {α β : Type} [AddMonoid β] [AddAction β α] (x : α) : Set α := AddAction.orbit β x
abbrev VIsAddBlockOf {α : Type} (β : Type) [AddMonoid β] [AddAction β α] (B : Set α) : Prop := AddAction.IsBlock β B
abbrev VAddFixedByOf {α β : Type} [AddMonoid β] [AddAction β α] (g : β) (_ : Set α) : Set α := AddAction.fixedBy α g
abbrev VNatPow (M : Type) : Type := Pow M ℕ
noncomputable abbrev VNatPowOf {α : Type} [VNatPow α] (a : α) (n : ℝ) : α := a ^ ⌊n⌋₊
noncomputable abbrev VResultantOf {α : Type} [CommRing α] (f g : Polynomial α) : α := Polynomial.resultant f g
noncomputable abbrev VPrimitiveRootsOf {α : Type} [CommRing α] [IsDomain α] (k : ℝ) : Set α := ↑(primitiveRoots ⌊k⌋₊ α)
abbrev VIsPrimitiveRootOf {α : Type} [CommMonoid α] (x : α) (n : ℝ) : Prop := IsPrimitiveRoot x ⌊n⌋₊
abbrev VIsRootOfUnityOf {α : Type} [CommMonoid α] (x : α) : Prop := ∃ n : ℕ, 0 < n ∧ x ^ n = 1
abbrev VGrowsPolynomiallyOf (f : ℝ → ℝ) : Prop := AkraBazziRecurrence.GrowsPolynomially f
noncomputable def VNoncommProdOf {ι M : Type} [Monoid M] (g : ι → M) (A : Set ι) : M := by
  classical exact if h : A.Finite ∧ A.Pairwise (fun i j => Commute (g i) (g j)) then h.1.toFinset.noncommProd g (by rw [Set.Finite.coe_toFinset]; exact h.2) else 1
noncomputable def VNoncommSumOf {ι M : Type} [AddMonoid M] (g : ι → M) (A : Set ι) : M := by
  classical exact if h : A.Finite ∧ A.Pairwise (fun i j => AddCommute (g i) (g j)) then h.1.toFinset.noncommSum g (by rw [Set.Finite.coe_toFinset]; exact h.2) else 0
noncomputable abbrev VPrimeFactorsOf {α : Type} [CommRing α] [NormalizationMonoid α] [UniqueFactorizationMonoid α] (a : α) : Set α := ↑(UniqueFactorizationMonoid.primeFactors a)
/-- `K` is a function field over `F`: a finite extension of the rational functions `F(t)`, for some
algebra structure of `F(t)` on `K` that has `F` in it (`FunctionField F K`). -/
class VFunctionFieldOf (β α : Type) [Field β] [Field α] : Prop where
  out : ∃ _ : Algebra (RatFunc β) α, FunctionField β α
abbrev VHeytingRegularOf {α : Type} [HeytingAlgebra α] (a : α) : Prop := Heyting.IsRegular a
abbrev VPseudocomplOf {α : Type} [HeytingAlgebra α] (a : α) : α := aᶜ
abbrev VIsTorsionPowersOf {R M : Type} [Ring R] [AddCommGroup M] [Module R M] (p : R) (_ : Set M) : Prop := Module.IsTorsion' M (Submonoid.powers p)
noncomputable abbrev VNsmulOf {α : Type} [AddMonoid α] (n : ℝ) (a : α) : α := ⌊n⌋₊ • a
noncomputable abbrev VZsmulOf {α : Type} [AddGroup α] (n : ℝ) (a : α) : α := ⌊n⌋ • a
noncomputable abbrev VZpowOf {α : Type} [Group α] (a : α) (n : ℝ) : α := a ^ ⌊n⌋
abbrev VOneLePartOf {α : Type} [Lattice α] [Group α] (a : α) : α := a⁺ᵐ
abbrev VLeOnePartOf {α : Type} [Lattice α] [Group α] (a : α) : α := a⁻ᵐ
abbrev WIsLindelofOf {α : Type} [TopologicalSpace α] (s : Set α) : Prop := IsLindelof s
abbrev WIsSigmaCompactOf {α : Type} [TopologicalSpace α] (s : Set α) : Prop := IsSigmaCompact s
abbrev WIsSimplyConnectedOf {α : Type} [TopologicalSpace α] (s : Set α) : Prop := IsSimplyConnected s
abbrev WIsTotallySeparatedOf {α : Type} [TopologicalSpace α] (s : Set α) : Prop := IsTotallySeparated s
abbrev WMatColOf {ι κ α : Type} (A : ι → κ → α) (j : κ) : ι → α := Matrix.col (Matrix.of A) j
abbrev WSqColOf {α ι : Type} (A : SqMatrix ι α) (j : ι) : ι → α := Matrix.col A j
abbrev WGraphOnOf {α β : Type} (f : α → β) (s : Set α) : α → β → Prop := fun a b => (a, b) ∈ Set.graphOn f s
abbrev WRegionBetweenOf {π α : Type} [Pairs α ℝ π] (f g : α → ℝ) (s : Set α) : Set π := fun p => (@fstOf π α ℝ _ p, @sndOf π α ℝ _ p) ∈ regionBetween f g s
noncomputable abbrev WIntFibOf (n : ℝ) : ℝ := (Int.fib ⌊n⌋ : ℝ)
noncomputable abbrev WIntGcdAOf (a b : ℝ) : ℝ := (Int.gcdA ⌊a⌋ ⌊b⌋ : ℝ)
noncomputable abbrev WIntGcdBOf (a b : ℝ) : ℝ := (Int.gcdB ⌊a⌋ ⌊b⌋ : ℝ)
noncomputable abbrev WPFMulHeight1Of {K : Type} [Field K] [Height.AdmissibleAbsValues K] (x : K) : ℝ := Height.mulHeight₁ x
noncomputable abbrev WPFLogHeight1Of {K : Type} [Field K] [Height.AdmissibleAbsValues K] (x : K) : ℝ := Height.logHeight₁ x
noncomputable abbrev WPFMulHeightOf {ι K : Type} [Field K] [Height.AdmissibleAbsValues K] (x : ι → K) : ℝ := Height.mulHeight x
noncomputable abbrev WPFLogHeightOf {ι K : Type} [Field K] [Height.AdmissibleAbsValues K] (x : ι → K) : ℝ := Height.logHeight x
noncomputable abbrev WPFTotalWeightOf {K : Type} [Field K] [Height.AdmissibleAbsValues K] (_ : Set K) : ℝ := (Height.totalWeight K : ℝ)
noncomputable abbrev WNFMulHeight1Of {K : Type} [Field K] [NumberField K] (x : K) : ℝ := Height.mulHeight₁ x
noncomputable abbrev WNFLogHeight1Of {K : Type} [Field K] [NumberField K] (x : K) : ℝ := Height.logHeight₁ x
noncomputable abbrev WNFMulHeightOf {ι K : Type} [Field K] [NumberField K] (x : ι → K) : ℝ := Height.mulHeight x
noncomputable abbrev WNFLogHeightOf {ι K : Type} [Field K] [NumberField K] (x : ι → K) : ℝ := Height.logHeight x
noncomputable abbrev WNFAbsMulHeightOf {K : Type} [Field K] [NumberField K] (x : K) : ℝ := NumberField.absMulHeight₁ x
noncomputable abbrev WNFAbsLogHeightOf {K : Type} [Field K] [NumberField K] (x : K) : ℝ := NumberField.absLogHeight₁ x
abbrev WIsHermitianRCOf {𝕜 ι : Type} [RCLike 𝕜] (A : SqMatrix ι 𝕜) : Prop := Matrix.IsHermitian A
open Classical in
noncomputable abbrev WHermEigenvalueOf {𝕜 ι : Type} [RCLike 𝕜] [Fintype ι] [DecidableEq ι] (A : SqMatrix ι 𝕜) (k : ℝ) : ℝ :=
  if h : Matrix.IsHermitian A ∧ 1 ≤ ⌊k⌋₊ ∧ ⌊k⌋₊ ≤ Fintype.card ι then
    h.1.eigenvalues₀ ⟨⌊k⌋₊ - 1, by have := h.2; omega⟩
  else 0
open Classical in
noncomputable abbrev WHermEigenvaluesOf {𝕜 ι : Type} [RCLike 𝕜] [Fintype ι] [DecidableEq ι] (A : SqMatrix ι 𝕜) (i : ι) : ℝ :=
  if h : Matrix.IsHermitian A then h.eigenvalues i else 0
abbrev WIsSymmetricOf {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (T : E → E) : Prop := ∃ h : IsLinearMap ℝ T, (IsLinearMap.mk' T h).IsSymmetric
open Classical in
noncomputable abbrev WSymmEigenvalueOf {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (T : E → E) (k : ℝ) : ℝ :=
  if h : FiniteDimensional ℝ E ∧ WIsSymmetricOf T ∧ 1 ≤ ⌊k⌋₊ ∧ ⌊k⌋₊ ≤ Module.finrank ℝ E then
    haveI := h.1
    h.2.1.choose_spec.eigenvalues rfl ⟨⌊k⌋₊ - 1, by have := h.2.2; omega⟩
  else 0
open Classical in
noncomputable abbrev WConformalFactorOf {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] (f : E → F) (x : E) : ℝ :=
  if h : ConformalAt f x then conformalFactorAt h else 0
open scoped ComplexOrder in
open Classical in
noncomputable abbrev WLDLLowerOf {𝕜 ι : Type} [RCLike 𝕜] [Fintype ι] [LinearOrder ι] (S : SqMatrix ι 𝕜) : SqMatrix ι 𝕜 :=
  letI : LocallyFiniteOrderBot ι := LocallyFiniteOrderBot.ofIic' ι (fun a => Finset.univ.filter (· ≤ a)) (by simp)
  if h : Matrix.PosDef S then LDL.lower h else 0
open scoped ComplexOrder in
open Classical in
noncomputable abbrev WLDLDiagOf {𝕜 ι : Type} [RCLike 𝕜] [Fintype ι] [LinearOrder ι] (S : SqMatrix ι 𝕜) : SqMatrix ι 𝕜 :=
  letI : LocallyFiniteOrderBot ι := LocallyFiniteOrderBot.ofIic' ι (fun a => Finset.univ.filter (· ≤ a)) (by simp)
  if h : Matrix.PosDef S then LDL.diag h else 0
/-- A type `F` whose elements are real functions on `α` through an injective coercion (Mathlib
`FunLike F α ℝ`): the test functions of a space of distributions, with `α` first, as a class over `α`. -/
abbrev WRealFunLikeOf (α F : Type) : Type := FunLike F α ℝ
abbrev WIsVanishingOnOf {F α : Type} [TopologicalSpace α] [WRealFunLikeOf α F] (T : F → ℝ) (s : Set α) : Prop := Distribution.IsVanishingOn T s
abbrev WDSupportOf {F α : Type} [TopologicalSpace α] [WRealFunLikeOf α F] (T : F → ℝ) : Set α := Distribution.dsupport T
/-- The modular forms of level one (for the image of `SL(2, ℤ)` in `GL(2, ℝ)`) of all integer weights,
as a constructor at a type, which the vocabulary uses at the real numbers: `Let $f$ be a level-one
modular form.` is a variable of `WLevelOneFormAt ℝ`, an integer `k` with a modular form of weight `k`. -/
abbrev WLevelOneFormAt (_ : Type) : Type :=
  Σ k : ℤ, ModularForm (MonoidHom.range (Matrix.SpecialLinearGroup.mapGL ℝ :
    Matrix.SpecialLinearGroup (Fin 2) ℤ →* Matrix.GeneralLinearGroup (Fin 2) ℝ)) k
abbrev WFormWeightOf (f : WLevelOneFormAt ℝ) : ℝ := (f.1 : ℝ)
open Classical in
noncomputable abbrev WFormCompletedLOf (f : WLevelOneFormAt ℝ) (s : ℂ) : ℂ := if h : 0 < f.1 then ModularForm.Λ h f.2 s else 0
open Classical in
noncomputable abbrev WFormLOf (f : WLevelOneFormAt ℝ) (s : ℂ) : ℂ := if h : 0 < f.1 then ModularForm.L h f.2 s else 0
noncomputable abbrev WDualFamilyOf {α : Type} (A : Set (Set α)) (X : Set α) : Set (Set (Set α)) :=
  by classical exact {C | ∃ D ∈ Finset.dualFamily (finsetsOf A) (finsetOf X), setsOf D = C}
abbrev WDiagonalOf {α ι : Type} [Zero α] [DecidableEq ι] (d : ι → α) : SqMatrix ι α := Matrix.diagonal d
abbrev WAnalyticOnOf {E F 𝕜 : Type} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] (f : E → F) (s : Set E) : Prop := AnalyticOn 𝕜 f s
abbrev WSSupOf {α : Type} [CompleteLattice α] (s : Set α) : α := sSup s
abbrev WSInfOf {α : Type} [CompleteLattice α] (s : Set α) : α := sInf s
/-! Batch Z: the devices of wave 1. `ZSubOf s d` is the substructure (of any `SetLike` type: subgroups,
ideals, submodules, …) whose set is `s`, and `d` where there is none; `ZFilOf 𝒜` is the filter whose sets are
`𝒜`, and `⊥` (the filter of all subsets) where there is none. Both are unique where they exist. -/
open Classical in
noncomputable def ZSubOf {S α : Type} [SetLike S α] (s : Set α) (d : S) : S :=
  if h : ∃ K : S, (K : Set α) = s then h.choose else d
theorem ZSubOf_coe {S α : Type} [SetLike S α] (K : S) (d : S) : ZSubOf (K : Set α) d = K := by
  have h : ∃ K' : S, (K' : Set α) = K := ⟨K, rfl⟩
  unfold ZSubOf; rw [dite_eq_left h]; exact SetLike.coe_injective h.choose_spec
open Classical in
noncomputable def ZFilOf {α : Type} (𝒜 : Set (Set α)) : Filter α :=
  if h : ∃ F : Filter α, F.sets = 𝒜 then h.choose else ⊥
theorem ZFilOf_sets {α : Type} (F : Filter α) : ZFilOf F.sets = F := by
  have h : ∃ G : Filter α, G.sets = F.sets := ⟨F, rfl⟩
  unfold ZFilOf; rw [dite_eq_left h]; exact Filter.filter_eq h.choose_spec
/-- `1` (`0`) lies in the set of a substructure: the form in which the claims state it (membership in a set of
the model that is the set of a substructure), for `apply`, which finds the substructure by unification. -/
theorem ZOneMem {S α : Type} [One α] [SetLike S α] [OneMemClass S α] (K : S) : (1 : α) ∈ (K : Set α) := one_mem K
theorem ZZeroMem {S α : Type} [Zero α] [SetLike S α] [ZeroMemClass S α] (K : S) : (0 : α) ∈ (K : Set α) := zero_mem K
abbrev ZIsFilterOf {α : Type} (𝒜 : Set (Set α)) : Prop := ∃ F : Filter α, F.sets = 𝒜
abbrev ZIsUltrafilterOf {α : Type} (𝒜 : Set (Set α)) : Prop := ∃ U : Ultrafilter α, (U : Filter α).sets = 𝒜
abbrev ZFilterNeBotOf {α : Type} (𝒜 : Set (Set α)) : Prop := ∃ F : Filter α, F.sets = 𝒜 ∧ F.NeBot
abbrev ZFilterIsCountablyGeneratedOf {α : Type} (𝒜 : Set (Set α)) : Prop := ∃ F : Filter α, F.sets = 𝒜 ∧ F.IsCountablyGenerated
abbrev ZCountableInterFilterOf {α : Type} (𝒜 : Set (Set α)) : Prop := ∃ F : Filter α, F.sets = 𝒜 ∧ CountableInterFilter F
abbrev ZFilterEventuallyEqOf {α β : Type} (𝒜 : Set (Set α)) (f : α → β) (g : α → β) : Prop := ∃ F : Filter α, F.sets = 𝒜 ∧ F.EventuallyEq f g
abbrev ZFilterEventuallyLEOf {α β : Type} [LE β] (𝒜 : Set (Set α)) (f : α → β) (g : α → β) : Prop := ∃ F : Filter α, F.sets = 𝒜 ∧ F.EventuallyLE f g
abbrev ZFilterEventuallyEqSetOf {α : Type} (𝒜 : Set (Set α)) (s : Set α) (t : Set α) : Prop := ∃ F : Filter α, F.sets = 𝒜 ∧ F.EventuallyEqSet s t
abbrev ZFilterEventuallySubsetOf {α : Type} (𝒜 : Set (Set α)) (s : Set α) (t : Set α) : Prop := ∃ F : Filter α, F.sets = 𝒜 ∧ F.EventuallySubset s t
abbrev ZFilterFrequentlyOf {α : Type} (𝒜 : Set (Set α)) (s : Set α) : Prop := ∃ F : Filter α, F.sets = 𝒜 ∧ ∃ᶠ x in F, x ∈ s
noncomputable abbrev ZFilterMapOf {α β : Type} (f : α → β) (𝒜 : Set (Set α)) : Set (Set β) := (Filter.map f (ZFilOf 𝒜)).sets
noncomputable abbrev ZFilterComapOf {α β : Type} (f : α → β) (𝒜 : Set (Set β)) : Set (Set α) := (Filter.comap f (ZFilOf 𝒜)).sets
abbrev ZFilterAtBotOf {α : Type} [Preorder α] : Set (Set α) := (Filter.atBot).sets
abbrev ZFilterCofiniteOf {α : Type} : Set (Set α) := (Filter.cofinite).sets
abbrev ZFilterCocompactOf {α : Type} [TopologicalSpace α] : Set (Set α) := (Filter.cocompact α).sets
abbrev ZBornologyCoboundedOf {α : Type} [MetricSpace α] : Set (Set α) := (Bornology.cobounded α).sets
abbrev ZNhdsSetOf {α : Type} [TopologicalSpace α] (s : Set α) : Set (Set α) := (nhdsSet s).sets
abbrev ZIsEntourageOf {α : Type} [UniformSpace α] (r : α → α → Prop) : Prop := {p : α × α | r p.1 p.2} ∈ uniformity α
abbrev ZFilterHasBasisOf {ι α : Type} (𝒜 : Set (Set α)) (p : Set ι) (s : ι → Set α) : Prop := ∃ F : Filter α, F.sets = 𝒜 ∧ F.HasBasis (fun i => i ∈ p) s
abbrev ZIsAddSubgroupOf {α : Type} [AddGroup α] (s : Set α) : Prop := ∃ K : AddSubgroup α, (K : Set α) = s
abbrev ZIsSubmonoidOf {α : Type} [Monoid α] (s : Set α) : Prop := ∃ K : Submonoid α, (K : Set α) = s
abbrev ZIsAddSubmonoidOf {α : Type} [AddMonoid α] (s : Set α) : Prop := ∃ K : AddSubmonoid α, (K : Set α) = s
abbrev ZAddSubgroupClosureOf {α : Type} [AddGroup α] (a : Set α) : Set α := ((AddSubgroup.closure a) : Set α)
abbrev ZAddSubgroupZmultiplesOf {α : Type} [AddGroup α] (a : α) : Set α := ((AddSubgroup.zmultiples a) : Set α)
abbrev ZSubmonoidClosureOf {α : Type} [Monoid α] (a : Set α) : Set α := ((Submonoid.closure a) : Set α)
abbrev ZAddSubmonoidClosureOf {α : Type} [AddMonoid α] (a : Set α) : Set α := ((AddSubmonoid.closure a) : Set α)
abbrev ZAlgebraAdjoinOf {α β : Type} [CommRing β] [Ring α] [Algebra β α] (a : Set α) : Set α := ((Algebra.adjoin β a) : Set α)
abbrev ZIntermediateFieldAdjoinOf {α β : Type} [Field β] [Field α] [Algebra β α] (a : Set α) : Set α := ((IntermediateField.adjoin β a) : Set α)
abbrev ZNonZeroDivisorsOf {α : Type} [MonoidWithZero α] : Set α := ((nonZeroDivisors α) : Set α)
abbrev ZMaximalIdealOf {α : Type} [CommRing α] [IsLocalRing α] : Set α := ((IsLocalRing.maximalIdeal α) : Set α)
abbrev ZUnitaryOf {α : Type} [Ring α] [StarRing α] : Set α := ((unitary α) : Set α)
abbrev ZSelfAdjointOf {α : Type} [Ring α] [StarRing α] : Set α := ((selfAdjoint α) : Set α)
abbrev ZAddSubgroupNormalOf {α : Type} [AddGroup α] (s : Set α) : Prop := ∃ K : AddSubgroup α, (K : Set α) = s ∧ K.Normal
abbrev ZIdealFGOf {α : Type} [CommRing α] (s : Set α) : Prop := ∃ K : Ideal α, (K : Set α) = s ∧ K.FG
abbrev ZSubmoduleFGOf {α β : Type} [Ring β] [AddCommGroup α] [Module β α] (s : Set α) : Prop := ∃ K : Submodule β α, (K : Set α) = s ∧ K.FG
abbrev ZIdealIsTwoSidedOf {α : Type} [Ring α] (s : Set α) : Prop := ∃ K : Ideal α, (K : Set α) = s ∧ K.IsTwoSided
abbrev ZOreSetOf {α : Type} [Monoid α] (s : Set α) : Prop := ∃ K : Submonoid α, (K : Set α) = s ∧ Nonempty (OreLocalization.OreSet K)
abbrev ZIsCartanSubalgebraOf {α β : Type} [CommRing β] [LieRing α] [LieAlgebra β α] (s : Set α) : Prop := ∃ K : LieSubalgebra β α, (K : Set α) = s ∧ K.IsCartanSubalgebra
abbrev ZHasOrthogonalProjectionOf {α : Type} [NormedAddCommGroup α] [InnerProductSpace ℝ α] (s : Set α) : Prop := ∃ K : Submodule ℝ α, (K : Set α) = s ∧ K.HasOrthogonalProjection
noncomputable abbrev ZAddRelIndexOf {α : Type} [AddGroup α] (k h : Set α) : ℝ := (((ZSubOf (S := AddSubgroup α) h (AddSubgroup.closure h))).relIndex (ZSubOf (S := AddSubgroup α) k (AddSubgroup.closure k)) : ℝ)
open Classical in
noncomputable abbrev ZIdealMapOf {α β : Type} [CommRing α] [CommRing β] (f : α → β) (s : Set α) : Set β :=
  if h : ∃ φ : α →+* β, ⇑φ = f then ((Ideal.map h.choose (ZSubOf (S := Ideal α) s (Ideal.span s))) : Set β) else (Ideal.span (f '' s) : Set β)
abbrev ZIsLocalizationOf {α β : Type} [CommRing β] [CommRing α] [Algebra β α] (M : Set β) : Prop := ∃ K : Submonoid β, (K : Set β) = M ∧ IsLocalization K α
open Classical in
noncomputable abbrev ZDomRestrictOf {α β : Type} (s : Set α) (f : α → β) : α → β := fun x => if h : x ∈ s then Set.domRestrict s f ⟨x, h⟩ else f x
abbrev ZSubrelOf {α : Type} (r : α → α → Prop) (s : Set α) : α → α → Prop := fun x y => ∃ (hx : x ∈ s) (hy : y ∈ s), Subrel r (· ∈ s) ⟨x, hx⟩ ⟨y, hy⟩
abbrev ZInduceOf {α : Type} (G : SimpleGraph α) (s : Set α) : SimpleGraph α := (G.induce s).spanningCoe
abbrev ZIsBoundedAboveUnderOf {α β : Type} [Preorder β] (𝒜 : Set (Set α)) (u : α → β) : Prop := ∃ F : Filter α, F.sets = 𝒜 ∧ F.IsBoundedUnder (· ≤ ·) u
abbrev ZIsBoundedBelowUnderOf {α β : Type} [Preorder β] (𝒜 : Set (Set α)) (u : α → β) : Prop := ∃ F : Filter α, F.sets = 𝒜 ∧ F.IsBoundedUnder (· ≥ ·) u
abbrev ZIsCoboundedAboveUnderOf {α β : Type} [Preorder β] (𝒜 : Set (Set α)) (u : α → β) : Prop := ∃ F : Filter α, F.sets = 𝒜 ∧ F.IsCoboundedUnder (· ≤ ·) u
abbrev ZIsCoboundedBelowUnderOf {α β : Type} [Preorder β] (𝒜 : Set (Set α)) (u : α → β) : Prop := ∃ F : Filter α, F.sets = 𝒜 ∧ F.IsCoboundedUnder (· ≥ ·) u
abbrev ZIsMaxFilterOf {α β : Type} [Preorder β] (𝒜 : Set (Set α)) (u : α → β) (x0 : α) : Prop := ∃ F : Filter α, F.sets = 𝒜 ∧ IsMaxFilter u F x0
abbrev ZIsMinFilterOf {α β : Type} [Preorder β] (𝒜 : Set (Set α)) (u : α → β) (x0 : α) : Prop := ∃ F : Filter α, F.sets = 𝒜 ∧ IsMinFilter u F x0
abbrev ZIsBoundedAboveUnderRealOf {α : Type} (𝒜 : Set (Set α)) (u : α → ℝ) : Prop := ∃ F : Filter α, F.sets = 𝒜 ∧ F.IsBoundedUnder (· ≤ ·) u
abbrev ZIsBoundedBelowUnderRealOf {α : Type} (𝒜 : Set (Set α)) (u : α → ℝ) : Prop := ∃ F : Filter α, F.sets = 𝒜 ∧ F.IsBoundedUnder (· ≥ ·) u
abbrev ZIsCoboundedAboveUnderRealOf {α : Type} (𝒜 : Set (Set α)) (u : α → ℝ) : Prop := ∃ F : Filter α, F.sets = 𝒜 ∧ F.IsCoboundedUnder (· ≤ ·) u
abbrev ZIsCoboundedBelowUnderRealOf {α : Type} (𝒜 : Set (Set α)) (u : α → ℝ) : Prop := ∃ F : Filter α, F.sets = 𝒜 ∧ F.IsCoboundedUnder (· ≥ ·) u
abbrev ZIsMaxFilterRealOf {α : Type} (𝒜 : Set (Set α)) (u : α → ℝ) (x0 : α) : Prop := ∃ F : Filter α, F.sets = 𝒜 ∧ IsMaxFilter u F x0
abbrev ZIsMinFilterRealOf {α : Type} (𝒜 : Set (Set α)) (u : α → ℝ) (x0 : α) : Prop := ∃ F : Filter α, F.sets = 𝒜 ∧ IsMinFilter u F x0
abbrev ZFilterEventuallyConstOf {α β : Type} (𝒜 : Set (Set α)) (u : α → β) : Prop := ∃ F : Filter α, F.sets = 𝒜 ∧ F.EventuallyConst u
abbrev ZFilterIsBoundedAboveOf {α : Type} [Preorder α] (𝒜 : Set (Set α)) : Prop := ∃ F : Filter α, F.sets = 𝒜 ∧ F.IsBounded (· ≤ ·)
abbrev ZFilterIsBoundedBelowOf {α : Type} [Preorder α] (𝒜 : Set (Set α)) : Prop := ∃ F : Filter α, F.sets = 𝒜 ∧ F.IsBounded (· ≥ ·)
abbrev ZFilterIsCoboundedAboveOf {α : Type} [Preorder α] (𝒜 : Set (Set α)) : Prop := ∃ F : Filter α, F.sets = 𝒜 ∧ F.IsCobounded (· ≤ ·)
abbrev ZFilterIsCoboundedBelowOf {α : Type} [Preorder α] (𝒜 : Set (Set α)) : Prop := ∃ F : Filter α, F.sets = 𝒜 ∧ F.IsCobounded (· ≥ ·)
abbrev ZClusterPtOf {α : Type} [TopologicalSpace α] (𝒜 : Set (Set α)) (x : α) : Prop := ∃ F : Filter α, F.sets = 𝒜 ∧ ClusterPt x F
abbrev ZMapClusterPtOf {ι α : Type} [TopologicalSpace α] (𝒜 : Set (Set ι)) (u : ι → α) (x : α) : Prop := ∃ F : Filter ι, F.sets = 𝒜 ∧ MapClusterPt x F u
abbrev ZCauchyOf {α : Type} [UniformSpace α] (𝒜 : Set (Set α)) : Prop := ∃ F : Filter α, F.sets = 𝒜 ∧ Cauchy F
abbrev ZFilterIsMeasurablyGeneratedOf {α : Type} [MeasurableSpace α] (𝒜 : Set (Set α)) : Prop := ∃ F : Filter α, F.sets = 𝒜 ∧ F.IsMeasurablyGenerated
abbrev ZFilterGenerateOf {α : Type} (𝒜 : Set (Set α)) : Set (Set α) := (Filter.generate 𝒜).sets
abbrev ZFilterCodiscreteOf {α : Type} [TopologicalSpace α] : Set (Set α) := (Filter.codiscrete α).sets
abbrev ZCodiscreteWithinOf {α : Type} [TopologicalSpace α] (s : Set α) : Set (Set α) := (Filter.codiscreteWithin s).sets
abbrev ZNhdsSetWithinOf {α : Type} [TopologicalSpace α] (s t : Set α) : Set (Set α) := (nhdsSetWithin s t).sets
noncomputable abbrev ZFilterKerOf {α : Type} (𝒜 : Set (Set α)) : Set α := Filter.ker (ZFilOf 𝒜)
noncomputable abbrev ZFilterSmallSetsOf {α : Type} (𝒜 : Set (Set α)) : Set (Set (Set α)) := (ZFilOf 𝒜).smallSets.sets
abbrev ZIsBigOWithRealOf {α : Type} (c : ℝ) (𝒜 : Set (Set α)) (f g : α → ℝ) : Prop := ∃ F : Filter α, F.sets = 𝒜 ∧ Asymptotics.IsBigOWith c F f g
abbrev ZTendstoUniformlyOf {ι α β : Type} [UniformSpace β] (𝒜 : Set (Set ι)) (u : ι → α → β) (f : α → β) : Prop := ∃ F : Filter ι, F.sets = 𝒜 ∧ TendstoUniformly u f F
abbrev ZTendstoUniformlyOnOf {ι α β : Type} [UniformSpace β] (𝒜 : Set (Set ι)) (u : ι → α → β) (f : α → β) (s : Set α) : Prop := ∃ F : Filter ι, F.sets = 𝒜 ∧ TendstoUniformlyOn u f F s
abbrev ZUniformCauchySeqOnOf {ι α β : Type} [UniformSpace β] (𝒜 : Set (Set ι)) (u : ι → α → β) (s : Set α) : Prop := ∃ F : Filter ι, F.sets = 𝒜 ∧ UniformCauchySeqOn u F s
abbrev ZSubringClosureOf {α : Type} [Ring α] (a : Set α) : Set α := ((Subring.closure a) : Set α)
abbrev ZSubsemiringClosureOf {α : Type} [Semiring α] (a : Set α) : Set α := ((Subsemiring.closure a) : Set α)
abbrev ZSubfieldClosureOf {α : Type} [Field α] (a : Set α) : Set α := ((Subfield.closure a) : Set α)
abbrev ZSubsemigroupClosureOf {α : Type} [Semigroup α] (a : Set α) : Set α := ((Subsemigroup.closure a) : Set α)
abbrev ZAddSubsemigroupClosureOf {α : Type} [AddSemigroup α] (a : Set α) : Set α := ((AddSubsemigroup.closure a) : Set α)
abbrev ZNonUnitalSubringClosureOf {α : Type} [NonUnitalRing α] (a : Set α) : Set α := ((NonUnitalSubring.closure a) : Set α)
abbrev ZNonUnitalSubsemiringClosureOf {α : Type} [NonUnitalSemiring α] (a : Set α) : Set α := ((NonUnitalSubsemiring.closure a) : Set α)
abbrev ZSubgroupNormalClosureOf {α : Type} [Group α] (a : Set α) : Set α := ((Subgroup.normalClosure a) : Set α)
abbrev ZLieSubalgebraLieSpanOf {α β : Type} [CommRing β] [LieRing α] [LieAlgebra β α] (a : Set α) : Set α := ((LieSubalgebra.lieSpan β α a) : Set α)
abbrev ZAddSubmonoidMultiplesOf {α : Type} [AddMonoid α] (a : α) : Set α := ((AddSubmonoid.multiples a) : Set α)
abbrev ZIsUnitSubmonoidOf {α : Type} [Monoid α] : Set α := ((IsUnit.submonoid α) : Set α)
abbrev ZAddSubgroupCenterOf {α : Type} [AddGroup α] : Set α := ((AddSubgroup.center α) : Set α)
abbrev ZNilradicalOf {α : Type} [CommRing α] : Set α := ((nilradical α) : Set α)
abbrev ZRingJacobsonOf {α : Type} [Ring α] : Set α := ((Ring.jacobson α) : Set α)
abbrev ZSkewAdjointOf {α : Type} [Ring α] [StarRing α] : Set α := ((skewAdjoint α) : Set α)
abbrev ZUpperCentralSeriesOf {α : Type} [Group α] (n : ℝ) : Set α := (Subgroup.upperCentralSeries α ⌊n⌋₊ : Set α)
abbrev ZAddSubgroupNormalizerOf {α : Type} [AddGroup α] (a : Set α) : Set α := ((AddSubgroup.normalizer a) : Set α)
abbrev ZAddSubgroupCentralizerOf {α : Type} [AddGroup α] (a : Set α) : Set α := ((AddSubgroup.centralizer a) : Set α)
abbrev ZFixingSubgroupOf {α β : Type} [Group β] [MulAction β α] (s : Set α) : Set β := (fixingSubgroup β s : Set β)
abbrev ZFixingAddSubgroupOf {α β : Type} [AddGroup β] [AddAction β α] (s : Set α) : Set β := (fixingAddSubgroup β s : Set β)
abbrev ZAddStabilizerOf {α β : Type} [AddGroup β] [AddAction β α] (x : α) : Set β := (AddAction.stabilizer β x : Set β)
abbrev ZAddSubgroupFiniteIndexOf {α : Type} [AddGroup α] (s : Set α) : Prop := ∃ K : AddSubgroup α, (K : Set α) = s ∧ K.FiniteIndex
abbrev ZSubgroupCharacteristicOf {α : Type} [Group α] (s : Set α) : Prop := ∃ K : Subgroup α, (K : Set α) = s ∧ K.Characteristic
abbrev ZAddSubgroupCharacteristicOf {α : Type} [AddGroup α] (s : Set α) : Prop := ∃ K : AddSubgroup α, (K : Set α) = s ∧ K.Characteristic
abbrev ZSubgroupCommensurableOf {α : Type} [Group α] (s t : Set α) : Prop := ∃ H K : Subgroup α, (H : Set α) = s ∧ (K : Set α) = t ∧ H.Commensurable K
abbrev ZSubgroupIsFiniteRelIndexOf {α : Type} [Group α] (s t : Set α) : Prop := ∃ H K : Subgroup α, (H : Set α) = s ∧ (K : Set α) = t ∧ H.IsFiniteRelIndex K
abbrev ZAddSubgroupIsFiniteRelIndexOf {α : Type} [AddGroup α] (s t : Set α) : Prop := ∃ H K : AddSubgroup α, (H : Set α) = s ∧ (K : Set α) = t ∧ H.IsFiniteRelIndex K
abbrev ZIdealIsRadicalOf {α : Type} [CommRing α] (s : Set α) : Prop := ∃ K : Ideal α, (K : Set α) = s ∧ K.IsRadical
abbrev ZSubmoduleCoFGOf {α β : Type} [Ring β] [AddCommGroup α] [Module β α] (s : Set α) : Prop := ∃ K : Submodule β α, (K : Set α) = s ∧ K.CoFG
abbrev ZSModEqOf {α β : Type} [Ring β] [AddCommGroup α] [Module β α] (U : Set α) (x y : α) : Prop := ∃ K : Submodule β α, (K : Set α) = U ∧ SModEq K x y
abbrev ZSubmoduleIsOrthoOf {α : Type} [NormedAddCommGroup α] [InnerProductSpace ℝ α] (U V : Set α) : Prop := ∃ K L : Submodule ℝ α, (K : Set α) = U ∧ (L : Set α) = V ∧ K.IsOrtho L
noncomputable abbrev ZSpanFinrankOf {α β : Type} [Ring β] [AddCommGroup α] [Module β α] (s : Set α) : ℝ := (((ZSubOf (S := Submodule β α) s (Submodule.span β s))).spanFinrank : ℝ)
noncomputable abbrev ZAnnihilatorOf {α β : Type} [CommRing β] [AddCommGroup α] [Module β α] (s : Set α) : Set β := (((ZSubOf (S := Submodule β α) s (Submodule.span β s))).annihilator : Set β)
abbrev ZSubgroupFGOf {α : Type} [Group α] (s : Set α) : Prop := ∃ K : Subgroup α, (K : Set α) = s ∧ K.FG
abbrev ZAddSubgroupFGOf {α : Type} [AddGroup α] (s : Set α) : Prop := ∃ K : AddSubgroup α, (K : Set α) = s ∧ K.FG
abbrev ZSubmonoidFGOf {α : Type} [Monoid α] (s : Set α) : Prop := ∃ K : Submonoid α, (K : Set α) = s ∧ K.FG
abbrev ZAddSubmonoidFGOf {α : Type} [AddMonoid α] (s : Set α) : Prop := ∃ K : AddSubmonoid α, (K : Set α) = s ∧ K.FG
abbrev ZSubalgebraFGOf {α β : Type} [CommRing β] [Ring α] [Algebra β α] (s : Set α) : Prop := ∃ K : Subalgebra β α, (K : Set α) = s ∧ K.FG
abbrev ZIdealFiniteHeightOf {α : Type} [CommRing α] (s : Set α) : Prop := ∃ K : Ideal α, (K : Set α) = s ∧ K.FiniteHeight
abbrev ZAddCommGroupTorsionOf {α : Type} [AddCommGroup α] : Set α := ((AddCommGroup.torsion α) : Set α)
abbrev ZIsAddUnitAddSubmonoidOf {α : Type} [AddMonoid α] : Set α := ((IsAddUnit.addSubmonoid α) : Set α)
abbrev ZNonZeroDivisorsLeftOf {α : Type} [MonoidWithZero α] : Set α := ((nonZeroDivisorsLeft α) : Set α)
abbrev ZNonZeroDivisorsRightOf {α : Type} [MonoidWithZero α] : Set α := ((nonZeroDivisorsRight α) : Set α)
abbrev ZDerivedSeriesOf {α : Type} [Group α] (n : ℝ) : Set α := (derivedSeries α ⌊n⌋₊ : Set α)
noncomputable abbrev ZSubgroupLowerCentralSeriesOf {α : Type} [Group α] (s : Set α) (n : ℝ) : Set α := ((ZSubOf (S := Subgroup α) s (Subgroup.closure s)).lowerCentralSeries ⌊n⌋₊ : Set α)
noncomputable abbrev ZAddSubgroupLowerCentralSeriesOf {α : Type} [AddGroup α] (s : Set α) (n : ℝ) : Set α := ((ZSubOf (S := AddSubgroup α) s (AddSubgroup.closure s)).lowerCentralSeries ⌊n⌋₊ : Set α)
abbrev ZAddSubgroupNormalClosureOf {α : Type} [AddGroup α] (a : Set α) : Set α := ((AddSubgroup.normalClosure a) : Set α)
abbrev ZSeparableClosureOf {α β : Type} [Field β] [Field α] [Algebra β α] : Set α := (separableClosure β α : Set α)
abbrev ZAlgebraicClosureOf {α β : Type} [Field β] [Field α] [Algebra β α] : Set α := (algebraicClosure β α : Set α)
abbrev ZIntegralClosureOf {α β : Type} [CommRing β] [CommRing α] [Algebra β α] : Set α := (integralClosure β α : Set α)
abbrev ZModuleJacobsonOf {α β : Type} [Ring β] [AddCommGroup α] [Module β α] : Set α := (Module.jacobson β α : Set α)
abbrev ZFilterCoclosedCompactOf {α : Type} [TopologicalSpace α] : Set (Set α) := (Filter.coclosedCompact α).sets
abbrev ZResidualOf {α : Type} [TopologicalSpace α] : Set (Set α) := (residual α).sets
abbrev ZFilterTotallyBoundedOf {α : Type} [UniformSpace α] (𝒜 : Set (Set α)) : Prop := ∃ F : Filter α, F.sets = 𝒜 ∧ F.TotallyBounded
abbrev ZFilterHasAntitoneBasisOf {ι α : Type} [Preorder ι] (𝒜 : Set (Set α)) (s : ι → Set α) : Prop := ∃ F : Filter α, F.sets = 𝒜 ∧ F.HasAntitoneBasis s
noncomputable abbrev ZFilterBlimsupOf {α : Type} (u : α → ℝ) (𝒜 : Set (Set α)) (s : Set α) : ℝ := Filter.blimsup u (ZFilOf 𝒜) (· ∈ s)
noncomputable abbrev ZFilterBliminfOf {α : Type} (u : α → ℝ) (𝒜 : Set (Set α)) (s : Set α) : ℝ := Filter.bliminf u (ZFilOf 𝒜) (· ∈ s)
noncomputable abbrev ZFilterLimsSupOf {α : Type} [ConditionallyCompleteLattice α] (𝒜 : Set (Set α)) : α := Filter.limsSup (ZFilOf 𝒜)
noncomputable abbrev ZFilterLimsInfOf {α : Type} [ConditionallyCompleteLattice α] (𝒜 : Set (Set α)) : α := Filter.limsInf (ZFilOf 𝒜)
abbrev ZIsUnramifiedAtOf {α β : Type} [CommRing β] [CommRing α] [Algebra β α] (s : Set α) : Prop := ∃ q : Ideal α, (q : Set α) = s ∧ ∃ _ : q.IsPrime, Algebra.IsUnramifiedAt β q
abbrev ZQuasiFiniteAtOf {α β : Type} [CommRing β] [CommRing α] [Algebra β α] (s : Set α) : Prop := ∃ q : Ideal α, (q : Set α) = s ∧ ∃ _ : q.IsPrime, Algebra.QuasiFiniteAt β q
abbrev ZAddCommutatorOf {α : Type} [AddGroup α] : Set α := ((addCommutator α) : Set α)
abbrev ZCommMonoidTorsionOf {α : Type} [CommMonoid α] : Set α := ((CommMonoid.torsion α) : Set α)
abbrev ZCommGroupTorsionOf {α : Type} [CommGroup α] : Set α := ((CommGroup.torsion α) : Set α)
abbrev ZAddCommMonoidAddTorsionOf {α : Type} [AddCommMonoid α] : Set α := ((AddCommMonoid.addTorsion α) : Set α)
abbrev ZLieRadicalOf {α β : Type} [CommRing β] [LieRing α] [LieAlgebra β α] : Set α := (LieAlgebra.radical β α : Set α)
noncomputable abbrev ZLieSubalgebraNormalizerOf {α β : Type} [CommRing β] [LieRing α] [LieAlgebra β α] (a : Set α) : Set α := ((((ZSubOf (S := LieSubalgebra β α) a (LieSubalgebra.lieSpan β α a))).normalizer) : Set α)
abbrev ZLieSubalgebraEngelOf {α β : Type} [CommRing β] [LieRing α] [LieAlgebra β α] (a : α) : Set α := ((LieSubalgebra.engel β a) : Set α)
abbrev ZSubmonoidCentralizerOf {α : Type} [Monoid α] (a : Set α) : Set α := ((Submonoid.centralizer a) : Set α)
noncomputable abbrev ZSubgroupNormalCoreOf {α : Type} [Group α] (a : Set α) : Set α := ((((ZSubOf (S := Subgroup α) a (Subgroup.closure a))).normalCore) : Set α)
noncomputable abbrev ZAddSubgroupNormalCoreOf {α : Type} [AddGroup α] (a : Set α) : Set α := ((((ZSubOf (S := AddSubgroup α) a (AddSubgroup.closure a))).normalCore) : Set α)
abbrev ZSubmoduleTorsionOf {α β : Type} [CommRing β] [AddCommGroup α] [Module β α] : Set α := (Submodule.torsion β α : Set α)
abbrev ZTorsionByOf {α β : Type} [CommRing β] [AddCommGroup α] [Module β α] (a : β) : Set α := (Submodule.torsionBy β α a : Set α)
abbrev ZTorsionBySetOf {α β : Type} [CommRing β] [AddCommGroup α] [Module β α] (s : Set β) : Set α := (Submodule.torsionBySet β α s : Set α)
abbrev ZTorsionOfOf {α β : Type} [CommRing β] [AddCommGroup α] [Module β α] (x : α) : Set β := (Ideal.torsionOf β α x : Set β)
abbrev ZIdealIsPrimaryOf {α : Type} [CommRing α] (s : Set α) : Prop := ∃ K : Ideal α, (K : Set α) = s ∧ K.IsPrimary
abbrev ZSubmoduleIsPrimaryOf {α β : Type} [CommRing β] [AddCommGroup α] [Module β α] (s : Set α) : Prop := ∃ K : Submodule β α, (K : Set α) = s ∧ K.IsPrimary
abbrev ZSubmoduleIsFullyInvariantOf {α β : Type} [Ring β] [AddCommGroup α] [Module β α] (s : Set α) : Prop := ∃ K : Submodule β α, (K : Set α) = s ∧ K.IsFullyInvariant
abbrev ZSubgroupIsFinitelyNormallyGeneratedOf {α : Type} [Group α] (s : Set α) : Prop := ∃ K : Subgroup α, (K : Set α) = s ∧ K.IsFinitelyNormallyGenerated
abbrev ZAddSubgroupIsFinitelyNormallyGeneratedOf {α : Type} [AddGroup α] (s : Set α) : Prop := ∃ K : AddSubgroup α, (K : Set α) = s ∧ K.IsFinitelyNormallyGenerated
abbrev ZAddSubgroupCommensurableOf {α : Type} [AddGroup α] (s t : Set α) : Prop := ∃ H K : AddSubgroup α, (H : Set α) = s ∧ (K : Set α) = t ∧ H.Commensurable K
noncomputable abbrev ZCardQuotOf {α β : Type} [Ring β] [AddCommGroup α] [Module β α] (s : Set α) : ℝ := (((ZSubOf (S := Submodule β α) s (Submodule.span β s))).cardQuot : ℝ)
abbrev ZIsEisensteinAtOf {α : Type} [CommRing α] (f : Polynomial α) (s : Set α) : Prop := ∃ P : Ideal α, (P : Set α) = s ∧ Polynomial.IsEisensteinAt f P
abbrev ZIsWeaklyEisensteinAtOf {α : Type} [CommRing α] (f : Polynomial α) (s : Set α) : Prop := ∃ P : Ideal α, (P : Set α) = s ∧ Polynomial.IsWeaklyEisensteinAt f P
noncomputable abbrev ZIdealUnderOf {α β : Type} [CommRing β] [CommRing α] [Algebra β α] (s : Set α) : Set β := (Ideal.under β (ZSubOf (S := Ideal α) s (Ideal.span s)) : Set β)
abbrev ZIdealLiesOverOf {α β : Type} [CommRing β] [CommRing α] [Algebra β α] (s : Set α) (t : Set β) : Prop := ∃ (P : Ideal α) (p : Ideal β), (P : Set α) = s ∧ (p : Set β) = t ∧ P.LiesOver p
noncomputable abbrev ZAlgebraMapSubmonoidOf {α β : Type} [CommRing β] [CommRing α] [Algebra β α] (s : Set β) : Set α := (Algebra.algebraMapSubmonoid α (ZSubOf (S := Submonoid β) s (Submonoid.closure s)) : Set α)
abbrev ZFilterSubsingletonOf {α : Type} (𝒜 : Set (Set α)) : Prop := ∃ F : Filter α, F.sets = 𝒜 ∧ F.Subsingleton
abbrev ZFilterCoLindelofOf {α : Type} [TopologicalSpace α] : Set (Set α) := (Filter.coLindelof α).sets
abbrev ZIsExtrFilterOf {α β : Type} [Preorder β] (𝒜 : Set (Set α)) (u : α → β) (x0 : α) : Prop := ∃ F : Filter α, F.sets = 𝒜 ∧ IsExtrFilter u F x0
abbrev ZIsExtrFilterRealOf {α : Type} (𝒜 : Set (Set α)) (u : α → ℝ) (x0 : α) : Prop := ∃ F : Filter α, F.sets = 𝒜 ∧ IsExtrFilter u F x0
abbrev ZBoundedAtFilterRealOf {α : Type} (𝒜 : Set (Set α)) (u : α → ℝ) : Prop := ∃ F : Filter α, F.sets = 𝒜 ∧ F.BoundedAtFilter u
abbrev ZZeroAtFilterRealOf {α : Type} (𝒜 : Set (Set α)) (u : α → ℝ) : Prop := ∃ F : Filter α, F.sets = 𝒜 ∧ F.ZeroAtFilter u
abbrev ZFilterHasCountableBasisOf {ι α : Type} (𝒜 : Set (Set α)) (p : Set ι) (s : ι → Set α) : Prop := ∃ F : Filter α, F.sets = 𝒜 ∧ F.HasCountableBasis (fun i => i ∈ p) s
abbrev ZTendstoLocallyUniformlyOf {ι α β : Type} [UniformSpace β] [TopologicalSpace α] (𝒜 : Set (Set ι)) (u : ι → α → β) (f : α → β) : Prop := ∃ F : Filter ι, F.sets = 𝒜 ∧ TendstoLocallyUniformly u f F
abbrev ZTendstoLocallyUniformlyOnOf {ι α β : Type} [UniformSpace β] [TopologicalSpace α] (𝒜 : Set (Set ι)) (u : ι → α → β) (f : α → β) (s : Set α) : Prop := ∃ F : Filter ι, F.sets = 𝒜 ∧ TendstoLocallyUniformlyOn u f F s
abbrev ZSubmoduleIsTopComplOf {α β : Type} [Ring β] [TopologicalSpace α] [AddCommGroup α] [Module β α] (s t : Set α) : Prop := ∃ K L : Submodule β α, (K : Set α) = s ∧ (L : Set α) = t ∧ K.IsTopCompl L
abbrev ZSubmoduleClosedComplementedOf {α β : Type} [Ring β] [TopologicalSpace α] [AddCommGroup α] [Module β α] (s : Set α) : Prop := ∃ K : Submodule β α, (K : Set α) = s ∧ K.ClosedComplemented
noncomputable abbrev ZRamificationIdxOf {α β : Type} [CommRing β] [CommRing α] [Algebra β α] (s : Set α) : ℝ := ((Ideal.ramificationIdx (ZSubOf (S := Ideal α) s (Ideal.span s)) β : ℕ) : ℝ)
noncomputable abbrev ZInertiaDegOf {α β : Type} [CommRing β] [CommRing α] [Algebra β α] (s : Set α) : ℝ := ((Ideal.inertiaDeg (ZSubOf (S := Ideal α) s (Ideal.span s)) β : ℕ) : ℝ)
noncomputable abbrev ZRamificationIdxPrimeOf {α β : Type} [CommRing β] [CommRing α] [Algebra β α] (p : Set β) (s : Set α) : ℝ := ((Ideal.ramificationIdx' (ZSubOf (S := Ideal β) p (Ideal.span p)) (ZSubOf (S := Ideal α) s (Ideal.span s)) : ℕ) : ℝ)
noncomputable abbrev ZSubmoduleColonOf {α β : Type} [CommRing β] [AddCommGroup α] [Module β α] (s t : Set α) : Set β := (((ZSubOf (S := Submodule β α) s (Submodule.span β s))).colon t : Set β)
abbrev ZUnitSphereOf {α : Type} [NormedDivisionRing α] : Set α := ((Submonoid.unitSphere α) : Set α)
abbrev ZLieAlgebraCenterOf {α β : Type} [CommRing β] [LieRing α] [LieAlgebra β α] : Set α := ((LieAlgebra.center β α) : Set α)
abbrev ZLieDerivedSeriesOf {α β : Type} [CommRing β] [LieRing α] [LieAlgebra β α] (n : ℝ) : Set α := (LieAlgebra.derivedSeries β α ⌊n⌋₊ : Set α)
abbrev ZAddUpperCentralSeriesOf {α : Type} [AddGroup α] (n : ℝ) : Set α := (AddSubgroup.upperCentralSeries α ⌊n⌋₊ : Set α)
noncomputable abbrev ZSubmonoidleftInvOf {α : Type} [Monoid α] (a : Set α) : Set α := ((((ZSubOf (S := Submonoid α) a (Submonoid.closure a))).leftInv) : Set α)
noncomputable abbrev ZAddSubmonoidleftNegOf {α : Type} [AddMonoid α] (a : Set α) : Set α := ((((ZSubOf (S := AddSubmonoid α) a (AddSubmonoid.closure a))).leftNeg) : Set α)
abbrev ZIsLocalizationMapOf {α β : Type} [CommMonoid α] [CommMonoid β] (s : Set α) (f : α → β) : Prop := ∃ K : Submonoid α, (K : Set α) = s ∧ K.IsLocalizationMap f
abbrev ZAddOreSetOf {α : Type} [AddMonoid α] (s : Set α) : Prop := ∃ K : AddSubmonoid α, (K : Set α) = s ∧ Nonempty (AddOreLocalization.AddOreSet K)
abbrev ZIsZLatticeOf {α : Type} [NormedAddCommGroup α] [NormedSpace ℝ α] (s : Set α) : Prop := ∃ L : Submodule ℤ α, (L : Set α) = s ∧ ∃ _ : DiscreteTopology L, IsZLattice ℝ L
abbrev ZValuativePosSubmonoidOf {α : Type} [CommRing α] [ValuativeRel α] : Set α := (ValuativeRel.posSubmonoid α : Set α)
abbrev ZMatrixUnitaryOf {α ι : Type} [CommRing α] [StarRing α] [Fintype ι] [DecidableEq ι] (A : SqMatrix ι α) : Prop := A ∈ Matrix.unitaryGroup ι α
abbrev ZFiniteAtFilterOf {α : Type} [MeasurableSpace α] (μ : MeasureTheory.Measure α) (𝒜 : Set (Set α)) : Prop := ∃ F : Filter α, F.sets = 𝒜 ∧ μ.FiniteAtFilter F
abbrev ZAECoverOf {ι α : Type} [MeasurableSpace α] (μ : MeasureTheory.Measure α) (𝒜 : Set (Set ι)) (s : ι → Set α) : Prop := ∃ F : Filter ι, F.sets = 𝒜 ∧ MeasureTheory.AECover μ F s
abbrev ZIntegrableAtFilterOf {α : Type} [MeasurableSpace α] (μ : MeasureTheory.Measure α) (𝒜 : Set (Set α)) (f : α → ℝ) : Prop := ∃ F : Filter α, F.sets = 𝒜 ∧ MeasureTheory.IntegrableAtFilter f F μ
abbrev ZStronglyMeasurableAtFilterOf {α : Type} [MeasurableSpace α] (μ : MeasureTheory.Measure α) (𝒜 : Set (Set α)) (f : α → ℝ) : Prop := ∃ F : Filter α, F.sets = 𝒜 ∧ StronglyMeasurableAtFilter f F μ
abbrev ZTendstoInMeasureRealOf {ι α : Type} [MeasurableSpace α] (μ : MeasureTheory.Measure α) (𝒜 : Set (Set ι)) (u : ι → α → ℝ) (f : α → ℝ) : Prop := ∃ F : Filter ι, F.sets = 𝒜 ∧ MeasureTheory.TendstoInMeasure μ u F f
abbrev ZIsAdicCompleteOf {α β : Type} [CommRing β] [AddCommGroup α] [Module β α] (I : Set β) : Prop := ∃ J : Ideal β, (J : Set β) = I ∧ IsAdicComplete J α
abbrev ZIsHausdorffOf {α β : Type} [CommRing β] [AddCommGroup α] [Module β α] (I : Set β) : Prop := ∃ J : Ideal β, (J : Set β) = I ∧ IsHausdorff J α
abbrev ZIsPrecompleteOf {α β : Type} [CommRing β] [AddCommGroup α] [Module β α] (I : Set β) : Prop := ∃ J : Ideal β, (J : Set β) = I ∧ IsPrecomplete J α
abbrev ZIsLocalizationAtPrimeOf {α β : Type} [CommRing β] [CommRing α] [Algebra β α] (I : Set β) : Prop := ∃ J : Ideal β, (J : Set β) = I ∧ ∃ _ : J.IsPrime, IsLocalization.AtPrime α J
abbrev ZIsAssociatedPrimeOf {α β : Type} [CommRing β] [AddCommGroup α] [Module β α] (I : Set β) : Prop := ∃ J : Ideal β, (J : Set β) = I ∧ IsAssociatedPrime J α
abbrev ZIdealIsPrimeAsOf {α : Type} [CommRing α] (s : Set α) : Prop := ∃ K : Ideal α, (K : Set α) = s ∧ K.IsPrime
abbrev ZAddSubmonoidNonnegOf {α : Type} [AddCommMonoid α] [PartialOrder α] [IsOrderedAddMonoid α] : Set α := ((AddSubmonoid.nonneg α) : Set α)
abbrev ZRingSubgroupsBasisOf {ι α : Type} [Ring α] (s : ι → Set α) : Prop := ∃ B : ι → AddSubgroup α, (∀ i, (B i : Set α) = s i) ∧ RingSubgroupsBasis B
abbrev ZMeasureCofiniteOf {α : Type} [MeasurableSpace α] (μ : MeasureTheory.Measure α) : Set (Set α) := μ.cofinite.sets
noncomputable abbrev ZFilterLimOf {α : Type} [TopologicalSpace α] [Nonempty α] (𝒜 : Set (Set α)) : α := Filter.lim (ZFilOf 𝒜)
abbrev ZFilterCoclosedLindelofOf {α : Type} [TopologicalSpace α] : Set (Set α) := (Filter.coclosedLindelof α).sets
abbrev ZIdealIsLocalOf {α : Type} [CommRing α] (s : Set α) : Prop := ∃ K : Ideal α, (K : Set α) = s ∧ K.IsLocal
abbrev ZAddSubmonoidIsPointedOf {α : Type} [AddGroup α] (s : Set α) : Prop := ∃ K : AddSubmonoid α, (K : Set α) = s ∧ K.IsPointed
abbrev ZSubmonoidIsMulPointedOf {α : Type} [Group α] (s : Set α) : Prop := ∃ K : Submonoid α, (K : Set α) = s ∧ K.IsMulPointed
noncomputable abbrev ZAddSubmonoidSupportOf {α : Type} [AddGroup α] (a : Set α) : Set α := ((((ZSubOf (S := AddSubmonoid α) a (AddSubmonoid.closure a))).support) : Set α)
noncomputable abbrev ZSubmonoidMulSupportOf {α : Type} [Group α] (a : Set α) : Set α := ((((ZSubOf (S := Submonoid α) a (Submonoid.closure a))).mulSupport) : Set α)
noncomputable abbrev ZCommensuratorOf {α : Type} [Group α] (a : Set α) : Set α := ((Subgroup.Commensurable.commensurator ((ZSubOf (S := Subgroup α) a (Subgroup.closure a)))) : Set α)
abbrev ZMatrixSpecialUnitaryOf {α ι : Type} [CommRing α] [StarRing α] [Fintype ι] [DecidableEq ι] (A : SqMatrix ι α) : Prop := A ∈ Matrix.specialUnitaryGroup ι α
/-- The functors from a category `C` to a category `D` of an article: the sort that `Let $F\colon C\to D$
be a functor.` binds (Mathlib `C ⥤ D`). -/
abbrev UFunctorOf (C D : Type) [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] : Type := CategoryTheory.Functor C D
abbrev UFunctorObjOf {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] (F : UFunctorOf C D) (X : C) : D := F.obj X
abbrev UFunctorMapOf {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] {X Y : C} (F : UFunctorOf C D) (f : X ⟶ Y) : F.obj X ⟶ F.obj Y := F.map f
abbrev UFunctorIdOf {C : Type} [Leanify.Types.SmallCategory C] (_ : Set C) : UFunctorOf C C := CategoryTheory.Functor.id C
abbrev UFunctorCompOf {C D E : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] [Leanify.Types.SmallCategory E] (G : UFunctorOf D E) (F : UFunctorOf C D) : UFunctorOf C E := CategoryTheory.Functor.comp F G
abbrev UFullOf {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] (F : UFunctorOf C D) : Prop := F.Full
abbrev UFaithfulOf {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] (F : UFunctorOf C D) : Prop := F.Faithful
abbrev UFullyFaithfulOf {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] (F : UFunctorOf C D) : Prop := Nonempty F.FullyFaithful
abbrev UEssSurjOf {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] (F : UFunctorOf C D) : Prop := F.EssSurj
abbrev UIsEquivalenceOf {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] (F : UFunctorOf C D) : Prop := F.IsEquivalence
abbrev UReflectsIsosOf {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] (F : UFunctorOf C D) : Prop := F.ReflectsIsomorphisms
abbrev UPreservesMonosOf {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] (F : UFunctorOf C D) : Prop := F.PreservesMonomorphisms
abbrev UPreservesEpisOf {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] (F : UFunctorOf C D) : Prop := F.PreservesEpimorphisms
abbrev UReflectsMonosOf {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] (F : UFunctorOf C D) : Prop := F.ReflectsMonomorphisms
abbrev UReflectsEpisOf {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] (F : UFunctorOf C D) : Prop := F.ReflectsEpimorphisms
abbrev UPreservesZeroOf {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] [CategoryTheory.Limits.HasZeroMorphisms C] [CategoryTheory.Limits.HasZeroMorphisms D] (F : UFunctorOf C D) : Prop := F.PreservesZeroMorphisms
abbrev UAdditiveOf {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] [CategoryTheory.Preadditive C] [CategoryTheory.Preadditive D] (F : UFunctorOf C D) : Prop := F.Additive
abbrev UFinalOf {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] (F : UFunctorOf C D) : Prop := F.Final
abbrev UInitialOf {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] (F : UFunctorOf C D) : Prop := F.Initial
abbrev UIsLeftAdjointOf {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] (F : UFunctorOf C D) : Prop := F.IsLeftAdjoint
abbrev UIsRightAdjointOf {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] (F : UFunctorOf C D) : Prop := F.IsRightAdjoint
abbrev UHasLimitOf {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] (F : UFunctorOf C D) : Prop := CategoryTheory.Limits.HasLimit F
abbrev UHasColimitOf {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] (F : UFunctorOf C D) : Prop := CategoryTheory.Limits.HasColimit F
abbrev UPreservesFiniteLimitsOf {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] (F : UFunctorOf C D) : Prop := CategoryTheory.Limits.PreservesFiniteLimits F
abbrev UPreservesFiniteColimitsOf {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] (F : UFunctorOf C D) : Prop := CategoryTheory.Limits.PreservesFiniteColimits F
abbrev UPreservesLimitsOf {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] (F : UFunctorOf C D) : Prop := CategoryTheory.Limits.PreservesLimitsOfSize.{0, 0} F
abbrev UPreservesColimitsOf {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] (F : UFunctorOf C D) : Prop := CategoryTheory.Limits.PreservesColimitsOfSize.{0, 0} F
abbrev UReflectsLimitsOf {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] (F : UFunctorOf C D) : Prop := CategoryTheory.Limits.ReflectsLimitsOfSize.{0, 0} F
abbrev UReflectsColimitsOf {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] (F : UFunctorOf C D) : Prop := CategoryTheory.Limits.ReflectsColimitsOfSize.{0, 0} F
abbrev UPreservesFiniteProductsOf {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] (F : UFunctorOf C D) : Prop := CategoryTheory.Limits.PreservesFiniteProducts F
abbrev UPreservesFiniteCoproductsOf {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] (F : UFunctorOf C D) : Prop := CategoryTheory.Limits.PreservesFiniteCoproducts F
abbrev UPreservesFilteredColimitsOf {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] (F : UFunctorOf C D) : Prop := CategoryTheory.Limits.PreservesFilteredColimitsOfSize.{0, 0} F
abbrev UReflectsFiniteLimitsOf {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] (F : UFunctorOf C D) : Prop := CategoryTheory.Limits.ReflectsFiniteLimits F
abbrev UAssociatorOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.MonoidalCategory C] (X Y Z : C) := (CategoryTheory.MonoidalCategoryStruct.associator X Y Z).hom
abbrev ULeftUnitorOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.MonoidalCategory C] (X : C) := (CategoryTheory.MonoidalCategoryStruct.leftUnitor X).hom
abbrev URightUnitorOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.MonoidalCategory C] (X : C) := (CategoryTheory.MonoidalCategoryStruct.rightUnitor X).hom
abbrev UBraidingOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.MonoidalCategory C] [CategoryTheory.BraidedCategory C] (X Y : C) := (CategoryTheory.BraidedCategory.braiding X Y).hom
noncomputable abbrev UProdBraidingOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasBinaryProducts C] (X Y : C) := (CategoryTheory.Limits.prod.braiding X Y).hom
/-- A category `O` with the objects and the morphisms of a category `C` reversed, given by functors
to and from Mathlib's `Cᵒᵖ`. The reading binds `C^{\mathrm{op}}` as a type of the article with this
class (`Doc.newOpposite`), and the translator states it as `Cᵒᵖ` itself (`uop_built`), where the
functors are identities. -/
class UOppositeOf (C : Type) [Leanify.Types.SmallCategory C] (O : Type) [Leanify.Types.SmallCategory O] where
  toOp : CategoryTheory.Functor O Cᵒᵖ
  ofOp : CategoryTheory.Functor Cᵒᵖ O
/-- Mathlib's opposite of a small category is small. -/
instance USmallOpposite (C : Type) [Leanify.Types.SmallCategory C] : Leanify.Types.SmallCategory Cᵒᵖ where
  toCategory := CategoryTheory.Category.opposite
/-- Mathlib's `Cᵒᵖ` is the opposite of `C`. -/
@[reducible] instance UOppositeOf.instOp (C : Type) [Leanify.Types.SmallCategory C] : UOppositeOf C Cᵒᵖ :=
  ⟨CategoryTheory.Functor.id _, CategoryTheory.Functor.id _⟩
/-- The type `O` is the opposite of `C`: its functors to and from `Cᵒᵖ` are inverse to each other. -/
abbrev UIsOppositeOf (O C : Type) [Leanify.Types.SmallCategory O] [Leanify.Types.SmallCategory C] [UOppositeOf C O] : Prop :=
  CategoryTheory.Functor.comp (UOppositeOf.ofOp (C := C) (O := O)) UOppositeOf.toOp = CategoryTheory.Functor.id _ ∧
    CategoryTheory.Functor.comp (UOppositeOf.toOp (C := C) (O := O)) UOppositeOf.ofOp = CategoryTheory.Functor.id _
theorem uop_built {C : Type} [Leanify.Types.SmallCategory C] : UIsOppositeOf Cᵒᵖ C := ⟨rfl, rfl⟩
abbrev UOpObjOf {O C : Type} [Leanify.Types.SmallCategory O] [Leanify.Types.SmallCategory C] [UOppositeOf C O] (X : C) : O := (UOppositeOf.ofOp (C := C)).obj (Opposite.op X)
abbrev UUnopObjOf {O C : Type} [Leanify.Types.SmallCategory O] [Leanify.Types.SmallCategory C] [UOppositeOf C O] (Y : O) : C := ((UOppositeOf.toOp (C := C)).obj Y).unop
abbrev UHomOpOf {O C : Type} [Leanify.Types.SmallCategory O] [Leanify.Types.SmallCategory C] [UOppositeOf C O] {X Y : C} (f : X ⟶ Y) : UOpObjOf (O := O) Y ⟶ UOpObjOf X := (UOppositeOf.ofOp (C := C)).map f.op
abbrev UHomUnopOf {O C : Type} [Leanify.Types.SmallCategory O] [Leanify.Types.SmallCategory C] [UOppositeOf C O] {X Y : O} (g : X ⟶ Y) : UUnopObjOf (C := C) Y ⟶ UUnopObjOf X := ((UOppositeOf.toOp (C := C)).map g).unop
abbrev UFunctorOpOf {Cop Dop C D : Type} [Leanify.Types.SmallCategory Cop] [Leanify.Types.SmallCategory Dop] [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] [UOppositeOf C Cop] [UOppositeOf D Dop] (F : UFunctorOf C D) : UFunctorOf Cop Dop := CategoryTheory.Functor.comp (UOppositeOf.toOp (C := C)) (CategoryTheory.Functor.comp F.op (UOppositeOf.ofOp (C := D)))
/-- The functors between two small categories make a small category (Mathlib `Functor.category`): its
morphisms are the natural transformations. -/
instance USmallFunctor (C D : Type) [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] :
    Leanify.Types.SmallCategory (UFunctorOf C D) where
  toCategory := CategoryTheory.Functor.category

/-- The natural transformations from a functor `F` to a functor `G` (Mathlib `CategoryTheory.NatTrans F G`,
the morphisms `F ⟶ G` of the functor category): the sort that `Let $\alpha\colon F\to G$ be a natural
transformation.` binds. -/
abbrev UNatHomOf (C D : Type) [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] (F G : UFunctorOf C D) : Type :=
  CategoryTheory.NatTrans F G


abbrev UNatAppOf {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] {F G : UFunctorOf C D} (α : F ⟶ G) (X : C) : F.obj X ⟶ G.obj X := α.app X
abbrev UNatIsIsoOf {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] {F G : UFunctorOf C D} (α : F ⟶ G) : Prop := CategoryTheory.IsIso α
abbrev UNatIsoRelOf {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] (F G : UFunctorOf C D) : Prop := Nonempty (CategoryTheory.Iso F G)
abbrev UAdjointOf {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] (F : UFunctorOf C D) (G : UFunctorOf D C) : Prop := Nonempty (CategoryTheory.Adjunction F G)
abbrev UEquivalentCatOf (C D : Type) [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] : Prop := Nonempty (CategoryTheory.Equivalence C D)
abbrev YIsLinearEquivOf {α β γ : Type} [Ring γ] [AddCommGroup α] [Module γ α] [AddCommGroup β] [Module γ β] (f : α → β) : Prop := ∃ e : α ≃ₗ[γ] β, ⇑e = f
abbrev YIsContinuousLinearEquivOf {α β γ : Type} [Ring γ] [TopologicalSpace α] [AddCommGroup α] [Module γ α] [TopologicalSpace β] [AddCommGroup β] [Module γ β] (f : α → β) : Prop := ∃ e : α ≃L[γ] β, ⇑e = f
abbrev YIsAddEquivOf {α β : Type} [Add α] [Add β] (f : α → β) : Prop := ∃ e : α ≃+ β, ⇑e = f
abbrev YIsMulEquivOf {α β : Type} [Mul α] [Mul β] (f : α → β) : Prop := ∃ e : α ≃* β, ⇑e = f
abbrev YIsMeasurableEquivOf {α β : Type} [MeasurableSpace α] [MeasurableSpace β] (f : α → β) : Prop := ∃ e : α ≃ᵐ β, ⇑e = f
abbrev YIsOrderIsoOf {α β : Type} [LE α] [LE β] (f : α → β) : Prop := ∃ e : α ≃o β, ⇑e = f
abbrev YIsOrderEmbeddingOf {α β : Type} [LE α] [LE β] (f : α → β) : Prop := ∃ e : α ↪o β, ⇑e = f
open Classical in
noncomputable abbrev YLinearEquivSymmOf {α β γ : Type} [Ring γ] [AddCommGroup α] [Module γ α] [AddCommGroup β] [Module γ β] (f : α → β) : β → α :=
  if h : ∃ e : α ≃ₗ[γ] β, ⇑e = f then ⇑(Classical.choose h).symm else 0
open Classical in
noncomputable abbrev YContinuousLinearEquivSymmOf {α β γ : Type} [Ring γ] [TopologicalSpace α] [AddCommGroup α] [Module γ α] [TopologicalSpace β] [AddCommGroup β] [Module γ β] (f : α → β) : β → α :=
  if h : ∃ e : α ≃L[γ] β, ⇑e = f then ⇑(Classical.choose h).symm else 0
open Classical in
noncomputable abbrev YAlgEquivSymmOf {α β γ : Type} [CommRing γ] [Ring α] [Algebra γ α] [Ring β] [Algebra γ β] (f : α → β) : β → α :=
  if h : ∃ e : α ≃ₐ[γ] β, ⇑e = f then ⇑(Classical.choose h).symm else 0
open Classical in
noncomputable abbrev YRingEquivSymmOf {α β : Type} [Mul α] [Add α] [Zero α] [Mul β] [Add β] (f : α → β) : β → α :=
  if h : ∃ e : α ≃+* β, ⇑e = f then ⇑(Classical.choose h).symm else 0
open Classical in
noncomputable abbrev YAddEquivSymmOf {α β : Type} [Add α] [Zero α] [Add β] (f : α → β) : β → α :=
  if h : ∃ e : α ≃+ β, ⇑e = f then ⇑(Classical.choose h).symm else 0
open Classical in
noncomputable abbrev YMulEquivSymmOf {α β : Type} [Mul α] [One α] [Mul β] (f : α → β) : β → α :=
  if h : ∃ e : α ≃* β, ⇑e = f then ⇑(Classical.choose h).symm else 1
open Classical in
noncomputable abbrev YHomeomorphSymmOf {α β : Type} [TopologicalSpace α] [TopologicalSpace β] [Nonempty α] (f : α → β) : β → α :=
  if h : ∃ e : α ≃ₜ β, ⇑e = f then ⇑(Classical.choose h).symm else fun _ => Classical.arbitrary α
open Classical in
noncomputable abbrev YMeasurableEquivSymmOf {α β : Type} [MeasurableSpace α] [MeasurableSpace β] [Nonempty α] (f : α → β) : β → α :=
  if h : ∃ e : α ≃ᵐ β, ⇑e = f then ⇑(Classical.choose h).symm else fun _ => Classical.arbitrary α
open Classical in
noncomputable abbrev YIsometryEquivSymmOf {α β : Type} [MetricSpace α] [MetricSpace β] [Nonempty α] (f : α → β) : β → α :=
  if h : ∃ e : α ≃ᵢ β, ⇑e = f then ⇑(Classical.choose h).symm else fun _ => Classical.arbitrary α
open Classical in
noncomputable abbrev YFrobeniusEquivOf {α : Type} [CommRing α] (_ : Set α) (p : ℝ) : α → α :=
  if h : ∃ _ : ExpChar α ⌊p⌋₊, PerfectRing α ⌊p⌋₊ then ⇑(@frobeniusEquiv α ⌊p⌋₊ _ h.fst h.snd) else id
open Classical in
noncomputable abbrev YIterateFrobeniusEquivOf {α : Type} [CommRing α] (_ : Set α) (p n : ℝ) : α → α :=
  if h : ∃ _ : ExpChar α ⌊p⌋₊, PerfectRing α ⌊p⌋₊ then ⇑(@iterateFrobeniusEquiv α ⌊p⌋₊ ⌊n⌋₊ _ h.fst h.snd) else id
open Classical in
noncomputable abbrev YPermExtendDomainOf {α β : Type} (σ : α → α) (f : α → β) : β → β :=
  if h : Function.Injective f then ⇑((permOf σ).extendDomain (Equiv.ofInjective f h)) else id
abbrev YIsTransvectionOf {α γ : Type} [Ring γ] [AddCommGroup α] [Module γ α] (f : α → α) : Prop :=
  ∃ e : α ≃ₗ[γ] α, ⇑e = f ∧ e ∈ LinearEquiv.transvections γ α
abbrev YIsDilatransvectionOf {α γ : Type} [Ring γ] [AddCommGroup α] [Module γ α] (f : α → α) : Prop :=
  ∃ e : α ≃ₗ[γ] α, ⇑e = f ∧ e ∈ LinearEquiv.dilatransvections γ α
abbrev YEquivComputableOf {α β : Type} [Primcodable α] [Primcodable β] (f : α → β) : Prop := ∃ e : α ≃ β, ⇑e = f ∧ e.Computable
noncomputable abbrev YMatrixToLinOf {α ι : Type} [CommRing α] [Fintype ι] [DecidableEq ι] (A : SqMatrix ι α) : (ι → α) → (ι → α) :=
  ⇑(Matrix.toLin' A)
open Classical in
noncomputable abbrev YLinearMapAdjointOf {α β γ : Type} [RCLike γ] [NormedAddCommGroup α] [InnerProductSpace γ α] [Module.Finite γ α] [NormedAddCommGroup β] [InnerProductSpace γ β] [Module.Finite γ β] (f : α → β) : β → α :=
  if h : ∃ φ : α →ₗ[γ] β, ⇑φ = f then ⇑(LinearMap.adjoint (Classical.choose h)) else 0
open Classical in
noncomputable abbrev YLinearMapToMatrixOf {α ι : Type} [CommRing α] [Fintype ι] [DecidableEq ι] (T : (ι → α) → (ι → α)) : SqMatrix ι α :=
  if h : ∃ φ : (ι → α) →ₗ[α] (ι → α), ⇑φ = T then LinearMap.toMatrix' (Classical.choose h) else 0
open Classical in
noncomputable abbrev YFiniteFieldFrobeniusOf {α β : Type} [Field α] [Field β] [Finite β] [Algebra β α] : α → α :=
  letI := Fintype.ofFinite β
  if h : Algebra.IsAlgebraic β α then ⇑(@FiniteField.frobeniusAlgEquivOfAlgebraic β _ _ α _ _ h) else id
noncomputable abbrev YTaylorEquivOf {α : Type} [CommRing α] (p : Polynomial α) (r : α) : Polynomial α := Polynomial.taylorEquiv r p
abbrev YIsStarAlgEquivOf {α β γ : Type} [CommRing γ] [Ring α] [StarRing α] [Algebra γ α] [Ring β] [StarRing β] [Algebra γ β] (f : α → β) : Prop := ∃ e : α ≃⋆ₐ[γ] β, ⇑e = f
abbrev YIsUniformEquivOf {α β : Type} [UniformSpace α] [UniformSpace β] (f : α → β) : Prop := ∃ e : α ≃ᵤ β, ⇑e = f
abbrev YIsLieEquivOf {α β γ : Type} [CommRing γ] [LieRing α] [LieAlgebra γ α] [LieRing β] [LieAlgebra γ β] (f : α → β) : Prop := ∃ e : α ≃ₗ⁅γ⁆ β, ⇑e = f
abbrev YIsDilationEquivOf {α β : Type} [MetricSpace α] [MetricSpace β] (f : α → β) : Prop := ∃ e : α ≃ᵈ β, ⇑e = f
abbrev YIsOrderRingIsoOf {α β : Type} [Mul α] [Add α] [LE α] [Mul β] [Add β] [LE β] (f : α → β) : Prop := ∃ e : α ≃+*o β, ⇑e = f
abbrev YIsAffineEquivOf {α β γ : Type} [Ring γ] [AddCommGroup α] [Module γ α] [AddCommGroup β] [Module γ β] (f : α → β) : Prop := ∃ e : α ≃ᵃ[γ] β, ⇑e = f
abbrev YIsContinuousAffineEquivOf {α β γ : Type} [Ring γ] [TopologicalSpace α] [AddCommGroup α] [Module γ α] [TopologicalSpace β] [AddCommGroup β] [Module γ β] (f : α → β) : Prop := ∃ e : α ≃ᴬ[γ] β, ⇑e = f
abbrev YIsRelIsoOf {α β : Type} (r : α → α → Prop) (s : β → β → Prop) (f : α → β) : Prop := ∃ e : r ≃r s, ⇑e = f
open Classical in
noncomputable abbrev YRelIsoSymmOf {α β : Type} [Nonempty α] (f : α → β) (r : α → α → Prop) (s : β → β → Prop) : β → α :=
  if h : ∃ e : r ≃r s, ⇑e = f then ⇑(Classical.choose h).symm else fun _ => Classical.arbitrary α
open Classical in
noncomputable abbrev YStarAlgEquivSymmOf {α β γ : Type} [CommRing γ] [Ring α] [StarRing α] [Algebra γ α] [Ring β] [StarRing β] [Algebra γ β] (f : α → β) : β → α :=
  if h : ∃ e : α ≃⋆ₐ[γ] β, ⇑e = f then ⇑(Classical.choose h).symm else 0
open Classical in
noncomputable abbrev YUniformEquivSymmOf {α β : Type} [UniformSpace α] [UniformSpace β] [Nonempty α] (f : α → β) : β → α :=
  if h : ∃ e : α ≃ᵤ β, ⇑e = f then ⇑(Classical.choose h).symm else fun _ => Classical.arbitrary α
open Classical in
noncomputable abbrev YLieEquivSymmOf {α β γ : Type} [CommRing γ] [LieRing α] [LieAlgebra γ α] [LieRing β] [LieAlgebra γ β] (f : α → β) : β → α :=
  if h : ∃ e : α ≃ₗ⁅γ⁆ β, ⇑e = f then ⇑(Classical.choose h).symm else 0
open Classical in
noncomputable abbrev YDilationEquivSymmOf {α β : Type} [MetricSpace α] [MetricSpace β] [Nonempty α] (f : α → β) : β → α :=
  if h : ∃ e : α ≃ᵈ β, ⇑e = f then ⇑(Classical.choose h).symm else fun _ => Classical.arbitrary α
open Classical in
noncomputable abbrev YOrderRingIsoSymmOf {α β : Type} [Mul α] [Add α] [LE α] [Zero α] [Mul β] [Add β] [LE β] (f : α → β) : β → α :=
  if h : ∃ e : α ≃+*o β, ⇑e = f then ⇑(Classical.choose h).symm else 0
open Classical in
noncomputable abbrev YAffineEquivSymmOf {α β γ : Type} [Ring γ] [AddCommGroup α] [Module γ α] [AddCommGroup β] [Module γ β] (f : α → β) : β → α :=
  if h : ∃ e : α ≃ᵃ[γ] β, ⇑e = f then ⇑(Classical.choose h).symm else 0
open Classical in
noncomputable abbrev YContinuousAffineEquivSymmOf {α β γ : Type} [Ring γ] [TopologicalSpace α] [AddCommGroup α] [Module γ α] [TopologicalSpace β] [AddCommGroup β] [Module γ β] (f : α → β) : β → α :=
  if h : ∃ e : α ≃ᴬ[γ] β, ⇑e = f then ⇑(Classical.choose h).symm else 0
open Classical in
noncomputable abbrev YSubmoduleReflectionOf {α γ : Type} [RCLike γ] [NormedAddCommGroup α] [InnerProductSpace γ α] (U : Set α) : α → α :=
  if h : ∃ K : Submodule γ α, (K : Set α) = U ∧ K.HasOrthogonalProjection then
    haveI := h.choose_spec.2; ⇑(Submodule.reflection h.choose) else id
open Classical in
noncomputable def ZLocalizationMkOf {α β : Type} [CommRing β] [CommRing α] [Algebra β α] (M : Set β) (x y : β) : α :=
  if h : ∃ K : Submonoid β, (K : Set β) = M ∧ IsLocalization K α ∧ y ∈ K then
    @IsLocalization.mk' β _ h.choose α _ _ h.choose_spec.2.1 x ⟨y, h.choose_spec.2.2⟩
  else 0
abbrev ZSubmoduleLinearDisjointOf {α β : Type} [CommRing β] [Ring α] [Algebra β α] (s t : Set α) : Prop := ∃ M N : Submodule β α, (M : Set α) = s ∧ (N : Set α) = t ∧ M.LinearDisjoint N
abbrev ZIdealMinimalPrimesOf {α : Type} [CommRing α] (s t : Set α) : Prop := ∃ P : Ideal α, (P : Set α) = s ∧ P ∈ ((ZSubOf (S := Ideal α) t (Ideal.span t))).minimalPrimes
abbrev ZMaximalRealSubfieldOf {α : Type} [Field α] : Set α := ((NumberField.maximalRealSubfield α) : Set α)
abbrev ZTendstoUniformlyOnFilterOf {ι α β : Type} [UniformSpace β] (𝒜 : Set (Set ι)) (u : ι → α → β) (f : α → β) (q : Set (Set α)) : Prop := ∃ F : Filter ι, F.sets = 𝒜 ∧ TendstoUniformlyOnFilter u f F (ZFilOf q)
abbrev ZUniformCauchySeqOnFilterOf {ι α β : Type} [UniformSpace β] (𝒜 : Set (Set ι)) (u : ι → α → β) (q : Set (Set α)) : Prop := ∃ F : Filter ι, F.sets = 𝒜 ∧ UniformCauchySeqOnFilter u F (ZFilOf q)
abbrev ZSuperpolynomialDecayRealOf {α : Type} (𝒜 : Set (Set α)) (u : α → ℝ) (k : α → ℝ) : Prop := ∃ F : Filter α, F.sets = 𝒜 ∧ Asymptotics.SuperpolynomialDecay F k u
abbrev ZConductorOf {α β : Type} [CommRing β] [CommRing α] [Algebra β α] (x : α) : Set α := (conductor β x : Set α)
abbrev ZIsFractionalOf {α β : Type} [CommRing β] [CommRing α] [Algebra β α] (m : Set β) (s : Set α) : Prop := ∃ I : Submodule β α, (I : Set α) = s ∧ IsFractional (ZSubOf (S := Submonoid β) m (Submonoid.closure m)) I
abbrev ZSubgroupIsSubnormalOf {α : Type} [Group α] (s : Set α) : Prop := ∃ K : Subgroup α, (K : Set α) = s ∧ K.IsSubnormal
abbrev ZAddSubgroupIsSubnormalOf {α : Type} [AddGroup α] (s : Set α) : Prop := ∃ K : AddSubgroup α, (K : Set α) = s ∧ K.IsSubnormal
abbrev ZContentIdealOf {α : Type} [CommRing α] (p : Polynomial α) : Set α := (Polynomial.contentIdeal p : Set α)
abbrev ZIsDistinguishedAtOf {α : Type} [CommRing α] (f : Polynomial α) (s : Set α) : Prop := ∃ P : Ideal α, (P : Set α) = s ∧ Polynomial.IsDistinguishedAt f P
abbrev ZPNilradicalOf {α : Type} [CommRing α] (p : ℝ) : Set α := (pNilradical α ⌊p⌋₊ : Set α)
abbrev ZDoublyStochasticOf {α ι : Type} [Semiring α] [PartialOrder α] [IsOrderedRing α] [Fintype ι] [DecidableEq ι] (A : SqMatrix ι α) : Prop := A ∈ doublyStochastic α ι
abbrev ZRowStochasticOf {α ι : Type} [Semiring α] [PartialOrder α] [IsOrderedRing α] [Fintype ι] [DecidableEq ι] (A : SqMatrix ι α) : Prop := A ∈ Matrix.rowStochastic α ι
abbrev ZColStochasticOf {α ι : Type} [Semiring α] [PartialOrder α] [IsOrderedRing α] [Fintype ι] [DecidableEq ι] (A : SqMatrix ι α) : Prop := A ∈ Matrix.colStochastic α ι
abbrev ZAddIsLocalizationMapOf {α β : Type} [AddCommMonoid α] [AddCommMonoid β] (s : Set α) (f : α → β) : Prop := ∃ K : AddSubmonoid α, (K : Set α) = s ∧ K.IsLocalizationMap f
abbrev ZPerfectClosureOf {α β : Type} [Field β] [Field α] [Algebra β α] : Set α := (perfectClosure β α : Set α)
noncomputable abbrev ZSigmoidOf (x : ℝ) : ℝ := (unitInterval.sigmoid x : ℝ)
noncomputable abbrev ZRamificationIdxInOf {α β : Type} [CommRing β] [CommRing α] [Algebra β α] (p : Set β) : ℝ := ((Ideal.ramificationIdxIn (ZSubOf (S := Ideal β) p (Ideal.span p)) α : ℕ) : ℝ)
noncomputable abbrev ZInertiaDegInOf {α β : Type} [CommRing β] [CommRing α] [Algebra β α] (p : Set β) : ℝ := ((Ideal.inertiaDegIn (ZSubOf (S := Ideal β) p (Ideal.span p)) α : ℕ) : ℝ)
noncomputable abbrev ZSubgroupFocalSubgroupOf {α : Type} [Group α] (a : Set α) : Set α := ((Subgroup.focalSubgroup (ZSubOf (S := Subgroup α) a (Subgroup.closure a))) : Set α)
abbrev ZSubmonoidMulSaturatedOf {α : Type} [Monoid α] (s : Set α) : Prop := ∃ K : Submonoid α, (K : Set α) = s ∧ K.MulSaturated
abbrev ZAddSubmonoidAddSaturatedOf {α : Type} [AddMonoid α] (s : Set α) : Prop := ∃ K : AddSubmonoid α, (K : Set α) = s ∧ K.AddSaturated
abbrev ZRootsOfUnityOf {α : Type} [CommMonoid α] (k : ℝ) : Set α := Units.val '' ((rootsOfUnity ⌊k⌋₊ α : Subgroup αˣ) : Set αˣ)
abbrev ZAntilipschitzWithOf {α β : Type} [MetricSpace α] [MetricSpace β] (K : ℝ) (f : α → β) : Prop := AntilipschitzWith K.toNNReal f
abbrev ZMemHolderOf {α β : Type} [MetricSpace α] [MetricSpace β] (r : ℝ) (f : α → β) : Prop := MemHolder r.toNNReal f
abbrev ZHolderOnWithOf {α β : Type} [MetricSpace α] [MetricSpace β] (C r : ℝ) (f : α → β) (s : Set α) : Prop := HolderOnWith C.toNNReal r.toNNReal f s
noncomputable abbrev ZNNHolderNormOf {α β : Type} [MetricSpace α] [MetricSpace β] (r : ℝ) (f : α → β) : ℝ := (nnHolderNorm r.toNNReal f : ℝ)
abbrev ZHasSubgaussianMGFOf {α : Type} [MeasurableSpace α] (c : ℝ) (μ : MeasureTheory.Measure α) (X : α → ℝ) : Prop := ProbabilityTheory.HasSubgaussianMGF X c.toNNReal μ
noncomputable abbrev ZAgmOf (x y : ℝ) : ℝ := (NNReal.agm x.toNNReal y.toNNReal : ℝ)
/-- The map device (batch X): a value `if h : ∃ φ, ⇑φ = ⇑ψ then G (Classical.choose h) else d` of
the map of a bundled morphism `ψ` is `G ψ` (the bundled morphism with given values is unique). -/
theorem XDite_coe {F α β γ : Type} [FunLike F α β] (ψ : F) (G : F → γ) (d : γ)
    {_ : Decidable (∃ φ : F, ⇑φ = ⇑ψ)} :
    (if h : ∃ φ : F, ⇑φ = ⇑ψ then G (Classical.choose h) else d) = G ψ := by
  have h : ∃ φ : F, ⇑φ = ⇑ψ := ⟨ψ, rfl⟩
  rw [dite_eq_left_of_eq_true (eq_true h)]
  exact congrArg G (DFunLike.coe_injective (Classical.choose_spec h))
open Classical in
/-- The map device (batch X): the value `G ψ` at the bundled morphism `ψ : F` whose map is `f`, and
`d` where `f` is the map of none (Mathlib's bundled morphism with given values is unique,
`DFunLike.coe_injective`). -/
noncomputable def XAt {F α β γ : Type} [FunLike F α β] (f : α → β) (G : F → γ) (d : γ) : γ :=
  if h : ∃ ψ : F, ⇑ψ = f then G (Classical.choose h) else d
/-- The map device (batch X): at the map of a bundled morphism `ψ`, `XAt` is the value at `ψ`. -/
theorem XAt_coe {F α β γ : Type} [FunLike F α β] (ψ : F) (G : F → γ) (d : γ) : XAt (⇑ψ) G d = G ψ := by
  unfold XAt; exact XDite_coe ψ G d
/-- The map device (batch X): `∃ φ, ⇑φ = ⇑ψ ∧ P φ` of the map of a bundled morphism `ψ` is `P ψ`. -/
theorem XExists_coe {F α β : Type} [FunLike F α β] (ψ : F) (P : F → Prop) :
    (∃ φ : F, ⇑φ = ⇑ψ ∧ P φ) ↔ P ψ :=
  ⟨fun ⟨_, h, hp⟩ => DFunLike.coe_injective h ▸ hp, fun h => ⟨ψ, rfl, h⟩⟩
/-- `f` is the map of a homomorphism of additive monoids (Mathlib `M →+ N`). -/
abbrev XIsAddMonoidHomOf {M N : Type} [AddMonoid M] [AddMonoid N] (f : M → N) : Prop := ∃ ψ : M →+ N, ⇑ψ = f
/-- `f` is the map of a homomorphism of additive groups (Mathlib `M →+ N`). -/
abbrev XIsAddGroupHomOf {M N : Type} [AddGroup M] [AddGroup N] (f : M → N) : Prop := ∃ ψ : M →+ N, ⇑ψ = f
abbrev XRCLikeReOf {K : Type} [RCLike K] (z : K) : ℝ := RCLike.re z
abbrev XRCLikeImOf {K : Type} [RCLike K] (z : K) : ℝ := RCLike.im z
noncomputable abbrev XAevalOf {A R : Type} [CommRing R] [Ring A] [Algebra R A] (p : Polynomial R) (x : A) : A := Polynomial.aeval x p
noncomputable abbrev XLinearMapTraceOf {M R : Type} [CommRing R] [AddCommGroup M] [Module R M] (f : M → M) : R :=
  XAt (F := M →ₗ[R] M) f (fun ψ => LinearMap.trace R M ψ) 0
/-- A linear map of a free module of finite rank to itself (Mathlib `M →ₗ[R] M` with
`Module.Free R M` and `Module.Finite R M`): where its trace and its determinant are those of its
matrix. Mathlib's `LinearMap.trace` and `LinearMap.det` are `0` and `1` elsewhere. -/
abbrev XLinearEndFreeFiniteOf {M R : Type} [CommRing R] [AddCommGroup M] [Module R M] (f : M → M) : Prop :=
  (∃ ψ : M →ₗ[R] M, ⇑ψ = f) ∧ Module.Free R M ∧ Module.Finite R M
noncomputable abbrev XLinearMapDetOf {M R : Type} [CommRing R] [AddCommGroup M] [Module R M] (f : M → M) : R :=
  XAt (F := M →ₗ[R] M) f (fun ψ => LinearMap.det ψ) 1
abbrev XRingHomFiniteOf {R S : Type} [CommRing R] [CommRing S] (f : R → S) : Prop := ∃ ψ : R →+* S, ⇑ψ = f ∧ ψ.Finite
abbrev XRingHomFiniteTypeOf {R S : Type} [CommRing R] [CommRing S] (f : R → S) : Prop := ∃ ψ : R →+* S, ⇑ψ = f ∧ ψ.FiniteType
abbrev XRingHomFinitePresentationOf {R S : Type} [CommRing R] [CommRing S] (f : R → S) : Prop := ∃ ψ : R →+* S, ⇑ψ = f ∧ ψ.FinitePresentation
abbrev XRingHomIsIntegralOf {R S : Type} [CommRing R] [CommRing S] (f : R → S) : Prop := ∃ ψ : R →+* S, ⇑ψ = f ∧ ψ.IsIntegral
abbrev XRingHomFlatOf {R S : Type} [CommRing R] [CommRing S] (f : R → S) : Prop := ∃ ψ : R →+* S, ⇑ψ = f ∧ ψ.Flat
abbrev XRingHomSmoothOf {R S : Type} [CommRing R] [CommRing S] (f : R → S) : Prop := ∃ ψ : R →+* S, ⇑ψ = f ∧ ψ.Smooth
abbrev XRingHomFormallySmoothOf {R S : Type} [CommRing R] [CommRing S] (f : R → S) : Prop := ∃ ψ : R →+* S, ⇑ψ = f ∧ ψ.FormallySmooth
abbrev XRingHomEssFiniteTypeOf {R S : Type} [CommRing R] [CommRing S] (f : R → S) : Prop := ∃ ψ : R →+* S, ⇑ψ = f ∧ ψ.EssFiniteType
abbrev XRingHomSurjectiveOnStalksOf {R S : Type} [CommRing R] [CommRing S] (f : R → S) : Prop := ∃ ψ : R →+* S, ⇑ψ = f ∧ ψ.SurjectiveOnStalks
abbrev XHasFDerivAtOf {E F 𝕜 : Type} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] (f f' : E → F) (x : E) : Prop :=
  ∃ ψ : E →L[𝕜] F, ⇑ψ = f' ∧ HasFDerivAt f ψ x
abbrev XHasFDerivWithinAtOf {E F 𝕜 : Type} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] (f f' : E → F) (s : Set E) (x : E) : Prop :=
  ∃ ψ : E →L[𝕜] F, ⇑ψ = f' ∧ HasFDerivWithinAt f ψ s x
abbrev XHasStrictFDerivAtOf {E F 𝕜 : Type} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] (f f' : E → F) (x : E) : Prop :=
  ∃ ψ : E →L[𝕜] F, ⇑ψ = f' ∧ HasStrictFDerivAt f ψ x
noncomputable abbrev XFDerivWithinOf {E F 𝕜 : Type} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] (f : E → F) (s : Set E) (x : E) : E → F := ⇑(fderivWithin 𝕜 f s x)
abbrev XCLMIsInvertibleOf {E F 𝕜 : Type} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] (f : E → F) : Prop := ∃ ψ : E →L[𝕜] F, ⇑ψ = f ∧ ψ.IsInvertible
abbrev XHomotopicOf {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f g : X → Y) : Prop :=
  ∃ ψ₀ ψ₁ : C(X, Y), ⇑ψ₀ = f ∧ ⇑ψ₁ = g ∧ ψ₀.Homotopic ψ₁
abbrev XHomotopicRelOf {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f g : X → Y) (s : Set X) : Prop :=
  ∃ ψ₀ ψ₁ : C(X, Y), ⇑ψ₀ = f ∧ ⇑ψ₁ = g ∧ ψ₀.HomotopicRel ψ₁ s
noncomputable abbrev XRothNumberNatOf (n : ℝ) : ℝ := (rothNumberNat ⌊n⌋₊ : ℝ)
noncomputable abbrev XAddRothNumberOf {α : Type} [AddMonoid α] (s : Set α) : ℝ := by
  classical exact (addRothNumber (finsetOf s) : ℝ)
noncomputable abbrev XEval₂Of {R S : Type} [CommRing R] [CommRing S] (p : Polynomial R) (f : R → S) (x : S) : S :=
  XAt (F := R →+* S) f (fun ψ => Polynomial.eval₂ ψ x p) 0
/-- An element of an algebra that is a free module of finite rank over its ring (Mathlib
`Module.Free R S` and `Module.Finite R S`): where its norm and its trace are those of the
multiplication by it. Mathlib's `Algebra.norm` and `Algebra.trace` are `1` and `0` elsewhere. -/
abbrev XAlgebraFreeFiniteOf {S R : Type} [CommRing R] [Ring S] [Algebra R S] (_ : S) : Prop :=
  Module.Free R S ∧ Module.Finite R S
noncomputable abbrev XAlgebraNormOf {S R : Type} [CommRing R] [Ring S] [Algebra R S] (s : S) : R := Algebra.norm R s
noncomputable abbrev XAlgebraTraceOf {S R : Type} [CommRing R] [CommRing S] [Algebra R S] (s : S) : R := Algebra.trace R S s
abbrev XCounitOf {A R : Type} [CommRing R] [AddCommGroup A] [Module R A] [Coalgebra R A] (a : A) : R := CoalgebraStruct.counit a
abbrev XAntipodeOf {A R : Type} [CommRing R] [Ring A] [HopfAlgebra R A] (a : A) : A := HopfAlgebraStruct.antipode R a
noncomputable abbrev XLinearMapCharpolyOf {M K : Type} [Field K] [AddCommGroup M] [Module K M] [Module.Finite K M] (f : M → M) : Polynomial K :=
  XAt (F := M →ₗ[K] M) f (fun ψ => LinearMap.charpoly ψ) 0
noncomputable abbrev XCLMInverseOf {E F 𝕜 : Type} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] (f : E → F) : F → E :=
  XAt (F := E →L[𝕜] F) f (fun ψ => ⇑(ContinuousLinearMap.inverse ψ)) 0
open Classical in
noncomputable abbrev XStarProjectionOf {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (x : E) (s : Set E) : E :=
  if h : ∃ K : Submodule ℝ E, (K : Set E) = s ∧ K.HasOrthogonalProjection then
    haveI := (Classical.choose_spec h).2; (Classical.choose h).starProjection x else 0
open Classical in
noncomputable abbrev XProjectionAlongOf {M R : Type} [Ring R] [AddCommGroup M] [Module R M] (x : M) (s t : Set M) : M :=
  if h : ∃ pq : Submodule R M × Submodule R M, (pq.1 : Set M) = s ∧ (pq.2 : Set M) = t ∧ IsCompl pq.1 pq.2 then
    Submodule.projection (Classical.choose h).1 (Classical.choose h).2 (Classical.choose_spec h).2.2 x else 0
noncomputable abbrev XPartialSupsOf {α : Type} [SemilatticeSup α] (n : ℝ) (f : ℝ → α) : α := partialSups (fun k : ℕ => f k) ⌊n⌋₊
noncomputable abbrev XRayleighQuotientOf {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (f : E → E) (x : E) : ℝ :=
  XAt (F := E →L[ℝ] E) f (fun ψ => ψ.rayleighQuotient x) 0
noncomputable abbrev XMulRothNumberOf {α : Type} [Monoid α] (s : Set α) : ℝ := by
  classical exact (mulRothNumber (finsetOf s) : ℝ)
abbrev XRCLikeNormSqOf {K : Type} [RCLike K] (z : K) : ℝ := RCLike.normSq z
abbrev XRingHomIsIntegralElemOf {R A : Type} [CommRing R] [Ring A] (f : R → A) (x : A) : Prop := ∃ ψ : R →+* A, ⇑ψ = f ∧ ψ.IsIntegralElem x
abbrev XRingHomIsStandardOpenImmersionOf {R S : Type} [CommRing R] [CommRing S] (f : R → S) : Prop := ∃ ψ : R →+* S, ⇑ψ = f ∧ ψ.IsStandardOpenImmersion
abbrev XScalarMatrixOf {α ι : Type} [Ring α] [Fintype ι] [DecidableEq ι] (a : α) : SqMatrix ι α := Matrix.scalar ι a
abbrev XRingHomIsometricOf {R S : Type} [NormedRing R] [NormedRing S] (f : R → S) : Prop := ∃ ψ : R →+* S, ⇑ψ = f ∧ RingHomIsometric ψ
abbrev XLinearMapIsPositiveOf {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (f : E → E) : Prop := ∃ ψ : E →ₗ[ℝ] E, ⇑ψ = f ∧ ψ.IsPositive
abbrev XIsSymmetricProjectionOf {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (f : E → E) : Prop := ∃ ψ : E →ₗ[ℝ] E, ⇑ψ = f ∧ ψ.IsSymmetricProjection
noncomputable abbrev XMonomialOf {R : Type} [Ring R] (n : ℝ) (a : R) : Polynomial R := Polynomial.monomial ⌊n⌋₊ a
noncomputable abbrev XExpandOf {R : Type} [CommRing R] (p : Polynomial R) (n : ℝ) : Polynomial R := Polynomial.expand R ⌊n⌋₊ p
noncomputable abbrev XTaylorOf {R : Type} [Ring R] (p : Polynomial R) (r : R) : Polynomial R := Polynomial.taylor r p
noncomputable abbrev XHasseDerivOf {R : Type} [Ring R] (k : ℝ) (p : Polynomial R) : Polynomial R := Polynomial.hasseDeriv ⌊k⌋₊ p
noncomputable abbrev XPolyMapOf {R S : Type} [CommRing R] [CommRing S] (p : Polynomial R) (f : R → S) : Polynomial S :=
  XAt (F := R →+* S) f (fun ψ => Polynomial.map ψ p) 0
/-- `f` is the map of a homomorphism of Lie algebras over the same ring (Mathlib `L →ₗ⁅R⁆ L'`). -/
abbrev XIsLieHomOf {L L' R : Type} [CommRing R] [LieRing L] [LieAlgebra R L] [LieRing L'] [LieAlgebra R L'] (f : L → L') : Prop :=
  ∃ ψ : L →ₗ⁅R⁆ L', ⇑ψ = f
abbrev XRingHomFaithfullyFlatOf {R S : Type} [CommRing R] [CommRing S] (f : R → S) : Prop := ∃ ψ : R →+* S, ⇑ψ = f ∧ ψ.FaithfullyFlat
abbrev XRingHomFormallyUnramifiedOf {R S : Type} [CommRing R] [CommRing S] (f : R → S) : Prop := ∃ ψ : R →+* S, ⇑ψ = f ∧ ψ.FormallyUnramified
abbrev XRingHomQuasiFiniteOf {R S : Type} [CommRing R] [CommRing S] (f : R → S) : Prop := ∃ ψ : R →+* S, ⇑ψ = f ∧ ψ.QuasiFinite
abbrev XCLMHasLeftInverseOf {E F 𝕜 : Type} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] (f : E → F) : Prop := ∃ ψ : E →L[𝕜] F, ⇑ψ = f ∧ ψ.HasLeftInverse
abbrev XCLMHasRightInverseOf {E F 𝕜 : Type} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] (f : E → F) : Prop := ∃ ψ : E →L[𝕜] F, ⇑ψ = f ∧ ψ.HasRightInverse
abbrev XLinearMapHasFiniteRangeOf {M N R : Type} [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (f : M → N) : Prop :=
  ∃ ψ : M →ₗ[R] N, ⇑ψ = f ∧ ψ.HasFiniteRange
abbrev XLinearMapHasNoetherianRangeOf {M N R : Type} [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (f : M → N) : Prop :=
  ∃ ψ : M →ₗ[R] N, ⇑ψ = f ∧ ψ.HasNoetherianRange
abbrev XLinearMapIsQuasiInverseOf {M N R : Type} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (u : M → N) (v : N → M) : Prop :=
  ∃ ψ : M →ₗ[R] N, ∃ φ : N →ₗ[R] M, ⇑ψ = u ∧ ⇑φ = v ∧ ψ.IsQuasiInverse φ
abbrev XLinearMapIsLeftQuasiInverseOf {M N R : Type} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (u : M → N) (v : N → M) : Prop :=
  ∃ ψ : M →ₗ[R] N, ∃ φ : N →ₗ[R] M, ⇑ψ = u ∧ ⇑φ = v ∧ ψ.IsLeftQuasiInverse φ
abbrev XLinearMapIsRightQuasiInverseOf {M N R : Type} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (u : M → N) (v : N → M) : Prop :=
  ∃ ψ : M →ₗ[R] N, ∃ φ : N →ₗ[R] M, ⇑ψ = u ∧ ⇑φ = v ∧ ψ.IsRightQuasiInverse φ
abbrev XCLMIsFredholmOf {E F 𝕜 : Type} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] (f : E → F) : Prop := ∃ ψ : E →L[𝕜] F, ⇑ψ = f ∧ ψ.IsFredholm
abbrev XNullhomotopicOf {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : X → Y) : Prop := ∃ ψ : C(X, Y), ⇑ψ = f ∧ ψ.Nullhomotopic
abbrev XLieHomIsIdealMorphismOf {L L' R : Type} [CommRing R] [LieRing L] [LieAlgebra R L] [LieRing L'] [LieAlgebra R L'] (f : L → L') : Prop :=
  ∃ ψ : L →ₗ⁅R⁆ L', ⇑ψ = f ∧ ψ.IsIdealMorphism
noncomputable abbrev XConstantCoeffOf {R : Type} [Ring R] (p : Polynomial R) : R := Polynomial.constantCoeff p
abbrev XRingHomEtaleOf {R S : Type} [CommRing R] [CommRing S] (f : R → S) : Prop := ∃ ψ : R →+* S, ⇑ψ = f ∧ ψ.Etale
abbrev XRingHomFormallyEtaleOf {R S : Type} [CommRing R] [CommRing S] (f : R → S) : Prop := ∃ ψ : R →+* S, ⇑ψ = f ∧ ψ.FormallyEtale
abbrev XRingHomIsPurelyInseparableOf {R S : Type} [CommRing R] [CommRing S] (f : R → S) : Prop := ∃ ψ : R →+* S, ⇑ψ = f ∧ ψ.IsPurelyInseparable
abbrev XCramerOf {α ι : Type} [CommRing α] [Fintype ι] [DecidableEq ι] (A : SqMatrix ι α) (b : ι → α) : ι → α := Matrix.cramer A b
abbrev XRingHomIsStandardSmoothOf {R S : Type} [CommRing R] [CommRing S] (f : R → S) : Prop := ∃ ψ : R →+* S, ⇑ψ = f ∧ ψ.IsStandardSmooth
abbrev XRingHomIsStandardSmoothOfRelDimOf {R S : Type} [CommRing R] [CommRing S] (n : ℝ) (f : R → S) : Prop :=
  ∃ ψ : R →+* S, ⇑ψ = f ∧ ψ.IsStandardSmoothOfRelativeDimension ⌊n⌋₊
abbrev XNormNonincOf {V W : Type} [NormedAddCommGroup V] [NormedAddCommGroup W] (f : V → W) : Prop :=
  ∃ ψ : NormedAddGroupHom V W, ⇑ψ = f ∧ ψ.NormNoninc
abbrev XAbsValueIsEquivOf {R : Type} [Semiring R] (v w : R → ℝ) : Prop :=
  ∃ ψ φ : AbsoluteValue R ℝ, ⇑ψ = v ∧ ⇑φ = w ∧ ψ.IsEquiv φ
abbrev XAbsValueIsNontrivialOf {R : Type} [Semiring R] (v : R → ℝ) : Prop :=
  ∃ ψ : AbsoluteValue R ℝ, ⇑ψ = v ∧ ψ.IsNontrivial
abbrev XEndIsSemisimpleOf {M R : Type} [CommRing R] [AddCommGroup M] [Module R M] (f : M → M) : Prop := ∃ ψ : Module.End R M, ⇑ψ = f ∧ ψ.IsSemisimple
abbrev XEndIsFinitelySemisimpleOf {M R : Type} [CommRing R] [AddCommGroup M] [Module R M] (f : M → M) : Prop := ∃ ψ : Module.End R M, ⇑ψ = f ∧ ψ.IsFinitelySemisimple
noncomputable abbrev XMaxGenEigenspaceOf {M R : Type} [CommRing R] [AddCommGroup M] [Module R M] (f : M → M) (μ : R) : Set M :=
  XAt (F := Module.End R M) f (fun ψ => (ψ.maxGenEigenspace μ : Set M)) ∅
noncomputable abbrev XQuadraticCharOf {F : Type} [Field F] [Finite F] (a : F) : ℝ := by
  classical haveI := Fintype.ofFinite F; exact ((quadraticChar F a : ℤ) : ℝ)
/-- `f` is the map of a valuation (Mathlib `Valuation R G`). -/
abbrev XIsValuationOf {R G : Type} [Ring R] [LinearOrderedCommMonoidWithZero G] (f : R → G) : Prop := ∃ ψ : Valuation R G, ⇑ψ = f
abbrev XValuationIsNontrivialOf {R G : Type} [Ring R] [LinearOrderedCommMonoidWithZero G] (f : R → G) : Prop := ∃ ψ : Valuation R G, ⇑ψ = f ∧ ψ.IsNontrivial
abbrev XValuationIsEquivOf {R G : Type} [Ring R] [LinearOrderedCommMonoidWithZero G] (f g : R → G) : Prop := ∃ ψ φ : Valuation R G, ⇑ψ = f ∧ ⇑φ = g ∧ ψ.IsEquiv φ
abbrev XValuationRankOneOf {R G : Type} [Ring R] [LinearOrderedCommGroupWithZero G] (f : R → G) : Prop := ∃ ψ : Valuation R G, ⇑ψ = f ∧ Nonempty ψ.RankOne
abbrev XValuationIsRankOneDiscreteOf {R G : Type} [Ring R] [LinearOrderedCommGroupWithZero G] (f : R → G) : Prop := ∃ ψ : Valuation R G, ⇑ψ = f ∧ ψ.IsRankOneDiscrete
abbrev XValuedVOf {R G : Type} [LinearOrderedCommGroupWithZero G] [Ring R] [ValuedOver G R] (x : R) : G := Valued.v x
/-- The class device (batch T): a dependent `if` whose condition holds is its first branch, for any instance of
decidability (the claims state the wrappers unfolded, with the classical instance). -/
theorem TDite_pos {c : Prop} {d : Decidable c} (h : c) {α : Sort*} {t : c → α} {e : ¬c → α} :
    @dite α c d t e = t h := by
  cases d with
  | isFalse h' => exact absurd h h'
  | isTrue _ => rfl
/-- The class device (batch T): of an element `x` of a group and a subgroup `H`: the class of `x` in the quotient `G ⧸ H` (Mathlib `QuotientGroup.mk x`), as the set of its representatives, the left coset `x H`; empty where `H` is no subgroup. -/
abbrev TQuotientGroupMkOf {α : Type} [Group α] (x : α) (s : Set α) : Set α :=
  fun y => ∃ K : Subgroup α, (K : Set α) = s ∧ (QuotientGroup.mk y : α ⧸ K) = QuotientGroup.mk x
/-- The class device (batch T): of an element `x` of an additive group and an additive subgroup `H`: the class of `x` in the quotient `G ⧸ H` (Mathlib `QuotientAddGroup.mk x`), as the set of its representatives, the coset `x + H`; empty where `H` is no additive subgroup. -/
abbrev TQuotientAddGroupMkOf {α : Type} [AddGroup α] (x : α) (s : Set α) : Set α :=
  fun y => ∃ K : AddSubgroup α, (K : Set α) = s ∧ (QuotientAddGroup.mk y : α ⧸ K) = QuotientAddGroup.mk x
/-- The class device (batch T): of an element `x` of a commutative ring and an ideal `I`: the class of `x` in the quotient ring `R ⧸ I` (Mathlib `Ideal.Quotient.mk I x`), as the set of its representatives, `x + I`; empty where `I` is no ideal. -/
abbrev TIdealQuotientMkOf {α : Type} [CommRing α] (x : α) (s : Set α) : Set α :=
  fun y => ∃ J : Ideal α, (J : Set α) = s ∧ Ideal.Quotient.mk J y = Ideal.Quotient.mk J x
/-- The class device (batch T): of an element `x` of a module over a ring and a submodule `N`: the class of `x` in the quotient module `M ⧸ N` (Mathlib `Submodule.Quotient.mk x`), as the set of its representatives, `x + N`; empty where `N` is no submodule. -/
abbrev TSubmoduleQuotientMkOf {α β : Type} [Ring β] [AddCommGroup α] [Module β α] (x : α) (s : Set α) : Set α :=
  fun y => ∃ p : Submodule β α, (p : Set α) = s ∧ (Submodule.Quotient.mk y : α ⧸ p) = Submodule.Quotient.mk x
open Classical in
/-- The class device (batch T): the class of `x` in the quotient by the equivalence relation `r` (Mathlib
`Quotient.mk'' x : Quotient s`), as the set of its representatives; `{x}` where `r` is no equivalence relation. -/
noncomputable abbrev TQuotientMkOf {α : Type} (x : α) (r : α → α → Prop) : Set α :=
  if h : Equivalence r then {y | (Quotient.mk'' y : Quotient (⟨r, h⟩ : Setoid α)) = Quotient.mk'' x} else {y | y = x}
/-- The class device (batch T): of a setoid, the equivalence class of `x` is the set of the `y` related to `x`. -/
theorem TQuotientMkOf_setoid {α : Type} (s : Setoid α) (x y : α) : y ∈ TQuotientMkOf x (⇑s) ↔ s y x := by
  have h : Equivalence ⇑s := s.iseqv
  unfold TQuotientMkOf
  rw [TDite_pos h]
  exact ⟨fun e => Quotient.exact e, fun e => Quotient.sound e⟩
open Classical in
/-- The class device (batch T): the representative that Mathlib chooses of the class of `x` in the quotient by
the equivalence relation `r` (Mathlib `Quotient.out`); `x` itself where `r` is no equivalence relation. -/
noncomputable abbrev TQuotientOutOf {α : Type} (x : α) (r : α → α → Prop) : α :=
  if h : Equivalence r then (Quotient.mk (⟨r, h⟩ : Setoid α) x).out else x
/-- The class device (batch T): the residue of the integer `x` modulo `n` cast into a ring `R` (Mathlib
`ZMod.cast`), of the representative of the class in `0, …, n-1` (in `ℤ` for `n = 0`); the numbers are `⌊x⌋` and
`⌊n⌋₊`, and the set names the type. -/
noncomputable abbrev TZModCastOf {α : Type} [Ring α] (x n : ℝ) (_ : Set α) : α :=
  (ZMod.cast ((⌊x⌋ : ℤ) : ZMod ⌊n⌋₊) : α)
/-- The class device (batch T): the representative of least absolute value of the class of the integer `x`
modulo `n`, in `(-n/2, n/2]` (Mathlib `ZMod.valMinAbs`); the numbers are `⌊x⌋` and `⌊n⌋₊`. -/
noncomputable abbrev TZModValMinAbsOf (x n : ℝ) : ℝ := ((((⌊x⌋ : ℤ) : ZMod ⌊n⌋₊)).valMinAbs : ℝ)
/-- The class device (batch T): the nontrivial multiplicative character modulo `4`, the quadratic character of `-1`: `1` at `1 mod 4`, `-1` at `3 mod 4`, `0` at even numbers (Mathlib `ZMod.χ₄`), at the class of the integer `⌊x⌋`. -/
noncomputable abbrev TZModChi4Of (x : ℝ) : ℝ := (ZMod.χ₄ ((⌊x⌋ : ℤ) : ZMod 4) : ℝ)
/-- The class device (batch T): the quadratic character of `2` modulo `8`: `1` at `±1 mod 8`, `-1` at `±3 mod 8`, `0` at even numbers (Mathlib `ZMod.χ₈`), at the class of the integer `⌊x⌋`. -/
noncomputable abbrev TZModChi8Of (x : ℝ) : ℝ := (ZMod.χ₈ ((⌊x⌋ : ℤ) : ZMod 8) : ℝ)
/-- The class device (batch T): the quadratic character of `-2` modulo `8`: `1` at `1` and `3 mod 8`, `-1` at `5` and `7 mod 8`, `0` at even numbers (Mathlib `ZMod.χ₈'`), at the class of the integer `⌊x⌋`. -/
noncomputable abbrev TZModChi8PrimeOf (x : ℝ) : ℝ := (ZMod.χ₈' ((⌊x⌋ : ℤ) : ZMod 8) : ℝ)
/-- The class device (batch T): the classes of `f` and `g` up to almost everywhere equality for `μ` are equal
(Mathlib `AEEqFun.mk f hf = AEEqFun.mk g hg`, maps that are almost everywhere strongly measurable). -/
abbrev TAEEqFunMkEqOf {α β : Type} [MeasurableSpace α] [TopologicalSpace β] (g : α → β) (μ : MeasureTheory.Measure α) (f : α → β) : Prop :=
  ∃ (hf : MeasureTheory.AEStronglyMeasurable f μ) (hg : MeasureTheory.AEStronglyMeasurable g μ),
    MeasureTheory.AEEqFun.mk f hf = MeasureTheory.AEEqFun.mk g hg
open Classical in
/-- The class device (batch T): the value at `x` of the representative that Mathlib chooses of the class of `f`
up to almost everywhere equality for `μ` (Mathlib `AEEqFun.cast (AEEqFun.mk f hf)`, a strongly measurable map
equal to `f` almost everywhere); `f x` where `f` is not almost everywhere strongly measurable. -/
noncomputable abbrev TAEEqFunCastOf {α β : Type} [MeasurableSpace α] [TopologicalSpace β] (f : α → β) (μ : MeasureTheory.Measure α) (x : α) : β :=
  if h : MeasureTheory.AEStronglyMeasurable f μ then (MeasureTheory.AEEqFun.mk f h).cast x else f x
/-- The class device (batch T): the class of `f` up to almost everywhere equality for `μ` is the class of the
constant map `c` (Mathlib `AEEqFun.mk f hf = AEEqFun.const α c`). -/
abbrev TAEEqFunConstEqOf {α β : Type} [MeasurableSpace α] [TopologicalSpace β] (c : β) (μ : MeasureTheory.Measure α) (f : α → β) : Prop :=
  ∃ hf : MeasureTheory.AEStronglyMeasurable f μ, MeasureTheory.AEEqFun.mk f hf = MeasureTheory.AEEqFun.const α c
/-- The class device (batch T): the class of `f` up to almost everywhere equality for `μ` is integrable (Mathlib
`AEEqFun.Integrable (AEEqFun.mk f hf)`, for an almost everywhere strongly measurable `f`). -/
abbrev TAEEqFunIntegrableOf {α β : Type} [MeasurableSpace α] [NormedAddCommGroup β] (μ : MeasureTheory.Measure α) (f : α → β) : Prop :=
  ∃ hf : MeasureTheory.AEStronglyMeasurable f μ, (MeasureTheory.AEEqFun.mk f hf).Integrable
/-- The class device (batch T): the image of the class of `x` modulo `S` in the quotient by a larger ideal `T`
(Mathlib `Ideal.Quotient.factor h (mk S x)`), as the set of its representatives (the class of `x` modulo `T`);
empty where `S`, `T` are not ideals with `S ⊆ T`. -/
abbrev TIdealQuotientFactorOf {α : Type} [CommRing α] (x : α) (S T : Set α) : Set α :=
  fun y => ∃ (I J : Ideal α) (h : I ≤ J), (I : Set α) = S ∧ (J : Set α) = T ∧
    Ideal.Quotient.mk J y = Ideal.Quotient.factor h (Ideal.Quotient.mk I x)
/-- The class device (batch T): the image of the class of `x` modulo `p` in the quotient by a larger submodule
`q` (Mathlib `Submodule.factor h (mk x)`), as the set of its representatives (the class of `x` modulo `q`);
empty where `p`, `q` are not submodules with `p ⊆ q`. -/
abbrev TSubmoduleFactorOf {α β : Type} [Ring β] [AddCommGroup α] [Module β α] (x : α) (S T : Set α) : Set α :=
  fun y => ∃ (p q : Submodule β α) (h : p ≤ q), (p : Set α) = S ∧ (q : Set α) = T ∧
    (Submodule.Quotient.mk y : α ⧸ q) = Submodule.factor h (Submodule.Quotient.mk x)
/-- The class device (batch T): the image of the class of `x` modulo `I` under the map `R ⧸ I → S ⧸ J` that a
ring homomorphism `f` with `f(I) ⊆ J` induces (Mathlib `Ideal.quotientMap J f h (mk I x)`), as the set of its
representatives (the class of `f x` modulo `J`); empty unless `f` is a ring homomorphism and `f(I) ⊆ J`. -/
abbrev TIdealQuotientMapOf {α β : Type} [CommRing α] [CommRing β] (x : α) (f : α → β) (s : Set α) (t : Set β) : Set β :=
  fun y => ∃ (I : Ideal α) (J : Ideal β) (φ : α →+* β) (h : I ≤ J.comap φ), (I : Set α) = s ∧ (J : Set β) = t ∧
    ⇑φ = f ∧ Ideal.Quotient.mk J y = Ideal.quotientMap J φ h (Ideal.Quotient.mk I x)
/-- The class device (batch T): the image of the class of `x` modulo `N` under the map `G ⧸ N → H ⧸ M` that a
homomorphism `f` with `f(N) ⊆ M` induces, `N` and `M` normal (Mathlib `QuotientGroup.map N M f h (mk x)`), as the
set of its representatives (the coset of `f x`); empty unless `f` is a homomorphism, `N`, `M` are normal
subgroups and `f(N) ⊆ M`. -/
abbrev TQuotientGroupMapOf {α β : Type} [Group α] [Group β] (x : α) (f : α → β) (s : Set α) (t : Set β) : Set β :=
  fun y => ∃ (N : Subgroup α) (M : Subgroup β) (_ : N.Normal) (_ : M.Normal) (φ : α →* β) (h : N ≤ M.comap φ),
    (N : Set α) = s ∧ (M : Set β) = t ∧ ⇑φ = f ∧
    (QuotientGroup.mk y : β ⧸ M) = QuotientGroup.map N M φ h (QuotientGroup.mk x)
/-- The class device (batch T): the image of the class of `x` modulo `p` under the map `M ⧸ p → N ⧸ q` that a
linear map `f` with `f(p) ⊆ q` induces (Mathlib `Submodule.mapQ p q f h (mk x)`), as the set of its
representatives (the class of `f x` modulo `q`); empty unless `f` is linear and `f(p) ⊆ q`. -/
abbrev TSubmoduleMapQOf {α β γ : Type} [Ring γ] [AddCommGroup α] [Module γ α] [AddCommGroup β] [Module γ β]
    (x : α) (f : α → β) (s : Set α) (t : Set β) : Set β :=
  fun y => ∃ (p : Submodule γ α) (q : Submodule γ β) (φ : α →ₗ[γ] β) (h : p ≤ q.comap φ),
    (p : Set α) = s ∧ (q : Set β) = t ∧ ⇑φ = f ∧
    (Submodule.Quotient.mk y : β ⧸ q) = Submodule.mapQ p q φ h (Submodule.Quotient.mk x)
/-- The class device (batch T): the image of the class of `x` under the map of the quotients that a map `f`
compatible with two equivalence relations induces (Mathlib `Quotient.map' f h (mk x)`), as the set of its
representatives (the class of `f x`); empty unless both are equivalence relations and `f` is compatible. -/
abbrev TQuotientMapOf {α β : Type} (x : α) (f : α → β) (r : α → α → Prop) (r' : β → β → Prop) : Set β :=
  fun y => ∃ (h₁ : Equivalence r) (h₂ : Equivalence r') (h : ∀ a b, r a b → r' (f a) (f b)),
    (Quotient.mk'' y : Quotient (⟨r', h₂⟩ : Setoid β)) = Quotient.map' (s₁ := ⟨r, h₁⟩) f h (Quotient.mk'' x)
/-- The class device (batch T): the image of the class of `x` modulo `N` under the map `G ⧸ N → H ⧸ M` that an
additive homomorphism `f` with `f(N) ⊆ M` induces, `N` and `M` normal (Mathlib `QuotientAddGroup.map N M f h (mk x)`),
as the set of its representatives (the coset of `f x`); empty unless `f` is an additive homomorphism, `N`, `M` are
normal additive subgroups and `f(N) ⊆ M`. -/
abbrev TQuotientAddGroupMapOf {α β : Type} [AddGroup α] [AddGroup β] (x : α) (f : α → β) (s : Set α) (t : Set β) : Set β :=
  fun y => ∃ (N : AddSubgroup α) (M : AddSubgroup β) (_ : N.Normal) (_ : M.Normal) (φ : α →+ β) (h : N ≤ M.comap φ),
    (N : Set α) = s ∧ (M : Set β) = t ∧ ⇑φ = f ∧
    (QuotientAddGroup.mk y : β ⧸ M) = QuotientAddGroup.map N M φ h (QuotientAddGroup.mk x)
open Classical in
/-- The class device (batch T): the element of a left transversal `S` of a subgroup `H` in the left coset of `x`
(Mathlib `Subgroup.IsComplement.leftQuotientEquiv h (mk x)`, of `Subgroup.IsComplement S H`); `x` itself where
`H` is no subgroup or `S` no transversal of it. -/
noncomputable abbrev TLeftQuotientEquivOf {α : Type} [Group α] (x : α) (S s : Set α) : α :=
  if h : ∃ K : Subgroup α, (K : Set α) = s ∧ Subgroup.IsComplement S (K : Set α) then
    ((h.choose_spec.2.leftQuotientEquiv (QuotientGroup.mk x : α ⧸ h.choose) : S) : α)
  else x
open Classical in
/-- The class device (batch T): the element of a transversal `S` of an additive subgroup `H` in the coset `x + H`
(Mathlib `AddSubgroup.IsComplement.leftQuotientEquiv h (mk x)`); `x` itself where `H` is no additive subgroup or `S`
no transversal of it. -/
noncomputable abbrev TAddLeftQuotientEquivOf {α : Type} [AddGroup α] (x : α) (S s : Set α) : α :=
  if h : ∃ K : AddSubgroup α, (K : Set α) = s ∧ AddSubgroup.IsComplement S (K : Set α) then
    ((h.choose_spec.2.leftQuotientEquiv (QuotientAddGroup.mk x : α ⧸ h.choose) : S) : α)
  else x
/-- The class device (batch T): the Lucas–Lehmer residue `s (p - 2)` modulo `2 ^ p - 1` of the natural number
`⌊p⌋₊` (Mathlib `LucasLehmer.lucasLehmerResidue`), by its representative in `0, …, 2 ^ p - 2` (`ZMod.val`). -/
noncomputable abbrev TLucasLehmerResidueOf (p : ℝ) : ℝ := ((LucasLehmer.lucasLehmerResidue ⌊p⌋₊).val : ℝ)
/-- The class device (batch T): the term `s i` of the Lucas–Lehmer sequence modulo `2 ^ p - 1` (Mathlib
`LucasLehmer.sZMod p i`), by its representative in `0, …, 2 ^ p - 2` (`ZMod.val`); `p = ⌊p⌋₊`, `i = ⌊i⌋₊`. -/
noncomputable abbrev TLucasLehmerSZModOf (i p : ℝ) : ℝ := ((LucasLehmer.sZMod ⌊p⌋₊ ⌊i⌋₊).val : ℝ)
/-- (batch S) The elements of `finsetOf s` of a finite set `s` are those of `s`. -/
theorem SMemFinsetOf {α : Type} {s : Set α} (h : s.Finite) (x : α) : x ∈ finsetOf s ↔ x ∈ s := by
  unfold finsetOf; rw [dite_eq_left h]; exact h.mem_toFinset
/-- (batch S) The permutation `permOf f` of a bijection `f` has the values of `f`. -/
theorem SPermOfApply {α : Type} {f : α → α} (h : Function.Bijective f) (x : α) : permOf f x = f x := by
  unfold permOf; rw [dite_eq_left h]; rfl
/-- (batch S) The floor of a real `x` that is an integer `≥ 0`, as a real number, is `x` (the hypotheses are those of
`x ∈ ℤ` and `x ≥ 0` of a reading). -/
theorem SFloorIntCast {x : ℝ} (h : ∃ k : ℤ, (k : ℝ) = x) (h0 : 0 ≤ x) : ((⌊x⌋₊ : ℕ) : ℝ) = x := by
  obtain ⟨k, rfl⟩ := h
  lift k to ℕ using (by exact_mod_cast h0)
  simp
/-- (batch S) A real `x` that is an integer `≥ 0` is a natural number. -/
theorem SNatOfInt {x : ℝ} (h : ∃ k : ℤ, (k : ℝ) = x) (h0 : 0 ≤ x) : ∃ k : ℕ, (k : ℝ) = x :=
  ⟨⌊x⌋₊, SFloorIntCast h h0⟩
/-- (batch S) `x` is an entry of the list `l` (Lean `x ∈ l`, `List.Mem`). -/
abbrev SListMemOf {α : Type} (l : List α) (x : α) : Prop := x ∈ l
/-- (batch S) The length of a list, a natural number as a real number (Lean `List.length`). -/
abbrev SListLengthOf {α : Type} (l : List α) : ℝ := (l.length : ℝ)
/-- (batch S) The length of a list of lists, a natural number as a real number (Lean `List.length`). -/
abbrev SListLengthLLOf {α : Type} (L : List (List α)) : ℝ := (L.length : ℝ)
open Classical in
/-- (batch S) The number of occurrences of `x` in the list `l`, as a real number (Lean `List.count`). -/
noncomputable abbrev SListCountOf {α : Type} (x : α) (l : List α) : ℝ := (l.count x : ℝ)
/-- (batch S) The entries of a list in the opposite order (Lean `List.reverse`). -/
abbrev SListReverseOf {α : Type} (l : List α) : List α := l.reverse
/-- (batch S) The list with `x` before the entries of `l` (Lean `x :: l`). -/
abbrev SListConsOf {α : Type} (l : List α) (x : α) : List α := x :: l
/-- (batch S) The entries of `l` followed by those of `m` (Lean `l ++ m`). -/
abbrev SListAppendOf {α : Type} (l m : List α) : List α := l ++ m
/-- (batch S) No entry of the list occurs twice (Lean `List.Nodup`). -/
abbrev SListNodupOf {α : Type} (l : List α) : Prop := l.Nodup
open Classical in
/-- (batch S) The set of the entries of a list (Mathlib `List.toFinset`, as a set). -/
noncomputable abbrev SListToFinsetOf {α : Type} (l : List α) : Set α := ↑l.toFinset
open Classical in
/-- (batch S) The list without its repeated entries, each kept at its last occurrence (Mathlib `List.dedup`). -/
noncomputable abbrev SListDedupOf {α : Type} (l : List α) : List α := l.dedup
open Classical in
/-- (batch S) The permutation of the type that sends each entry of a list to the next one and the last to the
first, and fixes the other elements (Mathlib `List.formPerm`, its map). -/
noncomputable abbrev SListFormPermOf {α : Type} (l : List α) : α → α := ⇑l.formPerm
/-- (batch S) `m` is a rotation of `l`: `m = l.rotate n` for some `n` (Mathlib `List.IsRotated`, `l ~r m`). -/
abbrev SListIsRotatedOf {α : Type} (l m : List α) : Prop := List.IsRotated l m
/-- (batch S) `x` occurs at least twice in `l` (Mathlib `List.Duplicate`, `x ∈+ l`). -/
abbrev SListDuplicateOf {α : Type} (l : List α) (x : α) : Prop := List.Duplicate x l
/-- (batch S) The list reads the same backwards (Mathlib `List.Palindrome`). -/
abbrev SListPalindromeOf {α : Type} (l : List α) : Prop := List.Palindrome l
/-- (batch S) The elements of a finite subset of a linearly ordered type in increasing order (Mathlib `Finset.sort`
with `≤`, of `finsetOf s`: the empty list for an infinite set). -/
noncomputable abbrev SFinsetSortOf {α : Type} [LinearOrder α] (s : Set α) : List α := (finsetOf s).sort (· ≤ ·)
/-- (batch S) The ideal generated by the entries of a list, as a set (Mathlib `Ideal.ofList`). -/
abbrev SIdealOfListOf {α : Type} [CommRing α] (l : List α) : Set α := ↑(Ideal.ofList l)
/-- (batch S) The first entry of a list of elements of a nonempty type, a chosen element for the empty list
(Mathlib `List.headI`, with `Classical.arbitrary` as the default). -/
noncomputable abbrev SListHeadIOf {α : Type} [Nonempty α] (l : List α) : α := @List.headI α ⟨Classical.arbitrary α⟩ l
/-- (batch S) The elements of a finite set as a list, each once, in an order chosen once (Mathlib `Finset.toList` of
`finsetOf s`: the empty list for an infinite set). -/
noncomputable abbrev SFinsetToListOf {α : Type} (s : Set α) : List α := (finsetOf s).toList
open Classical in
/-- (batch S) The entry after `x` in `l`, the first entry after the last, read cyclically; `x` itself where it is no
entry (Mathlib `List.next`). -/
noncomputable abbrev SListNextOf {α : Type} (x : α) (l : List α) : α := if h : x ∈ l then l.next x h else x
open Classical in
/-- (batch S) The entry before `x` in `l`, the last entry before the first, read cyclically; `x` itself where it is no
entry (Mathlib `List.prev`). -/
noncomputable abbrev SListPrevOf {α : Type} (x : α) (l : List α) : α := if h : x ∈ l then l.prev x h else x
/-- (batch S) The list of the rotations of a list, `l.rotate 0, …, l.rotate (n - 1)` (Mathlib `List.cyclicPermutations`). -/
abbrev SListCyclicPermutationsOf {α : Type} (l : List α) : List (List α) := l.cyclicPermutations
open Classical in
/-- (batch S) The cycle of a bijection of a finite type through `x` as a list `[x, f x, f (f x), …]`, the empty list where
`x` is fixed (Mathlib `Equiv.Perm.toList` of `permOf f`: of the identity where `f` is no bijection). -/
noncomputable abbrev SPermToListOf {α : Type} [Finite α] (f : α → α) (x : α) : List α :=
  letI := Fintype.ofFinite α; (permOf f).toList x
/-- (batch S) The list of the sublists of `l` of length `n` (Mathlib `List.sublistsLen`, at the floor of a real `n`). -/
noncomputable abbrev SListSublistsLenOf {α : Type} (n : ℝ) (l : List α) : List (List α) := List.sublistsLen ⌊n⌋₊ l
/-- (batch S) The list of the rearrangements of a list (Mathlib `List.permutations`). -/
abbrev SListPermutationsOf {α : Type} (l : List α) : List (List α) := l.permutations
/-- (batch S) `l_0 - l_1 + l_2 - …` (Mathlib `List.alternatingSum`). -/
abbrev SListAlternatingSumOf {α : Type} [AddCommGroup α] (l : List α) : α := l.alternatingSum
/-- (batch S) `l_0 l_1⁻¹ l_2 l_3⁻¹ …` (Mathlib `List.alternatingProd`). -/
abbrev SListAlternatingProdOf {α : Type} [CommGroup α] (l : List α) : α := l.alternatingProd
/-- (batch S) The entry of `l` at position `n` (from `0`), a chosen element past its end (Mathlib `List.getI`, with
`Classical.arbitrary` as the default, at the floor of a real `n`). -/
noncomputable abbrev SListGetIOf {α : Type} [Nonempty α] (l : List α) (n : ℝ) : α := @List.getI α ⟨Classical.arbitrary α⟩ l ⌊n⌋₊
/-- (batch S) The list of length `n` whose entries alternate between `a` and `b`, ending with `b` (Mathlib
`CoxeterSystem.alternatingWord`, at the floor of a real `n`). -/
noncomputable abbrev SCoxeterAlternatingWordOf {α : Type} (a b : α) (n : ℝ) : List α := CoxeterSystem.alternatingWord a b ⌊n⌋₊
/-- (batch S) The coefficients of a polynomial from the leading one down to the constant one (Mathlib
`Polynomial.coeffList`; the empty list for `0`). -/
abbrev SPolyCoeffListOf {α : Type} [Ring α] (p : Polynomial α) : List α := p.coeffList
/-- (batch S) The list has period `p`: its entry at `i + p` is the one at `i` wherever both exist (Mathlib
`List.HasPeriod`, at the floor of a real `p`). -/
noncomputable abbrev SListHasPeriodOf {α : Type} (l : List α) (p : ℝ) : Prop := l.HasPeriod ⌊p⌋₊
/-- (batch S) The number of sign changes between consecutive nonzero entries (Mathlib `List.signVariations`). -/
abbrev SListSignVariationsOf {α : Type} [Zero α] [LinearOrder α] (l : List α) : ℝ := (l.signVariations : ℝ)
/-- (batch S) `[x, f x, …, f^[n - 1] x]` (Mathlib `List.iterate f x n`, at the floor of a real `n`). -/
noncomputable abbrev SListIterateOf {α : Type} (n : ℝ) (x : α) (f : α → α) : List α := List.iterate f x ⌊n⌋₊
/-- (batch S) The last entry of a list of elements of a nonempty type, a chosen element for the empty list (Mathlib
`List.getLastI`, with `Classical.arbitrary` as the default). -/
noncomputable abbrev SListGetLastIOf {α : Type} [Nonempty α] (l : List α) : α := @List.getLastI α ⟨Classical.arbitrary α⟩ l
/-- (batch S) The list without its last `n` entries (Mathlib `List.rdrop`, at the floor of a real `n`). -/
noncomputable abbrev SListRdropOf {α : Type} (l : List α) (n : ℝ) : List α := l.rdrop ⌊n⌋₊
/-- (batch S) The last `n` entries of a list (Mathlib `List.rtake`, at the floor of a real `n`). -/
noncomputable abbrev SListRtakeOf {α : Type} (l : List α) (n : ℝ) : List α := l.rtake ⌊n⌋₊
/-- (batch S) The list `r_1, …, r_n` of elements of `R` is weakly regular on the module `M`: each `r_i` is a nonzerodivisor on
`M / (r_1, …, r_(i-1)) M` (Mathlib `RingTheory.Sequence.IsWeaklyRegular M rs`; the set only names the module). -/
abbrev SIsWeaklyRegularOf {M R : Type} [CommRing R] [AddCommGroup M] [Module R M] (_ : Set M) (rs : List R) : Prop :=
  RingTheory.Sequence.IsWeaklyRegular M rs
/-- (batch S) The list is a regular sequence on the module `M`: weakly regular and `M / (r_1, …, r_n) M ≠ 0` (Mathlib
`RingTheory.Sequence.IsRegular M rs`; the set only names the module). -/
abbrev SIsRegularSeqOf {M R : Type} [CommRing R] [AddCommGroup M] [Module R M] (_ : Set M) (rs : List R) : Prop :=
  RingTheory.Sequence.IsRegular M rs
/-- (batch S) `x` is an element of the multiset `s` (Mathlib `x ∈ s`, `Multiset.Mem`). -/
abbrev SMultisetMemOf {α : Type} (s : Multiset α) (x : α) : Prop := x ∈ s
/-- (batch S) The number of elements of a multiset counted with their multiplicities (Mathlib `Multiset.card`). -/
abbrev SMultisetCardOf {α : Type} (s : Multiset α) : ℝ := (Multiset.card s : ℝ)
/-- (batch S) The number of elements of a multiset of multisets, with multiplicities (Mathlib `Multiset.card`). -/
abbrev SMultisetCardMSSOf {α : Type} (S : Multiset (Multiset α)) : ℝ := (Multiset.card S : ℝ)
/-- (batch S) The sum of two multisets: the multiplicities add (Mathlib `s + t`). -/
abbrev SMultisetAddOf {α : Type} (s t : Multiset α) : Multiset α := Multiset.add s t
/-- (batch S) The multiset of the entries of a list, with their multiplicities (Mathlib `Multiset.ofList`, `↑l`). -/
abbrev SMultisetOfListOf {α : Type} (l : List α) : Multiset α := (l : Multiset α)
open Classical in
/-- (batch S) The difference of two multisets: the multiplicities subtract, down to `0` (Mathlib `s - t`, `Multiset.sub`). -/
noncomputable abbrev SMultisetSubOf {α : Type} (s t : Multiset α) : Multiset α := Multiset.sub s t
/-- (batch S) `s` is a submultiset of `t`: every element occurs in `t` at least as often as in `s` (Mathlib `s ≤ t`, `Multiset.Le`). -/
abbrev SMultisetLeOf {α : Type} (t s : Multiset α) : Prop := Multiset.Le s t
/-- (batch S) Every element of `s` is an element of `t`, multiplicities left aside (Mathlib `s ⊆ t`, `Multiset.Subset`). -/
abbrev SMultisetSubsetOf {α : Type} (t s : Multiset α) : Prop := Multiset.Subset s t
open Classical in
/-- (batch S) The union of two multisets: the larger of the two multiplicities (Mathlib `s ∪ t`, `Multiset.union`). -/
noncomputable abbrev SMultisetUnionOf {α : Type} (s t : Multiset α) : Multiset α := Multiset.union s t
open Classical in
/-- (batch S) The intersection of two multisets: the smaller of the two multiplicities (Mathlib `s ∩ t`, `Multiset.inter`). -/
noncomputable abbrev SMultisetInterOf {α : Type} (s t : Multiset α) : Multiset α := Multiset.inter s t
/-- (batch S) The empty multiset of elements of the type that the set names (Mathlib `0`, `Multiset.zero`). -/
abbrev SMultisetZeroOf {α : Type} (_ : Set α) : Multiset α := Multiset.zero
/-- (batch S) The image of a multiset under a map, multiplicities added (Mathlib `Multiset.map`). -/
abbrev SMultisetMapOf {α β : Type} (s : Multiset α) (f : α → β) : Multiset β := s.map f
open Classical in
/-- (batch S) The multiplicity of `x` in the multiset `s` (Mathlib `Multiset.count`). -/
noncomputable abbrev SMultisetCountOf {α : Type} (x : α) (s : Multiset α) : ℝ := (s.count x : ℝ)
/-- (batch S) The multiset with one more copy of `x` (Mathlib `Multiset.cons`, `x ::ₘ s`). -/
abbrev SMultisetConsOf {α : Type} (s : Multiset α) (x : α) : Multiset α := x ::ₘ s
/-- (batch S) No element of the multiset occurs twice (Mathlib `Multiset.Nodup`). -/
abbrev SMultisetNodupOf {α : Type} (s : Multiset α) : Prop := s.Nodup
/-- (batch S) The normalized prime factors of an element of a normalized unique factorization domain, with
multiplicities; `0` for `0` (Mathlib `UniqueFactorizationMonoid.normalizedFactors`). -/
noncomputable abbrev SNormalizedFactorsOf {α : Type} [CommRing α] [NormalizationMonoid α] [UniqueFactorizationMonoid α] (a : α) : Multiset α :=
  UniqueFactorizationMonoid.normalizedFactors a
open Classical in
/-- (batch S) The multiset with one copy of `x` less, `s` where `x` is no element (Mathlib `Multiset.erase`). -/
noncomputable abbrev SMultisetEraseOf {α : Type} (s : Multiset α) (x : α) : Multiset α := s.erase x
open Classical in
/-- (batch S) The multiset with each element once (Mathlib `Multiset.dedup`). -/
noncomputable abbrev SMultisetDedupOf {α : Type} (s : Multiset α) : Multiset α := s.dedup
/-- (batch S) `n` copies of `x` (Mathlib `Multiset.replicate`, at the floor of a real `n`). -/
noncomputable abbrev SMultisetReplicateOf {α : Type} (n : ℝ) (x : α) : Multiset α := Multiset.replicate ⌊n⌋₊ x
/-- (batch S) A multiset of irreducible factors of an element of a unique factorization domain whose product is
associated to it, chosen once; `0` for `0` (Mathlib `UniqueFactorizationMonoid.factors`). -/
noncomputable abbrev SUFMFactorsOf {α : Type} [CommRing α] [UniqueFactorizationMonoid α] (a : α) : Multiset α :=
  UniqueFactorizationMonoid.factors a
open Classical in
/-- (batch S) The number of elements of `s` in the set `A`, with multiplicities (Mathlib `Multiset.countP (· ∈ A) s`). -/
noncomputable abbrev SMultisetCountPOf {α : Type} (A : Set α) (s : Multiset α) : ℝ := (s.countP (· ∈ A) : ℝ)
open Classical in
/-- (batch S) `s` with `x` added where it is no element of `s` (Mathlib `Multiset.ndinsert`). -/
noncomputable abbrev SMultisetNdinsertOf {α : Type} (x : α) (s : Multiset α) : Multiset α := s.ndinsert x
/-- (batch S) The multiset of the submultisets of a multiset, one for each choice of its copies (Mathlib `Multiset.powerset`). -/
abbrev SMultisetPowersetOf {α : Type} (s : Multiset α) : Multiset (Multiset α) := s.powerset
/-- (batch S) The submultisets with `n` elements (Mathlib `Multiset.powersetCard`, at the floor of a real `n`). -/
noncomputable abbrev SMultisetPowersetCardOf {α : Type} (n : ℝ) (s : Multiset α) : Multiset (Multiset α) := Multiset.powersetCard ⌊n⌋₊ s
/-- (batch S) The `n`th elementary symmetric function of the elements of `s`: the sum of the products of its
submultisets with `n` elements (Mathlib `Multiset.esymm`, at the floor of a real `n`). -/
noncomputable abbrev SMultisetEsymmOf {α : Type} [CommRing α] (s : Multiset α) (n : ℝ) : α := s.esymm ⌊n⌋₊
/-- (batch S) The normalized greatest common divisor of the elements of a multiset (Mathlib `Multiset.gcd`). -/
noncomputable abbrev SMultisetGcdOf {α : Type} [CommRing α] [NormalizedGCDMonoid α] (s : Multiset α) : α := s.gcd
/-- (batch S) The normalized least common multiple of the elements of a multiset (Mathlib `Multiset.lcm`). -/
noncomputable abbrev SMultisetLcmOf {α : Type} [CommRing α] [NormalizedGCDMonoid α] (s : Multiset α) : α := s.lcm
/-- (batch S) The supremum of the elements of a multiset, the least element for the empty one (Mathlib `Multiset.sup`). -/
abbrev SMultisetSupOf {α : Type} [SemilatticeSup α] [OrderBot α] (s : Multiset α) : α := s.sup
/-- (batch S) The infimum of the elements of a multiset, the greatest element for the empty one (Mathlib `Multiset.inf`). -/
abbrev SMultisetInfOf {α : Type} [SemilatticeInf α] [OrderTop α] (s : Multiset α) : α := s.inf
/-- (batch S) The roots of `X^n - a` with their multiplicities (Mathlib `Polynomial.nthRoots`, at the floor of a real `n`). -/
noncomputable abbrev SNthRootsOf {α : Type} [CommRing α] [IsDomain α] (n : ℝ) (a : α) : Multiset α := Polynomial.nthRoots ⌊n⌋₊ a
/-- (batch S) The sum of the multisets of a multiset of multisets (Mathlib `Multiset.join`). -/
abbrev SMultisetJoinOf {α : Type} (S : Multiset (Multiset α)) : Multiset α := S.join
open Classical in
/-- (batch S) The number of distinct orderings of the elements of a multiset, `n! / ∏ (multiplicity)!` (Mathlib
`Multiset.countPerms`). -/
noncomputable abbrev SMultisetCountPermsOf {α : Type} (s : Multiset α) : ℝ := (s.countPerms : ℝ)
/-- (batch S) The natural number whose digits in base `b` are the entries of `L`, the least significant first:
`L_0 + b L_1 + b^2 L_2 + …` (Mathlib `Nat.ofDigits b L`, at the floors of the real numbers). -/
noncomputable abbrev SNatOfDigitsOf (L : List ℝ) (b : ℝ) : ℝ := ((Nat.ofDigits ⌊b⌋₊ (L.map fun x => ⌊x⌋₊) : ℕ) : ℝ)
/-- (batch S) The list of the natural numbers `n, n + 1, …, m - 1` (Mathlib `List.Ico n m`, at the floors of the real numbers). -/
noncomputable abbrev SListIcoOf (n m : ℝ) : List ℝ := (List.Ico ⌊n⌋₊ ⌊m⌋₊).map fun k : ℕ => (k : ℝ)
/-- (batch S) The positions of the binary digits `1` of a natural number, in increasing order (Mathlib `Nat.bitIndices`, at
the floor of a real number). -/
noncomputable abbrev SNatBitIndicesOf (n : ℝ) : List ℝ := (Nat.bitIndices ⌊n⌋₊).map fun k : ℕ => (k : ℝ)
/-- (batch S) The Zeckendorf representation of a natural number: the indices of non-consecutive Fibonacci numbers, from `2`
on, that add up to it, in decreasing order (Mathlib `Nat.zeckendorf`, at the floor of a real number). -/
noncomputable abbrev SNatZeckendorfOf (n : ℝ) : List ℝ := (Nat.zeckendorf ⌊n⌋₊).map fun k : ℕ => (k : ℝ)
/-- (batch S) The list is a Zeckendorf representation: decreasing indices `≥ 2` of non-consecutive Fibonacci numbers
(Mathlib `List.IsZeckendorfRep`, of the floors of the entries). -/
noncomputable abbrev SListIsZeckendorfRepOf (L : List ℝ) : Prop := (L.map fun x => ⌊x⌋₊).IsZeckendorfRep
/-- (batch S) `[i₀, …, iₙ]` is `m`-admissible: `i₀ < ⋯ < iₙ` and `i_k ≤ m + k` for every `k` (Mathlib
`SimplexCategoryGenRel.IsAdmissible`, of the floors). -/
noncomputable abbrev SIsAdmissibleOf (m : ℝ) (L : List ℝ) : Prop := SimplexCategoryGenRel.IsAdmissible ⌊m⌋₊ (L.map fun x => ⌊x⌋₊)
/-- (batch S) The multiset `{0, 1, …, n - 1}` (Mathlib `Multiset.range`, at the floor of a real number). -/
noncomputable abbrev SMultisetRangeOf (n : ℝ) : Multiset ℝ := (Multiset.range ⌊n⌋₊).map fun k : ℕ => (k : ℝ)
/-- (batch S) The multinomial coefficient `(Σ m)! / ∏ m_i!` of a multiset of natural numbers (Mathlib `Multiset.multinomial`,
of the floors). -/
noncomputable abbrev SMultisetMultinomialOf (s : Multiset ℝ) : ℝ := ((s.map fun x => ⌊x⌋₊).multinomial : ℝ)
/-- (batch S) The number of partitions of a set of `Σ m` elements into parts of the sizes `m_i` (Mathlib `Multiset.bell`, of
the floors). -/
noncomputable abbrev SMultisetBellOf (s : Multiset ℝ) : ℝ := ((s.map fun x => ⌊x⌋₊).bell : ℝ)
/-- (batch S) `f+g` of two formal power series (Mathlib `f + g`). -/
noncomputable abbrev SPowerSeriesAddOf {α : Type} [Ring α] (f g : PowerSeries α) : PowerSeries α := f + g
/-- (batch S) `f-g` of two formal power series (Mathlib `f - g`). -/
noncomputable abbrev SPowerSeriesSubOf {α : Type} [Ring α] (f g : PowerSeries α) : PowerSeries α := f - g
/-- (batch S) `fg` of two formal power series (Mathlib `f * g`). -/
noncomputable abbrev SPowerSeriesMulOf {α : Type} [Ring α] (f g : PowerSeries α) : PowerSeries α := f * g
/-- (batch S) `-f` of a formal power series. -/
noncomputable abbrev SPowerSeriesNegOf {α : Type} [Ring α] (f : PowerSeries α) : PowerSeries α := -f
/-- (batch S) `f^n` of a formal power series, `n` natural (at the floor of a real `n`). -/
noncomputable abbrev SPowerSeriesPowOf {α : Type} [Ring α] (f : PowerSeries α) (n : ℝ) : PowerSeries α := f ^ ⌊n⌋₊
/-- (batch S) The coefficient of `X^n` of a formal power series (Mathlib `PowerSeries.coeff n f`, at the floor of a real `n`). -/
noncomputable abbrev SPowerSeriesCoeffOf {α : Type} [Ring α] (n : ℝ) (f : PowerSeries α) : α := PowerSeries.coeff ⌊n⌋₊ f
/-- (batch S) The constant coefficient of a formal power series (Mathlib `PowerSeries.constantCoeff`). -/
noncomputable abbrev SPowerSeriesConstantCoeffOf {α : Type} [Ring α] (f : PowerSeries α) : α := PowerSeries.constantCoeff f
/-- (batch S) The variable `X` as a formal power series over the ring whose elements the set has, which only names the ring
(Mathlib `PowerSeries.X`). -/
noncomputable abbrev SPowerSeriesXOf {α : Type} [Ring α] (_ : Set α) : PowerSeries α := PowerSeries.X
/-- (batch S) An element of the ring as a constant formal power series (Mathlib `PowerSeries.C`). -/
noncomputable abbrev SPowerSeriesCOf {α : Type} [Ring α] (a : α) : PowerSeries α := PowerSeries.C a
/-- (batch S) A polynomial as a formal power series (Mathlib `Polynomial.toPowerSeries`, the coercion `↑p`). -/
noncomputable abbrev SPolyToPowerSeriesOf {α : Type} [Ring α] (p : Polynomial α) : PowerSeries α := p.toPowerSeries
/-- (batch S) The polynomial of the terms of degree below `n` of a formal power series (Mathlib `PowerSeries.trunc n f`, at the
floor of a real `n`). -/
noncomputable abbrev SPowerSeriesTruncOf {α : Type} [Ring α] (f : PowerSeries α) (n : ℝ) : Polynomial α := PowerSeries.trunc ⌊n⌋₊ f
/-- (batch S) The formal power series whose coefficient of `X^n` is `a n` (Mathlib `PowerSeries.mk`, of the sequence at the
natural numbers). -/
noncomputable abbrev SPowerSeriesMkOf {α : Type} (a : ℝ → α) : PowerSeries α := PowerSeries.mk fun n => a n
/-- (batch S) The formal derivative of a formal power series (Mathlib `PowerSeries.derivative`). -/
noncomputable abbrev SPowerSeriesDerivOf {α : Type} [CommRing α] (f : PowerSeries α) : PowerSeries α := PowerSeries.derivative (R := α) f
/-- (batch S) The monomial `a X^n` as a formal power series (Mathlib `PowerSeries.monomial n a`, at the floor of a real `n`). -/
noncomputable abbrev SPowerSeriesMonomialOf {α : Type} [Ring α] (n : ℝ) (a : α) : PowerSeries α := PowerSeries.monomial ⌊n⌋₊ a
/-- (batch S) `∑ aₙ X^(n p)` from `∑ aₙ X^n` for a natural number `p ≠ 0`; the series itself for `p = 0` (Mathlib
`PowerSeries.expand p`, at the floor of a real `p`). -/
noncomputable abbrev SPowerSeriesExpandOf {α : Type} [CommRing α] (p : ℝ) (f : PowerSeries α) : PowerSeries α :=
  if h : ⌊p⌋₊ ≠ 0 then PowerSeries.expand ⌊p⌋₊ h f else f
/-- (batch S) `f(aX)` of a formal power series `f(X)` (Mathlib `PowerSeries.rescale a f`). -/
noncomputable abbrev SPowerSeriesRescaleOf {α : Type} [CommRing α] (a : α) (f : PowerSeries α) : PowerSeries α := PowerSeries.rescale a f
/-- (batch S) `∑ X^n / n!`, the power series of the exponential function at `0` over a field of characteristic zero, which the set only names (Mathlib `PowerSeries.exp K`). -/
noncomputable abbrev SPowerSeriesExpOf {α : Type} [Field α] [CharZero α] (_ : Set α) : PowerSeries α := PowerSeries.exp α
/-- (batch S) `X - X^2/2 + X^3/3 - ⋯`, the power series of `log(1 + X)` over a field of characteristic zero, which the set only names (Mathlib `PowerSeries.log K`). -/
noncomputable abbrev SPowerSeriesLogOf {α : Type} [Field α] [CharZero α] (_ : Set α) : PowerSeries α := PowerSeries.log α
/-- (batch S) `X - X^3/3! + X^5/5! - ⋯`, the power series of the sine at `0` over a field of characteristic zero, which the set only names (Mathlib `PowerSeries.sin K`). -/
noncomputable abbrev SPowerSeriesSinOf {α : Type} [Field α] [CharZero α] (_ : Set α) : PowerSeries α := PowerSeries.sin α
/-- (batch S) `1 - X^2/2! + X^4/4! - ⋯`, the power series of the cosine at `0` over a field of characteristic zero, which the set only names (Mathlib `PowerSeries.cos K`). -/
noncomputable abbrev SPowerSeriesCosOf {α : Type} [Field α] [CharZero α] (_ : Set α) : PowerSeries α := PowerSeries.cos α
/-- (batch S) A nonzero formal power series divided by the largest power of `X` that divides it; `0` for `0` (Mathlib
`PowerSeries.divXPowOrder`). -/
noncomputable abbrev SPowerSeriesDivXPowOrderOf {α : Type} [Ring α] (f : PowerSeries α) : PowerSeries α := f.divXPowOrder
/-- (batch S) The inverse of `(1 - X)^d`, `∑ binom(d - 1 + n, d - 1) X^n` (Mathlib `PowerSeries.invOneSubPow S d`, its value as
a power series; the set only names the ring; at the floor of a real `d`). -/
noncomputable abbrev SPowerSeriesInvOneSubPowOf {α : Type} [CommRing α] (_ : Set α) (d : ℝ) : PowerSeries α := ↑(PowerSeries.invOneSubPow α ⌊d⌋₊)
/-- The class of morphisms of a category (Mathlib `MorphismProperty C`) of a set of its morphisms with
their ends: `f : X ⟶ Y` is in it where `⟨X, Y, f⟩` is in the set. -/
def UMorphismPropertyOf {C : Type} [Leanify.Types.SmallCategory C] (W : Set (ArrowsOf C)) : CategoryTheory.MorphismProperty C :=
  fun X Y f => (⟨X, ⟨Y, f⟩⟩ : Σ X Y : C, X ⟶ Y) ∈ W
/-- The set of the morphisms with their ends of a class of morphisms of a category. -/
def USetOfMorphisms {C : Type} [Leanify.Types.SmallCategory C] (P : CategoryTheory.MorphismProperty C) : Set (ArrowsOf C) :=
  fun a => P a.2.2
abbrev UIsMultiplicativeOf {C : Type} [Leanify.Types.SmallCategory C] (W : Set (ArrowsOf C)) : Prop := (UMorphismPropertyOf W).IsMultiplicative
abbrev URespectsIsoOf {C : Type} [Leanify.Types.SmallCategory C] (W : Set (ArrowsOf C)) : Prop := (UMorphismPropertyOf W).RespectsIso
abbrev UStableCompOf {C : Type} [Leanify.Types.SmallCategory C] (W : Set (ArrowsOf C)) : Prop := (UMorphismPropertyOf W).IsStableUnderComposition
abbrev UContainsIdOf {C : Type} [Leanify.Types.SmallCategory C] (W : Set (ArrowsOf C)) : Prop := (UMorphismPropertyOf W).ContainsIdentities
abbrev UStableBaseChangeOf {C : Type} [Leanify.Types.SmallCategory C] (W : Set (ArrowsOf C)) : Prop := (UMorphismPropertyOf W).IsStableUnderBaseChange
abbrev UStableCobaseChangeOf {C : Type} [Leanify.Types.SmallCategory C] (W : Set (ArrowsOf C)) : Prop := (UMorphismPropertyOf W).IsStableUnderCobaseChange
abbrev UStableRetractsOf {C : Type} [Leanify.Types.SmallCategory C] (W : Set (ArrowsOf C)) : Prop := (UMorphismPropertyOf W).IsStableUnderRetracts
abbrev UTwoOutOfThreeOf {C : Type} [Leanify.Types.SmallCategory C] (W : Set (ArrowsOf C)) : Prop := (UMorphismPropertyOf W).HasTwoOutOfThreeProperty
abbrev ULeftFractionsOf {C : Type} [Leanify.Types.SmallCategory C] (W : Set (ArrowsOf C)) : Prop := (UMorphismPropertyOf W).HasLeftCalculusOfFractions
abbrev URightFractionsOf {C : Type} [Leanify.Types.SmallCategory C] (W : Set (ArrowsOf C)) : Prop := (UMorphismPropertyOf W).HasRightCalculusOfFractions
abbrev UMonomorphismsClassOf {C : Type} [Leanify.Types.SmallCategory C] (_ : Set C) : Set (ArrowsOf C) := USetOfMorphisms (CategoryTheory.MorphismProperty.monomorphisms C)
abbrev UEpimorphismsClassOf {C : Type} [Leanify.Types.SmallCategory C] (_ : Set C) : Set (ArrowsOf C) := USetOfMorphisms (CategoryTheory.MorphismProperty.epimorphisms C)
abbrev UIsomorphismsClassOf {C : Type} [Leanify.Types.SmallCategory C] (_ : Set C) : Set (ArrowsOf C) := USetOfMorphisms (CategoryTheory.MorphismProperty.isomorphisms C)
abbrev UMorphIsoClosureOf {C : Type} [Leanify.Types.SmallCategory C] (W : Set (ArrowsOf C)) : Set (ArrowsOf C) := USetOfMorphisms (UMorphismPropertyOf W).isoClosure
abbrev URlpOf {C : Type} [Leanify.Types.SmallCategory C] (W : Set (ArrowsOf C)) : Set (ArrowsOf C) := USetOfMorphisms (UMorphismPropertyOf W).rlp
abbrev ULlpOf {C : Type} [Leanify.Types.SmallCategory C] (W : Set (ArrowsOf C)) : Set (ArrowsOf C) := USetOfMorphisms (UMorphismPropertyOf W).llp
abbrev UIsInvertedByOf {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] (W : Set (ArrowsOf C)) (F : UFunctorOf C D) : Prop := (UMorphismPropertyOf W).IsInvertedBy F
abbrev UMorphInverseImageOf {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] (W : Set (ArrowsOf D)) (F : UFunctorOf C D) : Set (ArrowsOf C) := USetOfMorphisms ((UMorphismPropertyOf W).inverseImage F)
abbrev UIsLocalizationOf {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] (L : UFunctorOf C D) (W : Set (ArrowsOf C)) : Prop := L.IsLocalization (UMorphismPropertyOf W)
abbrev UIsoClosedOf {C : Type} [Leanify.Types.SmallCategory C] (A : Set C) : Prop := CategoryTheory.ObjectProperty.IsClosedUnderIsomorphisms (fun X => X ∈ A)
abbrev UObjIsoClosureOf {C : Type} [Leanify.Types.SmallCategory C] (A : Set C) : Set C := fun X => CategoryTheory.ObjectProperty.isoClosure (fun X => X ∈ A) X
abbrev UEssImageOf {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] (F : UFunctorOf C D) : Set D := fun Y => F.essImage Y
abbrev UIsSeparatingOf {C : Type} [Leanify.Types.SmallCategory C] (A : Set C) : Prop := CategoryTheory.ObjectProperty.IsSeparating (fun X => X ∈ A)
abbrev UIsCoseparatingOf {C : Type} [Leanify.Types.SmallCategory C] (A : Set C) : Prop := CategoryTheory.ObjectProperty.IsCoseparating (fun X => X ∈ A)
abbrev UIsLimitPointOf {J C : Type} [Leanify.Types.SmallCategory J] [Leanify.Types.SmallCategory C] (F : UFunctorOf J C) (L : C) : Prop :=
  ∃ c : CategoryTheory.Limits.Cone F, c.pt = L ∧ Nonempty (CategoryTheory.Limits.IsLimit c)
abbrev UIsColimitPointOf {J C : Type} [Leanify.Types.SmallCategory J] [Leanify.Types.SmallCategory C] (F : UFunctorOf J C) (L : C) : Prop :=
  ∃ c : CategoryTheory.Limits.Cocone F, c.pt = L ∧ Nonempty (CategoryTheory.Limits.IsColimit c)
abbrev UIsEqualizerOf {C : Type} [Leanify.Types.SmallCategory C] {E X Y : C} (e : E ⟶ X) (f g : X ⟶ Y) : Prop := ∃ w : CategoryTheory.CategoryStruct.comp e f = CategoryTheory.CategoryStruct.comp e g, Nonempty (CategoryTheory.Limits.IsLimit (CategoryTheory.Limits.Fork.ofι e w))
abbrev UIsCoequalizerOf {C : Type} [Leanify.Types.SmallCategory C] {X Y Q : C} (c : Y ⟶ Q) (f g : X ⟶ Y) : Prop := ∃ w : CategoryTheory.CategoryStruct.comp f c = CategoryTheory.CategoryStruct.comp g c, Nonempty (CategoryTheory.Limits.IsColimit (CategoryTheory.Limits.Cofork.ofπ c w))
abbrev UIsKernelOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C] {K X Y : C} (k : K ⟶ X) (f : X ⟶ Y) : Prop := ∃ w : CategoryTheory.CategoryStruct.comp k f = 0, Nonempty (CategoryTheory.Limits.IsLimit (CategoryTheory.Limits.KernelFork.ofι k w))
abbrev UIsCokernelOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C] {X Y Q : C} (c : Y ⟶ Q) (f : X ⟶ Y) : Prop := ∃ w : CategoryTheory.CategoryStruct.comp f c = 0, Nonempty (CategoryTheory.Limits.IsColimit (CategoryTheory.Limits.CokernelCofork.ofπ c w))
abbrev ZFunctorMonoidalOf {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] [CategoryTheory.MonoidalCategory C] [CategoryTheory.MonoidalCategory D] (F : UFunctorOf C D) : Prop := Nonempty F.Monoidal
abbrev ZFunctorLaxMonoidalOf {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] [CategoryTheory.MonoidalCategory C] [CategoryTheory.MonoidalCategory D] (F : UFunctorOf C D) : Prop := Nonempty F.LaxMonoidal
abbrev ZFunctorOplaxMonoidalOf {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] [CategoryTheory.MonoidalCategory C] [CategoryTheory.MonoidalCategory D] (F : UFunctorOf C D) : Prop := Nonempty F.OplaxMonoidal
abbrev ZFunctorBraidedOf {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] [CategoryTheory.MonoidalCategory C] [CategoryTheory.MonoidalCategory D] [CategoryTheory.BraidedCategory C] [CategoryTheory.BraidedCategory D] (F : UFunctorOf C D) : Prop := Nonempty F.Braided
abbrev ZFunctorLaxBraidedOf {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] [CategoryTheory.MonoidalCategory C] [CategoryTheory.MonoidalCategory D] [CategoryTheory.BraidedCategory C] [CategoryTheory.BraidedCategory D] (F : UFunctorOf C D) : Prop := Nonempty F.LaxBraided
abbrev ZReflectiveOf {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] (F : UFunctorOf C D) : Prop := Nonempty (CategoryTheory.Reflective F)
abbrev ZCoreflectiveOf {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] (F : UFunctorOf C D) : Prop := Nonempty (CategoryTheory.Coreflective F)
abbrev ZMonadicRightAdjointOf {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] (F : UFunctorOf C D) : Prop := Nonempty (CategoryTheory.MonadicRightAdjoint F)
abbrev ZComonadicLeftAdjointOf {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] (F : UFunctorOf C D) : Prop := Nonempty (CategoryTheory.ComonadicLeftAdjoint F)
abbrev ZCreatesLimitsOf {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] (F : UFunctorOf C D) : Prop := Nonempty (CategoryTheory.CreatesLimits F)
abbrev ZCreatesColimitsOf {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] (F : UFunctorOf C D) : Prop := Nonempty (CategoryTheory.CreatesColimits F)
abbrev ZCreatesFiniteLimitsOf {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] (F : UFunctorOf C D) : Prop := Nonempty (CategoryTheory.Limits.CreatesFiniteLimits F)
abbrev ZCreatesFiniteColimitsOf {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] (F : UFunctorOf C D) : Prop := Nonempty (CategoryTheory.Limits.CreatesFiniteColimits F)
abbrev ZCreatesFiniteProductsOf {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] (F : UFunctorOf C D) : Prop := Nonempty (CategoryTheory.Limits.CreatesFiniteProducts F)
abbrev ZReflectsFiniteColimitsOf {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] (F : UFunctorOf C D) : Prop := CategoryTheory.Limits.ReflectsFiniteColimits F
abbrev ZFunctorIsDenseOf {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] (F : UFunctorOf C D) : Prop := F.IsDense
abbrev ZRepresentablyFlatOf {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] (F : UFunctorOf C D) : Prop := CategoryTheory.RepresentablyFlat F
abbrev ZRepresentablyCoflatOf {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] (F : UFunctorOf C D) : Prop := CategoryTheory.RepresentablyCoflat F
abbrev ZPreservesEffectiveEpisOf {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] (F : UFunctorOf C D) : Prop := F.PreservesEffectiveEpis
abbrev ZPreservesHomologyOf {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] [CategoryTheory.Limits.HasZeroMorphisms C] [CategoryTheory.Limits.HasZeroMorphisms D] (F : UFunctorOf C D) : Prop := ∃ _ : F.PreservesZeroMorphisms, F.PreservesHomology
abbrev ZHasWeakLimitOf {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] (F : UFunctorOf C D) : Prop := CategoryTheory.Limits.HasWeakLimit F
abbrev ZIsEventuallyConstantToOf {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] (F : UFunctorOf C D) (j : C) : Prop := F.IsEventuallyConstantTo j
abbrev ZIsEventuallyConstantFromOf {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] (F : UFunctorOf C D) (j : C) : Prop := F.IsEventuallyConstantFrom j
abbrev ZShiftFunctorOf {C A : Type} [Leanify.Types.SmallCategory C] [AddMonoid A] [Leanify.Types.HasShiftBy A C] (a : A) : UFunctorOf C C := CategoryTheory.shiftFunctor C a
abbrev ZPreservesLimitOf {J C D : Type} [Leanify.Types.SmallCategory J] [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] (K : UFunctorOf J C) (F : UFunctorOf C D) : Prop := CategoryTheory.Limits.PreservesLimit K F
abbrev ZPreservesColimitOf {J C D : Type} [Leanify.Types.SmallCategory J] [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] (K : UFunctorOf J C) (F : UFunctorOf C D) : Prop := CategoryTheory.Limits.PreservesColimit K F
abbrev ZReflectsLimitOf {J C D : Type} [Leanify.Types.SmallCategory J] [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] (K : UFunctorOf J C) (F : UFunctorOf C D) : Prop := CategoryTheory.Limits.ReflectsLimit K F
abbrev ZReflectsColimitOf {J C D : Type} [Leanify.Types.SmallCategory J] [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] (K : UFunctorOf J C) (F : UFunctorOf C D) : Prop := CategoryTheory.Limits.ReflectsColimit K F
abbrev ZCreatesLimitOf {J C D : Type} [Leanify.Types.SmallCategory J] [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] (K : UFunctorOf J C) (F : UFunctorOf C D) : Prop := Nonempty (CategoryTheory.CreatesLimit K F)
abbrev ZCreatesColimitOf {J C D : Type} [Leanify.Types.SmallCategory J] [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] (K : UFunctorOf J C) (F : UFunctorOf C D) : Prop := Nonempty (CategoryTheory.CreatesColimit K F)
abbrev ZHasLeftKanExtensionOf {C D J : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] [Leanify.Types.SmallCategory J] (K : UFunctorOf C J) (F : UFunctorOf C D) : Prop := CategoryTheory.Functor.HasLeftKanExtension K F
abbrev ZHasRightKanExtensionOf {C D J : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] [Leanify.Types.SmallCategory J] (K : UFunctorOf C J) (F : UFunctorOf C D) : Prop := CategoryTheory.Functor.HasRightKanExtension K F
abbrev ZHasPointwiseLeftKanExtensionOf {C D J : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] [Leanify.Types.SmallCategory J] (K : UFunctorOf C J) (F : UFunctorOf C D) : Prop := CategoryTheory.Functor.HasPointwiseLeftKanExtension K F
abbrev ZHasPointwiseRightKanExtensionOf {C D J : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] [Leanify.Types.SmallCategory J] (K : UFunctorOf C J) (F : UFunctorOf C D) : Prop := CategoryTheory.Functor.HasPointwiseRightKanExtension K F
abbrev ZFunctorCommShiftOf {C D A : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] [AddMonoid A] [Leanify.Types.HasShiftBy A C] [Leanify.Types.HasShiftBy A D] (_ : Set A) (F : UFunctorOf C D) : Prop := Nonempty (F.CommShift A)
abbrev ZFunctorLinearOf {C D A : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] [Semiring A] [CategoryTheory.Preadditive C] [CategoryTheory.Preadditive D] [CategoryTheory.Linear A C] [CategoryTheory.Linear A D] (_ : Set A) (F : UFunctorOf C D) : Prop := ∃ _ : F.Additive, CategoryTheory.Functor.Linear A F
noncomputable abbrev XIdealAbsNormOf {S : Type} [CommRing S] [IsDedekindDomain S] [Infinite S] (I : Set S) : ℝ :=
  ((Ideal.absNorm (Ideal.span I) : ℕ) : ℝ)
abbrev XIsPRadicalOf {R S : Type} [CommRing R] [CommRing S] (p : ℝ) (f : R → S) : Prop :=
  ∃ ψ : R →+* S, ⇑ψ = f ∧ IsPRadical ψ ⌊p⌋₊
noncomputable abbrev XLagrangeInterpolateOf {ι F : Type} [Field F] (r v : ι → F) (s : Set ι) : Polynomial F := by
  classical exact Lagrange.interpolate (finsetOf s) v r
noncomputable abbrev XSumIDerivOf {R : Type} [Ring R] (p : Polynomial R) : Polynomial R := Polynomial.sumIDeriv p
noncomputable abbrev XNormalizedTraceOf {K F : Type} [Field F] [Field K] [Algebra F K] [CharZero F] [Algebra.IsIntegral F K] (a : K) : F :=
  Algebra.normalizedTrace F K a
/-- `f` is the map of an additive character (Mathlib `AddChar R S`). -/
abbrev XIsAddCharOf {R S : Type} [CommRing R] [CommRing S] (f : R → S) : Prop := ∃ ψ : AddChar R S, ⇑ψ = f
/-- `f` is the map of a multiplicative character (Mathlib `MulChar R S`). -/
abbrev XIsMulCharOf {R S : Type} [CommRing R] [CommRing S] (f : R → S) : Prop := ∃ ψ : MulChar R S, ⇑ψ = f
abbrev XAddCharIsPrimitiveOf {R S : Type} [CommRing R] [CommRing S] (f : R → S) : Prop := ∃ ψ : AddChar R S, ⇑ψ = f ∧ ψ.IsPrimitive
abbrev XMulCharIsQuadraticOf {R S : Type} [CommRing R] [CommRing S] (f : R → S) : Prop := ∃ ψ : MulChar R S, ⇑ψ = f ∧ ψ.IsQuadratic
noncomputable abbrev XGaussSumOf {R S : Type} [CommRing R] [Finite R] [CommRing S] (χ ψ : R → S) : S := by
  classical haveI := Fintype.ofFinite R; exact XAt (F := MulChar R S) χ (fun χ' => XAt (F := AddChar R S) ψ (fun ψ' => gaussSum χ' ψ') 0) 0
noncomputable abbrev XJacobiSumOf {R S : Type} [CommRing R] [Finite R] [CommRing S] (χ ψ : R → S) : S := by
  classical haveI := Fintype.ofFinite R; exact XAt (F := MulChar R S) χ (fun χ' => XAt (F := MulChar R S) ψ (fun ψ' => jacobiSum χ' ψ') 0) 0
abbrev XDifferentialDerivOf {R : Type} [CommRing R] [Differential R] (x : R) : R := Differential.deriv x
abbrev XIsUniformizerOf {R G : Type} [Ring R] [LinearOrderedCommGroupWithZero G] (v : R → G) (π : R) : Prop :=
  ∃ ψ : Valuation R G, ⇑ψ = v ∧ ∃ h : ψ.IsRankOneDiscrete, @Valuation.IsUniformizer G _ R _ ψ h π
abbrev XValuationRankLeOneOf {R G : Type} [Ring R] [LinearOrderedCommGroupWithZero G] (f : R → G) : Prop := ∃ ψ : Valuation R G, ⇑ψ = f ∧ Nonempty ψ.RankLeOne
abbrev XAbsValueIsEuclideanOf {R : Type} [EuclideanDomain R] (v : R → ℝ) : Prop :=
  ∃ ψ : AbsoluteValue R ℝ, ⇑ψ = v ∧ ψ.IsEuclidean
noncomputable abbrev YPullbackOf {C : Type} [SmallCategory C] [CategoryTheory.Limits.HasPullbacks C] {X Y Z : C} (f : X ⟶ Z) (g : Y ⟶ Z) : C := CategoryTheory.Limits.pullback f g
noncomputable abbrev YPushoutOf {C : Type} [SmallCategory C] [CategoryTheory.Limits.HasPushouts C] {X Y Z : C} (f : X ⟶ Y) (g : X ⟶ Z) : C := CategoryTheory.Limits.pushout f g
noncomputable abbrev YKernelObjOf {C : Type} [SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C] [CategoryTheory.Limits.HasKernels C] {X Y : C} (f : X ⟶ Y) : C := CategoryTheory.Limits.kernel f
noncomputable abbrev YCokernelObjOf {C : Type} [SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C] [CategoryTheory.Limits.HasCokernels C] {X Y : C} (f : X ⟶ Y) : C := CategoryTheory.Limits.cokernel f
noncomputable abbrev YImageObjOf {C : Type} [SmallCategory C] [CategoryTheory.Limits.HasImages C] {X Y : C} (f : X ⟶ Y) : C := CategoryTheory.Limits.image f
noncomputable abbrev YEqualizerObjOf {C : Type} [SmallCategory C] [CategoryTheory.Limits.HasEqualizers C] {X Y : C} (f g : X ⟶ Y) : C := CategoryTheory.Limits.equalizer f g
noncomputable abbrev YCoequalizerObjOf {C : Type} [SmallCategory C] [CategoryTheory.Limits.HasCoequalizers C] {X Y : C} (f g : X ⟶ Y) : C := CategoryTheory.Limits.coequalizer f g
noncomputable abbrev YAbelianImageOf {C : Type} [SmallCategory C] [CategoryTheory.Abelian C] {X Y : C} (f : X ⟶ Y) : C := CategoryTheory.Abelian.image f
noncomputable abbrev YAbelianCoimageOf {C : Type} [SmallCategory C] [CategoryTheory.Abelian C] {X Y : C} (f : X ⟶ Y) : C := CategoryTheory.Abelian.coimage f
noncomputable abbrev YPullbackDiagonalObjOf {C : Type} [SmallCategory C] [CategoryTheory.Limits.HasPullbacks C] {X Y : C} (f : X ⟶ Y) : C := CategoryTheory.Limits.pullback.diagonalObj f
noncomputable abbrev YPullbackFstOf {C : Type} [SmallCategory C] [CategoryTheory.Limits.HasPullbacks C] {X Y Z : C} (f : X ⟶ Z) (g : Y ⟶ Z) : CategoryTheory.Limits.pullback f g ⟶ X := CategoryTheory.Limits.pullback.fst f g
noncomputable abbrev YPullbackSndOf {C : Type} [SmallCategory C] [CategoryTheory.Limits.HasPullbacks C] {X Y Z : C} (f : X ⟶ Z) (g : Y ⟶ Z) : CategoryTheory.Limits.pullback f g ⟶ Y := CategoryTheory.Limits.pullback.snd f g
noncomputable abbrev YPushoutInlOf {C : Type} [SmallCategory C] [CategoryTheory.Limits.HasPushouts C] {X Y Z : C} (f : X ⟶ Y) (g : X ⟶ Z) : Y ⟶ CategoryTheory.Limits.pushout f g := CategoryTheory.Limits.pushout.inl f g
noncomputable abbrev YPushoutInrOf {C : Type} [SmallCategory C] [CategoryTheory.Limits.HasPushouts C] {X Y Z : C} (f : X ⟶ Y) (g : X ⟶ Z) : Z ⟶ CategoryTheory.Limits.pushout f g := CategoryTheory.Limits.pushout.inr f g
noncomputable abbrev YKernelIotaOf {C : Type} [SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C] [CategoryTheory.Limits.HasKernels C] {X Y : C} (f : X ⟶ Y) : CategoryTheory.Limits.kernel f ⟶ X := CategoryTheory.Limits.kernel.ι f
noncomputable abbrev YCokernelPiOf {C : Type} [SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C] [CategoryTheory.Limits.HasCokernels C] {X Y : C} (f : X ⟶ Y) : Y ⟶ CategoryTheory.Limits.cokernel f := CategoryTheory.Limits.cokernel.π f
noncomputable abbrev YImageIotaOf {C : Type} [SmallCategory C] [CategoryTheory.Limits.HasImages C] {X Y : C} (f : X ⟶ Y) : CategoryTheory.Limits.image f ⟶ Y := CategoryTheory.Limits.image.ι f
noncomputable abbrev YFactorThruImageOf {C : Type} [SmallCategory C] [CategoryTheory.Limits.HasImages C] {X Y : C} (f : X ⟶ Y) : X ⟶ CategoryTheory.Limits.image f := CategoryTheory.Limits.factorThruImage f
noncomputable abbrev YEqualizerIotaOf {C : Type} [SmallCategory C] [CategoryTheory.Limits.HasEqualizers C] {X Y : C} (f g : X ⟶ Y) : CategoryTheory.Limits.equalizer f g ⟶ X := CategoryTheory.Limits.equalizer.ι f g
noncomputable abbrev YCoequalizerPiOf {C : Type} [SmallCategory C] [CategoryTheory.Limits.HasCoequalizers C] {X Y : C} (f g : X ⟶ Y) : Y ⟶ CategoryTheory.Limits.coequalizer f g := CategoryTheory.Limits.coequalizer.π f g
noncomputable abbrev YPullbackDiagonalOf {C : Type} [SmallCategory C] [CategoryTheory.Limits.HasPullbacks C] {X Y : C} (f : X ⟶ Y) : X ⟶ CategoryTheory.Limits.pullback f f := CategoryTheory.Limits.pullback.diagonal f
noncomputable abbrev YProdLiftOf {C : Type} [SmallCategory C] [CategoryTheory.Limits.HasBinaryProducts C] {W X Y : C} (f : W ⟶ X) (g : W ⟶ Y) : W ⟶ CategoryTheory.Limits.prod X Y := CategoryTheory.Limits.prod.lift f g
noncomputable abbrev YCoprodDescOf {C : Type} [SmallCategory C] [CategoryTheory.Limits.HasBinaryCoproducts C] {W X Y : C} (f : X ⟶ W) (g : Y ⟶ W) : CategoryTheory.Limits.coprod X Y ⟶ W := CategoryTheory.Limits.coprod.desc f g
noncomputable abbrev YProdMapOf {C : Type} [SmallCategory C] [CategoryTheory.Limits.HasBinaryProducts C] {W X Y Z : C} (f : W ⟶ Y) (g : X ⟶ Z) : CategoryTheory.Limits.prod W X ⟶ CategoryTheory.Limits.prod Y Z := CategoryTheory.Limits.prod.map f g
noncomputable abbrev YCoprodMapOf {C : Type} [SmallCategory C] [CategoryTheory.Limits.HasBinaryCoproducts C] {W X Y Z : C} (f : W ⟶ Y) (g : X ⟶ Z) : CategoryTheory.Limits.coprod W X ⟶ CategoryTheory.Limits.coprod Y Z := CategoryTheory.Limits.coprod.map f g
noncomputable abbrev YBiprodLiftOf {C : Type} [SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C] [CategoryTheory.Limits.HasBinaryBiproducts C] {W X Y : C} (f : W ⟶ X) (g : W ⟶ Y) : W ⟶ CategoryTheory.Limits.biprod X Y := CategoryTheory.Limits.biprod.lift f g
noncomputable abbrev YBiprodDescOf {C : Type} [SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C] [CategoryTheory.Limits.HasBinaryBiproducts C] {W X Y : C} (f : X ⟶ W) (g : Y ⟶ W) : CategoryTheory.Limits.biprod X Y ⟶ W := CategoryTheory.Limits.biprod.desc f g
noncomputable abbrev YBiprodMapOf {C : Type} [SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C] [CategoryTheory.Limits.HasBinaryBiproducts C] {W X Y Z : C} (f : W ⟶ Y) (g : X ⟶ Z) : CategoryTheory.Limits.biprod W X ⟶ CategoryTheory.Limits.biprod Y Z := CategoryTheory.Limits.biprod.map f g
noncomputable abbrev YWhiskerLeftOf {C : Type} [SmallCategory C] [CategoryTheory.MonoidalCategory C] {Y₁ Y₂ : C} (f : Y₁ ⟶ Y₂) (X : C) : CategoryTheory.MonoidalCategoryStruct.tensorObj X Y₁ ⟶ CategoryTheory.MonoidalCategoryStruct.tensorObj X Y₂ := CategoryTheory.MonoidalCategoryStruct.whiskerLeft X f
noncomputable abbrev YWhiskerRightOf {C : Type} [SmallCategory C] [CategoryTheory.MonoidalCategory C] {X₁ X₂ : C} (f : X₁ ⟶ X₂) (Y : C) : CategoryTheory.MonoidalCategoryStruct.tensorObj X₁ Y ⟶ CategoryTheory.MonoidalCategoryStruct.tensorObj X₂ Y := CategoryTheory.MonoidalCategoryStruct.whiskerRight f Y
noncomputable abbrev YTensorHomOf {C : Type} [SmallCategory C] [CategoryTheory.MonoidalCategory C] {X₁ Y₁ X₂ Y₂ : C} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) : CategoryTheory.MonoidalCategoryStruct.tensorObj X₁ X₂ ⟶ CategoryTheory.MonoidalCategoryStruct.tensorObj Y₁ Y₂ := CategoryTheory.MonoidalCategoryStruct.tensorHom f g
noncomputable abbrev YCartesianLiftOf {C : Type} [SmallCategory C] [CategoryTheory.CartesianMonoidalCategory C] {T X Y : C} (f : T ⟶ X) (g : T ⟶ Y) : T ⟶ CategoryTheory.MonoidalCategoryStruct.tensorObj X Y := CategoryTheory.CartesianMonoidalCategory.lift f g
noncomputable abbrev YProdFstOf {C : Type} [SmallCategory C] [CategoryTheory.Limits.HasBinaryProducts C] (X Y : C) : CategoryTheory.Limits.prod X Y ⟶ X := CategoryTheory.Limits.prod.fst
noncomputable abbrev YProdSndOf {C : Type} [SmallCategory C] [CategoryTheory.Limits.HasBinaryProducts C] (X Y : C) : CategoryTheory.Limits.prod X Y ⟶ Y := CategoryTheory.Limits.prod.snd
noncomputable abbrev YCoprodInlOf {C : Type} [SmallCategory C] [CategoryTheory.Limits.HasBinaryCoproducts C] (X Y : C) : X ⟶ CategoryTheory.Limits.coprod X Y := CategoryTheory.Limits.coprod.inl
noncomputable abbrev YCoprodInrOf {C : Type} [SmallCategory C] [CategoryTheory.Limits.HasBinaryCoproducts C] (X Y : C) : Y ⟶ CategoryTheory.Limits.coprod X Y := CategoryTheory.Limits.coprod.inr
noncomputable abbrev YBiprodInlOf {C : Type} [SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C] [CategoryTheory.Limits.HasBinaryBiproducts C] (X Y : C) : X ⟶ CategoryTheory.Limits.biprod X Y := CategoryTheory.Limits.biprod.inl
noncomputable abbrev YBiprodInrOf {C : Type} [SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C] [CategoryTheory.Limits.HasBinaryBiproducts C] (X Y : C) : Y ⟶ CategoryTheory.Limits.biprod X Y := CategoryTheory.Limits.biprod.inr
noncomputable abbrev YBiprodFstOf {C : Type} [SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C] [CategoryTheory.Limits.HasBinaryBiproducts C] (X Y : C) : CategoryTheory.Limits.biprod X Y ⟶ X := CategoryTheory.Limits.biprod.fst
noncomputable abbrev YBiprodSndOf {C : Type} [SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C] [CategoryTheory.Limits.HasBinaryBiproducts C] (X Y : C) : CategoryTheory.Limits.biprod X Y ⟶ Y := CategoryTheory.Limits.biprod.snd
noncomputable abbrev YTerminalFromOf {C : Type} [SmallCategory C] [CategoryTheory.Limits.HasTerminal C] (X : C) : X ⟶ CategoryTheory.Limits.terminal C := CategoryTheory.Limits.terminal.from X
noncomputable abbrev YInitialToOf {C : Type} [SmallCategory C] [CategoryTheory.Limits.HasInitial C] (X : C) : CategoryTheory.Limits.initial C ⟶ X := CategoryTheory.Limits.initial.to X
noncomputable abbrev YProdDiagOf {C : Type} [SmallCategory C] [CategoryTheory.Limits.HasBinaryProducts C] (X : C) : X ⟶ CategoryTheory.Limits.prod X X := CategoryTheory.Limits.diag X
noncomputable abbrev YTensorFstOf {C : Type} [SmallCategory C] [CategoryTheory.SemiCartesianMonoidalCategory C] (X Y : C) : CategoryTheory.MonoidalCategoryStruct.tensorObj X Y ⟶ X := CategoryTheory.SemiCartesianMonoidalCategory.fst X Y
noncomputable abbrev YTensorSndOf {C : Type} [SmallCategory C] [CategoryTheory.SemiCartesianMonoidalCategory C] (X Y : C) : CategoryTheory.MonoidalCategoryStruct.tensorObj X Y ⟶ Y := CategoryTheory.SemiCartesianMonoidalCategory.snd X Y
noncomputable abbrev YToUnitOf {C : Type} [SmallCategory C] [CategoryTheory.SemiCartesianMonoidalCategory C] (X : C) : X ⟶ CategoryTheory.MonoidalCategoryStruct.tensorUnit C := CategoryTheory.SemiCartesianMonoidalCategory.toUnit X
abbrev YGroupoidInvOf {C : Type} [SmallGroupoid C] {X Y : C} (f : X ⟶ Y) : Y ⟶ X := CategoryTheory.Groupoid.inv f
noncomputable abbrev YSigmaIotaOf {ι C : Type} [SmallCategory C] [HasCoproductsOf C] (F : ι → C) (i : ι) : F i ⟶ CategoryTheory.Limits.sigmaObj F := CategoryTheory.Limits.Sigma.ι F i
noncomputable abbrev YPiPiOf {ι C : Type} [SmallCategory C] [HasProductsOf C] (F : ι → C) (i : ι) : CategoryTheory.Limits.piObj F ⟶ F i := CategoryTheory.Limits.Pi.π F i
abbrev YHasPullbackOf {C : Type} [SmallCategory C]  {X Y Z : C} (f : X ⟶ Z) (g : Y ⟶ Z) : Prop := CategoryTheory.Limits.HasPullback f g
abbrev YHasPushoutOf {C : Type} [SmallCategory C]  {X Y Z : C} (f : X ⟶ Y) (g : X ⟶ Z) : Prop := CategoryTheory.Limits.HasPushout f g
abbrev YHasKernelOf {C : Type} [SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C] {X Y : C} (f : X ⟶ Y) : Prop := CategoryTheory.Limits.HasKernel f
abbrev YHasCokernelOf {C : Type} [SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C] {X Y : C} (f : X ⟶ Y) : Prop := CategoryTheory.Limits.HasCokernel f
abbrev YHasImageOf {C : Type} [SmallCategory C]  {X Y : C} (f : X ⟶ Y) : Prop := CategoryTheory.Limits.HasImage f
abbrev YHasEqualizerOf {C : Type} [SmallCategory C]  {X Y : C} (f g : X ⟶ Y) : Prop := CategoryTheory.Limits.HasEqualizer f g
abbrev YHasCoequalizerOf {C : Type} [SmallCategory C]  {X Y : C} (f g : X ⟶ Y) : Prop := CategoryTheory.Limits.HasCoequalizer f g
abbrev YIsPullbackOf {C : Type} [SmallCategory C]  {P X Y Z : C} (h : P ⟶ X) (k : P ⟶ Y) (f : X ⟶ Z) (g : Y ⟶ Z) : Prop := CategoryTheory.IsPullback h k f g
abbrev YIsPushoutOf {C : Type} [SmallCategory C]  {X Y Z P : C} (h : Y ⟶ P) (i : Z ⟶ P) (f : X ⟶ Y) (g : X ⟶ Z) : Prop := CategoryTheory.IsPushout f g h i
abbrev YIsSplitEpiOf {C : Type} [SmallCategory C]  {X Y : C} (f : X ⟶ Y) : Prop := CategoryTheory.IsSplitEpi f
abbrev YIsSplitMonoOf {C : Type} [SmallCategory C]  {X Y : C} (f : X ⟶ Y) : Prop := CategoryTheory.IsSplitMono f
abbrev YIsRegularEpiOf {C : Type} [SmallCategory C]  {X Y : C} (f : X ⟶ Y) : Prop := CategoryTheory.IsRegularEpi f
abbrev YIsRegularMonoOf {C : Type} [SmallCategory C]  {X Y : C} (f : X ⟶ Y) : Prop := CategoryTheory.IsRegularMono f
abbrev YStrongEpiOf {C : Type} [SmallCategory C]  {X Y : C} (f : X ⟶ Y) : Prop := CategoryTheory.StrongEpi f
abbrev YEffectiveEpiOf {C : Type} [SmallCategory C]  {X Y : C} (f : X ⟶ Y) : Prop := CategoryTheory.EffectiveEpi f
abbrev YWeakEquivalenceOf {C : Type} [SmallCategory C] [HomotopicalAlgebra.CategoryWithWeakEquivalences C] {X Y : C} (f : X ⟶ Y) : Prop := HomotopicalAlgebra.WeakEquivalence f
abbrev YFibrationOf {C : Type} [SmallCategory C] [HomotopicalAlgebra.CategoryWithFibrations C] {X Y : C} (f : X ⟶ Y) : Prop := HomotopicalAlgebra.Fibration f
abbrev YCofibrationOf {C : Type} [SmallCategory C] [HomotopicalAlgebra.CategoryWithCofibrations C] {X Y : C} (f : X ⟶ Y) : Prop := HomotopicalAlgebra.Cofibration f
abbrev YHasLiftingPropertyOf {C : Type} [SmallCategory C]  {A B X Y : C} (i : A ⟶ B) (p : X ⟶ Y) : Prop := CategoryTheory.HasLiftingProperty i p
abbrev YIsKernelPairOf {C : Type} [SmallCategory C]  {R X Y : C} (a b : R ⟶ X) (f : X ⟶ Y) : Prop := CategoryTheory.IsKernelPair f a b
abbrev YIsReflexivePairOf {C : Type} [SmallCategory C]  {A B : C} (f g : A ⟶ B) : Prop := CategoryTheory.IsReflexivePair f g
abbrev YHasPullbacksAlongOf {C : Type} [SmallCategory C]  {X Y : C} (f : X ⟶ Y) : Prop := CategoryTheory.Limits.HasPullbacksAlong f
abbrev YSigmaFiniteOf {α : Type} [MeasurableSpace α] (μ : MeasureTheory.Measure α) : Prop := MeasureTheory.SigmaFinite μ
abbrev YSFiniteOf {α : Type} [MeasurableSpace α] (μ : MeasureTheory.Measure α) : Prop := MeasureTheory.SFinite μ
abbrev YIsLocallyFiniteMeasureOf {α : Type} [MeasurableSpace α] [TopologicalSpace α] (μ : MeasureTheory.Measure α) : Prop := MeasureTheory.IsLocallyFiniteMeasure μ
abbrev YIsFiniteMeasureOnCompactsOf {α : Type} [MeasurableSpace α] [TopologicalSpace α] (μ : MeasureTheory.Measure α) : Prop := MeasureTheory.IsFiniteMeasureOnCompacts μ
abbrev YIsAddHaarMeasureOf {G : Type} [AddGroup G] [TopologicalSpace G] [MeasurableSpace G] (μ : MeasureTheory.Measure G) : Prop := MeasureTheory.Measure.IsAddHaarMeasure μ
abbrev YIsHaarMeasureOf {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] (μ : MeasureTheory.Measure G) : Prop := MeasureTheory.Measure.IsHaarMeasure μ
abbrev YIsOpenPosMeasureOf {α : Type} [MeasurableSpace α] [TopologicalSpace α] (μ : MeasureTheory.Measure α) : Prop := MeasureTheory.Measure.IsOpenPosMeasure μ
abbrev YIsAddLeftInvariantOf {G : Type} [MeasurableSpace G] [Add G] (μ : MeasureTheory.Measure G) : Prop := MeasureTheory.Measure.IsAddLeftInvariant μ
abbrev YIsAddRightInvariantOf {G : Type} [MeasurableSpace G] [Add G] (μ : MeasureTheory.Measure G) : Prop := MeasureTheory.Measure.IsAddRightInvariant μ
abbrev YIsMulLeftInvariantOf {G : Type} [MeasurableSpace G] [Mul G] (μ : MeasureTheory.Measure G) : Prop := MeasureTheory.Measure.IsMulLeftInvariant μ
abbrev YIsMulRightInvariantOf {G : Type} [MeasurableSpace G] [Mul G] (μ : MeasureTheory.Measure G) : Prop := MeasureTheory.Measure.IsMulRightInvariant μ
abbrev YIsNegInvariantOf {G : Type} [MeasurableSpace G] [Neg G] (μ : MeasureTheory.Measure G) : Prop := MeasureTheory.Measure.IsNegInvariant μ
abbrev YIsInvInvariantOf {G : Type} [MeasurableSpace G] [Inv G] (μ : MeasureTheory.Measure G) : Prop := MeasureTheory.Measure.IsInvInvariant μ
abbrev YNullSingletonOf {α : Type} [MeasurableSpace α] (μ : MeasureTheory.Measure α) : Prop := MeasureTheory.NullSingletonClass μ
abbrev YAbsContOf {α : Type} [MeasurableSpace α] (μ ν : MeasureTheory.Measure α) : Prop := MeasureTheory.Measure.AbsolutelyContinuous μ ν
abbrev YHaveLebesgueDecompositionOf {α : Type} [MeasurableSpace α] (μ ν : MeasureTheory.Measure α) : Prop := μ.HaveLebesgueDecomposition ν
abbrev YRegularOf {α : Type} [MeasurableSpace α] [TopologicalSpace α] (μ : MeasureTheory.Measure α) : Prop := MeasureTheory.Measure.Regular μ
abbrev YOuterRegularOf {α : Type} [MeasurableSpace α] [TopologicalSpace α] (μ : MeasureTheory.Measure α) : Prop := MeasureTheory.Measure.OuterRegular μ
abbrev YInnerRegularOf {α : Type} [MeasurableSpace α] [TopologicalSpace α] (μ : MeasureTheory.Measure α) : Prop := MeasureTheory.Measure.InnerRegular μ
abbrev YWeaklyRegularOf {α : Type} [MeasurableSpace α] [TopologicalSpace α] (μ : MeasureTheory.Measure α) : Prop := MeasureTheory.Measure.WeaklyRegular μ
abbrev YInnerRegularCompactLTTopOf {α : Type} [MeasurableSpace α] [TopologicalSpace α] (μ : MeasureTheory.Measure α) : Prop := MeasureTheory.Measure.InnerRegularCompactLTTop μ
abbrev YIsZeroOrProbabilityMeasureOf {α : Type} [MeasurableSpace α] (μ : MeasureTheory.Measure α) : Prop := MeasureTheory.IsZeroOrProbabilityMeasure μ
abbrev YIsUnifLocDoublingMeasureOf {α : Type} [PseudoMetricSpace α] [MeasurableSpace α] (μ : MeasureTheory.Measure α) : Prop := IsUnifLocDoublingMeasure μ
noncomputable abbrev YMeasureMapOf {α β : Type} [MeasurableSpace α] [MeasurableSpace β] (μ : MeasureTheory.Measure α) (f : α → β) : MeasureTheory.Measure β := μ.map f
noncomputable abbrev YMeasureComapOf {α β : Type} [MeasurableSpace α] [MeasurableSpace β] (ν : MeasureTheory.Measure β) (f : α → β) : MeasureTheory.Measure α := ν.comap f
noncomputable abbrev YMeasureRealOf {α : Type} [MeasurableSpace α] (s : Set α) (μ : MeasureTheory.Measure α) : ℝ := μ.real s
noncomputable abbrev YTiltedOf {α : Type} [MeasurableSpace α] (μ : MeasureTheory.Measure α) (f : α → ℝ) : MeasureTheory.Measure α := μ.tilted f
noncomputable abbrev YCountOf {α : Type} [MeasurableSpace α] (_ : Set α) : MeasureTheory.Measure α := MeasureTheory.Measure.count
noncomputable abbrev YSingularPartOf {α : Type} [MeasurableSpace α] (μ ν : MeasureTheory.Measure α) : MeasureTheory.Measure α := μ.singularPart ν
noncomputable abbrev YCondOf {Ω : Type} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) (s : Set Ω) : MeasureTheory.Measure Ω := ProbabilityTheory.cond μ s
noncomputable abbrev YToMeasurableOf {α : Type} [MeasurableSpace α] (s : Set α) (μ : MeasureTheory.Measure α) : Set α := MeasureTheory.toMeasurable μ s
noncomputable abbrev YConvOf {M : Type} [AddMonoid M] [MeasurableSpace M] (μ ν : MeasureTheory.Measure M) : MeasureTheory.Measure M := MeasureTheory.Measure.conv μ ν
noncomputable abbrev YMconvOf {M : Type} [Monoid M] [MeasurableSpace M] (μ ν : MeasureTheory.Measure M) : MeasureTheory.Measure M := MeasureTheory.Measure.mconv μ ν
noncomputable abbrev YHausdorffMeasureOf {X : Type} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X] (d : ℝ) (_ : Set X) : MeasureTheory.Measure X := MeasureTheory.Measure.hausdorffMeasure d
noncomputable abbrev YAverageOf {α E : Type} [MeasurableSpace α] [NormedAddCommGroup E] [NormedSpace ℝ E] (f : α → E) (μ : MeasureTheory.Measure α) : E := MeasureTheory.average μ f
noncomputable abbrev YCovarianceOf {Ω : Type} [MeasurableSpace Ω] (f g : Ω → ℝ) (μ : MeasureTheory.Measure Ω) : ℝ := ProbabilityTheory.covariance f g μ
noncomputable abbrev YMgfOf {Ω : Type} [MeasurableSpace Ω] (f : Ω → ℝ) (μ : MeasureTheory.Measure Ω) (t : ℝ) : ℝ := ProbabilityTheory.mgf f μ t
noncomputable abbrev YCgfOf {Ω : Type} [MeasurableSpace Ω] (f : Ω → ℝ) (μ : MeasureTheory.Measure Ω) (t : ℝ) : ℝ := ProbabilityTheory.cgf f μ t
noncomputable abbrev YLlrOf {α : Type} [MeasurableSpace α] (μ ν : MeasureTheory.Measure α) (x : α) : ℝ := MeasureTheory.llr μ ν x
abbrev YQuasiMeasurePreservingOf {α β : Type} [MeasurableSpace α] [MeasurableSpace β] (f : α → β) (μ : MeasureTheory.Measure α) (ν : MeasureTheory.Measure β) : Prop := MeasureTheory.Measure.QuasiMeasurePreserving f μ ν
abbrev YHasLawOf {Ω β : Type} [MeasurableSpace Ω] [MeasurableSpace β] (f : Ω → β) (ν : MeasureTheory.Measure β) (μ : MeasureTheory.Measure Ω) : Prop := ProbabilityTheory.HasLaw f ν μ
abbrev YIdentDistribOf {Ω β : Type} [MeasurableSpace Ω] [MeasurableSpace β] (f g : Ω → β) (μ ν : MeasureTheory.Measure Ω) : Prop := ProbabilityTheory.IdentDistrib f g μ ν
abbrev YIndepFunOf {Ω β γ : Type} [MeasurableSpace Ω] [MeasurableSpace β] [MeasurableSpace γ] (f : Ω → β) (g : Ω → γ) (μ : MeasureTheory.Measure Ω) : Prop := ProbabilityTheory.IndepFun f g μ
abbrev YIndepSetsOf {Ω : Type} [MeasurableSpace Ω] (S T : Set (Set Ω)) (μ : MeasureTheory.Measure Ω) : Prop := ProbabilityTheory.IndepSets S T μ
abbrev YiIndepFunOf {ι Ω β : Type} [MeasurableSpace Ω] [MeasurableSpace β] (F : ι → Ω → β) (μ : MeasureTheory.Measure Ω) : Prop := ProbabilityTheory.iIndepFun F μ
abbrev YAEDisjointOf {α : Type} [MeasurableSpace α] (s t : Set α) (μ : MeasureTheory.Measure α) : Prop := MeasureTheory.AEDisjoint μ s t
abbrev YErgodicOf {α : Type} [MeasurableSpace α] (f : α → α) (μ : MeasureTheory.Measure α) : Prop := Ergodic f μ
abbrev YHasFiniteIntegralOf {α E : Type} [MeasurableSpace α] [NormedAddCommGroup E] (f : α → E) (μ : MeasureTheory.Measure α) : Prop := MeasureTheory.HasFiniteIntegral f μ
abbrev YLocallyIntegrableOf {α E : Type} [MeasurableSpace α] [TopologicalSpace α] [NormedAddCommGroup E] (f : α → E) (μ : MeasureTheory.Measure α) : Prop := MeasureTheory.LocallyIntegrable f μ
abbrev YLocallyIntegrableOnOf {α E : Type} [MeasurableSpace α] [TopologicalSpace α] [NormedAddCommGroup E] (f : α → E) (s : Set α) (μ : MeasureTheory.Measure α) : Prop := MeasureTheory.LocallyIntegrableOn f s μ
abbrev ZCreatesFiniteCoproductsOf {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] (F : UFunctorOf C D) : Prop := Nonempty (CategoryTheory.Limits.CreatesFiniteCoproducts F)
abbrev ZReflectsFiniteProductsOf {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] (F : UFunctorOf C D) : Prop := CategoryTheory.Limits.ReflectsFiniteProducts F
abbrev ZReflectsFiniteCoproductsOf {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] (F : UFunctorOf C D) : Prop := CategoryTheory.Limits.ReflectsFiniteCoproducts F
abbrev ZReflectsEffectiveEpisOf {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] (F : UFunctorOf C D) : Prop := F.ReflectsEffectiveEpis
abbrev ZPreservesFiniteEffectiveEpiFamiliesOf {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] (F : UFunctorOf C D) : Prop := F.PreservesFiniteEffectiveEpiFamilies
abbrev ZReflectsFiniteEffectiveEpiFamiliesOf {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] (F : UFunctorOf C D) : Prop := F.ReflectsFiniteEffectiveEpiFamilies
abbrev ZPreservesProjectiveObjectsOf {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] (F : UFunctorOf C D) : Prop := F.PreservesProjectiveObjects
abbrev ZPreservesInjectiveObjectsOf {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] (F : UFunctorOf C D) : Prop := F.PreservesInjectiveObjects
abbrev ZFunctorIsIsoOf {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] (F : UFunctorOf C D) : Prop := F.IsIso
abbrev ZExponentialIdealOf {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] [CategoryTheory.CartesianMonoidalCategory D] [CategoryTheory.MonoidalClosed D] (F : UFunctorOf C D) : Prop := CategoryTheory.ExponentialIdeal F
abbrev ZPreservesBinaryBiproductOf {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] [CategoryTheory.Limits.HasZeroMorphisms C] [CategoryTheory.Limits.HasZeroMorphisms D] (X Y : C) (F : UFunctorOf C D) : Prop := ∃ _ : F.PreservesZeroMorphisms, CategoryTheory.Limits.PreservesBinaryBiproduct X Y F
abbrev ZPreservesBiproductOf {J C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] [CategoryTheory.Limits.HasZeroMorphisms C] [CategoryTheory.Limits.HasZeroMorphisms D] (f : J → C) (F : UFunctorOf C D) : Prop := ∃ _ : F.PreservesZeroMorphisms, CategoryTheory.Limits.PreservesBiproduct f F
abbrev ZHasPointwiseLeftKanExtensionAtOf {C D J : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] [Leanify.Types.SmallCategory J] (K : UFunctorOf C J) (Y : J) (F : UFunctorOf C D) : Prop := CategoryTheory.Functor.HasPointwiseLeftKanExtensionAt K F Y
abbrev ZHasPointwiseRightKanExtensionAtOf {C D J : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] [Leanify.Types.SmallCategory J] (K : UFunctorOf C J) (Y : J) (F : UFunctorOf C D) : Prop := CategoryTheory.Functor.HasPointwiseRightKanExtensionAt K F Y
abbrev ZTensorLeftOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.MonoidalCategory C] (X : C) : UFunctorOf C C := CategoryTheory.MonoidalCategory.tensorLeft X
abbrev ZTensorRightOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.MonoidalCategory C] (X : C) : UFunctorOf C C := CategoryTheory.MonoidalCategory.tensorRight X
abbrev ZTensorUnitLeftOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.MonoidalCategory C] (_ : Set C) : UFunctorOf C C := CategoryTheory.MonoidalCategory.tensorUnitLeft C
abbrev ZTensorUnitRightOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.MonoidalCategory C] (_ : Set C) : UFunctorOf C C := CategoryTheory.MonoidalCategory.tensorUnitRight C
abbrev UExactBeforeOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C] {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) : Prop :=
  ∃ w : CategoryTheory.CategoryStruct.comp f g = 0, (CategoryTheory.ShortComplex.mk f g w).Exact
abbrev UShortExactBeforeOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C] {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) : Prop :=
  ∃ w : CategoryTheory.CategoryStruct.comp f g = 0, (CategoryTheory.ShortComplex.mk f g w).ShortExact
open Classical in
/-- The family device (batch T): the value `G B` at the basis `B` whose vectors are the family `v`, and `d` where `v`
is no basis (a basis is determined by its vectors, `DFunLike.coe_injective`). -/
noncomputable def TBasisAt {ι R M γ : Type} [Semiring R] [AddCommMonoid M] [Module R M] (v : ι → M)
    (G : Module.Basis ι R M → γ) (d : γ) : γ :=
  if h : ∃ B : Module.Basis ι R M, ⇑B = v then G h.choose else d
/-- The family device (batch T): at the vectors of a basis `B`, `TBasisAt` is the value at `B`. -/
theorem TBasisAt_coe {ι R M γ : Type} [Semiring R] [AddCommMonoid M] [Module R M] (B : Module.Basis ι R M)
    (G : Module.Basis ι R M → γ) (d : γ) : TBasisAt (⇑B) G d = G B := by
  have h : ∃ B' : Module.Basis ι R M, ⇑B' = ⇑B := ⟨B, rfl⟩
  unfold TBasisAt
  rw [TDite_pos h]
  exact congrArg G (DFunLike.coe_injective h.choose_spec)
/-- The family device (batch T): the family `v` is a basis of the module (Mathlib `Module.Basis ι R M`, by its
vectors: `∃ B : Module.Basis ι R M, ⇑B = v`). -/
abbrev TIsBasisFamOf {ι M R : Type} [Ring R] [AddCommGroup M] [Module R M] (v : ι → M) : Prop := ∃ B : Module.Basis ι R M, ⇑B = v
/-- The family device (batch T): the family `v` is a basis of the real normed space over the real numbers (Mathlib
`Module.Basis ι ℝ E`, by its vectors). -/
abbrev TIsRealBasisFamOf {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (v : ι → E) : Prop := ∃ B : Module.Basis ι ℝ E, ⇑B = v
/-- The family device (batch T): the coordinate at the index `i` of the vector `x` with respect to the basis whose
vectors are `v` (Mathlib `B.repr x i`); `0` where `v` is no basis. -/
noncomputable abbrev TBasisReprOf {ι M R : Type} [Ring R] [AddCommGroup M] [Module R M] (x : M) (i : ι) (v : ι → M) : R := TBasisAt v (fun B => B.repr x i) 0
/-- The family device (batch T): the sum of the coordinates of `x` with respect to the basis whose vectors are `v`
(Mathlib `B.sumCoords x`); `0` where `v` is no basis. -/
noncomputable abbrev TBasisSumCoordsOf {ι M R : Type} [Ring R] [AddCommGroup M] [Module R M] (x : M) (v : ι → M) : R := TBasisAt v (fun B => B.sumCoords x) 0
/-- The family device (batch T): the determinant of the family `w` with respect to the basis whose vectors are `v`,
the determinant of the matrix of the coordinates of `w` (Mathlib `B.det w`); `0` where `v` is no basis. -/
noncomputable abbrev TBasisDetOf {ι M R : Type} [CommRing R] [AddCommGroup M] [Module R M] [Fintype ι] [DecidableEq ι] (w v : ι → M) : R := TBasisAt v (fun B => B.det w) 0
/-- The family device (batch T): the family `v`, indexed by a finite type, is an orthonormal basis of the real inner
product space (Mathlib `OrthonormalBasis ι ℝ E`, by its vectors: `∃ B, ⇑B = v`; unique, `DFunLike.coe_injective`). -/
abbrev TIsOrthonormalBasisFamOf {ι E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι] (v : ι → E) : Prop :=
  ∃ B : OrthonormalBasis ι ℝ E, ⇑B = v
/-- The family device (batch T): the fundamental domain of the lattice spanned by the basis whose vectors are `v`,
the points whose coordinates lie in `[0, 1)` (Mathlib `ZSpan.fundamentalDomain`); empty where `v` is no basis. -/
noncomputable abbrev TZSpanFundamentalDomainOf {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (v : ι → E) : Set E :=
  TBasisAt v (fun B : Module.Basis ι ℝ E => ZSpan.fundamentalDomain B) ∅
/-- The family device (batch T): the fractional part of `x` with respect to the lattice spanned by the basis whose
vectors are `v`, indexed by a finite type: `x` minus the lattice point with the floors of its coordinates (Mathlib
`ZSpan.fract`); `x` where `v` is no basis. -/
noncomputable abbrev TZSpanFractOf {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι] (x : E) (v : ι → E) : E :=
  TBasisAt v (fun B : Module.Basis ι ℝ E => ZSpan.fract B x) x
/-- The family device (batch T): the lattice point whose coordinates are the floors of the coordinates of `x` with
respect to the basis whose vectors are `v` (Mathlib `ZSpan.floor`, as a vector); `0` where `v` is no basis. -/
noncomputable abbrev TZSpanFloorOf {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι] (x : E) (v : ι → E) : E :=
  TBasisAt v (fun B : Module.Basis ι ℝ E => (ZSpan.floor B x : E)) 0
/-- The family device (batch T): the parallelepiped spanned by the basis whose vectors are `v`, indexed by a finite
type (Mathlib `Module.Basis.parallelepiped`, as a set: the sums `∑ tᵢ vᵢ` with `tᵢ ∈ [0, 1]`); empty where `v` is no
basis. -/
noncomputable abbrev TBasisParallelepipedOf {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι] (v : ι → E) : Set E :=
  TBasisAt v (fun B : Module.Basis ι ℝ E => (B.parallelepiped : Set E)) ∅
/-- The partial bijection device (batch T): `f` is the map of a partial bijection with source `s` and target `t`
(Mathlib `PartialEquiv α β`: `∃ e, ⇑e = f ∧ e.source = s ∧ e.target = t`; such an `e` is not unique, its inverse
outside `t` is free: said by its existence). -/
abbrev TIsPartialEquivOf {α β : Type} (s : Set α) (t : Set β) (f : α → β) : Prop :=
  ∃ e : PartialEquiv α β, ⇑e = f ∧ e.source = s ∧ e.target = t
/-- The partial bijection device (batch T): `f` is the map of a partial homeomorphism between open sets with source `s`
and target `t` (Mathlib `OpenPartialHomeomorph X Y`: `∃ e, ⇑e = f ∧ e.source = s ∧ e.target = t`; not unique, said
by its existence). -/
abbrev TIsOpenPartialHomeomorphOf {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (s : Set X) (t : Set Y) (f : X → Y) : Prop :=
  ∃ e : OpenPartialHomeomorph X Y, ⇑e = f ∧ e.source = s ∧ e.target = t
/-- The partial bijection device (batch T): `f` is the map of a partial homeomorphism (not necessarily between open
sets) with source `s` and target `t` (Mathlib `PartialHomeomorph X Y`: `∃ e, ⇑e = f ∧ e.source = s ∧ e.target = t`;
not unique, said by its existence). -/
abbrev TIsPartialHomeomorphOf {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (s : Set X) (t : Set Y) (f : X → Y) : Prop :=
  ∃ e : PartialHomeomorph X Y, ⇑e = f ∧ e.source = s ∧ e.target = t
/-- The partial bijection device (batch T): `g` is the inverse of a partial bijection with map `f`, source `s` and
target `t` (Mathlib `PartialEquiv.symm`: `∃ e, ⇑e = f ∧ e.source = s ∧ e.target = t ∧ ⇑e.symm = g`; with its inverse
map the partial bijection is unique, `PartialEquiv.ext`). -/
abbrev TIsPartialEquivSymmOf {β α : Type} (f : α → β) (s : Set α) (t : Set β) (g : β → α) : Prop :=
  ∃ e : PartialEquiv α β, ⇑e = f ∧ e.source = s ∧ e.target = t ∧ ⇑e.symm = g
/-- The partial bijection device (batch T): `g` is the inverse of a partial homeomorphism between open sets with map
`f`, source `s` and target `t` (Mathlib `OpenPartialHomeomorph.symm`: `∃ e, ⇑e = f ∧ e.source = s ∧ e.target = t ∧
⇑e.symm = g`; then unique). -/
abbrev TIsOpenPartialHomeomorphSymmOf {Y X : Type} [TopologicalSpace Y] [TopologicalSpace X] (f : X → Y) (s : Set X)
    (t : Set Y) (g : Y → X) : Prop :=
  ∃ e : OpenPartialHomeomorph X Y, ⇑e = f ∧ e.source = s ∧ e.target = t ∧ ⇑e.symm = g
/-- The partial bijection device (batch T): `g` is the inverse of a partial homeomorphism with map `f`, source `s` and
target `t` (Mathlib `PartialHomeomorph.symm`: `∃ e, ⇑e = f ∧ e.source = s ∧ e.target = t ∧ ⇑e.symm = g`; then
unique). -/
abbrev TIsPartialHomeomorphSymmOf {Y X : Type} [TopologicalSpace Y] [TopologicalSpace X] (f : X → Y) (s : Set X)
    (t : Set Y) (g : Y → X) : Prop :=
  ∃ e : PartialHomeomorph X Y, ⇑e = f ∧ e.source = s ∧ e.target = t ∧ ⇑e.symm = g
/-- The partial bijection device (batch T): the map of the preferred chart at `x` of the charted space `M` over `H`
(Mathlib `chartAt H x`, an open partial homeomorphism from a neighbourhood of `x` onto an open set of `H`). -/
abbrev TChartAtOf {M H : Type} [TopologicalSpace M] [TopologicalSpace H] [ChartedSpace H M] (x : M) : M → H := ⇑(chartAt H x)
/-- The partial bijection device (batch T): the domain (source) of the preferred chart at `x` of the charted space `M`
over `H` (Mathlib `(chartAt H x).source`, an open set containing `x`). -/
abbrev TChartSourceOf {M H : Type} [TopologicalSpace M] [TopologicalSpace H] [ChartedSpace H M] (x : M) : Set M := (chartAt H x).source
/-- The partial bijection device (batch T): the image (target) of the preferred chart at `x` of the charted space `M`
over `H` (Mathlib `(chartAt H x).target`, an open set of `H`). -/
abbrev TChartTargetOf {M H : Type} [TopologicalSpace M] [TopologicalSpace H] [ChartedSpace H M] (x : M) : Set H := (chartAt H x).target
/-- The partial bijection device (batch T): `f` is the map of a chart of the atlas of the charted space `M` over `H`
with source `s` and target `t` (Mathlib `atlas H M`: `∃ e ∈ atlas H M, ⇑e = f ∧ e.source = s ∧ e.target = t`). -/
abbrev TIsAtlasChartOf {M H : Type} [TopologicalSpace M] [TopologicalSpace H] [ChartedSpace H M] (s : Set M) (t : Set H) (f : M → H) : Prop :=
  ∃ e ∈ atlas H M, ⇑e = f ∧ e.source = s ∧ e.target = t
/-- The partial bijection device (batch T): `t` is an image of `s` under a partial bijection with map `f`, source `u`
and target `v` (Mathlib `PartialEquiv.IsImage`: `∀ x ∈ e.source, e x ∈ t ↔ x ∈ s`; said by the existence of `e`). -/
abbrev TIsImagePartialEquivOf {α β : Type} (s : Set α) (f : α → β) (u : Set α) (v : Set β) (t : Set β) : Prop :=
  ∃ e : PartialEquiv α β, ⇑e = f ∧ e.source = u ∧ e.target = v ∧ e.IsImage s t
/-- The partial bijection device (batch T): `t` is an image of `s` under a partial homeomorphism between open sets
with map `f`, source `u` and target `v` (Mathlib `OpenPartialHomeomorph.IsImage`; said by the existence of `e`). -/
abbrev TIsImageOpenPartialHomeomorphOf {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (s : Set X) (f : X → Y) (u : Set X) (v : Set Y) (t : Set Y) : Prop :=
  ∃ e : OpenPartialHomeomorph X Y, ⇑e = f ∧ e.source = u ∧ e.target = v ∧ e.IsImage s t
/-- The cochain complexes of a category with zero morphisms, indexed by the integers (Mathlib `CochainComplex C ℤ`,
`HomologicalComplex C (ComplexShape.up ℤ)`): the sort that `Let $K$ be a cochain complex in $C$.` binds. -/
abbrev UCochainComplexOf (C : Type) [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C] : Type :=
  CochainComplex C ℤ
noncomputable abbrev UCochainObjOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C] (K : UCochainComplexOf C) (n : ℝ) : C := K.X ⌊n⌋
noncomputable abbrev UCochainDiffOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C] (K : UCochainComplexOf C) (n : ℝ) : K.X ⌊n⌋ ⟶ K.X ⌊n + 1⌋ := K.d ⌊n⌋ ⌊n + 1⌋
abbrev UCochainExactAtOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C] (K : UCochainComplexOf C) (n : ℝ) : Prop := K.ExactAt ⌊n⌋
abbrev UCochainAcyclicOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C] (K : UCochainComplexOf C) : Prop := K.Acyclic
noncomputable abbrev WZPowerSeriesMapOf {R S : Type} [CommRing R] [CommRing S] (g : PowerSeries R) (f : R → S) : PowerSeries S :=
  XAt (F := R →+* S) f (fun ψ => PowerSeries.map ψ g) 0
abbrev WZPerfectionMapOf {P R : Type} [CommRing P] [CommRing R] (p : ℝ) (f : P → R) : Prop :=
  ∃ ψ : P →+* R, ⇑ψ = f ∧ ∃ (_ : Fact (Nat.Prime ⌊p⌋₊)) (_ : CharP R ⌊p⌋₊) (_ : CharP P ⌊p⌋₊) (_ : PerfectRing P ⌊p⌋₊), PerfectionMap ⌊p⌋₊ ψ
abbrev WZAlgHomIsArithFrobAtOf {S R : Type} [CommRing R] [CommRing S] [Algebra R S] (q : Set S) (f : S → S) : Prop :=
  ∃ ψ : S →ₐ[R] S, ⇑ψ = f ∧ ∃ Q : Ideal S, (Q : Set S) = q ∧ ψ.IsArithFrobAt Q
noncomputable abbrev WZZModStdAddCharOf  (n : ℝ) (j : ℝ) : ℂ :=
  if h : 0 < ⌊n⌋₊ then haveI : NeZero ⌊n⌋₊ := ⟨h.ne'⟩; ZMod.stdAddChar ((⌊j⌋ : ℤ) : ZMod ⌊n⌋₊) else 1
noncomputable abbrev WZAddCharZModOf  (x : ℝ) (n : ℝ) (y : ℝ) : ℂ :=
  if h : 0 < ⌊n⌋₊ then haveI : NeZero ⌊n⌋₊ := ⟨h.ne'⟩; ((AddChar.zmod ⌊n⌋₊ ((⌊x⌋ : ℤ) : ZMod ⌊n⌋₊) ((⌊y⌋ : ℤ) : ZMod ⌊n⌋₊) : Circle) : ℂ) else 1
noncomputable abbrev WZPolynomialMapMahlerMeasureOf {A : Type} [CommRing A] (p : Polynomial A) (f : A → ℂ) : ℝ :=
  XAt (F := A →+* ℂ) f (fun ψ => p.mapMahlerMeasure ψ) 0
abbrev WZNormedAddGroupHomIsQuotientOf {M N : Type} [SeminormedAddCommGroup M] [SeminormedAddCommGroup N] (f : M → N) : Prop :=
  ∃ ψ : NormedAddGroupHom M N, ⇑ψ = f ∧ ψ.IsQuotient
abbrev WZHasGenEigenvalueOf {M R : Type} [CommRing R] [AddCommGroup M] [Module R M] (μ : R) (k : ℝ) (f : M → M) : Prop :=
  ∃ ψ : Module.End R M, ⇑ψ = f ∧ ψ.HasGenEigenvalue μ ⌊k⌋₊
abbrev WZRingHomIsBoundedOf {R S : Type} [NormedRing R] [NormedRing S] (f : R → S) : Prop :=
  ∃ ψ : R →+* S, ⇑ψ = f ∧ ψ.IsBounded
abbrev WZRingHomQuasiFiniteAtOf {R S : Type} [CommRing R] [CommRing S] (q : Set S) (f : R → S) : Prop :=
  ∃ ψ : R →+* S, ⇑ψ = f ∧ ∃ (I : Ideal S) (_ : I.IsPrime), (I : Set S) = q ∧ ψ.QuasiFiniteAt I
abbrev WZComplexEmbeddingIsMixedOf {L K : Type} [Field K] [Field L] [Algebra K L] (_ : Set K) (f : L → ℂ) : Prop :=
  ∃ ψ : L →+* ℂ, ⇑ψ = f ∧ NumberField.ComplexEmbedding.IsMixed K ψ
abbrev WZComplexEmbeddingIsUnmixedOf {L K : Type} [Field K] [Field L] [Algebra K L] (_ : Set K) (f : L → ℂ) : Prop :=
  ∃ ψ : L →+* ℂ, ⇑ψ = f ∧ NumberField.ComplexEmbedding.IsUnmixed K ψ
noncomputable abbrev WZRelDerivedSetOf {X : Type} [TopologicalSpace X] (A : Set X) : Set X :=
  relDerivedSet A
/-- (batch VZ) The class of objects of a category (Mathlib `ObjectProperty C`) of a subset: `X` has it where `X ∈ A`. -/
abbrev VZObjProp {C : Type} [Leanify.Types.SmallCategory C] (A : Set C) : CategoryTheory.ObjectProperty C := fun X => X ∈ A
abbrev VZSCHasHomologyOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C] {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) : Prop := ∃ w : CategoryTheory.CategoryStruct.comp f g = 0, (CategoryTheory.ShortComplex.mk f g w).HasHomology
abbrev VZSCHasLeftHomologyOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C] {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) : Prop := ∃ w : CategoryTheory.CategoryStruct.comp f g = 0, (CategoryTheory.ShortComplex.mk f g w).HasLeftHomology
abbrev VZSCHasRightHomologyOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C] {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) : Prop := ∃ w : CategoryTheory.CategoryStruct.comp f g = 0, (CategoryTheory.ShortComplex.mk f g w).HasRightHomology
abbrev VZSCHomologyObjOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C] {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) (H : C) : Prop := ∃ w : CategoryTheory.CategoryStruct.comp f g = 0, ∃ _ : (CategoryTheory.ShortComplex.mk f g w).HasHomology, Nonempty ((CategoryTheory.ShortComplex.mk f g w).homology ≅ H)
abbrev VZSCCyclesObjOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C] {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) (H : C) : Prop := ∃ w : CategoryTheory.CategoryStruct.comp f g = 0, ∃ _ : (CategoryTheory.ShortComplex.mk f g w).HasLeftHomology, Nonempty ((CategoryTheory.ShortComplex.mk f g w).cycles ≅ H)
abbrev VZSCOpcyclesObjOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C] {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) (H : C) : Prop := ∃ w : CategoryTheory.CategoryStruct.comp f g = 0, ∃ _ : (CategoryTheory.ShortComplex.mk f g w).HasRightHomology, Nonempty ((CategoryTheory.ShortComplex.mk f g w).opcycles ≅ H)
abbrev VZSCLeftHomologyObjOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C] {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) (H : C) : Prop := ∃ w : CategoryTheory.CategoryStruct.comp f g = 0, ∃ _ : (CategoryTheory.ShortComplex.mk f g w).HasLeftHomology, Nonempty ((CategoryTheory.ShortComplex.mk f g w).leftHomology ≅ H)
abbrev VZSCRightHomologyObjOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C] {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) (H : C) : Prop := ∃ w : CategoryTheory.CategoryStruct.comp f g = 0, ∃ _ : (CategoryTheory.ShortComplex.mk f g w).HasRightHomology, Nonempty ((CategoryTheory.ShortComplex.mk f g w).rightHomology ≅ H)
abbrev VZPreservesLeftHomologyOfOf {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] [CategoryTheory.Limits.HasZeroMorphisms C] [CategoryTheory.Limits.HasZeroMorphisms D] {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) (F : UFunctorOf C D) : Prop := ∃ _ : F.PreservesZeroMorphisms, ∃ w : CategoryTheory.CategoryStruct.comp f g = 0, F.PreservesLeftHomologyOf (CategoryTheory.ShortComplex.mk f g w)
abbrev VZPreservesRightHomologyOfOf {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] [CategoryTheory.Limits.HasZeroMorphisms C] [CategoryTheory.Limits.HasZeroMorphisms D] {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) (F : UFunctorOf C D) : Prop := ∃ _ : F.PreservesZeroMorphisms, ∃ w : CategoryTheory.CategoryStruct.comp f g = 0, F.PreservesRightHomologyOf (CategoryTheory.ShortComplex.mk f g w)
abbrev VZWeakEquivalencesOf {C : Type} [Leanify.Types.SmallCategory C] [HomotopicalAlgebra.CategoryWithWeakEquivalences C] (_ : Set C) : Set (ArrowsOf C) := USetOfMorphisms (HomotopicalAlgebra.weakEquivalences C)
abbrev VZFibrationsOf {C : Type} [Leanify.Types.SmallCategory C] [HomotopicalAlgebra.CategoryWithFibrations C] (_ : Set C) : Set (ArrowsOf C) := USetOfMorphisms (HomotopicalAlgebra.fibrations C)
abbrev VZCofibrationsOf {C : Type} [Leanify.Types.SmallCategory C] [HomotopicalAlgebra.CategoryWithCofibrations C] (_ : Set C) : Set (ArrowsOf C) := USetOfMorphisms (HomotopicalAlgebra.cofibrations C)
abbrev VZTrivialFibrationsOf {C : Type} [Leanify.Types.SmallCategory C] [HomotopicalAlgebra.CategoryWithFibrations C] [HomotopicalAlgebra.CategoryWithWeakEquivalences C] (_ : Set C) : Set (ArrowsOf C) := USetOfMorphisms (HomotopicalAlgebra.trivialFibrations C)
abbrev VZTrivialCofibrationsOf {C : Type} [Leanify.Types.SmallCategory C] [HomotopicalAlgebra.CategoryWithCofibrations C] [HomotopicalAlgebra.CategoryWithWeakEquivalences C] (_ : Set C) : Set (ArrowsOf C) := USetOfMorphisms (HomotopicalAlgebra.trivialCofibrations C)
abbrev VZCofibrantObjectsOf {C : Type} [Leanify.Types.SmallCategory C] [HomotopicalAlgebra.CategoryWithCofibrations C] [CategoryTheory.Limits.HasInitial C] (_ : Set C) : Set C := fun X => (HomotopicalAlgebra.cofibrantObjects C) X
abbrev VZFibrantObjectsOf {C : Type} [Leanify.Types.SmallCategory C] [HomotopicalAlgebra.CategoryWithFibrations C] [CategoryTheory.Limits.HasTerminal C] (_ : Set C) : Set C := fun X => (HomotopicalAlgebra.fibrantObjects C) X
abbrev VZBifibrantObjectsOf {C : Type} [Leanify.Types.SmallCategory C] [HomotopicalAlgebra.CategoryWithCofibrations C] [CategoryTheory.Limits.HasInitial C] [HomotopicalAlgebra.CategoryWithFibrations C] [CategoryTheory.Limits.HasTerminal C] (_ : Set C) : Set C := fun X => (HomotopicalAlgebra.bifibrantObjects C) X
abbrev VZInjectiveObjectsOf {C : Type} [Leanify.Types.SmallCategory C] (_ : Set C) : Set C := fun X => (CategoryTheory.isInjective C) X
abbrev VZProjectiveObjectsOf {C : Type} [Leanify.Types.SmallCategory C] (_ : Set C) : Set C := fun X => (CategoryTheory.isProjective C) X
abbrev VZMorphIsMonoidalOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.MonoidalCategory C] (W : Set (ArrowsOf C)) : Prop := (UMorphismPropertyOf W).IsMonoidal
abbrev VZMorphIsMonoidalStableOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.MonoidalCategory C] (W : Set (ArrowsOf C)) : Prop := (UMorphismPropertyOf W).IsMonoidalStable
abbrev VZHasOfPostcompPropertyOf {C : Type} [Leanify.Types.SmallCategory C] (W V : Set (ArrowsOf C)) : Prop := (UMorphismPropertyOf W).HasOfPostcompProperty (UMorphismPropertyOf V)
abbrev VZHasOfPrecompPropertyOf {C : Type} [Leanify.Types.SmallCategory C] (W V : Set (ArrowsOf C)) : Prop := (UMorphismPropertyOf W).HasOfPrecompProperty (UMorphismPropertyOf V)
abbrev VZHasFactorizationOf {C : Type} [Leanify.Types.SmallCategory C] (W V : Set (ArrowsOf C)) : Prop := CategoryTheory.MorphismProperty.HasFactorization (UMorphismPropertyOf W) (UMorphismPropertyOf V)
abbrev VZIsWeakFactorizationSystemOf {C : Type} [Leanify.Types.SmallCategory C] (W V : Set (ArrowsOf C)) : Prop := CategoryTheory.MorphismProperty.IsWeakFactorizationSystem (UMorphismPropertyOf W) (UMorphismPropertyOf V)
abbrev VZDescendsAlongOf {C : Type} [Leanify.Types.SmallCategory C] (W V : Set (ArrowsOf C)) : Prop := (UMorphismPropertyOf W).DescendsAlong (UMorphismPropertyOf V)
abbrev VZCodescendsAlongOf {C : Type} [Leanify.Types.SmallCategory C] (W V : Set (ArrowsOf C)) : Prop := (UMorphismPropertyOf W).CodescendsAlong (UMorphismPropertyOf V)
abbrev VZRespectsLeftOf {C : Type} [Leanify.Types.SmallCategory C] (W V : Set (ArrowsOf C)) : Prop := (UMorphismPropertyOf W).RespectsLeft (UMorphismPropertyOf V)
abbrev VZRespectsRightOf {C : Type} [Leanify.Types.SmallCategory C] (W V : Set (ArrowsOf C)) : Prop := (UMorphismPropertyOf W).RespectsRight (UMorphismPropertyOf V)
abbrev VZRespectsOf {C : Type} [Leanify.Types.SmallCategory C] (W V : Set (ArrowsOf C)) : Prop := (UMorphismPropertyOf W).Respects (UMorphismPropertyOf V)
abbrev VZMorphRetractsOf {C : Type} [Leanify.Types.SmallCategory C] (W : Set (ArrowsOf C)) : Set (ArrowsOf C) := USetOfMorphisms ((UMorphismPropertyOf W).retracts)
abbrev VZMorphMapOf {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] (W : Set (ArrowsOf C)) (F : UFunctorOf C D) : Set (ArrowsOf D) := USetOfMorphisms ((UMorphismPropertyOf W).map F)
abbrev VZObjMapOf {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] (A : Set C) (F : UFunctorOf C D) : Set D := fun Y => ((VZObjProp A).map F) Y
abbrev VZRelativelyRepresentableOf {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] {X Y : D} (F : UFunctorOf C D) (f : X ⟶ Y) : Prop := F.relativelyRepresentable f
abbrev VZSerreClassOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Abelian C] (A : Set C) : Prop := CategoryTheory.ObjectProperty.IsSerreClass (VZObjProp A)
abbrev VZClosedUnderSubobjectsOf {C : Type} [Leanify.Types.SmallCategory C] (A : Set C) : Prop := CategoryTheory.ObjectProperty.IsClosedUnderSubobjects (VZObjProp A)
abbrev VZClosedUnderQuotientsOf {C : Type} [Leanify.Types.SmallCategory C] (A : Set C) : Prop := CategoryTheory.ObjectProperty.IsClosedUnderQuotients (VZObjProp A)
abbrev VZClosedUnderExtensionsOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C] (A : Set C) : Prop := CategoryTheory.ObjectProperty.IsClosedUnderExtensions (VZObjProp A)
abbrev VZClosedUnderKernelsOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C] (A : Set C) : Prop := CategoryTheory.ObjectProperty.IsClosedUnderKernels (VZObjProp A)
abbrev VZClosedUnderCokernelsOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C] (A : Set C) : Prop := CategoryTheory.ObjectProperty.IsClosedUnderCokernels (VZObjProp A)
abbrev VZContainsZeroOf {C : Type} [Leanify.Types.SmallCategory C] (A : Set C) : Prop := CategoryTheory.ObjectProperty.ContainsZero (VZObjProp A)
abbrev VZObjStableRetractsOf {C : Type} [Leanify.Types.SmallCategory C] (A : Set C) : Prop := CategoryTheory.ObjectProperty.IsStableUnderRetracts (VZObjProp A)
abbrev VZObjIsMonoidalOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.MonoidalCategory C] (A : Set C) : Prop := CategoryTheory.ObjectProperty.IsMonoidal (VZObjProp A)
abbrev VZStrongGeneratorOf {C : Type} [Leanify.Types.SmallCategory C] (A : Set C) : Prop := CategoryTheory.ObjectProperty.IsStrongGenerator (VZObjProp A)
abbrev VZDetectingOf {C : Type} [Leanify.Types.SmallCategory C] (A : Set C) : Prop := CategoryTheory.ObjectProperty.IsDetecting (VZObjProp A)
abbrev VZCodetectingOf {C : Type} [Leanify.Types.SmallCategory C] (A : Set C) : Prop := CategoryTheory.ObjectProperty.IsCodetecting (VZObjProp A)
abbrev VZObjRetractClosureOf {C : Type} [Leanify.Types.SmallCategory C] (A : Set C) : Set C := fun X => ((VZObjProp A).retractClosure) X
abbrev VZTriangulatedOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Preadditive C] [CategoryTheory.Limits.HasZeroObject C] [Leanify.Types.PretriangulatedCat C] (A : Set C) : Prop := CategoryTheory.ObjectProperty.IsTriangulated (VZObjProp A)
abbrev VZIsoModSerreOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Abelian C] {X Y : C} (f : X ⟶ Y) (A : Set C) : Prop := ∃ _ : CategoryTheory.ObjectProperty.IsSerreClass (VZObjProp A), CategoryTheory.ObjectProperty.isoModSerre (VZObjProp A) f
abbrev VZMonoModSerreOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Abelian C] {X Y : C} (f : X ⟶ Y) (A : Set C) : Prop := ∃ _ : CategoryTheory.ObjectProperty.IsSerreClass (VZObjProp A), CategoryTheory.ObjectProperty.monoModSerre (VZObjProp A) f
abbrev VZEpiModSerreOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Abelian C] {X Y : C} (f : X ⟶ Y) (A : Set C) : Prop := ∃ _ : CategoryTheory.ObjectProperty.IsSerreClass (VZObjProp A), CategoryTheory.ObjectProperty.epiModSerre (VZObjProp A) f
abbrev VZMorphIsLocalOf {C : Type} [Leanify.Types.SmallCategory C] (Z : C) (W : Set (ArrowsOf C)) : Prop := (UMorphismPropertyOf W).isLocal Z
abbrev VZObjIsLocalOf {C : Type} [Leanify.Types.SmallCategory C] {X Y : C} (f : X ⟶ Y) (A : Set C) : Prop := CategoryTheory.ObjectProperty.isLocal (VZObjProp A) f
abbrev VZObjIsColocalOf {C : Type} [Leanify.Types.SmallCategory C] {X Y : C} (f : X ⟶ Y) (A : Set C) : Prop := CategoryTheory.ObjectProperty.isColocal (VZObjProp A) f
abbrev VZDeterministicOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.MonoidalCategory C] [CategoryTheory.CopyDiscardCategory C] {X Y : C} (f : X ⟶ Y) : Prop := CategoryTheory.Deterministic f
abbrev VZJointlyMonoOf {C : Type} [Leanify.Types.SmallCategory C] {R X₁ X₂ : C} (p₁ : R ⟶ X₁) (p₂ : R ⟶ X₂) : Prop := CategoryTheory.JointlyMono₂ p₁ p₂
noncomputable abbrev VZCoimageImageComparisonOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Abelian C] {X Y : C} (f : X ⟶ Y) : CategoryTheory.Abelian.coimage f ⟶ CategoryTheory.Abelian.image f := CategoryTheory.Abelian.coimageImageComparison f
noncomputable abbrev VZAbelianImageIotaOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Abelian C] {X Y : C} (f : X ⟶ Y) : CategoryTheory.Abelian.image f ⟶ Y := CategoryTheory.Abelian.image.ι f
noncomputable abbrev VZAbelianCoimagePiOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Abelian C] {X Y : C} (f : X ⟶ Y) : X ⟶ CategoryTheory.Abelian.coimage f := CategoryTheory.Abelian.coimage.π f
abbrev VZHasRightDerivedFunctorOf {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] (W : Set (ArrowsOf C)) (F : UFunctorOf C D) : Prop := F.HasRightDerivedFunctor (UMorphismPropertyOf W)
abbrev VZHasLeftDerivedFunctorOf {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] (W : Set (ArrowsOf C)) (F : UFunctorOf C D) : Prop := F.HasLeftDerivedFunctor (UMorphismPropertyOf W)
abbrev VZIdentitiesOf {C : Type} [Leanify.Types.SmallCategory C] (_ : Set C) : Set (ArrowsOf C) := USetOfMorphisms (CategoryTheory.MorphismProperty.identities C)
abbrev VZExtremalEpiOf {C : Type} [Leanify.Types.SmallCategory C] {X Y : C} (f : X ⟶ Y) : Prop := CategoryTheory.ExtremalEpi f
abbrev VZClosedUnderFiniteProductsOf {C : Type} [Leanify.Types.SmallCategory C] (A : Set C) : Prop := CategoryTheory.ObjectProperty.IsClosedUnderFiniteProducts (VZObjProp A)
abbrev VZClosedUnderFiniteCoproductsOf {C : Type} [Leanify.Types.SmallCategory C] (A : Set C) : Prop := CategoryTheory.ObjectProperty.IsClosedUnderFiniteCoproducts (VZObjProp A)
abbrev VZObjStableShiftOf {C M : Type} [Leanify.Types.SmallCategory C] [AddMonoid M] [Leanify.Types.HasShiftBy M C] (A : Set C) (_ : Set M) : Prop := (VZObjProp A).IsStableUnderShift M
abbrev VZObjStableShiftByOf {C M : Type} [Leanify.Types.SmallCategory C] [AddMonoid M] [Leanify.Types.HasShiftBy M C] (A : Set C) (a : M) : Prop := (VZObjProp A).IsStableUnderShiftBy a
abbrev VZCompatibleShiftOf {C M : Type} [Leanify.Types.SmallCategory C] [AddMonoid M] [Leanify.Types.HasShiftBy M C] (W : Set (ArrowsOf C)) (_ : Set M) : Prop := (UMorphismPropertyOf W).IsCompatibleWithShift M
abbrev VZTrWOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Preadditive C] [CategoryTheory.Limits.HasZeroObject C] [Leanify.Types.PretriangulatedCat C] {X Y : C} (f : X ⟶ Y) (A : Set C) : Prop := CategoryTheory.ObjectProperty.trW (VZObjProp A) f
abbrev OZHasPullbacksAgainstOf {C : Type} [Leanify.Types.SmallCategory C] (W : Set (Leanify.Types.ArrowsOf C)) (V : Set (Leanify.Types.ArrowsOf C)) : Prop := (Leanify.Types.UMorphismPropertyOf W).HasPullbacksAgainst (Leanify.Types.UMorphismPropertyOf V)
abbrev OZHasPushoutsAgainstOf {C : Type} [Leanify.Types.SmallCategory C] (W : Set (Leanify.Types.ArrowsOf C)) (V : Set (Leanify.Types.ArrowsOf C)) : Prop := (Leanify.Types.UMorphismPropertyOf W).HasPushoutsAgainst (Leanify.Types.UMorphismPropertyOf V)
abbrev OZStableBaseChangeAgainstOf {C : Type} [Leanify.Types.SmallCategory C] (W : Set (Leanify.Types.ArrowsOf C)) (V : Set (Leanify.Types.ArrowsOf C)) : Prop := (Leanify.Types.UMorphismPropertyOf W).IsStableUnderBaseChangeAgainst (Leanify.Types.UMorphismPropertyOf V)
abbrev OZStableCobaseChangeAgainstOf {C : Type} [Leanify.Types.SmallCategory C] (W : Set (Leanify.Types.ArrowsOf C)) (V : Set (Leanify.Types.ArrowsOf C)) : Prop := (Leanify.Types.UMorphismPropertyOf W).IsStableUnderCobaseChangeAgainst (Leanify.Types.UMorphismPropertyOf V)
abbrev OZStableBaseChangeAlongOf {C : Type} [Leanify.Types.SmallCategory C] {X Y : C} (f : X ⟶ Y) (W : Set (Leanify.Types.ArrowsOf C)) : Prop := (Leanify.Types.UMorphismPropertyOf W).IsStableUnderBaseChangeAlong f
abbrev OZStableCobaseChangeAlongOf {C : Type} [Leanify.Types.SmallCategory C] {X Y : C} (f : X ⟶ Y) (W : Set (Leanify.Types.ArrowsOf C)) : Prop := (Leanify.Types.UMorphismPropertyOf W).IsStableUnderCobaseChangeAlong f
abbrev OZHasPullbacksAlongOf {C : Type} [Leanify.Types.SmallCategory C] {X Y : C} (f : X ⟶ Y) (W : Set (Leanify.Types.ArrowsOf C)) : Prop := (Leanify.Types.UMorphismPropertyOf W).HasPullbacksAlong f
abbrev OZHasPushoutsAlongOf {C : Type} [Leanify.Types.SmallCategory C] {X Y : C} (f : X ⟶ Y) (W : Set (Leanify.Types.ArrowsOf C)) : Prop := (Leanify.Types.UMorphismPropertyOf W).HasPushoutsAlong f
abbrev OZHasPullbacksOf {C : Type} [Leanify.Types.SmallCategory C] (W : Set (Leanify.Types.ArrowsOf C)) : Prop := (Leanify.Types.UMorphismPropertyOf W).HasPullbacks
abbrev OZHasPushoutsOf {C : Type} [Leanify.Types.SmallCategory C] (W : Set (Leanify.Types.ArrowsOf C)) : Prop := (Leanify.Types.UMorphismPropertyOf W).HasPushouts
abbrev OZStableColimitsOfShapeOf {J : Type} {C : Type} [Leanify.Types.SmallCategory J] [Leanify.Types.SmallCategory C] (W : Set (Leanify.Types.ArrowsOf C)) (_ : Set J) : Prop := (Leanify.Types.UMorphismPropertyOf W).IsStableUnderColimitsOfShape J
abbrev OZStableLimitsOfShapeOf {J : Type} {C : Type} [Leanify.Types.SmallCategory J] [Leanify.Types.SmallCategory C] (W : Set (Leanify.Types.ArrowsOf C)) (_ : Set J) : Prop := (Leanify.Types.UMorphismPropertyOf W).IsStableUnderLimitsOfShape J
abbrev OZStableCoproductsOf {C : Type} [Leanify.Types.SmallCategory C] (W : Set (Leanify.Types.ArrowsOf C)) : Prop := CategoryTheory.MorphismProperty.IsStableUnderCoproducts.{0} (Leanify.Types.UMorphismPropertyOf W)
abbrev OZStableFiniteProductsOf {C : Type} [Leanify.Types.SmallCategory C] (W : Set (Leanify.Types.ArrowsOf C)) : Prop := (Leanify.Types.UMorphismPropertyOf W).IsStableUnderFiniteProducts
abbrev OZStableFiniteCoproductsOf {C : Type} [Leanify.Types.SmallCategory C] (W : Set (Leanify.Types.ArrowsOf C)) : Prop := (Leanify.Types.UMorphismPropertyOf W).IsStableUnderFiniteCoproducts
abbrev OZStableFilteredColimitsOf {C : Type} [Leanify.Types.SmallCategory C] (W : Set (Leanify.Types.ArrowsOf C)) : Prop := CategoryTheory.MorphismProperty.IsStableUnderFilteredColimits.{0, 0} (Leanify.Types.UMorphismPropertyOf W)
abbrev OZPushoutsClassOf {C : Type} [Leanify.Types.SmallCategory C] (W : Set (Leanify.Types.ArrowsOf C)) : Set (Leanify.Types.ArrowsOf C) := Leanify.Types.USetOfMorphisms ((Leanify.Types.UMorphismPropertyOf W).pushouts)
abbrev OZPullbacksClassOf {C : Type} [Leanify.Types.SmallCategory C] (W : Set (Leanify.Types.ArrowsOf C)) : Set (Leanify.Types.ArrowsOf C) := Leanify.Types.USetOfMorphisms ((Leanify.Types.UMorphismPropertyOf W).pullbacks)
abbrev OZCoproductsClassOf {C : Type} [Leanify.Types.SmallCategory C] (W : Set (Leanify.Types.ArrowsOf C)) : Set (Leanify.Types.ArrowsOf C) := Leanify.Types.USetOfMorphisms (CategoryTheory.MorphismProperty.coproducts.{0} (Leanify.Types.UMorphismPropertyOf W))
abbrev OZDiagonalClassOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasPullbacks C] (W : Set (Leanify.Types.ArrowsOf C)) : Set (Leanify.Types.ArrowsOf C) := Leanify.Types.USetOfMorphisms ((Leanify.Types.UMorphismPropertyOf W).diagonal)
abbrev OZRegularEpiClassOf {C : Type} [Leanify.Types.SmallCategory C] (_ : Set C) : Set (Leanify.Types.ArrowsOf C) := Leanify.Types.USetOfMorphisms (CategoryTheory.MorphismProperty.regularEpi C)
abbrev OZRegularMonoClassOf {C : Type} [Leanify.Types.SmallCategory C] (_ : Set C) : Set (Leanify.Types.ArrowsOf C) := Leanify.Types.USetOfMorphisms (CategoryTheory.MorphismProperty.regularMono C)
abbrev OZUniversallyOf {C : Type} [Leanify.Types.SmallCategory C] {X Y : C} (f : X ⟶ Y) (W : Set (Leanify.Types.ArrowsOf C)) : Prop := (Leanify.Types.UMorphismPropertyOf W).universally f
abbrev OZClosedLimitsOfShapeOf {J : Type} {C : Type} [Leanify.Types.SmallCategory J] [Leanify.Types.SmallCategory C] (A : Set C) (_ : Set J) : Prop := CategoryTheory.ObjectProperty.IsClosedUnderLimitsOfShape (fun X => X ∈ A) J
abbrev OZClosedColimitsOfShapeOf {J : Type} {C : Type} [Leanify.Types.SmallCategory J] [Leanify.Types.SmallCategory C] (A : Set C) (_ : Set J) : Prop := CategoryTheory.ObjectProperty.IsClosedUnderColimitsOfShape (fun X => X ∈ A) J
abbrev OZNormalEpiOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C] {X Y : C} (f : X ⟶ Y) : Prop := Nonempty (CategoryTheory.NormalEpi f)
abbrev OZNormalMonoOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C] {X Y : C} (f : X ⟶ Y) : Prop := Nonempty (CategoryTheory.NormalMono f)
abbrev OZStrongMonoOf {C : Type} [Leanify.Types.SmallCategory C] {X Y : C} (f : X ⟶ Y) : Prop := CategoryTheory.StrongMono f
abbrev OZIsCoreflexivePairOf {C : Type} [Leanify.Types.SmallCategory C] {A B : C} (f g : A ⟶ B) : Prop := CategoryTheory.IsCoreflexivePair f g
abbrev OZHasWeakPullbackOf {C : Type} [Leanify.Types.SmallCategory C] {X Y Z : C} (f : X ⟶ Z) (g : Y ⟶ Z) : Prop := CategoryTheory.Limits.HasWeakPullback f g
abbrev OZHasWeakEqualizerOf {C : Type} [Leanify.Types.SmallCategory C] {X Y : C} (f g : X ⟶ Y) : Prop := CategoryTheory.Limits.HasWeakEqualizer f g
abbrev OZHasWeakKernelOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C] {X Y : C} (f : X ⟶ Y) : Prop := CategoryTheory.Limits.HasWeakKernel f
abbrev OZHasPushoutsAlongMorOf {C : Type} [Leanify.Types.SmallCategory C] {X Y : C} (f : X ⟶ Y) : Prop := CategoryTheory.Limits.HasPushoutsAlong f
abbrev OZHasSplitEqualizerOf {C : Type} [Leanify.Types.SmallCategory C] {X Y : C} (f g : X ⟶ Y) : Prop := CategoryTheory.HasSplitEqualizer f g
abbrev OZHasSplitCoequalizerOf {C : Type} [Leanify.Types.SmallCategory C] {X Y : C} (f g : X ⟶ Y) : Prop := CategoryTheory.HasSplitCoequalizer f g
abbrev OZBicartesianSqOf {C : Type} [Leanify.Types.SmallCategory C] {P X Y Z : C} (h : P ⟶ X) (k : P ⟶ Y) (f : X ⟶ Z) (g : Y ⟶ Z) : Prop := CategoryTheory.BicartesianSq h k f g
abbrev OZVanKampenColimitPointOf {J C : Type} [Leanify.Types.SmallCategory J] [Leanify.Types.SmallCategory C] (F : Leanify.Types.UFunctorOf J C) (L : C) : Prop := ∃ c : CategoryTheory.Limits.Cocone F, c.pt = L ∧ CategoryTheory.IsVanKampenColimit c
abbrev OZUniversalColimitPointOf {J C : Type} [Leanify.Types.SmallCategory J] [Leanify.Types.SmallCategory C] (F : Leanify.Types.UFunctorOf J C) (L : C) : Prop := ∃ c : CategoryTheory.Limits.Cocone F, c.pt = L ∧ CategoryTheory.IsUniversalColimit c
abbrev OZNatEquifiberedOf {J C : Type} [Leanify.Types.SmallCategory J] [Leanify.Types.SmallCategory C] {F G : Leanify.Types.UFunctorOf J C} (α : F ⟶ G) : Prop := CategoryTheory.NatTrans.Equifibered α
abbrev OZNatCoequifiberedOf {J C : Type} [Leanify.Types.SmallCategory J] [Leanify.Types.SmallCategory C] {F G : Leanify.Types.UFunctorOf J C} (α : F ⟶ G) : Prop := CategoryTheory.NatTrans.Coequifibered α
noncomputable abbrev OZBiproductPiOf {ι C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C] [CategoryTheory.Limits.HasFiniteBiproducts C] [Finite ι] (F : ι → C) (i : ι) : CategoryTheory.Limits.biproduct F ⟶ F i := CategoryTheory.Limits.biproduct.π F i
noncomputable abbrev OZBiproductIotaOf {ι C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C] [CategoryTheory.Limits.HasFiniteBiproducts C] [Finite ι] (F : ι → C) (i : ι) : F i ⟶ CategoryTheory.Limits.biproduct F := CategoryTheory.Limits.biproduct.ι F i
noncomputable abbrev OZCodiagOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasBinaryCoproducts C] (X : C) : CategoryTheory.Limits.coprod X X ⟶ X := CategoryTheory.Limits.codiag X
noncomputable abbrev OZPushoutCodiagonalOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasPushouts C] {X Y : C} (f : X ⟶ Y) : CategoryTheory.Limits.pushout f f ⟶ Y := CategoryTheory.Limits.pushout.codiagonal f
noncomputable abbrev OZWeakPullbackOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasWeakPullbacks C] {X Y Z : C} (f : X ⟶ Z) (g : Y ⟶ Z) : C := CategoryTheory.Limits.weakPullback f g
noncomputable abbrev OZWeakPullbackFstOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasWeakPullbacks C] {X Y Z : C} (f : X ⟶ Z) (g : Y ⟶ Z) : CategoryTheory.Limits.weakPullback f g ⟶ X := CategoryTheory.Limits.weakPullback.fst f g
noncomputable abbrev OZWeakPullbackSndOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasWeakPullbacks C] {X Y Z : C} (f : X ⟶ Z) (g : Y ⟶ Z) : CategoryTheory.Limits.weakPullback f g ⟶ Y := CategoryTheory.Limits.weakPullback.snd f g
noncomputable abbrev OZWeakEqualizerOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasWeakEqualizers C] {X Y : C} (f g : X ⟶ Y) : C := CategoryTheory.Limits.weakEqualizer f g
noncomputable abbrev OZWeakEqualizerIotaOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasWeakEqualizers C] {X Y : C} (f g : X ⟶ Y) : CategoryTheory.Limits.weakEqualizer f g ⟶ X := CategoryTheory.Limits.weakEqualizer.ι f g
noncomputable abbrev OZWeakKernelOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C] [CategoryTheory.Limits.HasWeakKernels C] {X Y : C} (f : X ⟶ Y) : C := CategoryTheory.Limits.weakKernel f
noncomputable abbrev OZWeakKernelIotaOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C] [CategoryTheory.Limits.HasWeakKernels C] {X Y : C} (f : X ⟶ Y) : CategoryTheory.Limits.weakKernel f ⟶ X := CategoryTheory.Limits.weakKernel.ι f
noncomputable abbrev OZCoprodBraidingOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasBinaryCoproducts C] (X Y : C) := (CategoryTheory.Limits.coprod.braiding X Y).hom
noncomputable abbrev OZBiprodBraidingOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C] [CategoryTheory.Limits.HasBinaryBiproducts C] (X Y : C) := (CategoryTheory.Limits.biprod.braiding X Y).hom
noncomputable abbrev OZProdAssociatorOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasBinaryProducts C] (X Y Z : C) := (CategoryTheory.Limits.prod.associator X Y Z).hom
noncomputable abbrev OZCoprodAssociatorOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasBinaryCoproducts C] (X Y Z : C) := (CategoryTheory.Limits.coprod.associator X Y Z).hom
noncomputable abbrev OZBiprodAssociatorOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C] [CategoryTheory.Limits.HasBinaryBiproducts C] (X Y Z : C) := (CategoryTheory.Limits.biprod.associator X Y Z).hom
noncomputable abbrev OZProdLeftUnitorOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasFiniteProducts C] (X : C) := (CategoryTheory.Limits.prod.leftUnitor X).hom
noncomputable abbrev OZProdRightUnitorOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasFiniteProducts C] (X : C) := (CategoryTheory.Limits.prod.rightUnitor X).hom
noncomputable abbrev OZCoprodLeftUnitorOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasFiniteCoproducts C] (X : C) := (CategoryTheory.Limits.coprod.leftUnitor X).hom
noncomputable abbrev OZCoprodRightUnitorOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasFiniteCoproducts C] (X : C) := (CategoryTheory.Limits.coprod.rightUnitor X).hom
noncomputable abbrev OZPullbackAssocOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasPullbacks C] {X₁ X₂ X₃ Y₁ Y₂ : C} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₁) (h : X₂ ⟶ Y₂) (k : X₃ ⟶ Y₂) := (CategoryTheory.Limits.pullbackAssoc f g h k).hom
noncomputable abbrev OZPushoutAssocOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasPushouts C] {X₁ X₂ X₃ Z₁ Z₂ : C} (f : Z₁ ⟶ X₁) (g : Z₁ ⟶ X₂) (h : Z₂ ⟶ X₂) (k : Z₂ ⟶ X₃) := (CategoryTheory.Limits.pushoutAssoc f g h k).hom
noncomputable abbrev OZPullbackLeftPastingOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasPullbacks C] {W X Y Z : C} (f : X ⟶ Z) (g : Y ⟶ Z) (h : W ⟶ Y) := (CategoryTheory.Limits.pullbackLeftPullbackSndIso f g h).hom
noncomputable abbrev OZPullbackRightPastingOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasPullbacks C] {W X Y Z : C} (f : X ⟶ Z) (g : Y ⟶ Z) (h : W ⟶ X) := (CategoryTheory.Limits.pullbackRightPullbackFstIso f g h).hom
noncomputable abbrev OZPushoutLeftPastingOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasPushouts C] {W X Y Z : C} (f : X ⟶ Y) (g : X ⟶ Z) (h : Z ⟶ W) := (CategoryTheory.Limits.pushoutLeftPushoutInrIso f g h).hom
noncomputable abbrev OZPushoutRightPastingOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasPushouts C] {W X Y Z : C} (f : X ⟶ Y) (g : X ⟶ Z) (h : Y ⟶ W) := (CategoryTheory.Limits.pushoutRightPushoutInlIso f g h).hom
noncomputable abbrev QNMeasureBindOf {α β : Type} [MeasurableSpace α] [MeasurableSpace β] (κ : α → MeasureTheory.Measure β) (μ : MeasureTheory.Measure α) : MeasureTheory.Measure β := μ.bind κ
abbrev QNSMulInvariantOf {α G : Type} [Monoid G] [MulAction G α] [MeasurableSpace α] (μ : MeasureTheory.Measure α) (_ : Set G) : Prop := MeasureTheory.SMulInvariantMeasure G α μ
abbrev QNVAddInvariantOf {α G : Type} [AddMonoid G] [AddAction G α] [MeasurableSpace α] (μ : MeasureTheory.Measure α) (_ : Set G) : Prop := MeasureTheory.VAddInvariantMeasure G α μ
abbrev QNErgodicSMulOf {α G : Type} [Monoid G] [MulAction G α] [MeasurableSpace α] (μ : MeasureTheory.Measure α) (_ : Set G) : Prop := ErgodicSMul G α μ
abbrev QNErgodicVAddOf {α G : Type} [AddMonoid G] [AddAction G α] [MeasurableSpace α] (μ : MeasureTheory.Measure α) (_ : Set G) : Prop := ErgodicVAdd G α μ
abbrev QNIsFundamentalDomainOf {α G : Type} [Group G] [MulAction G α] [MeasurableSpace α] (s : Set α) (_ : Set G) (μ : MeasureTheory.Measure α) : Prop := MeasureTheory.IsFundamentalDomain G s μ
abbrev QNIsAddFundamentalDomainOf {α G : Type} [AddGroup G] [AddAction G α] [MeasurableSpace α] (s : Set α) (_ : Set G) (μ : MeasureTheory.Measure α) : Prop := MeasureTheory.IsAddFundamentalDomain G s μ
abbrev QNHasFundamentalDomainOf {α G : Type} [Group G] [MulAction G α] [MeasurableSpace α] (μ : MeasureTheory.Measure α) (_ : Set G) : Prop := MeasureTheory.HasFundamentalDomain G α μ
abbrev QNHasAddFundamentalDomainOf {α G : Type} [AddGroup G] [AddAction G α] [MeasurableSpace α] (μ : MeasureTheory.Measure α) (_ : Set G) : Prop := MeasureTheory.HasAddFundamentalDomain G α μ
abbrev QNIsFiniteMeasureOf {α : Type} [MeasurableSpace α] (μ : MeasureTheory.Measure α) : Prop := MeasureTheory.IsFiniteMeasure μ
noncomputable abbrev QNCharFunOf {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] (μ : MeasureTheory.Measure E) (t : E) : ℂ := MeasureTheory.charFun μ t
abbrev QNIsGaussianOf {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : MeasureTheory.Measure E) : Prop := ProbabilityTheory.IsGaussian μ
abbrev QNHasGaussianLawOf {Ω E : Type} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] (f : Ω → E) (μ : MeasureTheory.Measure Ω) : Prop := ProbabilityTheory.HasGaussianLaw f μ
noncomputable abbrev QNStdGaussianOf {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [QFiniteDimReal E] [MeasurableSpace E] [BorelSpace E] (_ : Set E) : MeasureTheory.Measure E := ProbabilityTheory.stdGaussian E
abbrev QNIsGaussianProcessOf {T Ω E : Type} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] (X : T → Ω → E) (μ : MeasureTheory.Measure Ω) : Prop := ProbabilityTheory.IsGaussianProcess X μ
abbrev QNIntegrableExpSetOf {Ω : Type} [MeasurableSpace Ω] (f : Ω → ℝ) (μ : MeasureTheory.Measure Ω) : Set ℝ := ProbabilityTheory.integrableExpSet f μ
abbrev QNComplexMGFDefinedOf {Ω : Type} [MeasurableSpace Ω] (f : Ω → ℝ) (μ : MeasureTheory.Measure Ω) (z : ℂ) : Prop := MeasureTheory.Integrable (fun ω => Complex.exp (z * f ω)) μ
noncomputable abbrev QNComplexMGFOf {Ω : Type} [MeasurableSpace Ω] (f : Ω → ℝ) (μ : MeasureTheory.Measure Ω) (z : ℂ) : ℂ := ProbabilityTheory.complexMGF f μ z
abbrev QNMomentDefinedOf {Ω : Type} [MeasurableSpace Ω] (f : Ω → ℝ) (p : ℝ) (μ : MeasureTheory.Measure Ω) : Prop := (∃ n : ℕ, p = n) ∧ MeasureTheory.Integrable (f ^ ⌊p⌋₊) μ
noncomputable abbrev QNMomentOf {Ω : Type} [MeasurableSpace Ω] (f : Ω → ℝ) (p : ℝ) (μ : MeasureTheory.Measure Ω) : ℝ := ProbabilityTheory.moment f ⌊p⌋₊ μ
abbrev QNHasPDFOf {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E] (f : Ω → E) (μ : MeasureTheory.Measure Ω) (ν : MeasureTheory.Measure E) : Prop := MeasureTheory.HasPDF f μ ν
abbrev QNIsUniformOf {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E] (f : Ω → E) (s : Set E) (μ : MeasureTheory.Measure Ω) (ν : MeasureTheory.Measure E) : Prop := MeasureTheory.pdf.IsUniform f s μ ν
abbrev QNHasIndepIncrementsOf {T Ω E : Type} [Preorder T] [MeasurableSpace Ω] [MeasurableSpace E] [AddGroup E] (X : T → Ω → E) (μ : MeasureTheory.Measure Ω) : Prop := ProbabilityTheory.HasIndepIncrements X μ
abbrev QNHasTemperateGrowthOf {E : Type} [NormedAddCommGroup E] [MeasurableSpace E] (μ : MeasureTheory.Measure E) : Prop := MeasureTheory.Measure.HasTemperateGrowth μ
noncomputable abbrev QNIntegrablePowerOf {E : Type} [NormedAddCommGroup E] [MeasurableSpace E] (μ : MeasureTheory.Measure E) : ℝ := (μ.integrablePower : ℝ)
abbrev QNInnerRegularWRTOf {α : Type} [MeasurableSpace α] (μ : MeasureTheory.Measure α) (q p : Set (Set α)) : Prop := μ.InnerRegularWRT (· ∈ p) (· ∈ q)
abbrev QNMeasureSupportOf {X : Type} [TopologicalSpace X] [MeasurableSpace X] (μ : MeasureTheory.Measure X) : Set X := μ.support
abbrev QNConservativeOf {α : Type} [MeasurableSpace α] (f : α → α) (μ : MeasureTheory.Measure α) : Prop := MeasureTheory.Conservative f μ
abbrev QNMeasureDenseOf {α : Type} [MeasurableSpace α] (𝒜 : Set (Set α)) (μ : MeasureTheory.Measure α) : Prop := μ.MeasureDense 𝒜
abbrev QNIsSeparableOf {α : Type} [MeasurableSpace α] (μ : MeasureTheory.Measure α) : Prop := MeasureTheory.IsSeparable μ
open Classical in
noncomputable abbrev QNToFiniteOf {α : Type} [MeasurableSpace α] (μ : MeasureTheory.Measure α) : MeasureTheory.Measure α := if h : MeasureTheory.SFinite μ then @MeasureTheory.Measure.toFinite α _ μ h else 0
open Classical in
noncomputable abbrev QNSFiniteSeqOf {α : Type} [MeasurableSpace α] (μ : MeasureTheory.Measure α) (n : ℝ) : MeasureTheory.Measure α := if h : MeasureTheory.SFinite μ then @MeasureTheory.sfiniteSeq α _ μ h ⌊n⌋₊ else 0
noncomputable abbrev QNSigmaFiniteSetWRTOf {α : Type} [MeasurableSpace α] (μ ν : MeasureTheory.Measure α) : Set α := μ.sigmaFiniteSetWRT ν
noncomputable abbrev QNHaarOf {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [LocallyCompactSpace G] (_ : Set G) : MeasureTheory.Measure G := MeasureTheory.Measure.haar
abbrev QNMultisetSortOf {α : Type} [LinearOrder α] (s : Multiset α) : List α := Multiset.sort s (· ≤ ·)
noncomputable abbrev QNMultisetToListOf {α : Type} (s : Multiset α) : List α := s.toList
abbrev QNShortlexOf {α : Type} (l m : List α) (r : α → α → Prop) : Prop := List.Shortlex r l m
abbrev QNMultisetPairwiseOf {α : Type} (s : Multiset α) (r : α → α → Prop) : Prop := Multiset.Pairwise r s
abbrev QNIsUniquelyDecodableOf {α : Type} (S : Set (List α)) : Prop := InformationTheory.IsUniquelyDecodable S
abbrev QNIsPrefixFreeOf {α : Type} (S : Set (List α)) : Prop := InformationTheory.IsPrefixFree S
noncomputable abbrev QNPiNatResOf {α : Type} (n : ℝ) (x : ℝ → α) : List α := PiNat.res (fun k : ℕ => x k) ⌊n⌋₊
abbrev QNIsDershowitzMannaLTOf {α : Type} [Preorder α] (s t : Multiset α) : Prop := Multiset.IsDershowitzMannaLT s t
noncomputable abbrev QNListMultinomialOf (l : List ℝ) : ℝ := (List.multinomial (l.map fun x => ⌊x⌋₊) : ℝ)
noncomputable abbrev ULimitOf {J C : Type} [Leanify.Types.SmallCategory J] [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasLimits C] (F : UFunctorOf J C) : C := CategoryTheory.Limits.limit F
noncomputable abbrev UColimitOf {J C : Type} [Leanify.Types.SmallCategory J] [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasColimits C] (F : UFunctorOf J C) : C := CategoryTheory.Limits.colimit F
noncomputable abbrev ULimitPiOf {J C : Type} [Leanify.Types.SmallCategory J] [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasLimits C] (F : UFunctorOf J C) (j : J) := CategoryTheory.Limits.limit.π F j
noncomputable abbrev UColimitIotaOf {J C : Type} [Leanify.Types.SmallCategory J] [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasColimits C] (F : UFunctorOf J C) (j : J) := CategoryTheory.Limits.colimit.ι F j
abbrev ZWhiskerLeftOf {C D E : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] [Leanify.Types.SmallCategory E] {G H : UFunctorOf D E} (α : G ⟶ H) (F : UFunctorOf C D) : UFunctorCompOf G F ⟶ UFunctorCompOf H F := CategoryTheory.Functor.whiskerLeft F α
abbrev ZWhiskerRightOf {C D E : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] [Leanify.Types.SmallCategory E] {F G : UFunctorOf C D} (α : F ⟶ G) (H : UFunctorOf D E) : UFunctorCompOf H F ⟶ UFunctorCompOf H G := CategoryTheory.Functor.whiskerRight α H
abbrev ZFunctorRightUnitorOf {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] (F : UFunctorOf C D) : CategoryTheory.Functor.comp F (CategoryTheory.Functor.id D) ⟶ F := (CategoryTheory.Functor.rightUnitor F).hom
abbrev ZFunctorLeftUnitorOf {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] (F : UFunctorOf C D) : CategoryTheory.Functor.comp (CategoryTheory.Functor.id C) F ⟶ F := (CategoryTheory.Functor.leftUnitor F).hom
noncomputable abbrev ZLimitObjOf {J C : Type} [Leanify.Types.SmallCategory J] [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasLimits C] (F : UFunctorOf J C) : C := CategoryTheory.Limits.limit F
noncomputable abbrev ZColimitObjOf {J C : Type} [Leanify.Types.SmallCategory J] [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasColimits C] (F : UFunctorOf J C) : C := CategoryTheory.Limits.colimit F
noncomputable abbrev ZLimMapOf {J C : Type} [Leanify.Types.SmallCategory J] [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasLimits C] {F G : UFunctorOf J C} (α : F ⟶ G) : CategoryTheory.Limits.limit F ⟶ CategoryTheory.Limits.limit G := CategoryTheory.Limits.limMap α
noncomputable abbrev ZColimMapOf {J C : Type} [Leanify.Types.SmallCategory J] [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasColimits C] {F G : UFunctorOf J C} (α : F ⟶ G) : CategoryTheory.Limits.colimit F ⟶ CategoryTheory.Limits.colimit G := CategoryTheory.Limits.colimMap α
noncomputable abbrev ZLimitPreOf {K J C : Type} [Leanify.Types.SmallCategory K] [Leanify.Types.SmallCategory J] [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasLimits C] (F : UFunctorOf J C) (E : UFunctorOf K J) : CategoryTheory.Limits.limit F ⟶ CategoryTheory.Limits.limit (UFunctorCompOf F E) := CategoryTheory.Limits.limit.pre F E
noncomputable abbrev ZColimitPreOf {K J C : Type} [Leanify.Types.SmallCategory K] [Leanify.Types.SmallCategory J] [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasColimits C] (F : UFunctorOf J C) (E : UFunctorOf K J) : CategoryTheory.Limits.colimit (UFunctorCompOf F E) ⟶ CategoryTheory.Limits.colimit F := CategoryTheory.Limits.colimit.pre F E
noncomputable abbrev ZLimitPostOf {J C D : Type} [Leanify.Types.SmallCategory J] [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] [CategoryTheory.Limits.HasLimits C] [CategoryTheory.Limits.HasLimits D] (F : UFunctorOf J C) (G : UFunctorOf C D) : G.obj (CategoryTheory.Limits.limit F) ⟶ CategoryTheory.Limits.limit (UFunctorCompOf G F) := CategoryTheory.Limits.limit.post F G
abbrev ZPreservesCofilteredLimitsOf {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] (F : UFunctorOf C D) : Prop := CategoryTheory.Limits.PreservesCofilteredLimitsOfSize.{0, 0} F
abbrev ZPreservesPullbacksOfInclusionsOf {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] [CategoryTheory.Limits.HasBinaryCoproducts C] (F : UFunctorOf C D) : Prop := CategoryTheory.PreservesPullbacksOfInclusions F
noncomputable abbrev YCoimageImageComparisonOf {C : Type} [SmallCategory C] [CategoryTheory.Abelian C] {X Y : C} (f : X ⟶ Y) := CategoryTheory.Abelian.coimageImageComparison f
noncomputable abbrev YAbelianImageIotaOf {C : Type} [SmallCategory C] [CategoryTheory.Abelian C] {X Y : C} (f : X ⟶ Y) := CategoryTheory.Abelian.image.ι f
noncomputable abbrev YAbelianCoimagePiOf {C : Type} [SmallCategory C] [CategoryTheory.Abelian C] {X Y : C} (f : X ⟶ Y) := CategoryTheory.Abelian.coimage.π f
noncomputable abbrev YAbelianFactorThruImageOf {C : Type} [SmallCategory C] [CategoryTheory.Abelian C] {X Y : C} (f : X ⟶ Y) := CategoryTheory.Abelian.factorThruImage f
noncomputable abbrev YAbelianFactorThruCoimageOf {C : Type} [SmallCategory C] [CategoryTheory.Abelian C] {X Y : C} (f : X ⟶ Y) := CategoryTheory.Abelian.factorThruCoimage f
noncomputable abbrev YWeakPullbackOf {C : Type} [SmallCategory C] [CategoryTheory.Limits.HasWeakPullbacks C] {X Y Z : C} (f : X ⟶ Z) (g : Y ⟶ Z) := CategoryTheory.Limits.weakPullback f g
noncomputable abbrev YWeakPullbackFstOf {C : Type} [SmallCategory C] [CategoryTheory.Limits.HasWeakPullbacks C] {X Y Z : C} (f : X ⟶ Z) (g : Y ⟶ Z) := CategoryTheory.Limits.weakPullback.fst f g
noncomputable abbrev YWeakPullbackSndOf {C : Type} [SmallCategory C] [CategoryTheory.Limits.HasWeakPullbacks C] {X Y Z : C} (f : X ⟶ Z) (g : Y ⟶ Z) := CategoryTheory.Limits.weakPullback.snd f g
noncomputable abbrev YWeakEqualizerOf {C : Type} [SmallCategory C] [CategoryTheory.Limits.HasWeakEqualizers C] {X Y : C} (f g : X ⟶ Y) := CategoryTheory.Limits.weakEqualizer f g
noncomputable abbrev YWeakEqualizerIotaOf {C : Type} [SmallCategory C] [CategoryTheory.Limits.HasWeakEqualizers C] {X Y : C} (f g : X ⟶ Y) := CategoryTheory.Limits.weakEqualizer.ι f g
noncomputable abbrev YWeakKernelOf {C : Type} [SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C] [CategoryTheory.Limits.HasWeakKernels C] {X Y : C} (f : X ⟶ Y) := CategoryTheory.Limits.weakKernel f
noncomputable abbrev YWeakKernelIotaOf {C : Type} [SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C] [CategoryTheory.Limits.HasWeakKernels C] {X Y : C} (f : X ⟶ Y) := CategoryTheory.Limits.weakKernel.ι f
noncomputable abbrev YPushoutCodiagonalOf {C : Type} [SmallCategory C] [CategoryTheory.Limits.HasPushouts C] {X Y : C} (f : X ⟶ Y) := CategoryTheory.Limits.pushout.codiagonal f
noncomputable abbrev YImagePreCompOf {C : Type} [SmallCategory C] [CategoryTheory.Limits.HasImages C] {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) := CategoryTheory.Limits.image.preComp f g
noncomputable abbrev YCodiagOf {C : Type} [SmallCategory C] [CategoryTheory.Limits.HasBinaryCoproducts C] (X : C) := CategoryTheory.Limits.codiag X
noncomputable abbrev YCoprodFstOf {C : Type} [SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C] [CategoryTheory.Limits.HasBinaryCoproducts C] (X Y : C) := CategoryTheory.Limits.coprod.fst X Y
noncomputable abbrev YInjectiveIotaOf {C : Type} [SmallCategory C] [CategoryTheory.EnoughInjectives C] (X : C) := CategoryTheory.Injective.ι X
noncomputable abbrev YTruthOf {C : Type} [SmallCategory C] [CategoryTheory.HasSubobjectClassifier C] (_ : Set C) := CategoryTheory.HasSubobjectClassifier.truth C
abbrev YFinStronglyMeasurableOf {α β : Type} [MeasurableSpace α] [TopologicalSpace β] [Zero β] (f : α → β) (μ : MeasureTheory.Measure α) : Prop := MeasureTheory.FinStronglyMeasurable f μ
abbrev YNullMeasurableOf {α β : Type} [MeasurableSpace α] [MeasurableSpace β] (f : α → β) (μ : MeasureTheory.Measure α) : Prop := MeasureTheory.NullMeasurable f μ
abbrev YPreErgodicOf {α : Type} [MeasurableSpace α] (f : α → α) (μ : MeasureTheory.Measure α) : Prop := PreErgodic f μ
abbrev YQuasiErgodicOf {α : Type} [MeasurableSpace α] (f : α → α) (μ : MeasureTheory.Measure α) : Prop := QuasiErgodic f μ
abbrev YIndepSetOf {Ω : Type} [MeasurableSpace Ω] (s t : Set Ω) (μ : MeasureTheory.Measure Ω) : Prop := ProbabilityTheory.IndepSet s t μ
abbrev YiIndepSetOf {ι Ω : Type} [MeasurableSpace Ω] (s : ι → Set Ω) (μ : MeasureTheory.Measure Ω) : Prop := ProbabilityTheory.iIndepSet s μ
abbrev YIsEverywherePosOf {α : Type} [TopologicalSpace α] [MeasurableSpace α] (s : Set α) (μ : MeasureTheory.Measure α) : Prop := μ.IsEverywherePos s
abbrev YIsHahnDecompositionOf {α : Type} [MeasurableSpace α] (s : Set α) (μ ν : MeasureTheory.Measure α) : Prop := MeasureTheory.IsHahnDecomposition μ ν s
abbrev YMeasureIsCompleteOf {α : Type} [MeasurableSpace α] (μ : MeasureTheory.Measure α) : Prop := MeasureTheory.Measure.IsComplete μ
abbrev YIsZeroOneMeasureOf {α : Type} [MeasurableSpace α] (μ : MeasureTheory.Measure α) : Prop := MeasureTheory.IsZeroOneMeasure μ
noncomputable abbrev YEssInfOf {α β : Type} [MeasurableSpace α] [ConditionallyCompleteLattice β] (f : α → β) (μ : MeasureTheory.Measure α) : β := essInf f μ
noncomputable abbrev YMeasureInvOf {G : Type} [MeasurableSpace G] [Inv G] (μ : MeasureTheory.Measure G) : MeasureTheory.Measure G := μ.inv
noncomputable abbrev YMeasureNegOf {G : Type} [MeasurableSpace G] [Neg G] (μ : MeasureTheory.Measure G) : MeasureTheory.Measure G := μ.neg
abbrev YEverywherePosSubsetOf {α : Type} [TopologicalSpace α] [MeasurableSpace α] (s : Set α) (μ : MeasureTheory.Measure α) : Set α := μ.everywherePosSubset s
noncomputable abbrev YLevyProkhorovDistOf {Ω : Type} [MeasurableSpace Ω] [PseudoEMetricSpace Ω] (μ ν : MeasureTheory.Measure Ω) : ℝ := MeasureTheory.levyProkhorovDist μ ν
noncomputable abbrev YCentralMomentOf {Ω : Type} [MeasurableSpace Ω] (f : Ω → ℝ) (p : ℝ) (μ : MeasureTheory.Measure Ω) : ℝ := ProbabilityTheory.centralMoment f ⌊p⌋₊ μ
open Classical in
noncomputable abbrev YSpanningSetOf {α : Type} [MeasurableSpace α] (μ : MeasureTheory.Measure α) (n : ℝ) : Set α := if h : MeasureTheory.SigmaFinite μ then @MeasureTheory.spanningSets α _ μ h ⌊n⌋₊ else ∅
noncomputable abbrev YSigmaFiniteSetOf {α : Type} [MeasurableSpace α] (μ : MeasureTheory.Measure α) : Set α := μ.sigmaFiniteSet
noncomputable abbrev YMeasureAddHaarOf {G : Type} [AddGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G] [MeasurableSpace G] [BorelSpace G] [LocallyCompactSpace G] (_ : Set G) : MeasureTheory.Measure G := MeasureTheory.Measure.addHaar
open Classical in
/-- The class device (batch T): the element of a right transversal `S` of a subgroup `H` in the right coset `H x`
(Mathlib `Subgroup.IsComplement.rightQuotientEquiv h (mk x)`, of `Subgroup.IsComplement H S`); `x` itself where `H`
is no subgroup or `S` no right transversal of it. -/
noncomputable abbrev TRightQuotientEquivOf {α : Type} [Group α] (x : α) (S s : Set α) : α :=
  if h : ∃ K : Subgroup α, (K : Set α) = s ∧ Subgroup.IsComplement (K : Set α) S then
    ((h.choose_spec.2.rightQuotientEquiv (Quotient.mk'' x : Quotient (QuotientGroup.rightRel h.choose)) : S) : α)
  else x
open Classical in
/-- The class device (batch T): the element of a right transversal `S` of an additive subgroup `H` in the coset
`H + x` (Mathlib `AddSubgroup.IsComplement.rightQuotientEquiv h (mk x)`); `x` itself where `H` is no additive subgroup
or `S` no right transversal of it. -/
noncomputable abbrev TAddRightQuotientEquivOf {α : Type} [AddGroup α] (x : α) (S s : Set α) : α :=
  if h : ∃ K : AddSubgroup α, (K : Set α) = s ∧ AddSubgroup.IsComplement (K : Set α) S then
    ((h.choose_spec.2.rightQuotientEquiv (Quotient.mk'' x : Quotient (QuotientAddGroup.rightRel h.choose)) : S) : α)
  else x
abbrev XIsVanKampenColimitPointOf {J C : Type} [Leanify.Types.SmallCategory J] [Leanify.Types.SmallCategory C] (F : UFunctorOf J C) (L : C) : Prop :=
  ∃ c : CategoryTheory.Limits.Cocone F, c.pt = L ∧ CategoryTheory.IsVanKampenColimit c
abbrev XIsUniversalColimitPointOf {J C : Type} [Leanify.Types.SmallCategory J] [Leanify.Types.SmallCategory C] (F : UFunctorOf J C) (L : C) : Prop :=
  ∃ c : CategoryTheory.Limits.Cocone F, c.pt = L ∧ CategoryTheory.IsUniversalColimit c
noncomputable abbrev QNFrattiniOf {α : Type} [Group α] : Set α := ((frattini α) : Set α)
noncomputable abbrev QNSubmonoidSquareOf {α : Type} [CommMonoid α] : Set α := ((Submonoid.square α) : Set α)
noncomputable abbrev QNSubgroupSquareOf {α : Type} [CommGroup α] : Set α := ((Subgroup.square α) : Set α)
noncomputable abbrev QNAddSubmonoidEvenOf {α : Type} [AddCommMonoid α] : Set α := ((AddSubmonoid.even α) : Set α)
noncomputable abbrev QNAddSubgroupEvenOf {α : Type} [AddCommGroup α] : Set α := ((AddSubgroup.even α) : Set α)
noncomputable abbrev QNAddSubsemigroupEvenOf {α : Type} [AddCommSemigroup α] : Set α := ((AddSubsemigroup.even α) : Set α)
noncomputable abbrev QNSubsemiringSumSqOf {α : Type} [CommSemiring α] : Set α := ((Subsemiring.sumSq α) : Set α)
noncomputable abbrev QNAddSubmonoidSumSqOf {α : Type} [Semiring α] : Set α := ((AddSubmonoid.sumSq α) : Set α)
noncomputable abbrev QNAddSubsemigroupSumNonzeroSqOf {α : Type} [Semiring α] : Set α := ((AddSubsemigroup.sumNonzeroSq α) : Set α)
noncomputable abbrev QNCompleteIntegralClosureOf {α β : Type} [CommRing β] [CommRing α] [Algebra β α] : Set α := ((completeIntegralClosure β α) : Set α)
noncomputable abbrev QNSubalgebraAlgebraicClosureOf {α β : Type} [CommRing β] [IsDomain β] [CommRing α] [Algebra β α] : Set α := ((Subalgebra.algebraicClosure β α) : Set α)
noncomputable abbrev QNCommMonoidPrimaryComponentOf {α : Type} [CommMonoid α] (p : ℝ) : Set α := ((CommMonoid.primaryComponent α ⌊p⌋₊) : Set α)
noncomputable abbrev QNAddCommMonoidPrimaryComponentOf {α : Type} [AddCommMonoid α] (p : ℝ) : Set α := ((AddCommMonoid.primaryComponent α ⌊p⌋₊) : Set α)
noncomputable abbrev QNAddSubgroupTorsionByOf {α : Type} [AddCommGroup α] (n : ℝ) : Set α := ((AddSubgroup.torsionBy α ⌊n⌋) : Set α)
noncomputable abbrev QNSubsemigroupCornerOf {α : Type} [Semigroup α] (a : α) : Set α := ((Subsemigroup.corner a) : Set α)
noncomputable abbrev QNStabilizerSubmonoidOf {α β : Type} [Monoid β] [MulAction β α] (a : α) : Set β := ((MulAction.stabilizerSubmonoid β a) : Set β)
noncomputable abbrev QNStabilizerAddSubmonoidOf {α β : Type} [AddMonoid β] [AddAction β α] (a : α) : Set β := ((AddAction.stabilizerAddSubmonoid β a) : Set β)
noncomputable abbrev QNFixingSubmonoidOf {α β : Type} [Monoid β] [MulAction β α] (a : Set α) : Set β := ((fixingSubmonoid β a) : Set β)
noncomputable abbrev QNFixingAddSubmonoidOf {α β : Type} [AddMonoid β] [AddAction β α] (a : Set α) : Set β := ((fixingAddSubmonoid β a) : Set β)
noncomputable abbrev QNFocalAddSubgroupOf {α : Type} [AddGroup α] (a : Set α) : Set α := ((AddSubgroup.focalAddSubgroup (ZSubOf (S := AddSubgroup α) a (AddSubgroup.closure a))) : Set α)
abbrev QNIdealPureOf {α : Type} [CommRing α] (s : Set α) : Prop := ∃ K : Ideal α, (K : Set α) = s ∧ K.Pure
abbrev QNPowSaturatedOf {α : Type} [Monoid α] (s : Set α) : Prop := ∃ K : Submonoid α, (K : Set α) = s ∧ K.PowSaturated
abbrev QNNSMulSaturatedOf {α : Type} [AddMonoid α] (s : Set α) : Prop := ∃ K : AddSubmonoid α, (K : Set α) = s ∧ K.NSMulSaturated
abbrev QNHenselianIdealOf {α : Type} [CommRing α] (s : Set α) : Prop := ∃ K : Ideal α, (K : Set α) = s ∧ HenselianRing α K
abbrev QNSubalgebraIsAlgebraicOf {α β : Type} [CommRing β] [Ring α] [Algebra β α] (s : Set α) : Prop := ∃ K : Subalgebra β α, (K : Set α) = s ∧ K.IsAlgebraic
abbrev QNIsWeierstrassDivisorAtOf {α : Type} [CommRing α] (g : PowerSeries α) (I : Set α) : Prop := ∃ K : Ideal α, (K : Set α) = I ∧ g.IsWeierstrassDivisorAt K
abbrev QNIsWeierstrassDivisionAtOf {α : Type} [CommRing α] (f : PowerSeries α) (I : Set α) (g q : PowerSeries α) (r : Polynomial α) : Prop := ∃ K : Ideal α, (K : Set α) = I ∧ f.IsWeierstrassDivisionAt g q r K
abbrev QNIsWeierstrassDivisionOf {α : Type} [CommRing α] [IsLocalRing α] (f g q : PowerSeries α) (r : Polynomial α) : Prop := f.IsWeierstrassDivision g q r
abbrev QNIsWeierstrassFactorizationAtOf {α : Type} [CommRing α] (g : PowerSeries α) (I : Set α) (f : Polynomial α) (h : PowerSeries α) : Prop := ∃ K : Ideal α, (K : Set α) = I ∧ g.IsWeierstrassFactorizationAt f h K
abbrev QNIsWeierstrassFactorizationOf {α : Type} [CommRing α] [IsLocalRing α] (g : PowerSeries α) (f : Polynomial α) (h : PowerSeries α) : Prop := g.IsWeierstrassFactorization f h
noncomputable abbrev QNSubsemigroupSquareOf {α : Type} [CommSemigroup α] : Set α := ((Subsemigroup.square α) : Set α)
abbrev QNAdicCompleteIdealOf {α : Type} [CommRing α] (I : Set α) : Prop := ∃ K : Ideal α, (K : Set α) = I ∧ IsAdicComplete K α
abbrev QNAdicPrecompleteIdealOf {α : Type} [CommRing α] (I : Set α) : Prop := ∃ K : Ideal α, (K : Set α) = I ∧ IsPrecomplete K α
abbrev QNNonzeroModMaxOf {α : Type} [CommRing α] [IsLocalRing α] (g : PowerSeries α) : Prop := g.map (IsLocalRing.residue α) ≠ 0
abbrev QNIsWeierstrassDivisorOf {α : Type} [CommRing α] [IsLocalRing α] (g : PowerSeries α) : Prop := g.IsWeierstrassDivisor
abbrev QNWeierstrassDivDefinedOf {α : Type} [CommRing α] [IsLocalRing α] (g : PowerSeries α) : Prop := IsPrecomplete (IsLocalRing.maximalIdeal α) α ∧ g.map (IsLocalRing.residue α) ≠ 0
noncomputable def QNWeierstrassDivOf {α : Type} [CommRing α] [IsLocalRing α] (f g : PowerSeries α) : PowerSeries α :=
  @dite _ (IsPrecomplete (IsLocalRing.maximalIdeal α) α) (Classical.dec _) (fun h => haveI := h; PowerSeries.weierstrassDiv f g) (fun _ => 0)
noncomputable def QNWeierstrassModOf {α : Type} [CommRing α] [IsLocalRing α] (f g : PowerSeries α) : Polynomial α :=
  @dite _ (IsPrecomplete (IsLocalRing.maximalIdeal α) α) (Classical.dec _) (fun h => haveI := h; PowerSeries.weierstrassMod f g) (fun _ => 0)
theorem QNWeierstrassDivSelf {α : Type} [CommRing α] [IsLocalRing α] [IsAdicComplete (IsLocalRing.maximalIdeal α) α]
    {g : PowerSeries α} (hg : g.map (IsLocalRing.residue α) ≠ 0) : QNWeierstrassDivOf g g = 1 := by
  have H : g.IsWeierstrassDivision g 1 0 := ⟨by simp, by simp⟩
  unfold QNWeierstrassDivOf; split_ifs with h
  · exact (H.unique hg).1.symm
  · exact (h inferInstance).elim
theorem QNWeierstrassModSelf {α : Type} [CommRing α] [IsLocalRing α] [IsAdicComplete (IsLocalRing.maximalIdeal α) α]
    {g : PowerSeries α} (hg : g.map (IsLocalRing.residue α) ≠ 0) : QNWeierstrassModOf g g = 0 := by
  have H : g.IsWeierstrassDivision g 1 0 := ⟨by simp, by simp⟩
  unfold QNWeierstrassModOf; split_ifs with h
  · exact (H.unique hg).2.symm
  · exact (h inferInstance).elim
abbrev QNWeierstrassPrepDefinedOf {α : Type} [CommRing α] [IsLocalRing α] (g : PowerSeries α) : Prop := IsAdicComplete (IsLocalRing.maximalIdeal α) α ∧ g.map (IsLocalRing.residue α) ≠ 0
noncomputable def QNWeierstrassPolyOf {α : Type} [CommRing α] [IsLocalRing α] (g : PowerSeries α) : Polynomial α :=
  @dite _ (IsAdicComplete (IsLocalRing.maximalIdeal α) α ∧ g.map (IsLocalRing.residue α) ≠ 0) (Classical.dec _) (fun h => haveI := h.1; g.weierstrassDistinguished h.2) (fun _ => 0)
noncomputable def QNWeierstrassUnitOf {α : Type} [CommRing α] [IsLocalRing α] (g : PowerSeries α) : PowerSeries α :=
  @dite _ (IsAdicComplete (IsLocalRing.maximalIdeal α) α ∧ g.map (IsLocalRing.residue α) ≠ 0) (Classical.dec _) (fun h => haveI := h.1; g.weierstrassUnit h.2) (fun _ => 0)
noncomputable abbrev OZPushoutProductOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasPushouts C] [CategoryTheory.MonoidalCategory C] {X Y Z W : C} (f : X ⟶ Y) (g : Z ⟶ W) := ((CategoryTheory.MonoidalCategory.Arrow.pushoutProduct.obj (CategoryTheory.Arrow.mk f)).obj (CategoryTheory.Arrow.mk g)).hom
noncomputable abbrev OZPullbackHomOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasPullbacks C] [CategoryTheory.MonoidalCategory C] [CategoryTheory.MonoidalClosed C] {X Y Z W : C} (f : X ⟶ Y) (g : Z ⟶ W) := ((CategoryTheory.MonoidalCategory.Arrow.pullbackHom.obj (Opposite.op (CategoryTheory.Arrow.mk f))).obj (CategoryTheory.Arrow.mk g)).hom
abbrev OZHasImageMapOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasImages C] {W X Y Z : C} (f : W ⟶ X) (g : Y ⟶ Z) (u : W ⟶ Y) (v : X ⟶ Z) : Prop := ∃ h : CategoryTheory.CategoryStruct.comp u g = CategoryTheory.CategoryStruct.comp f v, CategoryTheory.Limits.HasImageMap (CategoryTheory.Arrow.homMk (f := CategoryTheory.Arrow.mk f) (g := CategoryTheory.Arrow.mk g) u v h)
abbrev OZLimitsOfShapeClassOf {J : Type} {C : Type} [Leanify.Types.SmallCategory J] [Leanify.Types.SmallCategory C] (_ : Set J) (A : Set C) : Set C := {X | CategoryTheory.ObjectProperty.limitsOfShape (fun Y => Y ∈ A) J X}
noncomputable abbrev OZPullbackProdFstOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasPullbacks C] [CategoryTheory.Limits.HasBinaryProducts C] {X Y : C} (f : X ⟶ Y) (Z : C) := (CategoryTheory.Limits.pullbackProdFstIsoProd f Z).hom
noncomputable abbrev OZPullbackProdSndOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasPullbacks C] [CategoryTheory.Limits.HasBinaryProducts C] {X Y : C} (f : X ⟶ Y) (Z : C) := (CategoryTheory.Limits.pullbackProdSndIsoProd f Z).hom
noncomputable abbrev OZPullbackDiagonalMapIdOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasPullbacks C] {X Y S T : C} (f : X ⟶ T) (g : Y ⟶ T) (i : T ⟶ S) := (CategoryTheory.Limits.pullbackDiagonalMapIdIso f g i).hom
noncomputable abbrev OZPushoutComparisonOf {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] [CategoryTheory.Limits.HasPushouts C] [CategoryTheory.Limits.HasPushouts D] {X Y Z : C} (f : X ⟶ Y) (g : X ⟶ Z) (G : Leanify.Types.UFunctorOf C D) := CategoryTheory.Limits.pushoutComparison G f g
noncomputable abbrev OZPullbackComparisonOf {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] [CategoryTheory.Limits.HasPullbacks C] [CategoryTheory.Limits.HasPullbacks D] {X Y Z : C} (f : X ⟶ Z) (g : Y ⟶ Z) (G : Leanify.Types.UFunctorOf C D) := CategoryTheory.Limits.pullbackComparison G f g
noncomputable abbrev OZEqualizerComparisonOf {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] [CategoryTheory.Limits.HasEqualizers C] [CategoryTheory.Limits.HasEqualizers D] {X Y : C} (f g : X ⟶ Y) (G : Leanify.Types.UFunctorOf C D) := CategoryTheory.Limits.equalizerComparison f g G
noncomputable abbrev OZCoequalizerComparisonOf {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] [CategoryTheory.Limits.HasCoequalizers C] [CategoryTheory.Limits.HasCoequalizers D] {X Y : C} (f g : X ⟶ Y) (G : Leanify.Types.UFunctorOf C D) := CategoryTheory.Limits.coequalizerComparison f g G
noncomputable abbrev OZInitialComparisonOf {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] [CategoryTheory.Limits.HasInitial C] [CategoryTheory.Limits.HasInitial D] (G : Leanify.Types.UFunctorOf C D) := CategoryTheory.Limits.initialComparison G
noncomputable abbrev OZTerminalComparisonOf {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] [CategoryTheory.Limits.HasTerminal C] [CategoryTheory.Limits.HasTerminal D] (G : Leanify.Types.UFunctorOf C D) := CategoryTheory.Limits.terminalComparison G
noncomputable abbrev OZBiprodComparisonOf {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] [CategoryTheory.Limits.HasZeroMorphisms C] [CategoryTheory.Limits.HasZeroMorphisms D] [CategoryTheory.Limits.HasBinaryBiproducts C] [CategoryTheory.Limits.HasBinaryBiproducts D] (X Y : C) (G : Leanify.Types.UFunctorOf C D) := CategoryTheory.Functor.biprodComparison G X Y
noncomputable abbrev OZBiprodCocomparisonOf {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] [CategoryTheory.Limits.HasZeroMorphisms C] [CategoryTheory.Limits.HasZeroMorphisms D] [CategoryTheory.Limits.HasBinaryBiproducts C] [CategoryTheory.Limits.HasBinaryBiproducts D] (X Y : C) (G : Leanify.Types.UFunctorOf C D) := CategoryTheory.Functor.biprodComparison' G X Y
noncomputable abbrev OZSigmaComparisonOf {J C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] [Leanify.Types.HasCoproductsOf C] [Leanify.Types.HasCoproductsOf D] (f : J → C) (G : Leanify.Types.UFunctorOf C D) := CategoryTheory.Limits.sigmaComparison G f
noncomputable abbrev OZPiComparisonOf {J C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] [Leanify.Types.HasProductsOf C] [Leanify.Types.HasProductsOf D] (f : J → C) (G : Leanify.Types.UFunctorOf C D) := CategoryTheory.Limits.piComparison G f
noncomputable abbrev OZBiproductComparisonOf {J C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] [CategoryTheory.Limits.HasZeroMorphisms C] [CategoryTheory.Limits.HasZeroMorphisms D] [CategoryTheory.Limits.HasFiniteBiproducts C] [CategoryTheory.Limits.HasFiniteBiproducts D] [Finite J] (f : J → C) (G : Leanify.Types.UFunctorOf C D) := CategoryTheory.Functor.biproductComparison G f
noncomputable abbrev OZBiproductCocomparisonOf {J C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] [CategoryTheory.Limits.HasZeroMorphisms C] [CategoryTheory.Limits.HasZeroMorphisms D] [CategoryTheory.Limits.HasFiniteBiproducts C] [CategoryTheory.Limits.HasFiniteBiproducts D] [Finite J] (f : J → C) (G : Leanify.Types.UFunctorOf C D) := CategoryTheory.Functor.biproductComparison' G f
noncomputable abbrev OZLimitComparisonOf {J C D : Type} [Leanify.Types.SmallCategory J] [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] [CategoryTheory.Limits.HasLimits C] [CategoryTheory.Limits.HasLimits D] (F : Leanify.Types.UFunctorOf J C) (G : Leanify.Types.UFunctorOf C D) : G.obj (CategoryTheory.Limits.limit F) ⟶ CategoryTheory.Limits.limit (CategoryTheory.Functor.comp F G) := CategoryTheory.Limits.limit.post F G
noncomputable abbrev OZColimitComparisonOf {J C D : Type} [Leanify.Types.SmallCategory J] [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] [CategoryTheory.Limits.HasColimits C] [CategoryTheory.Limits.HasColimits D] (F : Leanify.Types.UFunctorOf J C) (G : Leanify.Types.UFunctorOf C D) : CategoryTheory.Limits.colimit (CategoryTheory.Functor.comp F G) ⟶ G.obj (CategoryTheory.Limits.colimit F) := CategoryTheory.Limits.colimit.post F G
abbrev OZPreservesCofilteredLimitsOf {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] (F : Leanify.Types.UFunctorOf C D) : Prop := CategoryTheory.Limits.PreservesCofilteredLimitsOfSize.{0, 0} F
abbrev OZReflectsCofilteredLimitsOf {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] (F : Leanify.Types.UFunctorOf C D) : Prop := CategoryTheory.Limits.ReflectsCofilteredLimitsOfSize.{0, 0} F
abbrev OZReflectsFilteredColimitsOf {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] (F : Leanify.Types.UFunctorOf C D) : Prop := CategoryTheory.Limits.ReflectsFilteredColimitsOfSize.{0, 0} F
abbrev OZPreservesBinaryBiproductsOf {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] [CategoryTheory.Limits.HasZeroMorphisms C] [CategoryTheory.Limits.HasZeroMorphisms D] (F : Leanify.Types.UFunctorOf C D) : Prop := ∃ _ : F.PreservesZeroMorphisms, CategoryTheory.Limits.PreservesBinaryBiproducts F
abbrev OZPreservesFiniteBiproductsOf {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] [CategoryTheory.Limits.HasZeroMorphisms C] [CategoryTheory.Limits.HasZeroMorphisms D] (F : Leanify.Types.UFunctorOf C D) : Prop := ∃ _ : F.PreservesZeroMorphisms, CategoryTheory.Limits.PreservesFiniteBiproducts F
abbrev OZPreservesBiproductsOf {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] [CategoryTheory.Limits.HasZeroMorphisms C] [CategoryTheory.Limits.HasZeroMorphisms D] (F : Leanify.Types.UFunctorOf C D) : Prop := ∃ _ : F.PreservesZeroMorphisms, CategoryTheory.Limits.PreservesBiproducts.{0} F
noncomputable abbrev OZProdPullbackOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasTerminal C] [CategoryTheory.Limits.HasPullbacks C] [CategoryTheory.Limits.HasBinaryProducts C] (X Y : C) := (prodIsoPullback X Y).hom
noncomputable abbrev OZCoprodPushoutOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasInitial C] [CategoryTheory.Limits.HasPushouts C] [CategoryTheory.Limits.HasBinaryCoproducts C] (X Y : C) := (coprodIsoPushout X Y).hom
noncomputable abbrev OZCoprodFstOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C] [CategoryTheory.Limits.HasBinaryCoproducts C] (X Y : C) : CategoryTheory.Limits.coprod X Y ⟶ X := CategoryTheory.Limits.coprod.fst X Y
noncomputable abbrev OZCoprodSndOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C] [CategoryTheory.Limits.HasBinaryCoproducts C] (X Y : C) : CategoryTheory.Limits.coprod X Y ⟶ Y := CategoryTheory.Limits.coprod.snd X Y
noncomputable abbrev OZProdInlOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C] [CategoryTheory.Limits.HasBinaryProducts C] (X Y : C) : X ⟶ CategoryTheory.Limits.prod X Y := CategoryTheory.Limits.prod.inl X Y
noncomputable abbrev OZProdInrOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C] [CategoryTheory.Limits.HasBinaryProducts C] (X Y : C) : Y ⟶ CategoryTheory.Limits.prod X Y := CategoryTheory.Limits.prod.inr X Y
noncomputable abbrev OZProdComparisonOf {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] [CategoryTheory.Limits.HasBinaryProducts C] [CategoryTheory.Limits.HasBinaryProducts D] (X Y : C) (G : Leanify.Types.UFunctorOf C D) := CategoryTheory.Limits.prodComparison G X Y
noncomputable abbrev OZCoprodComparisonOf {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] [CategoryTheory.Limits.HasBinaryCoproducts C] [CategoryTheory.Limits.HasBinaryCoproducts D] (X Y : C) (G : Leanify.Types.UFunctorOf C D) := CategoryTheory.Limits.coprodComparison G X Y
noncomputable abbrev OZImagePreCompOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasImages C] {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) := CategoryTheory.Limits.image.preComp f g
noncomputable abbrev OZKernelFactorThruImageOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C] [CategoryTheory.Limits.HasImages C] [CategoryTheory.Limits.HasKernels C] {X Y : C} (f : X ⟶ Y) := (CategoryTheory.Limits.kernelFactorThruImage f).hom
noncomputable abbrev OZPullbackZeroZeroOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasZeroObject C] [CategoryTheory.Limits.HasZeroMorphisms C] [CategoryTheory.Limits.HasBinaryProducts C] (X Y : C) := (CategoryTheory.Limits.pullbackZeroZeroIso X Y).hom
noncomputable abbrev OZPushoutZeroZeroOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasZeroObject C] [CategoryTheory.Limits.HasZeroMorphisms C] [CategoryTheory.Limits.HasBinaryCoproducts C] (X Y : C) := (CategoryTheory.Limits.pushoutZeroZeroIso X Y).hom
noncomputable abbrev OZKernelComparisonOf {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] [CategoryTheory.Limits.HasZeroMorphisms C] [CategoryTheory.Limits.HasZeroMorphisms D] [CategoryTheory.Limits.HasKernels C] [CategoryTheory.Limits.HasKernels D] {X Y : C} (f : X ⟶ Y) (G : Leanify.Types.UFunctorOf C D) : G.obj (CategoryTheory.Limits.kernel f) ⟶ CategoryTheory.Limits.kernel (G.map f) := @dite _ (G.PreservesZeroMorphisms) (Classical.propDecidable _) (fun h => haveI := h; CategoryTheory.Limits.kernelComparison f G) (fun _ => 0)
noncomputable abbrev OZCokernelComparisonOf {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] [CategoryTheory.Limits.HasZeroMorphisms C] [CategoryTheory.Limits.HasZeroMorphisms D] [CategoryTheory.Limits.HasCokernels C] [CategoryTheory.Limits.HasCokernels D] {X Y : C} (f : X ⟶ Y) (G : Leanify.Types.UFunctorOf C D) : CategoryTheory.Limits.cokernel (G.map f) ⟶ G.obj (CategoryTheory.Limits.cokernel f) := @dite _ (G.PreservesZeroMorphisms) (Classical.propDecidable _) (fun h => haveI := h; CategoryTheory.Limits.cokernelComparison f G) (fun _ => 0)
noncomputable abbrev OZKernelCompMonoOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C] [CategoryTheory.Limits.HasKernels C] {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) : CategoryTheory.Limits.kernel (CategoryTheory.CategoryStruct.comp f g) ⟶ CategoryTheory.Limits.kernel f := @dite _ (CategoryTheory.Mono g) (Classical.propDecidable _) (fun h => haveI := h; (CategoryTheory.Limits.kernelCompMono f g).hom) (fun _ => 0)
noncomputable abbrev OZKernelIsIsoCompOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C] [CategoryTheory.Limits.HasKernels C] {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) : CategoryTheory.Limits.kernel (CategoryTheory.CategoryStruct.comp f g) ⟶ CategoryTheory.Limits.kernel g := @dite _ (CategoryTheory.IsIso f) (Classical.propDecidable _) (fun h => haveI := h; (CategoryTheory.Limits.kernelIsIsoComp f g).hom) (fun _ => 0)
noncomputable abbrev OZCokernelCompIsIsoOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C] [CategoryTheory.Limits.HasCokernels C] {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) : CategoryTheory.Limits.cokernel (CategoryTheory.CategoryStruct.comp f g) ⟶ CategoryTheory.Limits.cokernel f := @dite _ (CategoryTheory.IsIso g) (Classical.propDecidable _) (fun h => haveI := h; (CategoryTheory.Limits.cokernelCompIsIso f g).hom) (fun _ => 0)
noncomputable abbrev OZCokernelEpiCompOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C] [CategoryTheory.Limits.HasCokernels C] {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) : CategoryTheory.Limits.cokernel (CategoryTheory.CategoryStruct.comp f g) ⟶ CategoryTheory.Limits.cokernel g := @dite _ (CategoryTheory.Epi f) (Classical.propDecidable _) (fun h => haveI := h; (CategoryTheory.Limits.cokernelEpiComp f g).hom) (fun _ => 0)
noncomputable abbrev OZLimitProductOf {J : Type} {C : Type} [Leanify.Types.SmallCategory J] [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasLimits C] (F : Leanify.Types.UFunctorOf J C) : CategoryTheory.Limits.limit F ⟶ CategoryTheory.Limits.piObj (fun j => F.obj j) := CategoryTheory.Limits.limitSubobjectProduct F
noncomputable abbrev OZCoproductColimitOf {J : Type} {C : Type} [Leanify.Types.SmallCategory J] [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasColimits C] (F : Leanify.Types.UFunctorOf J C) : CategoryTheory.Limits.sigmaObj (fun j => F.obj j) ⟶ CategoryTheory.Limits.colimit F := CategoryTheory.Limits.colimitQuotientCoproduct F
abbrev WZDenomsClearableOf {R K : Type} [CommRing R] [CommRing K] (p : Polynomial R) (a : R) (b : R) (N : ℝ) (i : R → K) : Prop :=
  ∃ ψ : R →+* K, ⇑ψ = i ∧ DenomsClearable a b ⌊N⌋₊ p ψ
abbrev WZIsFinitePlaceOf {K : Type} [Field K] [NumberField K] (v : K → ℝ) : Prop :=
  ∃ ψ : AbsoluteValue K ℝ, ⇑ψ = v ∧ NumberField.IsFinitePlace ψ
abbrev WZIsInfinitePlaceOf {K : Type} [Field K] (v : K → ℝ) : Prop :=
  ∃ ψ : AbsoluteValue K ℝ, ⇑ψ = v ∧ NumberField.IsInfinitePlace ψ
noncomputable abbrev WZMonotonicSequenceLimitOf {α : Type} [Preorder α] (s : ℝ → α) : α :=
  s ((sInf {n : ℕ | ∀ m : ℕ, n ≤ m → s n = s m} : ℕ) : ℝ)
noncomputable abbrev WZMonotonicSequenceLimitIndexOf {α : Type} [Preorder α] (s : ℝ → α) : ℝ :=
  ((sInf {n : ℕ | ∀ m : ℕ, n ≤ m → s n = s m} : ℕ) : ℝ)
abbrev WZHasGenEigenvectorOf {M R : Type} [CommRing R] [AddCommGroup M] [Module R M] (x : M) (μ : R) (k : ℝ) (f : M → M) : Prop :=
  ∃ ψ : Module.End R M, ⇑ψ = f ∧ ψ.HasGenEigenvector μ ⌊k⌋₊ x
noncomputable abbrev WZMaxGenEigenspaceIndexOf {M R : Type} [CommRing R] [AddCommGroup M] [Module R M] (f : M → M) (μ : R) : ℝ :=
  XAt (F := Module.End R M) f (fun ψ => (ψ.maxGenEigenspaceIndex μ : ℝ)) 0
abbrev WZRingHomIsBoundedWrtOf {R S : Type} [Ring R] [Ring S] (nR : R → ℝ) (nS : S → ℝ) (f : R → S) : Prop :=
  ∃ ψ : R →+* S, ⇑ψ = f ∧ ψ.IsBoundedWrt nR nS
noncomputable abbrev WZNormedAddGroupHomOpNormOf {M N : Type} [SeminormedAddCommGroup M] [SeminormedAddCommGroup N] (f : M → N) : ℝ :=
  XAt (F := NormedAddGroupHom M N) f (fun ψ => ψ.opNorm) 0
abbrev WZIsSelfAdjointOf {M R : Type} [CommRing R] [AddCommGroup M] [Module R M] (B : M → M → R) (f : M → M) : Prop :=
  ∃ β : M →ₗ[R] M →ₗ[R] R, (fun u w => β u w) = B ∧ β.IsSelfAdjoint f
abbrev WZIsSkewAdjointOf {M R : Type} [CommRing R] [AddCommGroup M] [Module R M] (B : M → M → R) (f : M → M) : Prop :=
  ∃ β : M →ₗ[R] M →ₗ[R] R, (fun u w => β u w) = B ∧ β.IsSkewAdjoint f
abbrev WZIsPairSelfAdjointOf {M R : Type} [CommRing R] [AddCommGroup M] [Module R M] (B : M → M → R) (C : M → M → R) (f : M → M) : Prop :=
  ∃ β γ : M →ₗ[R] M →ₗ[R] R, (fun u w => β u w) = B ∧ (fun u w => γ u w) = C ∧ β.IsPairSelfAdjoint γ f
abbrev WZBilinFormEquivalentOf {M R : Type} [CommRing R] [AddCommGroup M] [Module R M] (C : M → M → R) (B : M → M → R) : Prop :=
  ∃ β γ : LinearMap.BilinForm R M, (fun u w => β u w) = B ∧ (fun u w => γ u w) = C ∧ β.Equivalent γ
noncomputable abbrev WZLeftAdjointOfNondegenerateOf {V K : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] (f : V → V) (B : V → V → K) (x : V) : V :=
  open Classical in if h : ∃ β : LinearMap.BilinForm K V, (fun u w => β u w) = B ∧ β.Nondegenerate then XAt (F := V →ₗ[K] V) f (fun φ => h.choose.leftAdjointOfNondegenerate h.choose_spec.2 φ x) 0 else 0
noncomputable abbrev WZOrderHomNextFixedOf {α : Type} [CompleteLattice α] (f : α → α) (x : α) : α :=
  open Classical in if h : Monotone f ∧ x ≤ f x then (↑(OrderHom.nextFixed ⟨f, h.1⟩ x h.2) : α) else x
noncomputable abbrev WZOrderHomPrevFixedOf {α : Type} [CompleteLattice α] (f : α → α) (x : α) : α :=
  open Classical in if h : Monotone f ∧ f x ≤ x then (↑(OrderHom.prevFixed ⟨f, h.1⟩ x h.2) : α) else x
noncomputable abbrev WZBernsteinApproximationOf  (n : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  open Classical in if h : ContinuousOn f (Set.Icc 0 1) ∧ x ∈ Set.Icc (0 : ℝ) 1 then bernsteinApproximation ⌊n⌋₊ ⟨Set.domRestrict (Set.Icc 0 1) f, h.1.domRestrict⟩ ⟨x, h.2⟩ else 0
noncomputable abbrev WZPosConvolutionOf  (f : ℝ → ℝ) (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  MeasureTheory.posConvolution f g (ContinuousLinearMap.mul ℝ ℝ) MeasureTheory.volume x
abbrev WZConvolutionExistsAtOf {M R : Type} [Monoid M] [Ring R] [TopologicalSpace R] (g : M → R) (x : M) (f : M → R) : Prop :=
  DiscreteConvolution.ConvolutionExistsAt (LinearMap.mul ℕ R) f g x
abbrev WZAddConvolutionExistsAtOf {M R : Type} [AddMonoid M] [Ring R] [TopologicalSpace R] (g : M → R) (x : M) (f : M → R) : Prop :=
  DiscreteConvolution.AddConvolutionExistsAt (LinearMap.mul ℕ R) f g x
noncomputable abbrev WZNormFromConstOf {K : Type} [Field K] (g : K → ℝ) (c : K) (x : K) : ℝ :=
  XAt (F := RingSeminorm K) g (fun ψ => open Classical in if h : ψ c ≠ 0 ∧ IsPowMul ψ then normFromConst h.1 h.2 x else 0) 0
noncomputable abbrev WZNormFromBoundedOf {R : Type} [CommRing R] (f : R → ℝ) (x : R) : ℝ :=
  open Classical in if h : ∃ c : ℝ, f 0 = 0 ∧ 0 ≤ f ∧ (∀ u w, f (u * w) ≤ c * f u * f w) ∧ (∀ u w, f (u + w) ≤ f u + f w) ∧ (∀ u, f (-u) = f u) ∧ f ⁻¹' {0} = {0} then normFromBounded h.choose_spec.1 h.choose_spec.2.1 h.choose_spec.2.2.1 h.choose_spec.2.2.2.1 h.choose_spec.2.2.2.2.1 h.choose_spec.2.2.2.2.2 x else 0
noncomputable abbrev WZModularCharacterOf {G : Type} [TopologicalSpace G] [Group G] [IsTopologicalGroup G] [LocallyCompactSpace G] (g : G) : ℝ :=
  ((MeasureTheory.Measure.modularCharacter g : NNReal) : ℝ)
abbrev WZBilinFormOf {M R : Type} [CommRing R] [AddCommGroup M] [Module R M] (B : M → M → R) : Prop :=
  ∃ β : LinearMap.BilinForm R M, (fun u w => β u w) = B
abbrev WZBilinIsSymmOf {M R : Type} [CommRing R] [AddCommGroup M] [Module R M] (B : M → M → R) : Prop :=
  ∃ β : LinearMap.BilinForm R M, (fun u w => β u w) = B ∧ β.IsSymm
abbrev WZBilinIsReflOf {M R : Type} [CommRing R] [AddCommGroup M] [Module R M] (B : M → M → R) : Prop :=
  ∃ β : LinearMap.BilinForm R M, (fun u w => β u w) = B ∧ β.IsRefl
abbrev WZBilinIsAltOf {M R : Type} [CommRing R] [AddCommGroup M] [Module R M] (B : M → M → R) : Prop :=
  ∃ β : LinearMap.BilinForm R M, (fun u w => β u w) = B ∧ β.IsAlt
abbrev WZPairNondegenerateOf {M N R : Type} [CommRing R] [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N] (B : M → N → R) : Prop :=
  ∃ β : M →ₗ[R] N →ₗ[R] R, (fun u w => β u w) = B ∧ β.Nondegenerate
abbrev WZPairSeparatingLeftOf {M N R : Type} [CommRing R] [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N] (B : M → N → R) : Prop :=
  ∃ β : M →ₗ[R] N →ₗ[R] R, (fun u w => β u w) = B ∧ β.SeparatingLeft
abbrev WZPairSeparatingRightOf {M N R : Type} [CommRing R] [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N] (B : M → N → R) : Prop :=
  ∃ β : M →ₗ[R] N →ₗ[R] R, (fun u w => β u w) = B ∧ β.SeparatingRight
abbrev WZPairIsOrthoOf {M N R : Type} [CommRing R] [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N] (y : N) (B : M → N → R) (x : M) : Prop :=
  ∃ β : M →ₗ[R] N →ₗ[R] R, (fun u w => β u w) = B ∧ β x y = 0
abbrev WZBilinIIsOrthoOf {ι M R : Type} [CommRing R] [AddCommGroup M] [Module R M] (B : M → M → R) (v : ι → M) : Prop :=
  ∃ β : LinearMap.BilinForm R M, (fun u w => β u w) = B ∧ β.iIsOrtho v
abbrev WZBilinIsOrthogonalOf {M R : Type} [CommRing R] [AddCommGroup M] [Module R M] (B : M → M → R) (f : M → M) : Prop :=
  ∃ β : LinearMap.BilinForm R M, (fun u w => β u w) = B ∧ LinearMap.IsOrthogonal β f
abbrev WZFormsIsAdjointPairOf {M N R : Type} [CommRing R] [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N] (g : N → M) (B : M → M → R) (C : N → N → R) (f : M → N) : Prop :=
  ∃ β : LinearMap.BilinForm R M, (fun u w => β u w) = B ∧ ∃ γ : LinearMap.BilinForm R N, (fun u w => γ u w) = C ∧ LinearMap.IsAdjointPair β γ f g
abbrev WZBilinIsPosSemidefOf {V : Type} [AddCommGroup V] [Module ℝ V] (B : V → V → ℝ) : Prop :=
  ∃ β : LinearMap.BilinForm ℝ V, (fun u w => β u w) = B ∧ β.IsPosSemidef
abbrev WZBilinIsCoerciveOf {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (B : E → E → ℝ) : Prop :=
  ∃ β : E →L[ℝ] E →L[ℝ] ℝ, (fun u w => β u w) = B ∧ IsCoercive β
noncomputable abbrev WZBilinOrthogonalOf {M R : Type} [CommRing R] [AddCommGroup M] [Module R M] (S : Set M) (B : M → M → R) : Set M :=
  open Classical in if h : ∃ β : LinearMap.BilinForm R M, (fun u w => β u w) = B then ((h.choose.orthogonal (Submodule.span R S) : Submodule R M) : Set M) else ∅
abbrev WZMultilinearOf {ι M N R : Type} [AddCommGroup M] [AddCommGroup N] [CommRing R] [Module R M] [Module R N] (f : (ι → M) → N) : Prop :=
  ∃ φ : MultilinearMap R (fun _ : ι => M) N, ⇑φ = f
abbrev WZAlternatingOf {ι M N R : Type} [AddCommGroup M] [AddCommGroup N] [CommRing R] [Module R M] [Module R N] (f : (ι → M) → N) : Prop :=
  ∃ φ : M [⋀^ι]→ₗ[R] N, ⇑φ = f
noncomputable abbrev WZAlternatizationOf {ι M N R : Type} [AddCommGroup M] [AddCommGroup N] [CommRing R] [Module R M] [Module R N] [Fintype ι] [DecidableEq ι] (f : (ι → M) → N) : (ι → M) → N :=
  open Classical in if h : ∃ φ : MultilinearMap R (fun _ : ι => M) N, ⇑φ = f then ⇑(MultilinearMap.alternatization h.choose) else fun _ => 0
abbrev WZContinuousMultilinearOf {ι E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (f : (ι → E) → F) : Prop :=
  ∃ φ : ContinuousMultilinearMap ℝ (fun _ : ι => E) F, ⇑φ = f
noncomputable abbrev WZMultilinearOpNormOf {ι E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι] (f : (ι → E) → F) : ℝ :=
  XAt (F := ContinuousMultilinearMap ℝ (fun _ : ι => E) F) f (fun ψ => ‖ψ‖) 0
abbrev WZQuadraticFormOf {M R : Type} [CommRing R] [AddCommGroup M] [Module R M] (q : M → R) : Prop :=
  ∃ φ : QuadraticForm R M, ⇑φ = q
abbrev WZQuadraticAnisotropicOf {M R : Type} [CommRing R] [AddCommGroup M] [Module R M] (q : M → R) : Prop :=
  ∃ φ : QuadraticForm R M, ⇑φ = q ∧ φ.Anisotropic
abbrev WZQuadraticPosDefOf {V : Type} [AddCommGroup V] [Module ℝ V] (q : V → ℝ) : Prop :=
  ∃ φ : QuadraticForm ℝ V, ⇑φ = q ∧ φ.PosDef
abbrev WZQuadraticIsOrthoOf {M R : Type} [CommRing R] [AddCommGroup M] [Module R M] (y : M) (q : M → R) (x : M) : Prop :=
  ∃ φ : QuadraticForm R M, ⇑φ = q ∧ φ.IsOrtho x y
noncomputable abbrev WZQuadraticRadicalOf {M R : Type} [CommRing R] [AddCommGroup M] [Module R M] (q : M → R) : Set M :=
  open Classical in if h : ∃ φ : QuadraticForm R M, ⇑φ = q then ((QuadraticMap.radical h.choose : Submodule R M) : Set M) else ∅
abbrev WZQuadraticFormRealOf {V : Type} [AddCommGroup V] [Module ℝ V] (q : V → ℝ) : Prop :=
  ∃ φ : QuadraticForm ℝ V, ⇑φ = q
noncomputable abbrev WZQuadraticAssociatedOf {V : Type} [AddCommGroup V] [Module ℝ V] (q : V → ℝ) : V → V → ℝ :=
  open Classical in if h : ∃ φ : QuadraticForm ℝ V, ⇑φ = q then (letI : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero; fun x y => QuadraticMap.associated h.choose x y) else fun _ _ => 0
abbrev WZPosConvolvableOf  (g : ℝ → ℝ) (x : ℝ) (f : ℝ → ℝ) : Prop :=
  0 ≤ x ∧ IntervalIntegrable (fun t => f t * g (x - t)) MeasureTheory.volume 0 x
noncomputable abbrev VZAbelianImageProjOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Abelian C] {X Y : C} (f : X ⟶ Y) : X ⟶ CategoryTheory.Abelian.image f := CategoryTheory.Abelian.factorThruImage f
noncomputable abbrev VZAbelianCoimageInclOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Abelian C] {X Y : C} (f : X ⟶ Y) : CategoryTheory.Abelian.coimage f ⟶ Y := CategoryTheory.Abelian.factorThruCoimage f
noncomputable abbrev VZSubobjectTruthOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.HasSubobjectClassifier C] (_ : Set C) : CategoryTheory.HasSubobjectClassifier.Ω₀ C ⟶ CategoryTheory.HasSubobjectClassifier.Ω C := CategoryTheory.HasSubobjectClassifier.truth C
abbrev VZClosedUnderFiniteLimitsOf {C : Type} [Leanify.Types.SmallCategory C] (A : Set C) : Prop := CategoryTheory.ObjectProperty.IsClosedUnderFiniteLimits (VZObjProp A)
abbrev VZClosedUnderFiniteColimitsOf {C : Type} [Leanify.Types.SmallCategory C] (A : Set C) : Prop := CategoryTheory.ObjectProperty.IsClosedUnderFiniteColimits (VZObjProp A)
abbrev VZClosedUnderBinaryProductsOf {C : Type} [Leanify.Types.SmallCategory C] (A : Set C) : Prop := CategoryTheory.ObjectProperty.IsClosedUnderBinaryProducts (VZObjProp A)
abbrev VZClosedUnderBinaryCoproductsOf {C : Type} [Leanify.Types.SmallCategory C] (A : Set C) : Prop := CategoryTheory.ObjectProperty.IsClosedUnderBinaryCoproducts (VZObjProp A)
abbrev VZObjContainsUnitOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.MonoidalCategory C] (A : Set C) : Prop := CategoryTheory.ObjectProperty.ContainsUnit (VZObjProp A)
abbrev VZTensorLEOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.MonoidalCategory C] (A B Q : Set C) : Prop := CategoryTheory.ObjectProperty.TensorLE (VZObjProp A) (VZObjProp B) (VZObjProp Q)
abbrev VZObjMonoidalClosedOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.MonoidalCategory C] [CategoryTheory.MonoidalClosed C] (A : Set C) : Prop := CategoryTheory.ObjectProperty.IsMonoidalClosed (VZObjProp A)
abbrev VZLeftOrthogonalOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C] (A : Set C) : Set C := fun X => ((VZObjProp A).leftOrthogonal) X
abbrev VZRightOrthogonalOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C] (A : Set C) : Set C := fun X => ((VZObjProp A).rightOrthogonal) X
abbrev VZInheritedFromSourceOf {C : Type} [Leanify.Types.SmallCategory C] (W : Set (ArrowsOf C)) (A : Set C) : Prop := CategoryTheory.ObjectProperty.InheritedFromSource (VZObjProp A) (UMorphismPropertyOf W)
abbrev VZInheritedFromTargetOf {C : Type} [Leanify.Types.SmallCategory C] (W : Set (ArrowsOf C)) (A : Set C) : Prop := CategoryTheory.ObjectProperty.InheritedFromTarget (VZObjProp A) (UMorphismPropertyOf W)
abbrev VZGeneratingMonosOf {C : Type} [Leanify.Types.SmallCategory C] (G : C) : Set (ArrowsOf C) := USetOfMorphisms (CategoryTheory.IsGrothendieckAbelian.generatingMonomorphisms G)
abbrev VZStableUnderBraidingOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.MonoidalCategory C] [CategoryTheory.BraidedCategory C] (W : Set (ArrowsOf C)) : Prop := CategoryTheory.MorphismProperty.IsStableUnderBraiding (UMorphismPropertyOf W)
abbrev VZStableUnderUnitorOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.MonoidalCategory C] (W : Set (ArrowsOf C)) : Prop := (UMorphismPropertyOf W).IsStableUnderUnitor
abbrev VZStableUnderAssociatorOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.MonoidalCategory C] (W : Set (ArrowsOf C)) : Prop := (UMorphismPropertyOf W).IsStableUnderAssociator
abbrev VZStableUnderInverseOf {C : Type} [Leanify.Types.SmallCategory C] (W : Set (ArrowsOf C)) : Prop := (UMorphismPropertyOf W).StableUnderInverse
abbrev VZHasFunctorialFactorizationOf {C : Type} [Leanify.Types.SmallCategory C] (W V : Set (ArrowsOf C)) : Prop := CategoryTheory.MorphismProperty.HasFunctorialFactorization (UMorphismPropertyOf W) (UMorphismPropertyOf V)
abbrev VZMorphIsColocalOf {C : Type} [Leanify.Types.SmallCategory C] (Z : C) (W : Set (ArrowsOf C)) : Prop := (UMorphismPropertyOf W).isColocal Z
abbrev VZEqualizedByLocalizationOf {C : Type} [Leanify.Types.SmallCategory C] {X Y : C} (f g : X ⟶ Y) (W : Set (ArrowsOf C)) : Prop := CategoryTheory.AreEqualizedByLocalization (UMorphismPropertyOf W) f g
abbrev VZPreservesPullbacksOfInclusionsOf {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] [CategoryTheory.Limits.HasBinaryCoproducts C] (F : UFunctorOf C D) : Prop := CategoryTheory.PreservesPullbacksOfInclusions F
abbrev VZIsFiberedOf {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] (F : UFunctorOf C D) : Prop := F.IsFibered
abbrev VZPreservesEffEpiFamiliesOf {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] (F : UFunctorOf C D) : Prop := CategoryTheory.Functor.PreservesEffectiveEpiFamilies.{0} F
abbrev VZReflectsEffEpiFamiliesOf {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] (F : UFunctorOf C D) : Prop := CategoryTheory.Functor.ReflectsEffectiveEpiFamilies.{0} F
abbrev VZHasPointwiseRightDerivedFunctorOf {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] (W : Set (ArrowsOf C)) (F : UFunctorOf C D) : Prop := F.HasPointwiseRightDerivedFunctor (UMorphismPropertyOf W)
abbrev VZHasPointwiseLeftDerivedFunctorOf {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] (W : Set (ArrowsOf C)) (F : UFunctorOf C D) : Prop := F.HasPointwiseLeftDerivedFunctor (UMorphismPropertyOf W)
abbrev VZHasPointwiseRightDerivedFunctorAtOf {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] (X : C) (W : Set (ArrowsOf C)) (F : UFunctorOf C D) : Prop := F.HasPointwiseRightDerivedFunctorAt (UMorphismPropertyOf W) X
abbrev VZHasPointwiseLeftDerivedFunctorAtOf {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] (X : C) (W : Set (ArrowsOf C)) (F : UFunctorOf C D) : Prop := F.HasPointwiseLeftDerivedFunctorAt (UMorphismPropertyOf W) X
abbrev VZHasCoeqOfSplitPairOf {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] (F : UFunctorOf C D) : Prop := CategoryTheory.Monad.HasCoequalizerOfIsSplitPair F
abbrev VZPresCoeqOfSplitPairOf {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] (F : UFunctorOf C D) : Prop := CategoryTheory.Monad.PreservesColimitOfIsSplitPair F
abbrev VZRefCoeqOfSplitPairOf {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] (F : UFunctorOf C D) : Prop := CategoryTheory.Monad.ReflectsColimitOfIsSplitPair F
abbrev VZPresCoeqOfReflexivePairOf {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] (F : UFunctorOf C D) : Prop := CategoryTheory.Monad.PreservesColimitOfIsReflexivePair F
abbrev VZHasEqOfCosplitPairOf {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] (F : UFunctorOf C D) : Prop := CategoryTheory.Comonad.HasEqualizerOfIsCosplitPair F
abbrev VZPresEqOfCosplitPairOf {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] (F : UFunctorOf C D) : Prop := CategoryTheory.Comonad.PreservesLimitOfIsCosplitPair F
abbrev VZRefEqOfCosplitPairOf {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] (F : UFunctorOf C D) : Prop := CategoryTheory.Comonad.ReflectsLimitOfIsCosplitPair F
abbrev VZPresEqOfCoreflexivePairOf {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] (F : UFunctorOf C D) : Prop := CategoryTheory.Comonad.PreservesLimitOfIsCoreflexivePair F
abbrev VZSolutionSetConditionOf {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] (F : UFunctorOf C D) : Prop := CategoryTheory.SolutionSetCondition.{0} F
abbrev VZPreservesIsConnectedOf {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] (F : UFunctorOf C D) : Prop := CategoryTheory.PreGaloisCategory.PreservesIsConnected F
abbrev VZFunctorKernelOf {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] (F : UFunctorOf C D) : Set C := fun X => (CategoryTheory.Functor.kernel F) X
abbrev VZPresPointwiseLeftKansOf {B D A C : Type} [Leanify.Types.SmallCategory B] [Leanify.Types.SmallCategory D] [Leanify.Types.SmallCategory A] [Leanify.Types.SmallCategory C] (L : UFunctorOf A C) (G : UFunctorOf B D) : Prop := CategoryTheory.Functor.PreservesPointwiseLeftKanExtensions G L
abbrev VZPresLeftKansOf {B D A C : Type} [Leanify.Types.SmallCategory B] [Leanify.Types.SmallCategory D] [Leanify.Types.SmallCategory A] [Leanify.Types.SmallCategory C] (L : UFunctorOf A C) (G : UFunctorOf B D) : Prop := CategoryTheory.Functor.PreservesLeftKanExtensions G L
abbrev VZPresPointwiseRightKansOf {B D A C : Type} [Leanify.Types.SmallCategory B] [Leanify.Types.SmallCategory D] [Leanify.Types.SmallCategory A] [Leanify.Types.SmallCategory C] (L : UFunctorOf A C) (G : UFunctorOf B D) : Prop := CategoryTheory.Functor.PreservesPointwiseRightKanExtensions G L
abbrev VZPresRightKansOf {B D A C : Type} [Leanify.Types.SmallCategory B] [Leanify.Types.SmallCategory D] [Leanify.Types.SmallCategory A] [Leanify.Types.SmallCategory C] (L : UFunctorOf A C) (G : UFunctorOf B D) : Prop := CategoryTheory.Functor.PreservesRightKanExtensions G L
abbrev VZEpiWithInjectiveKernelOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Abelian C] (_ : Set C) : Set (ArrowsOf C) := USetOfMorphisms (CategoryTheory.Abelian.epiWithInjectiveKernel (C := C))
abbrev VZConcInjectiveOf {C : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallConcreteCategory C] (_ : Set C) : Set (ArrowsOf C) := USetOfMorphisms (CategoryTheory.MorphismProperty.injective C)
abbrev VZConcSurjectiveOf {C : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallConcreteCategory C] (_ : Set C) : Set (ArrowsOf C) := USetOfMorphisms (CategoryTheory.MorphismProperty.surjective C)
abbrev VZConcBijectiveOf {C : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallConcreteCategory C] (_ : Set C) : Set (ArrowsOf C) := USetOfMorphisms (CategoryTheory.MorphismProperty.bijective C)
abbrev VZFinPresMorphismsOf {C : Type} [Leanify.Types.SmallCategory C] (_ : Set C) : Set (ArrowsOf C) := USetOfMorphisms (CategoryTheory.MorphismProperty.isFinitelyPresentable.{0} C)
abbrev VZStableUnderInfiniteCompositionOf {C : Type} [Leanify.Types.SmallCategory C] (W : Set (ArrowsOf C)) : Prop := (UMorphismPropertyOf W).IsStableUnderInfiniteComposition
abbrev KNSym2MemOf {α : Type} (e : Sym2 α) (x : α) : Prop := x ∈ e
abbrev KNSym2MkOf {α : Type} (x y : α) : Sym2 α := s(x, y)
abbrev KNSym2IsDiagOf {α : Type} (e : Sym2 α) : Prop := e.IsDiag
abbrev KNSym2DiagOf {α : Type} (x : α) : Sym2 α := Sym2.diag x
abbrev KNSym2DiagSetOf {α : Type} (_ : Set α) : Set (Sym2 α) := Sym2.diagSet
abbrev KNSym2MapOf {α β : Type} (e : Sym2 α) (f : α → β) : Sym2 β := Sym2.map f e
abbrev KNSym2FromRelOf {α : Type} (r : α → α → Prop) : Set (Sym2 α) := @dite _ (Std.Symm r) (Classical.propDecidable _) (fun h => Sym2.fromRel h) (fun _ => ∅)
abbrev KNSym2ToRelOf {α : Type} (x y : α) (s : Set (Sym2 α)) : Prop := Sym2.ToRel s x y
abbrev KNSym2ToFinsetOf {α : Type} (e : Sym2 α) : Set α := {x | x ∈ e}
abbrev KNSym2SupOf {α : Type} [Lattice α] (e : Sym2 α) : α := Sym2.sup e
abbrev KNSym2InfOf {α : Type} [Lattice α] (e : Sym2 α) : α := Sym2.inf e
abbrev KNSym2MulOf {α : Type} [CommMonoid α] (e : Sym2 α) : α := Sym2.mul e
abbrev KNSym2AddOf {α : Type} [AddCommMonoid α] (e : Sym2 α) : α := Sym2.add e
abbrev KNSym2ToMultisetOf {α : Type} (e : Sym2 α) : Multiset α := e.toMultiset
abbrev KNSetSym2Of {α : Type} (s : Set α) : Set (Sym2 α) := s.sym2
abbrev KNListSym2Of {α : Type} (l : List α) : List (Sym2 α) := l.sym2
abbrev KNMultisetSym2Of {α : Type} (m : Multiset α) : Multiset (Sym2 α) := m.sym2
abbrev KNPolarSym2Of {α β : Type} [AddCommGroup α] [AddCommGroup β] (f : α → β) (e : Sym2 α) : β := QuadraticMap.polarSym2 f e
abbrev KNEdgeSetOf {α : Type} (G : SimpleGraph α) : Set (Sym2 α) := G.edgeSet
abbrev KNDeleteEdgesOf {α : Type} (G : SimpleGraph α) (s : Set (Sym2 α)) : SimpleGraph α := G.deleteEdges s
abbrev KNIncidenceSetOf {α : Type} (v : α) (G : SimpleGraph α) : Set (Sym2 α) := G.incidenceSet v
abbrev KNFromEdgeSetOf {α : Type} (s : Set (Sym2 α)) : SimpleGraph α := SimpleGraph.fromEdgeSet s
abbrev KNIsBridgeOf {α : Type} (e : Sym2 α) (G : SimpleGraph α) : Prop := G.IsBridge e
abbrev KNWithTopSomeOf {α : Type} (x : α) : WithTop α := (WithTop.some x)
abbrev KNWithTopTopOf {α : Type} (_ : Set α) : WithTop α := ⊤
abbrev KNWithTopLeOf {α : Type} [Preorder α] (a b : WithTop α) : Prop := a ≤ b
abbrev KNWithTopLtOf {α : Type} [Preorder α] (a b : WithTop α) : Prop := a < b
abbrev KNWithTopDefaultOf {α : Type} (e : WithTop α) (d : α) : α := WithTop.untopD d e
abbrev KNWithTopMapOf {α β : Type} (e : WithTop α) (f : α → β) : WithTop β := WithTop.map f e
noncomputable abbrev KNFinsetMinOf {α : Type} [LinearOrder α] (s : Set α) : WithTop α := @dite _ s.Finite (Classical.propDecidable _) (fun h => h.toFinset.min) (fun _ => ⊤)
abbrev KNListMinimumOf {α : Type} [LinearOrder α] (l : List α) : WithTop α := l.minimum
abbrev KNWithBotSomeOf {α : Type} (x : α) : WithBot α := (WithBot.some x)
abbrev KNWithBotBotOf {α : Type} (_ : Set α) : WithBot α := ⊥
abbrev KNWithBotLeOf {α : Type} [Preorder α] (a b : WithBot α) : Prop := a ≤ b
abbrev KNWithBotLtOf {α : Type} [Preorder α] (a b : WithBot α) : Prop := a < b
abbrev KNWithBotDefaultOf {α : Type} (e : WithBot α) (d : α) : α := WithBot.unbotD d e
abbrev KNWithBotMapOf {α β : Type} (e : WithBot α) (f : α → β) : WithBot β := WithBot.map f e
noncomputable abbrev KNFinsetMaxOf {α : Type} [LinearOrder α] (s : Set α) : WithBot α := @dite _ s.Finite (Classical.propDecidable _) (fun h => h.toFinset.max) (fun _ => ⊥)
abbrev KNListMaximumOf {α : Type} [LinearOrder α] (l : List α) : WithBot α := l.maximum
noncomputable abbrev KNSumInlOf {α β : Type} (x : α) (_ : Set (α ⊕ β)) : α ⊕ β := Sum.inl x
noncomputable abbrev KNSumInrOf {α β : Type} (y : β) (_ : Set (α ⊕ β)) : α ⊕ β := Sum.inr y
noncomputable abbrev KNSumSetOf {α β : Type} (A : Set α) (B : Set β) : Set (α ⊕ β) := Sum.inl '' A ∪ Sum.inr '' B
noncomputable abbrev KNSumLeftOf {α β : Type} (U : Set (α ⊕ β)) : Set α := Sum.inl ⁻¹' U
noncomputable abbrev KNSumRightOf {α β : Type} (U : Set (α ⊕ β)) : Set β := Sum.inr ⁻¹' U
noncomputable abbrev KNMultisetSumOf {α β : Type} (s : Multiset α) (t : Multiset β) : Multiset (α ⊕ β) := s.disjSum t
noncomputable abbrev KNGraphSumOf {α β : Type} (G : SimpleGraph α) (H : SimpleGraph β) : SimpleGraph (α ⊕ β) := G ⊕g H
noncomputable abbrev KNFinsuppValueOf {α β : Type} [Zero β] (f : α →₀ β) (x : α) : β := f x
noncomputable abbrev KNFinsuppSupportOf {α β : Type} [Zero β] (f : α →₀ β) : Set α := ↑f.support
noncomputable abbrev KNFinsuppSingleOf {α β : Type} [Zero β] (x : α) (m : β) : α →₀ β := Finsupp.single x m
noncomputable abbrev KNFinsuppUpdateOf {α β : Type} [Zero β] (f : α →₀ β) (x : α) (m : β) : α →₀ β := by classical exact f.update x m
noncomputable abbrev KNFinsuppEraseOf {α β : Type} [Zero β] (f : α →₀ β) (x : α) : α →₀ β := by classical exact Finsupp.erase x f
noncomputable abbrev KNFinsuppFilterOf {α β : Type} [Zero β] (f : α →₀ β) (A : Set α) : α →₀ β := by classical exact Finsupp.filter (· ∈ A) f
noncomputable abbrev KNFinsuppNeLocusOf {α β : Type} [Zero β] (f g : α →₀ β) : Set α := by classical exact ↑(f.neLocus g)
noncomputable abbrev KNFinsuppRangeOf {α β : Type} [Zero β] (f : α →₀ β) : Set β := by classical exact ↑f.frange
noncomputable abbrev KNFiniteSupportOf {α β : Type} [Zero β] (f : α → β) : Prop := (Function.support f).Finite
noncomputable abbrev KNFinsuppOfOf {α β : Type} [Zero β] (f : α → β) : α →₀ β := @dite _ (Function.support f).Finite (Classical.propDecidable _) (fun h => Finsupp.ofSupportFinite f h) (fun _ => 0)
/-- A multi-index on a type `σ`: a finitely supported map of `σ` into the natural numbers (Mathlib `σ →₀ ℕ`). -/
abbrev KNMultiIndex (σ : Type) : Type := σ →₀ ℕ
noncomputable abbrev KNMultiIndexValueOf {α : Type} (m : KNMultiIndex α) (x : α) : ℝ := (m x : ℝ)
noncomputable abbrev KNMultiIndexDegreeOf {α : Type} (m : KNMultiIndex α) : ℝ := (m.degree : ℝ)
noncomputable abbrev KNMultiIndexUnitOf {α : Type} (x : α) : KNMultiIndex α := Finsupp.single x 1
noncomputable abbrev KNMultiIndexMultinomialOf {α : Type} (m : KNMultiIndex α) : ℝ := (m.multinomial : ℝ)
noncomputable abbrev KNMvCoeffOf {α β : Type} [CommRing α] (p : MvPolynomial β α) (m : KNMultiIndex β) : α := p.coeff m
noncomputable abbrev KNMvVarsOf {α β : Type} [CommRing α] (p : MvPolynomial β α) : Set β := by classical exact ↑p.vars
noncomputable abbrev KNMvCoeffsOf {α β : Type} [CommRing α] (p : MvPolynomial β α) : Set α := ↑p.coeffs
noncomputable abbrev KNMvXOf {α β : Type} [CommRing α] (i : β) (_ : Set α) : MvPolynomial β α := MvPolynomial.X i
noncomputable abbrev KNMvCOf {α β : Type} [CommRing α] (a : α) (_ : Set β) : MvPolynomial β α := MvPolynomial.C a
noncomputable abbrev KNMvMonomialOf {α β : Type} [CommRing α] (m : KNMultiIndex β) (a : α) : MvPolynomial β α := MvPolynomial.monomial m a
noncomputable abbrev KNMvEvalOf {α β : Type} [CommRing α] (p : MvPolynomial β α) (x : β → α) : α := MvPolynomial.eval x p
noncomputable abbrev KNMvTotalDegreeOf {α β : Type} [CommRing α] (p : MvPolynomial β α) : ℝ := (p.totalDegree : ℝ)
noncomputable abbrev KNMvDegreeOfOf {α β : Type} [CommRing α] (p : MvPolynomial β α) (i : β) : ℝ := by classical exact (p.degreeOf i : ℝ)
noncomputable abbrev KNMvDegreesOf {α β : Type} [CommRing α] (p : MvPolynomial β α) : Multiset β := by classical exact p.degrees
noncomputable abbrev KNMvSupportOf {α β : Type} [CommRing α] (p : MvPolynomial β α) : Set (KNMultiIndex β) := ↑p.support
noncomputable abbrev KNMvIsHomogeneousOf {α β : Type} [CommRing α] (n : ℝ) (p : MvPolynomial β α) : Prop := ∃ k : ℕ, (k : ℝ) = n ∧ p.IsHomogeneous k
noncomputable abbrev KNMvIsSymmetricOf {α β : Type} [CommRing α] (p : MvPolynomial β α) : Prop := p.IsSymmetric
noncomputable abbrev KNMvPderivOf {α β : Type} [CommRing α] (i : β) (p : MvPolynomial β α) : MvPolynomial β α := MvPolynomial.pderiv i p
noncomputable abbrev KNMvDivMonomialOf {α β : Type} [CommRing α] (p : MvPolynomial β α) (m : KNMultiIndex β) : MvPolynomial β α := p.divMonomial m
noncomputable abbrev KNMvModMonomialOf {α β : Type} [CommRing α] (p : MvPolynomial β α) (m : KNMultiIndex β) : MvPolynomial β α := p.modMonomial m
/-- A module `T` over `R` with linear maps to and from Mathlib's tensor product `M ⊗[R] N`. The reading binds
`$M\otimes_R N$` as a type of the article with this class and the statement `MNIsTensorOf` that the two maps are inverse
to each other (`Doc.newTensor`), and the translator states it as `M ⊗[R] N` itself (`MNtensor_built`), where both maps are
the identity. -/
class MNTensorOf (R : Type) [CommRing R] (M : Type) [AddCommGroup M] [Module R M] (N : Type) [AddCommGroup N]
    [Module R N] (T : Type) [AddCommGroup T] [Module R T] where
  toTP : T →ₗ[R] TensorProduct R M N
  ofTP : TensorProduct R M N →ₗ[R] T
/-- Mathlib's tensor product, with the identity both ways. -/
@[reducible] instance MNTensorOf.instTP (R : Type) [CommRing R] (M : Type) [AddCommGroup M] [Module R M] (N : Type)
    [AddCommGroup N] [Module R N] : MNTensorOf R M N (TensorProduct R M N) := ⟨LinearMap.id, LinearMap.id⟩
@[simp] theorem MNTensorOf.toTP_tp {R M N : Type} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
    [Module R N] (t : TensorProduct R M N) : MNTensorOf.toTP (R := R) (M := M) (N := N) t = t := rfl
@[simp] theorem MNTensorOf.ofTP_tp {R M N : Type} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
    [Module R N] (t : TensorProduct R M N) : MNTensorOf.ofTP (R := R) (M := M) (N := N) (T := TensorProduct R M N) t = t := rfl
/-- The type `T` is the tensor product of `M` and `N` over `R`: its maps to and from `M ⊗[R] N` are inverse to each other. -/
abbrev MNIsTensorOf {T R M N : Type} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup T] [Module R T] [MNTensorOf R M N T] : Prop :=
  (MNTensorOf.toTP (R := R) (M := M) (N := N) (T := T)).comp MNTensorOf.ofTP = LinearMap.id ∧
    (MNTensorOf.ofTP (R := R) (M := M) (N := N) (T := T)).comp MNTensorOf.toTP = LinearMap.id
theorem MNtensor_built {R M N : Type} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] :
    MNIsTensorOf (T := TensorProduct R M N) (R := R) (M := M) (N := N) := ⟨rfl, rfl⟩
/-- The pure tensor `m ⊗ n` (Mathlib `TensorProduct.tmul R m n`, `m ⊗ₜ[R] n`). -/
abbrev MNtmulOf {T R M N : Type} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup T] [Module R T] [MNTensorOf R M N T] (m : M) (n : N) : T := MNTensorOf.ofTP (TensorProduct.tmul R m n)
open Classical in
/-- The tensor product `f ⊗ g` of two linear maps `f : M → M'`, `g : N → N'`: the linear map `M ⊗ N → M' ⊗ N'` with
`m ⊗ n ↦ f m ⊗ g n` (Mathlib `TensorProduct.map f g`); the zero map where `f` or `g` is not linear. -/
noncomputable abbrev MNmapOf {X Y R M N M' N' : Type} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup M'] [Module R M'] [AddCommGroup N'] [Module R N'] [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y] [MNTensorOf R M N X] [MNTensorOf R M' N' Y] (f : M → M') (g : N → N') : X → Y :=
  if h : IsLinearMap R f ∧ IsLinearMap R g then fun x =>
    MNTensorOf.ofTP (TensorProduct.map (IsLinearMap.mk' f h.1) (IsLinearMap.mk' g h.2) (MNTensorOf.toTP (R := R) (M := M) (N := N) x))
  else fun _ => 0
open Classical in
/-- `f ⊗ id_N : M ⊗ N → M' ⊗ N` of a linear map `f : M → M'` (Mathlib `LinearMap.rTensor N f`); the zero map where `f`
is not linear. -/
noncomputable abbrev MNrTensorOf {X Y R M N M' : Type} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup M'] [Module R M'] [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y] [MNTensorOf R M N X] [MNTensorOf R M' N Y] (f : M → M') : X → Y :=
  if h : IsLinearMap R f then fun x =>
    MNTensorOf.ofTP (LinearMap.rTensor N (IsLinearMap.mk' f h) (MNTensorOf.toTP (R := R) (M := M) (N := N) x))
  else fun _ => 0
open Classical in
/-- `id_M ⊗ g : M ⊗ N → M ⊗ N'` of a linear map `g : N → N'` (Mathlib `LinearMap.lTensor M g`); the zero map where `g`
is not linear. -/
noncomputable abbrev MNlTensorOf {X Y R M N M' : Type} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup M'] [Module R M'] [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y] [MNTensorOf R M N X] [MNTensorOf R M M' Y] (g : N → M') : X → Y :=
  if h : IsLinearMap R g then fun x =>
    MNTensorOf.ofTP (LinearMap.lTensor M (IsLinearMap.mk' g h) (MNTensorOf.toTP (R := R) (M := M) (N := N) x))
  else fun _ => 0
/-- The linear isomorphism `M ⊗ N ≃ N ⊗ M` with `m ⊗ n ↦ n ⊗ m` (Mathlib `TensorProduct.comm R M N`). -/
abbrev MNcommOf {X Y R M N : Type} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y] [MNTensorOf R M N X] [MNTensorOf R N M Y] (x : X) : Y :=
  MNTensorOf.ofTP (TensorProduct.comm R M N (MNTensorOf.toTP (R := R) (M := M) (N := N) x))
/-- The linear isomorphism `R ⊗ N ≃ N` with `r ⊗ n ↦ r • n` (Mathlib `TensorProduct.lid R N`). -/
abbrev MNlidOf {T R N : Type} [CommRing R] [AddCommGroup N] [Module R N] [AddCommGroup T] [Module R T] [MNTensorOf R R N T]
    (t : T) : N := TensorProduct.lid R N (MNTensorOf.toTP (R := R) (M := R) (N := N) t)
/-- The linear isomorphism `M ⊗ R ≃ M` with `m ⊗ r ↦ r • m` (Mathlib `TensorProduct.rid R M`). -/
abbrev MNridOf {T M R : Type} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup T] [Module R T] [MNTensorOf R M R T]
    (t : T) : M := TensorProduct.rid R M (MNTensorOf.toTP (R := R) (M := M) (N := R) t)
/-- The comultiplication `Δ : A → A ⊗ A` of a coalgebra (Mathlib `CoalgebraStruct.comul`). -/
abbrev MNcomulOf {T R A : Type} [CommRing R] [AddCommGroup A] [Module R A] [AddCommGroup T] [Module R T] [Coalgebra R A]
    [MNTensorOf R A A T] (a : A) : T := MNTensorOf.ofTP (CoalgebraStruct.comul (R := R) a)
/-- The multiplication `A ⊗ A → A`, `a ⊗ b ↦ a b`, of an algebra over a commutative ring (Mathlib `LinearMap.mul' R A`). -/
abbrev MNmulMapOf {T R A : Type} [CommRing R] [Ring A] [Algebra R A] [AddCommGroup T] [Module R T] [MNTensorOf R A A T]
    (t : T) : A := LinearMap.mul' R A (MNTensorOf.toTP (R := R) (M := A) (N := A) t)
/-- The algebra map `A → A ⊗ B`, `a ↦ a ⊗ 1` (Mathlib `Algebra.TensorProduct.includeLeft`). -/
abbrev MNincludeLeftOf {T R A B : Type} [CommRing R] [Ring A] [Algebra R A] [Ring B] [Algebra R B] [AddCommGroup T] [Module R T] [MNTensorOf R A B T] (a : A) : T :=
  MNTensorOf.ofTP ((Algebra.TensorProduct.includeLeft : A →ₐ[R] TensorProduct R A B) a)
/-- The algebra map `B → A ⊗ B`, `b ↦ 1 ⊗ b` (Mathlib `Algebra.TensorProduct.includeRight`). -/
abbrev MNincludeRightOf {T R A B : Type} [CommRing R] [Ring A] [Algebra R A] [Ring B] [Algebra R B] [AddCommGroup T] [Module R T] [MNTensorOf R A B T] (b : B) : T :=
  MNTensorOf.ofTP ((Algebra.TensorProduct.includeRight : B →ₐ[R] TensorProduct R A B) b)
/-- A map `f : X → M` is finitely supported: it is the function of a finitely supported map `g : X →₀ M` (which is
unique, `DFunLike.coe_injective`). -/
abbrev MNIsFinsuppOf {X M : Type} [AddCommMonoid M] (f : X → M) : Prop := ∃ g : X →₀ M, ⇑g = f
theorem MNIsFinsuppOf_iff {X M : Type} [AddCommMonoid M] (f : X → M) : MNIsFinsuppOf f ↔ Function.HasFiniteSupport f :=
  ⟨fun ⟨g, h⟩ => h ▸ g.hasFiniteSupport,
    fun h => ⟨Finsupp.ofSupportFinite f (by rwa [Function.HasFiniteSupport] at h), rfl⟩⟩
open Classical in
/-- The finitely supported map `X →₀ M` of a finitely supported map `f : X → M`; `0` where `f` is not finitely
supported (every notion that uses it asks that `f` be). -/
noncomputable abbrev MNfsOf {X M : Type} [AddCommMonoid M] (f : X → M) : X →₀ M :=
  if h : ∃ g : X →₀ M, ⇑g = f then Classical.choose h else 0
theorem MNfsOf_coe {X M : Type} [AddCommMonoid M] {f : X → M} (h : MNIsFinsuppOf f) : ⇑(MNfsOf f) = f := by
  unfold MNfsOf; split_ifs with h'
  exacts [Classical.choose_spec h', absurd h h']
@[simp] theorem MNfsOf_fs {X M : Type} [AddCommMonoid M] (g : X →₀ M) : MNfsOf ⇑g = g := DFunLike.coe_injective (MNfsOf_coe ⟨g, rfl⟩)
/-- The map `X → M` that is `b` at `a` and `0` elsewhere (Mathlib `Finsupp.single a b`). -/
noncomputable abbrev MNsingleOf {X M : Type} [AddCommMonoid M] (a : X) (b : M) : X → M := ⇑(Finsupp.single a b)
/-- The finite support of a finitely supported map: the points where it is not `0` (Mathlib `Finsupp.support`). -/
noncomputable abbrev MNfsSupportOf {X M : Type} [AddCommMonoid M] (f : X → M) : Set X := ↑(MNfsOf f).support
/-- The finitely supported map `f` with the value `b` at `a` (Mathlib `Finsupp.update f a b`). -/
noncomputable abbrev MNfsUpdateOf {X M : Type} [AddCommMonoid M] (f : X → M) (a : X) (b : M) : X → M := ⇑((MNfsOf f).update a b)
/-- The finitely supported map `f` with the value `0` at `a` (Mathlib `Finsupp.erase a f`). -/
noncomputable abbrev MNfsEraseOf {X M : Type} [AddCommMonoid M] (f : X → M) (a : X) : X → M := ⇑(Finsupp.erase a (MNfsOf f))
open Classical in
/-- The finitely supported map `f` on a set `S` and `0` outside (Mathlib `Finsupp.filter (· ∈ S) f`). -/
noncomputable abbrev MNfsFilterOf {X M : Type} [AddCommMonoid M] (f : X → M) (S : Set X) : X → M := ⇑(Finsupp.filter (· ∈ S) (MNfsOf f))
open Classical in
/-- The finite set of the points where two finitely supported maps differ (Mathlib `Finsupp.neLocus f g`). -/
noncomputable abbrev MNfsNeLocusOf {X M : Type} [AddCommMonoid M] (f g : X → M) : Set X := ↑(Finsupp.neLocus (MNfsOf f) (MNfsOf g))
/-- The sum of the values of a finitely supported map, over its support (Mathlib `Finsupp.sum f (fun _ m => m)`,
also `Finsupp.degree f`). -/
noncomputable abbrev MNfsSumOf {X M : Type} [AddCommMonoid M] (f : X → M) : M := (MNfsOf f).sum (fun _ m => m)
theorem MNfsSumOf_degree {X M : Type} [AddCommMonoid M] (f : X → M) : MNfsSumOf f = Finsupp.degree (MNfsOf f) := rfl
/-- The product of the values of a finitely supported map into a commutative ring at the points of its support
(Mathlib `Finsupp.prod f (fun _ m => m)`). -/
noncomputable abbrev MNfsProdOf {X M : Type} [CommRing M] (f : X → M) : M := (MNfsOf f).prod (fun _ m => m)
open Classical in
/-- The finitely supported map `y ↦ ∑_{v x = y} f x` of a finitely supported map `f : X → M` and a map `v : X → Y`
(Mathlib `Finsupp.mapDomain v f`). -/
noncomputable abbrev MNfsMapDomainOf {X M Y : Type} [AddCommMonoid M] (f : X → M) (v : X → Y) : Y → M :=
  ⇑(Finsupp.mapDomain v (MNfsOf f))
/-- The linear combination `∑ c x • v x` of a family `v : X → M` of vectors with finitely supported coefficients
`c : X → R` (Mathlib `Finsupp.linearCombination R v c`). -/
noncomputable abbrev MNlinCombOf {X M R : Type} [AddCommGroup M] [Ring R] [Module R M] (v : X → M) (c : X → R) : M :=
  Finsupp.linearCombination R v (MNfsOf c)
theorem MNfamSection_inj {ι E : Type} [TypeFamilyOf ι E] {x y : (i : ι) → famOf ι E i}
    (h : famSectionOf x = famSectionOf y) : x = y := by
  funext i; have := congrFun h i
  exact eq_of_heq (Sigma.mk.inj_iff.mp ((famEquivOf ι E).symm.injective this)).2
/-- A section `s : ι → E` of a family of additive commutative monoids is finitely supported: it is the section of an
element of `Π₀ i, M i` (Mathlib `DFinsupp`), `0` at all but finitely many indices. -/
abbrev MNIsDfOf {E ι : Type} [TypeFamilyOf ι E] [AddCommMonoidFamilyOf ι E] (s : ι → E) : Prop := ∃ g : Π₀ i, famOf ι E i, famSectionOf ⇑g = s
open Classical in
/-- The element of `Π₀ i, M i` of a finitely supported section; `0` where the section is not finitely supported (every
notion that uses it asks that it be). -/
noncomputable abbrev MNdfOf {E ι : Type} [TypeFamilyOf ι E] [AddCommMonoidFamilyOf ι E] (s : ι → E) : Π₀ i, famOf ι E i :=
  if h : ∃ g : Π₀ i, famOf ι E i, famSectionOf ⇑g = s then Classical.choose h else 0
theorem MNdfOf_sec {E ι : Type} [TypeFamilyOf ι E] [AddCommMonoidFamilyOf ι E] {s : ι → E} (h : MNIsDfOf s) : famSectionOf ⇑(MNdfOf s) = s := by
  unfold MNdfOf; split_ifs with h'
  exacts [Classical.choose_spec h', absurd h h']
@[simp] theorem MNdfOf_df {E ι : Type} [TypeFamilyOf ι E] [AddCommMonoidFamilyOf ι E] (g : Π₀ i, famOf ι E i) : MNdfOf (famSectionOf ⇑g) = g :=
  DFunLike.coe_injective (MNfamSection_inj (MNdfOf_sec ⟨g, rfl⟩))
open Classical in
/-- The finitely supported section that is `a` at the index of `a` and `0` elsewhere (Mathlib `DFinsupp.single i a`). -/
noncomputable abbrev MNdfSingleOf {E ι : Type} [TypeFamilyOf ι E] [AddCommMonoidFamilyOf ι E] (a : E) : ι → E :=
  famSectionOf ⇑(DFinsupp.single (famEquivOf ι E a).1 (famEquivOf ι E a).2)
open Classical in
/-- The image of an element `a` of the member `M_i` in the direct sum `⨁ i, M i`, as a section (Mathlib
`DirectSum.of M i a`). -/
noncomputable abbrev MNdsOfOf {E ι : Type} [TypeFamilyOf ι E] [AddCommMonoidFamilyOf ι E] (a : E) : ι → E :=
  famSectionOf ⇑((DirectSum.of (famOf ι E) (famEquivOf ι E a).1 (famEquivOf ι E a).2 : DirectSum ι (famOf ι E)) :
    Π₀ i, famOf ι E i)
open Classical in
/-- The finite set of the indices where a finitely supported section is not `0` (Mathlib `DFinsupp.support`). -/
noncomputable abbrev MNdfSupportOf {E ι : Type} [TypeFamilyOf ι E] [AddCommMonoidFamilyOf ι E] (s : ι → E) : Set ι := ↑(MNdfOf s).support
open Classical in
/-- The finitely supported section `s` with `0` at the index `i` (Mathlib `DFinsupp.erase i s`). -/
noncomputable abbrev MNdfEraseOf {E ι : Type} [TypeFamilyOf ι E] [AddCommMonoidFamilyOf ι E] (s : ι → E) (i : ι) : ι → E := famSectionOf ⇑(DFinsupp.erase i (MNdfOf s))
open Classical in
/-- The finitely supported section `s` with the value `a` at the index of `a` (Mathlib `DFinsupp.update s i a`). -/
noncomputable abbrev MNdfUpdateOf {E ι : Type} [TypeFamilyOf ι E] [AddCommMonoidFamilyOf ι E] (s : ι → E) (a : E) : ι → E :=
  famSectionOf ⇑((MNdfOf s).update (famEquivOf ι E a).1 (famEquivOf ι E a).2)
open Classical in
/-- The finitely supported section `s` on a set `S` of indices and `0` outside (Mathlib `DFinsupp.filter (· ∈ S) s`). -/
noncomputable abbrev MNdfFilterOf {E ι : Type} [TypeFamilyOf ι E] [AddCommMonoidFamilyOf ι E] (s : ι → E) (S : Set ι) : ι → E := famSectionOf ⇑(DFinsupp.filter (· ∈ S) (MNdfOf s))
open Classical in
/-- The finite set of the indices where two finitely supported sections differ (Mathlib `DFinsupp.neLocus s t`). -/
noncomputable abbrev MNdfNeLocusOf {E ι : Type} [TypeFamilyOf ι E] [AddCommMonoidFamilyOf ι E] (s t : ι → E) : Set ι := ↑(DFinsupp.neLocus (MNdfOf s) (MNdfOf t))
/-- The elements of a set `T` of elements of a family that lie over the indices of a set `S` (Mathlib `Set.sigma S t`,
of the family `t i` of the elements of `T` over `i`). -/
abbrev MNsigmaSetOf {E ι : Type} [TypeFamilyOf ι E] (T : Set E) (S : Set ι) : Set E :=
  {x | famEquivOf ι E x ∈ Set.sigma S (fun i => {a | (famEquivOf ι E).symm ⟨i, a⟩ ∈ T})}
open Classical in
/-- The sum `∑ g (s i)` over the indices `i` where a finitely supported section `s` is not `0`, of a map `g` from the
family into an additive commutative monoid (Mathlib `DFinsupp.sum s (fun i a => g a)`). -/
noncomputable abbrev MNdfSumOf {ι E N : Type} [TypeFamilyOf ι E] [AddCommMonoidFamilyOf ι E] [AddCommMonoid N]
    (g : E → N) (s : ι → E) : N := (MNdfOf s).sum (fun i a => g ((famEquivOf ι E).symm ⟨i, a⟩))
open Classical in
/-- The product `∏ g (s i)` over the indices `i` where a finitely supported section `s` is not `0`, of a map `g` from the
family into a commutative monoid (Mathlib `DFinsupp.prod s (fun i a => g a)`). -/
noncomputable abbrev MNdfProdOf {ι E N : Type} [TypeFamilyOf ι E] [AddCommMonoidFamilyOf ι E] [CommMonoid N]
    (g : E → N) (s : ι → E) : N := (MNdfOf s).prod (fun i a => g ((famEquivOf ι E).symm ⟨i, a⟩))
/-- A map `f : X → M` is finitely supported and `0` outside a set `S` (Mathlib `Finsupp.supported M R S`, whose
elements do not depend on the ring `R`). -/
abbrev MNfsSupportedInOf {X M : Type} [AddCommMonoid M] (S : Set X) (f : X → M) : Prop :=
  ∃ g : X →₀ M, ⇑g = f ∧ g ∈ Finsupp.supported M ℕ S
open Classical in
/-- The component at `i` of an element `m` in a decomposition of an additive abelian group into the direct sum of a
family of additive submonoids, given by their sets `A i` (Mathlib `DirectSum.decompose 𝒜 m i`); `0` where the family is
not a decomposition (the notion asks that it be). -/
noncomputable abbrev MNdecompCompOf {ι M : Type} [AddCommGroup M] (m : M) (i : ι) (A : ι → Set M) : M :=
  if h : DecompositionFam A then
    ((@DirectSum.decompose ι M (AddSubmonoid M) _ _ _ _ (Classical.choose h) (Classical.choose_spec h).2.some m) i : M)
  else 0
theorem MNdecomp_congr {ι M : Type} [AddCommGroup M] (q₁ q₂ : DecidableEq ι) {𝒜₁ 𝒜₂ : ι → AddSubmonoid M}
    (e : 𝒜₁ = 𝒜₂) (d₁ : @DirectSum.Decomposition ι M (AddSubmonoid M) q₁ _ _ _ 𝒜₁)
    (d₂ : @DirectSum.Decomposition ι M (AddSubmonoid M) q₂ _ _ _ 𝒜₂) (m : M) (i : ι) :
    ((@DirectSum.decompose ι M (AddSubmonoid M) q₁ _ _ _ 𝒜₁ d₁ m) i : M) =
      ((@DirectSum.decompose ι M (AddSubmonoid M) q₂ _ _ _ 𝒜₂ d₂ m) i : M) := by
  subst e; cases Subsingleton.elim q₁ q₂; cases Subsingleton.elim d₁ d₂; rfl
/-- The component is Mathlib's `DirectSum.decompose`, for any decomposition with these sets. -/
theorem MNdecompCompOf_eq {ι M : Type} [AddCommGroup M] [DecidableEq ι] (𝒜 : ι → AddSubmonoid M)
    [DirectSum.Decomposition 𝒜] (m : M) (i : ι) :
    MNdecompCompOf m i (fun j => (𝒜 j : Set M)) = (DirectSum.decompose 𝒜 m i : M) := by
  have h : DecompositionFam (fun j => (𝒜 j : Set M)) := by
    classical exact ⟨𝒜, fun _ => rfl, ⟨by convert (inferInstance : DirectSum.Decomposition 𝒜)⟩⟩
  unfold MNdecompCompOf; split_ifs
  exact MNdecomp_congr _ _ (funext fun j => SetLike.coe_injective ((Classical.choose_spec h).1 j)) _ _ m i
/-- The tensor product `T` of two algebras is their tensor product as an algebra: its map to `A ⊗[R] B` is
multiplicative and sends `1` to `1` (Mathlib `Algebra.TensorProduct.instRing`, `(a ⊗ b) (c ⊗ d) = (a c) ⊗ (b d)`). -/
abbrev MNIsAlgTensorOf {T R A B : Type} [CommRing R] [Ring A] [Algebra R A] [Ring B] [Algebra R B] [Ring T]
    [Algebra R T] [MNTensorOf R A B T] : Prop :=
  (∀ x y : T, MNTensorOf.toTP (R := R) (M := A) (N := B) (x * y) =
      MNTensorOf.toTP (R := R) (M := A) (N := B) x * MNTensorOf.toTP (R := R) (M := A) (N := B) y) ∧
    MNTensorOf.toTP (R := R) (M := A) (N := B) (1 : T) = 1
theorem MNalgTensor_built {R A B : Type} [CommRing R] [Ring A] [Algebra R A] [Ring B] [Algebra R B] :
    MNIsAlgTensorOf (T := TensorProduct R A B) (R := R) (A := A) (B := B) := ⟨fun _ _ => rfl, rfl⟩
/-- The tensor product `T` of an algebra `A` over `R` and a module `M` over `R` is the base change of `M` to `A`, a
module over `A`: its map to `A ⊗[R] M` is `A`-linear (Mathlib `TensorProduct.leftModule`, `a (b ⊗ m) = (a b) ⊗ m`). -/
abbrev MNIsBaseChangeOf {T R A M : Type} [CommRing R] [Ring A] [Algebra R A] [AddCommGroup M] [Module R M]
    [AddCommGroup T] [Module R T] [Module A T] [MNTensorOf R A M T] : Prop :=
  ∀ (a : A) (t : T), MNTensorOf.toTP (R := R) (M := A) (N := M) (a • t) = a • MNTensorOf.toTP (R := R) (M := A) (N := M) t
theorem MNbaseChange_built {R A M : Type} [CommRing R] [Ring A] [Algebra R A] [AddCommGroup M] [Module R M] :
    MNIsBaseChangeOf (T := TensorProduct R A M) (R := R) (A := A) (M := M) := fun _ _ => rfl
/-- The base change `A ⊗ p` of a submodule `p` of `M`: the submodule over `A` of `A ⊗[R] M` spanned by the `1 ⊗ m`
with `m ∈ p` (Mathlib `Submodule.baseChange A p`). -/
noncomputable abbrev MNsubBaseChangeOf {T R A M : Type} [CommRing R] [Ring A] [Algebra R A] [AddCommGroup M] [Module R M]
    [AddCommGroup T] [Module R T] [MNTensorOf R A M T] (p : Set M) : Set T :=
  MNTensorOf.ofTP (R := R) (M := A) (N := M) '' (Submodule.baseChange A (Submodule.span R p) : Set (TensorProduct R A M))
noncomputable abbrev OZCoequalizerDescOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasCoequalizers C] {X Y W : C} (k : Y ⟶ W) (f g : X ⟶ Y) (w : (CategoryTheory.CategoryStruct.comp f k) = (CategoryTheory.CategoryStruct.comp g k)) : CategoryTheory.Limits.coequalizer f g ⟶ W := CategoryTheory.Limits.coequalizer.desc k w
noncomputable abbrev OZEqualizerLiftOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasEqualizers C] {W X Y : C} (k : W ⟶ X) (f g : X ⟶ Y) (w : (CategoryTheory.CategoryStruct.comp k f) = (CategoryTheory.CategoryStruct.comp k g)) : W ⟶ CategoryTheory.Limits.equalizer f g := CategoryTheory.Limits.equalizer.lift k w
noncomputable abbrev OZKernelMapOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C] [CategoryTheory.Limits.HasKernels C] {X Y X' Y' : C} (f : X ⟶ Y) (f' : X' ⟶ Y') (p : X ⟶ X') (q : Y ⟶ Y') (w : (CategoryTheory.CategoryStruct.comp f q) = (CategoryTheory.CategoryStruct.comp p f')) : CategoryTheory.Limits.kernel f ⟶ CategoryTheory.Limits.kernel f' := CategoryTheory.Limits.kernel.map f f' p q w
noncomputable abbrev OZCokernelMapOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C] [CategoryTheory.Limits.HasCokernels C] {X Y X' Y' : C} (f : X ⟶ Y) (f' : X' ⟶ Y') (p : X ⟶ X') (q : Y ⟶ Y') (w : (CategoryTheory.CategoryStruct.comp f q) = (CategoryTheory.CategoryStruct.comp p f')) : CategoryTheory.Limits.cokernel f ⟶ CategoryTheory.Limits.cokernel f' := CategoryTheory.Limits.cokernel.map f f' p q w
noncomputable abbrev OZPullbackMapOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasPullbacks C] {W X Y Z S T : C} (f₁ : W ⟶ S) (f₂ : X ⟶ S) (g₁ : Y ⟶ T) (g₂ : Z ⟶ T) (i₁ : W ⟶ Y) (i₂ : X ⟶ Z) (i₃ : S ⟶ T) (eq₁ : (CategoryTheory.CategoryStruct.comp f₁ i₃) = (CategoryTheory.CategoryStruct.comp i₁ g₁)) (eq₂ : (CategoryTheory.CategoryStruct.comp f₂ i₃) = (CategoryTheory.CategoryStruct.comp i₂ g₂)) : CategoryTheory.Limits.pullback f₁ f₂ ⟶ CategoryTheory.Limits.pullback g₁ g₂ := CategoryTheory.Limits.pullback.map f₁ f₂ g₁ g₂ i₁ i₂ i₃ eq₁ eq₂
noncomputable abbrev OZPushoutMapOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasPushouts C] {W X Y Z S T : C} (f₁ : S ⟶ W) (f₂ : S ⟶ X) (g₁ : T ⟶ Y) (g₂ : T ⟶ Z) (i₁ : W ⟶ Y) (i₂ : X ⟶ Z) (i₃ : S ⟶ T) (eq₁ : (CategoryTheory.CategoryStruct.comp f₁ i₁) = (CategoryTheory.CategoryStruct.comp i₃ g₁)) (eq₂ : (CategoryTheory.CategoryStruct.comp f₂ i₂) = (CategoryTheory.CategoryStruct.comp i₃ g₂)) : CategoryTheory.Limits.pushout f₁ f₂ ⟶ CategoryTheory.Limits.pushout g₁ g₂ := CategoryTheory.Limits.pushout.map f₁ f₂ g₁ g₂ i₁ i₂ i₃ eq₁ eq₂
noncomputable abbrev OZPullbackMapDescOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasPullbacks C] {X Y S T : C} (f : X ⟶ S) (g : Y ⟶ S) (i : S ⟶ T) : CategoryTheory.Limits.pullback f g ⟶ CategoryTheory.Limits.pullback ((CategoryTheory.CategoryStruct.comp f i)) ((CategoryTheory.CategoryStruct.comp g i)) := CategoryTheory.Limits.pullback.mapDesc f g i
noncomputable abbrev OZPushoutMapLiftOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasPushouts C] {X Y S T : C} (f : T ⟶ X) (g : T ⟶ Y) (i : S ⟶ T) : CategoryTheory.Limits.pushout ((CategoryTheory.CategoryStruct.comp i f)) ((CategoryTheory.CategoryStruct.comp i g)) ⟶ CategoryTheory.Limits.pushout f g := CategoryTheory.Limits.pushout.mapLift f g i
noncomputable abbrev OZIsPullbackLiftOf {C : Type} [Leanify.Types.SmallCategory C] {P X Y Z W : C} (h : W ⟶ X) (k : W ⟶ Y) (fst : P ⟶ X) (snd : P ⟶ Y) (f : X ⟶ Z) (g : Y ⟶ Z) (hP : CategoryTheory.IsPullback fst snd f g) (w : (CategoryTheory.CategoryStruct.comp h f) = (CategoryTheory.CategoryStruct.comp k g)) : W ⟶ P := hP.lift h k w
noncomputable abbrev OZIsPushoutDescOf {C : Type} [Leanify.Types.SmallCategory C] {P X Y Z W : C} (h : X ⟶ W) (k : Y ⟶ W) (inl : X ⟶ P) (inr : Y ⟶ P) (f : Z ⟶ X) (g : Z ⟶ Y) (hP : CategoryTheory.IsPushout f g inl inr) (w : (CategoryTheory.CategoryStruct.comp f h) = (CategoryTheory.CategoryStruct.comp g k)) : P ⟶ W := hP.desc h k w
noncomputable abbrev OZIsKernelPairLiftOf {C : Type} [Leanify.Types.SmallCategory C] {R X Y S : C} (p q : S ⟶ X) (a b : R ⟶ X) (f : X ⟶ Y) (hK : CategoryTheory.IsKernelPair f a b) (w : (CategoryTheory.CategoryStruct.comp p f) = (CategoryTheory.CategoryStruct.comp q f)) : S ⟶ R := hK.lift p q w
noncomputable abbrev OZImageMapOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasImages C] [CategoryTheory.Limits.HasImageMaps C] {X Y P Q : C} (f : X ⟶ Y) (g : P ⟶ Q) (u : X ⟶ P) (v : Y ⟶ Q) (w : (CategoryTheory.CategoryStruct.comp u g) = (CategoryTheory.CategoryStruct.comp f v)) : CategoryTheory.Limits.image f ⟶ CategoryTheory.Limits.image g := CategoryTheory.Limits.image.map (CategoryTheory.Arrow.homMk' u v w)
noncomputable abbrev OZImageCompIsoOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasEqualizers C] [CategoryTheory.Limits.HasImages C] {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) (w : CategoryTheory.IsIso g) : CategoryTheory.Limits.image f ⟶ CategoryTheory.Limits.image ((CategoryTheory.CategoryStruct.comp f g)) := haveI := w; (CategoryTheory.Limits.image.compIso f g).hom
noncomputable abbrev OZImageStrongEpiMonoOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasStrongEpiMonoFactorisations C] {X I Y : C} (e : X ⟶ I) (m : I ⟶ Y) (w₁ : CategoryTheory.StrongEpi e) (w₂ : CategoryTheory.Mono m) : I ⟶ CategoryTheory.Limits.image ((CategoryTheory.CategoryStruct.comp e m)) := haveI := w₁; haveI := w₂; (CategoryTheory.Limits.image.isoStrongEpiMono e m rfl).hom
noncomputable abbrev OZWeakEqualizerLiftOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasWeakEqualizers C] {W X Y : C} (k : W ⟶ X) (f g : X ⟶ Y) (w : (CategoryTheory.CategoryStruct.comp k f) = (CategoryTheory.CategoryStruct.comp k g)) : W ⟶ CategoryTheory.Limits.weakEqualizer f g := CategoryTheory.Limits.weakEqualizer.lift k w
noncomputable abbrev OZWeakPullbackLiftOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasWeakPullbacks C] {W X Y Z : C} (h : W ⟶ X) (k : W ⟶ Y) (f : X ⟶ Z) (g : Y ⟶ Z) (w : (CategoryTheory.CategoryStruct.comp h f) = (CategoryTheory.CategoryStruct.comp k g)) : W ⟶ CategoryTheory.Limits.weakPullback f g := CategoryTheory.Limits.weakPullback.lift h k w
noncomputable abbrev OZWeakLimitOf {J C : Type} [Leanify.Types.SmallCategory J] [Leanify.Types.SmallCategory C] (F : Leanify.Types.UFunctorOf J C) (w : CategoryTheory.Limits.HasWeakLimit F) : C := haveI := w; CategoryTheory.Limits.weakLimit F
noncomputable abbrev OZWeakLimitPiOf {J C : Type} [Leanify.Types.SmallCategory J] [Leanify.Types.SmallCategory C] (F : Leanify.Types.UFunctorOf J C) (j : J) (w : CategoryTheory.Limits.HasWeakLimit F) : (haveI := w; CategoryTheory.Limits.weakLimit F) ⟶ F.obj j := haveI := w; CategoryTheory.Limits.weakLimit.π F j
open CategoryTheory in
noncomputable abbrev VZChosenRetractionOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C] {X Y : C} (f : X ⟶ Y) : Y ⟶ X :=
  @dite _ (CategoryTheory.IsSplitMono f) (Classical.propDecidable _) (fun h => haveI := h; CategoryTheory.retraction f) (fun _ => 0)
open CategoryTheory in
noncomputable abbrev VZChosenSectionOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C] {X Y : C} (f : X ⟶ Y) : Y ⟶ X :=
  @dite _ (CategoryTheory.IsSplitEpi f) (Classical.propDecidable _) (fun h => haveI := h; CategoryTheory.section_ f) (fun _ => 0)
open CategoryTheory in
noncomputable abbrev VZClassifyingMorphismOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.HasSubobjectClassifier C] {U X : C} (m : U ⟶ X) : X ⟶ CategoryTheory.HasSubobjectClassifier.Ω C :=
  @dite _ (CategoryTheory.Mono m) (Classical.propDecidable _) (fun h => haveI := h; CategoryTheory.HasSubobjectClassifier.χ m) (fun _ => CategoryTheory.HasSubobjectClassifier.χ (CategoryTheory.CategoryStruct.id X))
/-- (batch VZ) The chosen cycles object of the short complex of `f` and `g` where it exists (Mathlib
`(ShortComplex.mk f g w).cycles`), else `Y`: an object with a domain, said only through the morphisms of the entries that
ask the condition. -/
noncomputable def VZSCCyclesObj {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C] {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) : C :=
  @dite _ (VZSCHasLeftHomologyOf f g) (Classical.propDecidable _) (fun h => haveI := h.2; (CategoryTheory.ShortComplex.mk f g h.1).cycles) (fun _ => Y)
theorem VZSCCyclesObj_eq {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C] {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z} (h : VZSCHasLeftHomologyOf f g) :
    (haveI := h.2; (CategoryTheory.ShortComplex.mk f g h.1).cycles) = VZSCCyclesObj f g := by
  unfold VZSCCyclesObj; rw [dite_eq_left h]
/-- (batch VZ) The chosen opcycles object of the short complex of `f` and `g` where it exists (Mathlib
`(ShortComplex.mk f g w).opcycles`), else `Y`: an object with a domain, said only through the morphisms of the entries that
ask the condition. -/
noncomputable def VZSCOpcyclesObj {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C] {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) : C :=
  @dite _ (VZSCHasRightHomologyOf f g) (Classical.propDecidable _) (fun h => haveI := h.2; (CategoryTheory.ShortComplex.mk f g h.1).opcycles) (fun _ => Y)
theorem VZSCOpcyclesObj_eq {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C] {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z} (h : VZSCHasRightHomologyOf f g) :
    (haveI := h.2; (CategoryTheory.ShortComplex.mk f g h.1).opcycles) = VZSCOpcyclesObj f g := by
  unfold VZSCOpcyclesObj; rw [dite_eq_left h]
/-- (batch VZ) The chosen homology object of the short complex of `f` and `g` where it exists (Mathlib
`(ShortComplex.mk f g w).homology`), else `Y`: an object with a domain, said only through the morphisms of the entries that
ask the condition. -/
noncomputable def VZSCHomologyObj {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C] {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) : C :=
  @dite _ (VZSCHasHomologyOf f g) (Classical.propDecidable _) (fun h => haveI := h.2; (CategoryTheory.ShortComplex.mk f g h.1).homology) (fun _ => Y)
theorem VZSCHomologyObj_eq {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C] {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z} (h : VZSCHasHomologyOf f g) :
    (haveI := h.2; (CategoryTheory.ShortComplex.mk f g h.1).homology) = VZSCHomologyObj f g := by
  unfold VZSCHomologyObj; rw [dite_eq_left h]
/-- (batch VZ) The chosen leftHomology object of the short complex of `f` and `g` where it exists (Mathlib
`(ShortComplex.mk f g w).leftHomology`), else `Y`: an object with a domain, said only through the morphisms of the entries that
ask the condition. -/
noncomputable def VZSCLeftHomologyObj {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C] {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) : C :=
  @dite _ (VZSCHasLeftHomologyOf f g) (Classical.propDecidable _) (fun h => haveI := h.2; (CategoryTheory.ShortComplex.mk f g h.1).leftHomology) (fun _ => Y)
theorem VZSCLeftHomologyObj_eq {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C] {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z} (h : VZSCHasLeftHomologyOf f g) :
    (haveI := h.2; (CategoryTheory.ShortComplex.mk f g h.1).leftHomology) = VZSCLeftHomologyObj f g := by
  unfold VZSCLeftHomologyObj; rw [dite_eq_left h]
/-- (batch VZ) The chosen rightHomology object of the short complex of `f` and `g` where it exists (Mathlib
`(ShortComplex.mk f g w).rightHomology`), else `Y`: an object with a domain, said only through the morphisms of the entries that
ask the condition. -/
noncomputable def VZSCRightHomologyObj {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C] {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) : C :=
  @dite _ (VZSCHasRightHomologyOf f g) (Classical.propDecidable _) (fun h => haveI := h.2; (CategoryTheory.ShortComplex.mk f g h.1).rightHomology) (fun _ => Y)
theorem VZSCRightHomologyObj_eq {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C] {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z} (h : VZSCHasRightHomologyOf f g) :
    (haveI := h.2; (CategoryTheory.ShortComplex.mk f g h.1).rightHomology) = VZSCRightHomologyObj f g := by
  unfold VZSCRightHomologyObj; rw [dite_eq_left h]
theorem VZSCHasHomologyLeft {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C] {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z}
    (h : VZSCHasHomologyOf f g) : VZSCHasLeftHomologyOf f g := ⟨h.1, haveI := h.2; inferInstance⟩
theorem VZSCHasHomologyRight {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C] {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z}
    (h : VZSCHasHomologyOf f g) : VZSCHasRightHomologyOf f g := ⟨h.1, haveI := h.2; inferInstance⟩
open CategoryTheory in
noncomputable abbrev VZHomologyProjectionOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C] {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) : VZSCCyclesObj f g ⟶ VZSCHomologyObj f g :=
  @dite _ (VZSCHasHomologyOf f g) (Classical.propDecidable _) (fun h => haveI := h.2; CategoryTheory.eqToHom (VZSCCyclesObj_eq (VZSCHasHomologyLeft h)).symm ≫ (CategoryTheory.ShortComplex.mk f g h.1).homologyπ ≫ CategoryTheory.eqToHom (VZSCHomologyObj_eq (h))) (fun _ => 0)
open CategoryTheory in
noncomputable abbrev VZHomologyInclusionOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C] {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) : VZSCHomologyObj f g ⟶ VZSCOpcyclesObj f g :=
  @dite _ (VZSCHasHomologyOf f g) (Classical.propDecidable _) (fun h => haveI := h.2; CategoryTheory.eqToHom (VZSCHomologyObj_eq (h)).symm ≫ (CategoryTheory.ShortComplex.mk f g h.1).homologyι ≫ CategoryTheory.eqToHom (VZSCOpcyclesObj_eq (VZSCHasHomologyRight h))) (fun _ => 0)
open CategoryTheory in
noncomputable abbrev VZLeftHomologyProjectionOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C] {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) : VZSCCyclesObj f g ⟶ VZSCLeftHomologyObj f g :=
  @dite _ (VZSCHasLeftHomologyOf f g) (Classical.propDecidable _) (fun h => haveI := h.2; CategoryTheory.eqToHom (VZSCCyclesObj_eq (h)).symm ≫ (CategoryTheory.ShortComplex.mk f g h.1).leftHomologyπ ≫ CategoryTheory.eqToHom (VZSCLeftHomologyObj_eq (h))) (fun _ => 0)
open CategoryTheory in
noncomputable abbrev VZRightHomologyInclusionOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C] {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) : VZSCRightHomologyObj f g ⟶ VZSCOpcyclesObj f g :=
  @dite _ (VZSCHasRightHomologyOf f g) (Classical.propDecidable _) (fun h => haveI := h.2; CategoryTheory.eqToHom (VZSCRightHomologyObj_eq (h)).symm ≫ (CategoryTheory.ShortComplex.mk f g h.1).rightHomologyι ≫ CategoryTheory.eqToHom (VZSCOpcyclesObj_eq (h))) (fun _ => 0)
open CategoryTheory in
noncomputable abbrev VZInducedCyclesMorphismOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C] {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) : X ⟶ VZSCCyclesObj f g :=
  @dite _ (VZSCHasLeftHomologyOf f g) (Classical.propDecidable _) (fun h => haveI := h.2; (CategoryTheory.ShortComplex.mk f g h.1).toCycles ≫ CategoryTheory.eqToHom (VZSCCyclesObj_eq (h))) (fun _ => 0)
open CategoryTheory in
noncomputable abbrev VZInducedOpcyclesMorphismOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C] {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) : VZSCOpcyclesObj f g ⟶ Z :=
  @dite _ (VZSCHasRightHomologyOf f g) (Classical.propDecidable _) (fun h => haveI := h.2; CategoryTheory.eqToHom (VZSCOpcyclesObj_eq (h)).symm ≫ (CategoryTheory.ShortComplex.mk f g h.1).fromOpcycles) (fun _ => 0)
abbrev VZComposesToZeroOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C] {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) : Prop := CategoryTheory.CategoryStruct.comp f g = 0
open CategoryTheory in
noncomputable abbrev VZCyclesLiftOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C] {A X Y Z : C} (k : A ⟶ Y) (f : X ⟶ Y) (g : Y ⟶ Z) : A ⟶ VZSCCyclesObj f g :=
  @dite _ (VZSCHasLeftHomologyOf f g ∧ CategoryTheory.CategoryStruct.comp k g = 0) (Classical.propDecidable _) (fun h => haveI := h.1.2; (CategoryTheory.ShortComplex.mk f g h.1.1).liftCycles k h.2 ≫ CategoryTheory.eqToHom (VZSCCyclesObj_eq (h.1))) (fun _ => 0)
open CategoryTheory in
noncomputable abbrev VZOpcyclesDescentOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C] {A X Y Z : C} (k : Y ⟶ A) (f : X ⟶ Y) (g : Y ⟶ Z) : VZSCOpcyclesObj f g ⟶ A :=
  @dite _ (VZSCHasRightHomologyOf f g ∧ CategoryTheory.CategoryStruct.comp f k = 0) (Classical.propDecidable _) (fun h => haveI := h.1.2; CategoryTheory.eqToHom (VZSCOpcyclesObj_eq (h.1)).symm ≫ (CategoryTheory.ShortComplex.mk f g h.1.1).descOpcycles k h.2) (fun _ => 0)
open CategoryTheory in
noncomputable abbrev VZLeftRightHomologyComparisonOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C] {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) : VZSCLeftHomologyObj f g ⟶ VZSCRightHomologyObj f g :=
  @dite _ (VZSCHasLeftHomologyOf f g ∧ VZSCHasRightHomologyOf f g) (Classical.propDecidable _) (fun h => haveI := h.1.2; haveI := h.2.2; CategoryTheory.eqToHom (VZSCLeftHomologyObj_eq (h.1)).symm ≫ (CategoryTheory.ShortComplex.mk f g h.1.1).leftRightHomologyComparison ≫ CategoryTheory.eqToHom (VZSCRightHomologyObj_eq (h.2))) (fun _ => 0)
open CategoryTheory in
noncomputable abbrev VZAbelianImageToKernelOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Abelian C] {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) : CategoryTheory.Abelian.image f ⟶ CategoryTheory.Limits.kernel g :=
  @dite _ (CategoryTheory.CategoryStruct.comp f g = 0) (Classical.propDecidable _) (fun h => (CategoryTheory.ShortComplex.mk f g h).abelianImageToKernel) (fun _ => 0)
open CategoryTheory in
noncomputable abbrev VZCokernelToAbelianCoimageOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Abelian C] {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) : CategoryTheory.Limits.cokernel f ⟶ CategoryTheory.Abelian.coimage g :=
  @dite _ (CategoryTheory.CategoryStruct.comp f g = 0) (Classical.propDecidable _) (fun h => (CategoryTheory.ShortComplex.mk f g h).cokernelToAbelianCoimage) (fun _ => 0)
open CategoryTheory in
noncomputable abbrev VZImageToKernelOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C] [CategoryTheory.Limits.HasKernels C] [CategoryTheory.Limits.HasImages C] {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) : CategoryTheory.Limits.image f ⟶ CategoryTheory.Limits.kernel g :=
  @dite _ (CategoryTheory.CategoryStruct.comp f g = 0) (Classical.propDecidable _) (fun h => imageToKernel' f g h) (fun _ => 0)
abbrev WZEventuallyConstSeqOf {α : Type} (s : ℝ → α) : Prop :=
  ∃ m : ℕ, ∀ n : ℕ, m ≤ n → s n = s m
abbrev WZIsNormedAddGroupHomOf {M N : Type} [SeminormedAddCommGroup M] [SeminormedAddCommGroup N] (f : M → N) : Prop :=
  ∃ ψ : NormedAddGroupHom M N, ⇑ψ = f
abbrev WZRingSeminormOf {R : Type} [Ring R] (g : R → ℝ) : Prop :=
  ∃ ψ : RingSeminorm R, ⇑ψ = g
abbrev WZAddGroupNormOf {R : Type} [AddCommGroup R] (f : R → ℝ) : Prop :=
  ∃ ψ : AddGroupNorm R, ⇑ψ = f
abbrev WZMulBoundedOf {R : Type} [Monoid R] (f : R → ℝ) : Prop :=
  ∃ c : ℝ, ∀ u w : R, f (u * w) ≤ c * f u * f w
abbrev WZRingHomToComplexOf {A : Type} [CommRing A] (f : A → ℂ) : Prop :=
  ∃ ψ : A →+* ℂ, ⇑ψ = f
noncomputable abbrev WZBilinDualBasisOf {ι V K : Type} [Field K] [AddCommGroup V] [Module K V] [Fintype ι] [DecidableEq ι] (v : ι → V) (B : V → V → K) : ι → V :=
  open Classical in if h : (∃ b : Module.Basis ι K V, ⇑b = v) ∧ ∃ β : LinearMap.BilinForm K V, (fun u w => β u w) = B ∧ β.Nondegenerate then ⇑(h.2.choose.dualBasis h.2.choose_spec.2 h.1.choose) else v
noncomputable abbrev WZBilinSymmCompOf {V K : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] (B₁ : V → V → K) (B₂ : V → V → K) (x : V) : V :=
  open Classical in if h : (∃ β : LinearMap.BilinForm K V, (fun u w => β u w) = B₁) ∧ ∃ γ : LinearMap.BilinForm K V, (fun u w => γ u w) = B₂ ∧ γ.Nondegenerate then h.1.choose.symmCompOfNondegenerate h.2.choose h.2.choose_spec.2 x else x
noncomputable abbrev WZBasisToDualFlipOf {ι M R : Type} [CommRing R] [AddCommGroup M] [Module R M] [DecidableEq ι] (x : M) (y : M) (v : ι → M) : R :=
  open Classical in if h : ∃ b : Module.Basis ι R M, ⇑b = v then h.choose.toDualFlip x y else 0
abbrev QBIsEtaleAtOf {α β : Type} [CommRing β] [CommRing α] [Algebra β α] (s : Set α) : Prop := ∃ q : Ideal α, (q : Set α) = s ∧ ∃ _ : q.IsPrime, Algebra.IsEtaleAt β q
abbrev QBIsSmoothAtOf {α β : Type} [CommRing β] [CommRing α] [Algebra β α] (s : Set α) : Prop := ∃ q : Ideal α, (q : Set α) = s ∧ ∃ _ : q.IsPrime, Algebra.IsSmoothAt β q
abbrev QBZariskisMainPropertyOf {α β : Type} [CommRing β] [CommRing α] [Algebra β α] (s : Set α) : Prop := ∃ q : Ideal α, (q : Set α) = s ∧ ∃ _ : q.IsPrime, Algebra.ZariskisMainProperty β q
abbrev QBIsUnramifiedInOf {α β : Type} [CommRing β] [CommRing α] [Algebra β α] (s : Set β) : Prop := ∃ p : Ideal β, (p : Set β) = s ∧ ∃ _ : p.IsPrime, Algebra.IsUnramifiedIn α p
abbrev QBHasSeparableResidueFieldsAtOf {α β : Type} [CommRing β] [CommRing α] [Algebra β α] (s : Set β) : Prop := ∃ p : Ideal β, (p : Set β) = s ∧ ∃ _ : p.IsPrime, Algebra.HasSeparableResidueFieldsAt β α p
abbrev QBIsQuotientEquivQuotientPrimeOf {α β : Type} [CommRing β] [AddCommGroup α] [Module β α] (s t : Set α) : Prop := ∃ N₂ : Submodule β α, (N₂ : Set α) = s ∧ ∃ N₁ : Submodule β α, (N₁ : Set α) = t ∧ Submodule.IsQuotientEquivQuotientPrime N₁ N₂
abbrev QBIsAssociatedPrimeOf {α β : Type} [CommRing β] [AddCommGroup α] [Module β α] (s : Set β) (t : Set α) : Prop := ∃ I : Ideal β, (I : Set β) = s ∧ ∃ N : Submodule β α, (N : Set α) = t ∧ N.IsAssociatedPrime I
abbrev QBIdealIsOkaOf {α : Type} [CommRing α] (s : Set (Set α)) : Prop := Ideal.IsOka (fun I : Ideal α => (I : Set α) ∈ s)
noncomputable abbrev QBIdealLeadingCoeffOf {α : Type} [CommRing α] (s : Set (Polynomial α)) : Set α := ((Ideal.leadingCoeff (ZSubOf (S := Ideal (Polynomial α)) s (Ideal.span s))) : Set α)
noncomputable abbrev QBIdealLeadingCoeffNthOf {α : Type} [CommRing α] (s : Set (Polynomial α)) (n : ℝ) : Set α := ((Ideal.leadingCoeffNth (ZSubOf (S := Ideal (Polynomial α)) s (Ideal.span s)) ⌊n⌋₊) : Set α)
noncomputable abbrev QBAnnIdealOf {α β : Type} [CommRing β] [CommRing α] [Algebra β α] (a : α) : Set (Polynomial β) := ((Polynomial.annIdeal β a : Ideal (Polynomial β)) : Set (Polynomial β))
noncomputable abbrev QBModuleEqIdealOf {α β : Type} [Ring β] [AddCommGroup α] [Module β α] (m m' : α) : Set β := ((Module.eqIdeal β m m' : Ideal β) : Set β)
noncomputable abbrev QBValuativeSuppOf {α : Type} [CommRing α] [ValuativeRel α] : Set α := ((ValuativeRel.supp α : Ideal α) : Set α)
abbrev QBIsOrthogonalMatOf {α β : Type} [CommRing α] [Fintype β] [DecidableEq β] (A : SqMatrix β α) : Prop := A ∈ Matrix.orthogonalGroup β α
abbrev QBIsSpecialOrthogonalMatOf {α β : Type} [CommRing α] [Fintype β] [DecidableEq β] (A : SqMatrix β α) : Prop := A ∈ Matrix.specialOrthogonalGroup β α
abbrev QBIsSelfAdjointMatOf {α β : Type} [CommRing α] [Fintype β] [DecidableEq β] (A J : SqMatrix β α) : Prop := A ∈ selfAdjointMatricesSubmodule J
abbrev QBIsPairSelfAdjointMatOf {α β : Type} [CommRing α] [Fintype β] [DecidableEq β] (A J J₂ : SqMatrix β α) : Prop := A ∈ pairSelfAdjointMatricesSubmodule J J₂
noncomputable abbrev QBFilterCocountableOf {α : Type} : Set (Set α) := (Filter.cocountable : Filter α).sets
noncomputable abbrev QBFilterKernMapOf {α β : Type} (f : α → β) (𝒜 : Set (Set α)) : Set (Set β) := (Filter.kernMap f (ZFilOf 𝒜)).sets
abbrev QBIsPositiveCompactOf {α : Type} [TopologicalSpace α] (s : Set α) : Prop := IsCompact s ∧ (interior s).Nonempty
noncomputable abbrev QBHaarMeasureOf {α : Type} [Group α] [TopologicalSpace α] [IsTopologicalGroup α] [MeasurableSpace α] [BorelSpace α] (s : Set α) : MeasureTheory.Measure α := @dite _ (QBIsPositiveCompactOf s) (Classical.propDecidable _) (fun h => MeasureTheory.Measure.haarMeasure ⟨⟨s, h.1⟩, h.2⟩) (fun _ => 0)
noncomputable abbrev QBAddHaarMeasureOf {α : Type} [AddGroup α] [TopologicalSpace α] [IsTopologicalAddGroup α] [MeasurableSpace α] [BorelSpace α] (s : Set α) : MeasureTheory.Measure α := @dite _ (QBIsPositiveCompactOf s) (Classical.propDecidable _) (fun h => MeasureTheory.Measure.addHaarMeasure ⟨⟨s, h.1⟩, h.2⟩) (fun _ => 0)
abbrev QBSetNonemptyOf {α : Type} (s : Set α) : Prop := s.Nonempty
noncomputable abbrev QBPowCardSubgroupOf {α : Type} [Group α] [Finite α] (s : Set α) : Set α := @dite _ (s.Nonempty) (Classical.propDecidable _) (fun h => ((@powCardSubgroup α _ (Fintype.ofFinite α) s h : Subgroup α) : Set α)) (fun _ => ∅)
noncomputable abbrev QBSMulCardAddSubgroupOf {α : Type} [AddGroup α] [Finite α] (s : Set α) : Set α := @dite _ (s.Nonempty) (Classical.propDecidable _) (fun h => ((@smulCardAddSubgroup α _ (Fintype.ofFinite α) s h : AddSubgroup α) : Set α)) (fun _ => ∅)
noncomputable abbrev QBMaxNilpotentIdealOf {α β : Type} [CommRing β] [LieRing α] [LieAlgebra β α] : Set α := ((LieAlgebra.maxNilpotentIdeal β α : LieIdeal β α) : Set α)
abbrev QBPowerSeriesIsRestrictedOf {α : Type} [NormedRing α] (f : PowerSeries α) (c : ℝ) : Prop := PowerSeries.IsRestricted c f
abbrev QBPowerSeriesHasGaussNormOf {α : Type} [Ring α] (f : PowerSeries α) (v : α → ℝ) (c : ℝ) : Prop := PowerSeries.HasGaussNorm v c f
abbrev QBGaussBoundedOf {α : Type} [Ring α] (f : PowerSeries α) (v : α → ℝ) (c : ℝ) : Prop := PowerSeries.HasGaussNorm v c f
noncomputable abbrev QBPowerSeriesGaussNormOf {α : Type} [Ring α] (f : PowerSeries α) (v : α → ℝ) (c : ℝ) : ℝ := PowerSeries.gaussNorm v c f
abbrev QBIsUnitOf {α : Type} [Monoid α] (a : α) : Prop := IsUnit a
noncomputable abbrev QBPowerSeriesInvOfUnitOf {α : Type} [Ring α] (f : PowerSeries α) (a : α) : PowerSeries α := @dite _ (IsUnit a) (Classical.propDecidable _) (fun h => PowerSeries.invOfUnit f h.unit) (fun _ => 0)
noncomputable abbrev QBPowerSeriesInvUnitsSubOf {α : Type} [Ring α] (a : α) : PowerSeries α := @dite _ (IsUnit a) (Classical.propDecidable _) (fun h => PowerSeries.invUnitsSub h.unit) (fun _ => 0)
noncomputable abbrev QBBernoulliPowerSeriesOf {α : Type} [Field α] [CharZero α] (_ : Set α) : PowerSeries α := bernoulliPowerSeries α
noncomputable abbrev QBBernoulliPrimePowerSeriesOf {α : Type} [Field α] [CharZero α] (_ : Set α) : PowerSeries α := bernoulli'PowerSeries α
abbrev QBAddAscendingCentralOf {α : Type} [AddGroup α] (s : ℝ → Set α) : Prop := ∃ H : ℕ → AddSubgroup α, (∀ n : ℕ, (H n : Set α) = s n) ∧ AddSubgroup.IsAscendingCentralSeries H
abbrev QBAddDescendingCentralOf {α : Type} [AddGroup α] (s : ℝ → Set α) : Prop := ∃ H : ℕ → AddSubgroup α, (∀ n : ℕ, (H n : Set α) = s n) ∧ AddSubgroup.IsDescendingCentralSeries H
noncomputable abbrev QBAddSubgroupInertiaOf {α β : Type} [AddCommGroup α] [Group β] [MulAction β α] (s : Set α) : Set β := ((AddSubgroup.inertia (ZSubOf (S := AddSubgroup α) s (AddSubgroup.closure s)) β : Subgroup β) : Set β)
noncomputable abbrev QBPrimesOverFinsetOf {α β : Type} [CommRing β] [CommRing α] [IsDedekindDomain α] [Algebra β α] (s : Set β) : Set (Set α) := fun t => ∃ P ∈ IsDedekindDomain.primesOverFinset (ZSubOf (S := Ideal β) s (Ideal.span s)) α, (P : Set α) = t
abbrev QBLogOfDomOf {α : Type} [CommRing α] (f : PowerSeries α) : Prop := PowerSeries.constantCoeff f = 1
noncomputable abbrev QBPowerSeriesLogOfOf {α : Type} [Field α] [CharZero α] (f : PowerSeries α) : PowerSeries α := @dite _ (PowerSeries.constantCoeff f = 1) (Classical.propDecidable _) (fun _ => PowerSeries.logOf f) (fun _ => 0)
noncomputable abbrev QBFilterAbsorbingOf {α β : Type} [NormedField β] [AddCommGroup α] [Module β α] (s : Set α) : Set (Set α) := (Filter.absorbing β s).sets
abbrev QBFilterIsApproximateUnitOf {α : Type} [TopologicalSpace α] [Monoid α] (𝒜 : Set (Set α)) : Prop := ∃ F : Filter α, F.sets = 𝒜 ∧ F.IsApproximateUnit
abbrev QBMemPowersOf {α : Type} [Monoid α] (n x : α) : Prop := x ∈ Submonoid.powers n
noncomputable abbrev QBSubmonoidLogOf {α : Type} [Monoid α] (n x : α) : ℝ := @dite _ (x ∈ Submonoid.powers n) (Classical.propDecidable _) (fun h => ((@Submonoid.log α _ (Classical.decEq α) n ⟨x, h⟩ : ℕ) : ℝ)) (fun _ => 0)
abbrev QBOnUnitCircleOf (z : ℂ) : Prop := ‖z‖ = 1
noncomputable abbrev QBCircleAngleDiffOf (z w : ℂ) : ℝ := @dite _ (‖z‖ = 1 ∧ ‖w‖ = 1) (Classical.propDecidable _) (fun h => Circle.angleDiff ⟨z, by simpa [Submonoid.unitSphere] using h.1⟩ ⟨w, by simpa [Submonoid.unitSphere] using h.2⟩) (fun _ => 0)
abbrev QBVerticalIntegrableOf {E : Type} [NormedAddCommGroup E] (f : ℂ → E) (σ : ℝ) : Prop := Complex.VerticalIntegrable f σ
noncomputable abbrev QBIdealPrimaryComponentOf {α β : Type} [CommRing β] [AddCommGroup α] [Module β α] (s : Set β) : Set α := ((Ideal.primaryComponent α (ZSubOf (S := Ideal β) s (Ideal.span s)) : Submodule β α) : Set α)
noncomputable abbrev QBIsotypicComponentsOf {α β : Type} [Ring β] [AddCommGroup α] [Module β α] : Set (Set α) := fun t => ∃ N ∈ isotypicComponents β α, (N : Set α) = t
noncomputable abbrev QBNonZeroSMulDivisorsOf {α β : Type} [CommRing β] [AddCommGroup α] [Module β α] : Set β := ((nonZeroSMulDivisors β α : Submonoid β) : Set β)
noncomputable abbrev QBInvSubmonoidOf {α β : Type} [CommRing β] [CommRing α] [Algebra β α] (s : Set β) : Set α := ((IsLocalization.invSubmonoid (ZSubOf (S := Submonoid β) s (Submonoid.closure s)) α : Submonoid α) : Set α)
noncomputable abbrev QBLocLocSubmonoidOf {α β : Type} [CommRing β] [CommRing α] [Algebra β α] (s : Set β) (t : Set α) : Set β := ((IsLocalization.localizationLocalizationSubmodule (ZSubOf (S := Submonoid β) s (Submonoid.closure s)) (ZSubOf (S := Submonoid α) t (Submonoid.closure t)) : Submonoid β) : Set β)
abbrev QBIsAugmentationOf {α β : Type} [CommRing β] [CommRing α] [Algebra β α] (s : Set α) : Prop := ∃ I : Ideal α, (I : Set α) = s ∧ Ideal.IsAugmentation β I
abbrev QBAdicCauchyOf {α β : Type} [CommRing β] [AddCommGroup α] [Module β α] (f : ℝ → α) (s : Set β) : Prop := (fun n : ℕ => f n) ∈ AdicCompletion.AdicCauchySequence.submodule (ZSubOf (S := Ideal β) s (Ideal.span s)) α
abbrev QBLinearEquivIsExceptionalOf {α β : Type} [DivisionRing β] [AddCommGroup α] [Module β α] (f : α → α) : Prop := ∃ e : α ≃ₗ[β] α, ⇑e = f ∧ e.IsExceptional
abbrev QBIsHeckeTripleOf {α : Type} [Group α] (s h₁ h₂ : Set α) : Prop := ∃ (D : Submonoid α) (H₁ H₂ : Subgroup α), (D : Set α) = s ∧ (H₁ : Set α) = h₁ ∧ (H₂ : Set α) = h₂ ∧ IsHeckeTriple D H₁ H₂
noncomputable abbrev QBAlgebraElementalOf {α β : Type} [CommRing β] [Ring α] [Algebra β α] [TopologicalSpace α] [IsTopologicalRing α] (a : α) : Set α := ((Algebra.elemental β a : Subalgebra β α) : Set α)
noncomputable abbrev QBNonUnitalElementalOf {α β : Type} [CommRing β] [Ring α] [Algebra β α] [TopologicalSpace α] [IsTopologicalRing α] (a : α) : Set α := ((NonUnitalAlgebra.elemental β a : NonUnitalSubalgebra β α) : Set α)
abbrev QBSaturationDomOf {α β : Type} [CommRing β] [CommRing α] [Algebra β α] (s m : Set α) : Prop := ∃ (K : Subalgebra β α) (N : Submonoid α), (K : Set α) = s ∧ (N : Set α) = m ∧ N ≤ K.toSubmonoid
noncomputable abbrev QBSubalgebraSaturationOf {α β : Type} [CommRing β] [CommRing α] [Algebra β α] (s m : Set α) : Set α := @dite _ (∃ (K : Subalgebra β α) (N : Submonoid α), (K : Set α) = s ∧ (N : Set α) = m ∧ N ≤ K.toSubmonoid) (Classical.propDecidable _) (fun h => ((h.choose.saturation h.choose_spec.choose h.choose_spec.choose_spec.2.2 : Subalgebra β α) : Set α)) (fun _ => ∅)
/-- A type `S` with a map into a type `X`: the reading binds `$\bigsqcup_{i\in I}A_i$`, the disjoint union of a
family of subsets of `X`, as a type of the article with this class and the class of a family of types over `I`
(`TypeFamilyOf I S`), and the statement `MNIsSigmaOf` that the map `z ↦ (i, x)` to the index and the value is injective
with the pairs `x ∈ A_i` as its values (`Doc.newSigma`); the translator states it as `Σ i, ↥(A i)` (`MNsigma_built`). -/
class MNSigmaValOf (ι X S : Type) where
  val : S → X
/-- Mathlib's `Σ i, ↥(A i)`: the value of `⟨i, x⟩` is `x`. -/
@[reducible] instance MNSigmaValOf.inst {ι X : Type} (A : ι → Set X) : MNSigmaValOf ι X (Σ i, ↥(A i)) := ⟨fun z => z.2.1⟩
/-- The element of `X` of an element `⟨i, x⟩` of the disjoint union `⊔ A_i` of a family of subsets of `X`: `x`
(Mathlib `Function.Embedding.sigmaSet`, `Set.sigmaToiUnion`, as functions). -/
abbrev MNsigmaValueOf {S ι X : Type} [MNSigmaValOf ι X S] (z : S) : X := MNSigmaValOf.val (ι := ι) z
/-- The type `S` with an index map into `ι` and the map `v` into `X` is the disjoint union of the family `A` of
subsets of `X`: `z ↦ (i, v z)` is injective, and its values are the pairs with `v z ∈ A i`. -/
def MNIsSigmaOf {S ι X : Type} [TypeFamilyOf ι S] [MNSigmaValOf ι X S] (v : S → X) (A : ι → Set X) : Prop :=
  Function.Injective (fun z : S => (fibreIndexOf (ι := ι) z, v z)) ∧
    ∀ (i : ι) (x : X), (∃ z : S, fibreIndexOf (ι := ι) z = i ∧ v z = x) ↔ x ∈ A i
/-- Mathlib's `Σ i, ↥(A i)` is the disjoint union. -/
theorem MNsigma_built {ι X : Type} (A : ι → Set X) : MNIsSigmaOf (MNsigmaValueOf (ι := ι) : (Σ i, ↥(A i)) → X) A := by
  refine ⟨?_, fun i x => ⟨?_, fun h => ⟨⟨i, x, h⟩, rfl, rfl⟩⟩⟩
  · rintro ⟨i, x, hx⟩ ⟨j, y, hy⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    change i = j at h1
    change x = y at h2
    subst h1; subst h2; rfl
  · rintro ⟨⟨j, y, hy⟩, h1, h2⟩
    change j = i at h1
    change y = x at h2
    subst h1; subst h2; exact hy
/-- (VZ, checkpoint 5) A category `O` whose objects are the functors from `D` to `E`, given by functors to and from
Mathlib's `D ⥤ E`. The reading binds `\mathrm{Fun}(D,E)` as a type of the article with this class
(`Doc.newFunctorCat`), and the translator states it as `D ⥤ E` itself (`vzfuncat_built`), where the functors are
identities. -/
class VZFunctorCatOf (D E : Type) [Leanify.Types.SmallCategory D] [Leanify.Types.SmallCategory E] (O : Type) [Leanify.Types.SmallCategory O] where
  toFun : CategoryTheory.Functor O (UFunctorOf D E)
  ofFun : CategoryTheory.Functor (UFunctorOf D E) O
/-- Mathlib's `D ⥤ E` is the category of the functors from `D` to `E`. -/
@[reducible] instance VZFunctorCatOf.instFun (D E : Type) [Leanify.Types.SmallCategory D] [Leanify.Types.SmallCategory E] : VZFunctorCatOf D E (UFunctorOf D E) :=
  ⟨CategoryTheory.Functor.id _, CategoryTheory.Functor.id _⟩
/-- The type `O` is the category of the functors from `D` to `E`: its functors to and from `D ⥤ E` are inverse to
each other. -/
abbrev VZIsFunctorCatOf (O D E : Type) [Leanify.Types.SmallCategory O] [Leanify.Types.SmallCategory D] [Leanify.Types.SmallCategory E] [VZFunctorCatOf D E O] : Prop :=
  CategoryTheory.Functor.comp (VZFunctorCatOf.ofFun (D := D) (E := E) (O := O)) VZFunctorCatOf.toFun = CategoryTheory.Functor.id _ ∧
    CategoryTheory.Functor.comp (VZFunctorCatOf.toFun (D := D) (E := E) (O := O)) VZFunctorCatOf.ofFun = CategoryTheory.Functor.id _
theorem vzfuncat_built {D E : Type} [Leanify.Types.SmallCategory D] [Leanify.Types.SmallCategory E] : VZIsFunctorCatOf (UFunctorOf D E) D E := ⟨rfl, rfl⟩
abbrev VZFunCatObjOf {O D E : Type} [Leanify.Types.SmallCategory O] [Leanify.Types.SmallCategory D] [Leanify.Types.SmallCategory E] [VZFunctorCatOf D E O] (X : O) (d : D) : E :=
  ((VZFunctorCatOf.toFun (D := D) (E := E)).obj X).obj d
abbrev VZFunCatMapOf {O D E : Type} [Leanify.Types.SmallCategory O] [Leanify.Types.SmallCategory D] [Leanify.Types.SmallCategory E] [VZFunctorCatOf D E O] {a b : D} (X : O) (g : a ⟶ b) :
    VZFunCatObjOf (E := E) X a ⟶ VZFunCatObjOf (E := E) X b :=
  ((VZFunctorCatOf.toFun (D := D) (E := E)).obj X).map g
abbrev VZFunCatAppOf {O D E : Type} [Leanify.Types.SmallCategory O] [Leanify.Types.SmallCategory D] [Leanify.Types.SmallCategory E] [VZFunctorCatOf D E O] {X Y : O} (α : X ⟶ Y) (d : D) :
    VZFunCatObjOf (E := E) X d ⟶ VZFunCatObjOf (E := E) Y d :=
  ((VZFunctorCatOf.toFun (D := D) (E := E)).map α).app d
abbrev VZTensoringLeftOf {O C : Type} [Leanify.Types.SmallCategory O] [Leanify.Types.SmallCategory C] [CategoryTheory.MonoidalCategory C] [VZFunctorCatOf C C O] (_ : Set C) : UFunctorOf C O :=
  CategoryTheory.Functor.comp (CategoryTheory.MonoidalCategory.tensoringLeft C) VZFunctorCatOf.ofFun
abbrev VZTensoringRightOf {O C : Type} [Leanify.Types.SmallCategory O] [Leanify.Types.SmallCategory C] [CategoryTheory.MonoidalCategory C] [VZFunctorCatOf C C O] (_ : Set C) : UFunctorOf C O :=
  CategoryTheory.Functor.comp (CategoryTheory.MonoidalCategory.tensoringRight C) VZFunctorCatOf.ofFun
noncomputable abbrev VZEvalLeftAdjointOf {O C D : Type} [Leanify.Types.SmallCategory O] [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] [VZFunctorCatOf C D O] [HasCoproductsOf D] (c : C) (_ : Set O) : UFunctorOf D O :=
  CategoryTheory.Functor.comp (CategoryTheory.evaluationLeftAdjoint D c) VZFunctorCatOf.ofFun
noncomputable abbrev VZEvalRightAdjointOf {O C D : Type} [Leanify.Types.SmallCategory O] [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] [VZFunctorCatOf C D O] [HasProductsOf D] (c : C) (_ : Set O) : UFunctorOf D O :=
  CategoryTheory.Functor.comp (CategoryTheory.evaluationRightAdjoint D c) VZFunctorCatOf.ofFun
/-- (VZ, checkpoint 6) Mathlib's product of two small categories is small (`CategoryTheory.uniformProd`): its
morphisms are the pairs of morphisms. -/
instance VZSmallProd (C D : Type) [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] :
    Leanify.Types.SmallCategory (C × D) where
  toCategory := CategoryTheory.uniformProd C D
/-- (VZ, checkpoint 6) A category `P` that is the product category of `C` and `D`, given by functors to and from
Mathlib's `C × D`. The reading gives a product `$C\times D$` of two categories this class (`Doc.newProduct`), and the
translator states it as `C × D` itself (`vzprodcat_built`), where the functors are identities. -/
class VZProdCatOf (C D : Type) [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] (P : Type) [Leanify.Types.SmallCategory P] where
  toProd : CategoryTheory.Functor P (C × D)
  ofProd : CategoryTheory.Functor (C × D) P
/-- Mathlib's `C × D` is the product category of `C` and `D`. -/
@[reducible] instance VZProdCatOf.instProd (C D : Type) [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] : VZProdCatOf C D (C × D) :=
  ⟨CategoryTheory.Functor.id _, CategoryTheory.Functor.id _⟩
/-- The type `P` with the projections `p₁`, `p₂` is the product category of `C` and `D`: its functors to and from
`C × D` are inverse to each other, and the first takes an object to its two projections. -/
abbrev VZIsProdCatOf (P C D : Type) [Leanify.Types.SmallCategory P] [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] [VZProdCatOf C D P] (p₁ : P → C) (p₂ : P → D) : Prop :=
  CategoryTheory.Functor.comp (VZProdCatOf.ofProd (C := C) (D := D) (P := P)) VZProdCatOf.toProd = CategoryTheory.Functor.id _ ∧
    CategoryTheory.Functor.comp (VZProdCatOf.toProd (C := C) (D := D) (P := P)) VZProdCatOf.ofProd = CategoryTheory.Functor.id _ ∧
    ∀ X : P, (VZProdCatOf.toProd (C := C) (D := D)).obj X = (p₁ X, p₂ X)
theorem vzprodcat_built {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] :
    VZIsProdCatOf (C × D) C D (fstOf (β := D)) (sndOf (α := C)) := ⟨rfl, rfl, fun _ => rfl⟩
abbrev VZProdHomFstOf {P C D : Type} [Leanify.Types.SmallCategory P] [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] [VZProdCatOf C D P] {X Y : P} (f : X ⟶ Y) :
    ((VZProdCatOf.toProd (C := C) (D := D)).obj X).1 ⟶ ((VZProdCatOf.toProd (C := C) (D := D)).obj Y).1 :=
  ((VZProdCatOf.toProd (C := C) (D := D)).map f).1
abbrev VZProdHomSndOf {P C D : Type} [Leanify.Types.SmallCategory P] [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] [VZProdCatOf C D P] {X Y : P} (f : X ⟶ Y) :
    ((VZProdCatOf.toProd (C := C) (D := D)).obj X).2 ⟶ ((VZProdCatOf.toProd (C := C) (D := D)).obj Y).2 :=
  ((VZProdCatOf.toProd (C := C) (D := D)).map f).2
abbrev VZProdHomPairOf {P C D : Type} [Leanify.Types.SmallCategory P] [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] [VZProdCatOf C D P] {a a' : C} {b b' : D} (f : a ⟶ a') (g : b ⟶ b') :
    (VZProdCatOf.ofProd (P := P)).obj (a, b) ⟶ (VZProdCatOf.ofProd (P := P)).obj (a', b') :=
  (VZProdCatOf.ofProd (P := P)).map (X := (a, b)) (Y := (a', b')) (f, g)
abbrev VZFunctorProdOf {P Q A B C D : Type} [Leanify.Types.SmallCategory P] [Leanify.Types.SmallCategory Q] [Leanify.Types.SmallCategory A] [Leanify.Types.SmallCategory B] [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] [VZProdCatOf A B P] [VZProdCatOf C D Q] (F : UFunctorOf A C) (G : UFunctorOf B D) : UFunctorOf P Q :=
  CategoryTheory.Functor.comp VZProdCatOf.toProd (CategoryTheory.Functor.comp (CategoryTheory.Functor.prod F G) VZProdCatOf.ofProd)
abbrev VZFunctorPairOf {P C D A : Type} [Leanify.Types.SmallCategory P] [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] [Leanify.Types.SmallCategory A] [VZProdCatOf C D P] (F : UFunctorOf A C) (G : UFunctorOf A D) : UFunctorOf A P :=
  CategoryTheory.Functor.comp (CategoryTheory.Functor.prod' F G) VZProdCatOf.ofProd
abbrev VZProdFstFunctorOf {P C D : Type} [Leanify.Types.SmallCategory P] [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] [VZProdCatOf C D P] (_ : Set P) : UFunctorOf P C :=
  CategoryTheory.Functor.comp (VZProdCatOf.toProd (C := C) (D := D)) (CategoryTheory.Prod.fst C D)
abbrev VZProdSndFunctorOf {P C D : Type} [Leanify.Types.SmallCategory P] [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] [VZProdCatOf C D P] (_ : Set P) : UFunctorOf P D :=
  CategoryTheory.Functor.comp (VZProdCatOf.toProd (C := C) (D := D)) (CategoryTheory.Prod.snd C D)
abbrev VZDiagFunctorOf {P C : Type} [Leanify.Types.SmallCategory P] [Leanify.Types.SmallCategory C] [VZProdCatOf C C P] (_ : Set C) : UFunctorOf C P :=
  CategoryTheory.Functor.comp (CategoryTheory.Functor.diag C) VZProdCatOf.ofProd
abbrev VZLeftAssocTensorOf {P C Q : Type} [Leanify.Types.SmallCategory P] [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory Q] [CategoryTheory.MonoidalCategory C] [VZProdCatOf C Q P] [VZProdCatOf C C Q] (_ : Set P) : UFunctorOf P C :=
  CategoryTheory.Functor.comp (VZProdCatOf.toProd (C := C) (D := Q) (P := P))
    (CategoryTheory.Functor.comp (CategoryTheory.Functor.prod (CategoryTheory.Functor.id C) (VZProdCatOf.toProd (C := C) (D := C) (P := Q))) (CategoryTheory.MonoidalCategory.leftAssocTensor C))
abbrev VZRightAssocTensorOf {P C Q : Type} [Leanify.Types.SmallCategory P] [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory Q] [CategoryTheory.MonoidalCategory C] [VZProdCatOf C Q P] [VZProdCatOf C C Q] (_ : Set P) : UFunctorOf P C :=
  CategoryTheory.Functor.comp (VZProdCatOf.toProd (C := C) (D := Q) (P := P))
    (CategoryTheory.Functor.comp (CategoryTheory.Functor.prod (CategoryTheory.Functor.id C) (VZProdCatOf.toProd (C := C) (D := C) (P := Q))) (CategoryTheory.MonoidalCategory.rightAssocTensor C))
/-- LZ: the schemes (Mathlib `AlgebraicGeometry.Scheme`), a sort of the vocabulary in `Type 1`: a large
category, whose objects the article binds (`Let $X$ be a scheme.`). -/
abbrev LZSchemeOf : Type 1 := AlgebraicGeometry.Scheme.{0}
/-- LZ: the category of schemes, as a category of the vocabulary (its morphisms in `Type`). -/
instance LZSchemeCat : SmallCategory.{1} LZSchemeOf where
  toCategory := inferInstanceAs (CategoryTheory.Category.{0} AlgebraicGeometry.Scheme.{0})
abbrev LZSchemeIsAffineOf (X : LZSchemeOf) : Prop := AlgebraicGeometry.IsAffine X
abbrev LZSchemeIsIntegralOf (X : LZSchemeOf) : Prop := AlgebraicGeometry.IsIntegral X
abbrev LZSchemeIsReducedOf (X : LZSchemeOf) : Prop := AlgebraicGeometry.IsReduced X
abbrev LZSchemeIsLocallyNoetherianOf (X : LZSchemeOf) : Prop := AlgebraicGeometry.IsLocallyNoetherian X
abbrev LZSchemeIsNoetherianOf (X : LZSchemeOf) : Prop := AlgebraicGeometry.IsNoetherian X
abbrev LZSchemeIsLocallyArtinianOf (X : LZSchemeOf) : Prop := AlgebraicGeometry.IsLocallyArtinian X
abbrev LZSchemeIsArtinianSchemeOf (X : LZSchemeOf) : Prop := AlgebraicGeometry.IsArtinianScheme X
abbrev LZSchemeIsQuasiAffineOf (X : LZSchemeOf) : Prop := AlgebraicGeometry.Scheme.IsQuasiAffine X
abbrev LZSchemeIsSeparatedOf (X : LZSchemeOf) : Prop := AlgebraicGeometry.Scheme.IsSeparated X
abbrev LZIsProperOf {X Y : LZSchemeOf} (f : X ⟶ Y) : Prop := AlgebraicGeometry.IsProper f
abbrev LZQuasiCompactOf {X Y : LZSchemeOf} (f : X ⟶ Y) : Prop := AlgebraicGeometry.QuasiCompact f
abbrev LZQuasiSeparatedOf {X Y : LZSchemeOf} (f : X ⟶ Y) : Prop := AlgebraicGeometry.QuasiSeparated f
abbrev LZIsSeparatedOf {X Y : LZSchemeOf} (f : X ⟶ Y) : Prop := AlgebraicGeometry.IsSeparated f
abbrev LZIsAffineHomOf {X Y : LZSchemeOf} (f : X ⟶ Y) : Prop := AlgebraicGeometry.IsAffineHom f
abbrev LZFlatOf {X Y : LZSchemeOf} (f : X ⟶ Y) : Prop := AlgebraicGeometry.Flat f
abbrev LZEtaleOf {X Y : LZSchemeOf} (f : X ⟶ Y) : Prop := AlgebraicGeometry.Etale f
abbrev LZSmoothOf {X Y : LZSchemeOf} (f : X ⟶ Y) : Prop := AlgebraicGeometry.Smooth f
abbrev LZIsFiniteOf {X Y : LZSchemeOf} (f : X ⟶ Y) : Prop := AlgebraicGeometry.IsFinite f
abbrev LZIsIntegralHomOf {X Y : LZSchemeOf} (f : X ⟶ Y) : Prop := AlgebraicGeometry.IsIntegralHom f
abbrev LZSurjectiveOf {X Y : LZSchemeOf} (f : X ⟶ Y) : Prop := AlgebraicGeometry.Surjective f
abbrev LZIsDominantOf {X Y : LZSchemeOf} (f : X ⟶ Y) : Prop := AlgebraicGeometry.IsDominant f
abbrev LZIsClosedImmersionOf {X Y : LZSchemeOf} (f : X ⟶ Y) : Prop := AlgebraicGeometry.IsClosedImmersion f
abbrev LZIsOpenImmersionOf {X Y : LZSchemeOf} (f : X ⟶ Y) : Prop := AlgebraicGeometry.IsOpenImmersion f
abbrev LZIsImmersionOf {X Y : LZSchemeOf} (f : X ⟶ Y) : Prop := AlgebraicGeometry.IsImmersion f
abbrev LZIsPreimmersionOf {X Y : LZSchemeOf} (f : X ⟶ Y) : Prop := AlgebraicGeometry.IsPreimmersion f
abbrev LZLocallyOfFiniteTypeOf {X Y : LZSchemeOf} (f : X ⟶ Y) : Prop := AlgebraicGeometry.LocallyOfFiniteType f
abbrev LZLocallyOfFinitePresentationOf {X Y : LZSchemeOf} (f : X ⟶ Y) : Prop := AlgebraicGeometry.LocallyOfFinitePresentation f
abbrev LZUniversallyClosedOf {X Y : LZSchemeOf} (f : X ⟶ Y) : Prop := AlgebraicGeometry.UniversallyClosed f
abbrev LZUniversallyOpenOf {X Y : LZSchemeOf} (f : X ⟶ Y) : Prop := AlgebraicGeometry.UniversallyOpen f
abbrev LZUniversallyInjectiveOf {X Y : LZSchemeOf} (f : X ⟶ Y) : Prop := AlgebraicGeometry.UniversallyInjective f
abbrev LZFormallyUnramifiedOf {X Y : LZSchemeOf} (f : X ⟶ Y) : Prop := AlgebraicGeometry.FormallyUnramified f
abbrev LZWeaklyEtaleOf {X Y : LZSchemeOf} (f : X ⟶ Y) : Prop := AlgebraicGeometry.WeaklyEtale f
abbrev LZSurjectiveOnStalksOf {X Y : LZSchemeOf} (f : X ⟶ Y) : Prop := AlgebraicGeometry.SurjectiveOnStalks f
abbrev LZLocallyQuasiFiniteOf {X Y : LZSchemeOf} (f : X ⟶ Y) : Prop := AlgebraicGeometry.LocallyQuasiFinite f
abbrev LZIsLocalIsoOf {X Y : LZSchemeOf} (f : X ⟶ Y) : Prop := AlgebraicGeometry.IsLocalIso f
abbrev LZIsSchemeTheoreticallyDominantOf {X Y : LZSchemeOf} (f : X ⟶ Y) : Prop := AlgebraicGeometry.IsSchemeTheoreticallyDominant f
/-- LZ: the spectrum of a commutative ring of the article, as a scheme (the ring named as the set of its
elements). -/
noncomputable abbrev LZSpecOf {R : Type} [CommRing R] (_ : Set R) : LZSchemeOf := AlgebraicGeometry.Spec (CommRingCat.of R)
/-- LZ: a commutative ring as an object of the category of commutative rings (Mathlib `CommRingCat`), a sort of the vocabulary in `Type 1`: a large category, whose
objects the article binds. -/
abbrev LZCommRingCatOf : Type 1 := CommRingCat.{0}
/-- LZ: the category of commutative rings, as a category of the vocabulary (its morphisms in `Type`). -/
instance LZCommRingCatCat : SmallCategory.{1} LZCommRingCatOf where
  toCategory := inferInstanceAs (CategoryTheory.Category.{0} CommRingCat.{0})
/-- LZ: a ring as an object of the category of rings (Mathlib `RingCat`), a sort of the vocabulary in `Type 1`: a large category, whose
objects the article binds. -/
abbrev LZRingCatOf : Type 1 := RingCat.{0}
/-- LZ: the category of rings, as a category of the vocabulary (its morphisms in `Type`). -/
instance LZRingCatCat : SmallCategory.{1} LZRingCatOf where
  toCategory := inferInstanceAs (CategoryTheory.Category.{0} RingCat.{0})
/-- LZ: a topological space as an object of the category of topological spaces (Mathlib `TopCat`), a sort of the vocabulary in `Type 1`: a large category, whose
objects the article binds. -/
abbrev LZTopCatOf : Type 1 := TopCat.{0}
/-- LZ: the category of topological spaces, as a category of the vocabulary (its morphisms in `Type`). -/
instance LZTopCatCat : SmallCategory.{1} LZTopCatOf where
  toCategory := inferInstanceAs (CategoryTheory.Category.{0} TopCat.{0})
/-- LZ: a group as an object of the category of groups (Mathlib `GrpCat`), a sort of the vocabulary in `Type 1`: a large category, whose
objects the article binds. -/
abbrev LZGrpCatOf : Type 1 := GrpCat.{0}
/-- LZ: the category of groups, as a category of the vocabulary (its morphisms in `Type`). -/
instance LZGrpCatCat : SmallCategory.{1} LZGrpCatOf where
  toCategory := inferInstanceAs (CategoryTheory.Category.{0} GrpCat.{0})
/-- LZ: an abelian group, written additively, as an object of the category of abelian groups (Mathlib `AddCommGrpCat`), a sort of the vocabulary in `Type 1`: a large category, whose
objects the article binds. -/
abbrev LZAddCommGrpCatOf : Type 1 := AddCommGrpCat.{0}
/-- LZ: the category of abelian groups, as a category of the vocabulary (its morphisms in `Type`). -/
instance LZAddCommGrpCatCat : SmallCategory.{1} LZAddCommGrpCatOf where
  toCategory := inferInstanceAs (CategoryTheory.Category.{0} AddCommGrpCat.{0})
/-- LZ: a simplicial set, a functor from the opposite of the simplex category to the category of types (Mathlib `SSet`), a sort of the vocabulary in `Type 1`: a large category, whose
objects the article binds. -/
abbrev LZSSetOf : Type 1 := SSet.{0}
/-- LZ: the category of simplicial sets, as a category of the vocabulary (its morphisms in `Type`). -/
instance LZSSetCat : SmallCategory.{1} LZSSetOf where
  toCategory := inferInstanceAs (CategoryTheory.Category.{0} SSet.{0})
abbrev LZKanComplexOf (X : LZSSetOf) : Prop := SSet.KanComplex X
abbrev LZQuasicategoryOf (X : LZSSetOf) : Prop := SSet.Quasicategory X
abbrev LZGeometricallyIrreducibleOf {X Y : LZSchemeOf} (f : X ⟶ Y) : Prop := AlgebraicGeometry.GeometricallyIrreducible f
abbrev LZGeometricallyIntegralOf {X Y : LZSchemeOf} (f : X ⟶ Y) : Prop := AlgebraicGeometry.GeometricallyIntegral f
abbrev LZGeometricallyConnectedOf {X Y : LZSchemeOf} (f : X ⟶ Y) : Prop := AlgebraicGeometry.GeometricallyConnected f
abbrev LZGeometricallyReducedOf {X Y : LZSchemeOf} (f : X ⟶ Y) : Prop := AlgebraicGeometry.GeometricallyReduced f
abbrev LZSchemeIsoRelOf (X Y : LZSchemeOf) : Prop := Nonempty (CategoryTheory.Iso X Y)
/-- LZ: the spectrum of an object of the category of commutative rings. -/
noncomputable abbrev LZSpecObjOf (R : LZCommRingCatOf) : LZSchemeOf := AlgebraicGeometry.Spec R
/-- LZ: the ring of global sections of a scheme, `Γ(X, ⊤)`. -/
noncomputable abbrev LZGlobalSectionsOf (X : LZSchemeOf) : LZCommRingCatOf := AlgebraicGeometry.Scheme.Γ.obj (Opposite.op X)
/-- LZ: the morphism of spectra that a morphism of commutative rings induces (in the other direction). -/
noncomputable abbrev LZSpecMapOf {R S : LZCommRingCatOf} (f : R ⟶ S) : LZSpecObjOf S ⟶ LZSpecObjOf R :=
  AlgebraicGeometry.Spec.map f
/-- LZ: the map on global sections that a morphism of schemes induces (in the other direction). -/
noncomputable abbrev LZAppTopOf {X Y : LZSchemeOf} (f : X ⟶ Y) : LZGlobalSectionsOf Y ⟶ LZGlobalSectionsOf X :=
  AlgebraicGeometry.Scheme.Γ.map f.op
/-- LZ: the Grothendieck topologies on a category of the article (Mathlib `CategoryTheory.GrothendieckTopology C`). -/
abbrev LZGrothendieckTopologyOf.{u} (C : Type u) [SmallCategory.{u} C] : Type u := CategoryTheory.GrothendieckTopology C
/-- LZ: `J` is finer than `K`: every sieve that covers for `K` covers for `J` (`K ≤ J` in Mathlib's order). -/
abbrev LZFinerOf.{u} {C : Type u} [SmallCategory.{u} C] (J K : LZGrothendieckTopologyOf C) : Prop := K ≤ J
/-- LZ: `J` is coarser than `K`: every sieve that covers for `J` covers for `K` (`J ≤ K` in Mathlib's order). -/
abbrev LZCoarserOf.{u} {C : Type u} [SmallCategory.{u} C] (J K : LZGrothendieckTopologyOf C) : Prop := J ≤ K
/-- LZ: a subcanonical Grothendieck topology: every representable presheaf is a sheaf. -/
abbrev LZSubcanonicalOf.{u} {C : Type u} [SmallCategory.{u} C] (J : LZGrothendieckTopologyOf C) : Prop :=
  CategoryTheory.GrothendieckTopology.Subcanonical J
noncomputable abbrev KSMvPSCoeffOf {α β : Type} [Ring α] (f : MvPowerSeries β α) (m : KNMultiIndex β) : α := MvPowerSeries.coeff m f
noncomputable abbrev KSMvPSConstantCoeffOf {α β : Type} [Ring α] (f : MvPowerSeries β α) : α := MvPowerSeries.constantCoeff f
noncomputable abbrev KSMvPSXOf {α β : Type} [Ring α] (i : β) (_ : Set α) : MvPowerSeries β α := MvPowerSeries.X i
noncomputable abbrev KSMvPSCOf {α β : Type} [Ring α] (a : α) (_ : Set β) : MvPowerSeries β α := MvPowerSeries.C a
noncomputable abbrev KSMvPSMonomialOf {α β : Type} [Ring α] (m : KNMultiIndex β) (a : α) : MvPowerSeries β α := MvPowerSeries.monomial m a
noncomputable abbrev KSMvPSOfPolyOf {α β : Type} [CommRing α] (p : MvPolynomial β α) : MvPowerSeries β α := (p : MvPowerSeries β α)
noncomputable abbrev KSMvPSHasSubstOf {α β : Type} [CommRing α] (f : MvPowerSeries β α) : Prop := PowerSeries.HasSubst f
noncomputable abbrev KSMvPSTruncTotalOf {α β : Type} [CommRing α] [Finite β] (f : MvPowerSeries β α) (n : ℝ) : MvPolynomial β α := MvPowerSeries.truncTotal ⌊n⌋₊ f
noncomputable abbrev KSMvPSTruncOf {α β : Type} [CommRing α] (f : MvPowerSeries β α) (m : KNMultiIndex β) : MvPolynomial β α := by classical exact MvPowerSeries.trunc α m f
noncomputable abbrev KSMvPSTruncLeOf {α β : Type} [CommRing α] (f : MvPowerSeries β α) (m : KNMultiIndex β) : MvPolynomial β α := by classical exact MvPowerSeries.trunc' α m f
noncomputable abbrev KSMvPSHomCompOf {α β : Type} [Ring α] (n : ℝ) (f : MvPowerSeries β α) : MvPowerSeries β α := MvPowerSeries.homogeneousComponent ⌊n⌋₊ f
noncomputable abbrev KSMvPSRescaleOf {α β : Type} [CommRing α] (a : β → α) (f : MvPowerSeries β α) : MvPowerSeries β α := MvPowerSeries.rescale a f
noncomputable abbrev KSPSToMvOf {α β : Type} [CommRing α] (f : PowerSeries α) (i : β) : MvPowerSeries β α := PowerSeries.toMvPowerSeries i f
noncomputable abbrev KSMvPSExpandOf {α β : Type} [CommRing α] (f : MvPowerSeries β α) (p : ℝ) : MvPowerSeries β α := if h : ⌊p⌋₊ ≠ 0 then MvPowerSeries.expand ⌊p⌋₊ h f else f
noncomputable abbrev KSMvPSIsHomogeneousOf {α β : Type} [Ring α] (n : ℝ) (f : MvPowerSeries β α) : Prop := ∃ k : ℕ, (k : ℝ) = n ∧ f.IsHomogeneous k
noncomputable abbrev KSMvPSIsWeightedHomogeneousOf {α β : Type} [Ring α] (n : ℝ) (w : β → ℝ) (f : MvPowerSeries β α) : Prop := ∃ k : ℕ, (k : ℝ) = n ∧ ∃ w' : β → ℕ, (fun i => (w' i : ℝ)) = w ∧ MvPowerSeries.IsWeightedHomogeneous w' f k
noncomputable abbrev KSMvPSWHomCompOf {α β : Type} [Ring α] (n : ℝ) (w : β → ℝ) (f : MvPowerSeries β α) : MvPowerSeries β α := MvPowerSeries.weightedHomogeneousComponent (fun i => ⌊w i⌋₊) ⌊n⌋₊ f
noncomputable abbrev KSMvPSInvOf {α β : Type} [Field α] (f : MvPowerSeries β α) : MvPowerSeries β α := f⁻¹
noncomputable abbrev KSMvPSConstantCoeffFOf {α β : Type} [Field α] (f : MvPowerSeries β α) : α := MvPowerSeries.constantCoeff f
noncomputable abbrev KSMvPSPderivOf {α β : Type} [CommRing α] (i : β) (f : MvPowerSeries β α) : MvPowerSeries β α := MvPowerSeries.pderiv i f
noncomputable abbrev KSMvPSHasGaussNormOf {α β : Type} [Ring α] (v : α → ℝ) (s : β → ℝ) (f : MvPowerSeries β α) : Prop := MvPowerSeries.HasGaussNorm v s f
noncomputable abbrev KSMvPSGaussNormOf {α β : Type} [Ring α] (v : α → ℝ) (s : β → ℝ) (f : MvPowerSeries β α) : ℝ := MvPowerSeries.gaussNorm v s f
noncomputable abbrev KSMvPSIsRestrictedOf {α β : Type} [NormedRing α] (c : β → ℝ) (f : MvPowerSeries β α) : Prop := MvPowerSeries.IsRestricted c f
/-- The element of `[0,∞]` that the model of an article takes as its default (`Vocab.typeLean`). -/
noncomputable def KSENNRealZero : ENNReal := 0
noncomputable abbrev KSENNOfRealOf (x : ℝ) : ENNReal := ENNReal.ofReal x
noncomputable abbrev KSENNAddOf (a b : ENNReal) : ENNReal := a + b
noncomputable abbrev KSENNMulOf (a b : ENNReal) : ENNReal := a * b
noncomputable abbrev KSENNLeOf (a b : ENNReal) : Prop := a ≤ b
noncomputable abbrev KSENNLtOf (a b : ENNReal) : Prop := a < b
noncomputable abbrev KSENNPowOf (a : ENNReal) (n : ℝ) : ENNReal := ENNReal.rpow a n
noncomputable abbrev KSENNTopOf : ENNReal := ⊤
noncomputable abbrev KSENNToRealOf (a : ENNReal) : ℝ := a.toReal
noncomputable abbrev KSENNHolderConjOf (q p : ENNReal) : Prop := p.HolderConjugate q
noncomputable abbrev KSENNHolderTripleOf (q r p : ENNReal) : Prop := ENNReal.HolderTriple p q r
noncomputable abbrev KSMeasureOf {α : Type} [MeasurableSpace α] (A : Set α) (μ : MeasureTheory.Measure α) : ENNReal := μ A
noncomputable abbrev KSWithDensityOf {α : Type} [MeasurableSpace α] (f : α → ENNReal) (μ : MeasureTheory.Measure α) : MeasureTheory.Measure α := μ.withDensity f
noncomputable abbrev KSLIntegralOf {α : Type} [MeasurableSpace α] (f : α → ENNReal) (μ : MeasureTheory.Measure α) : ENNReal := ∫⁻ x, f x ∂μ
noncomputable abbrev KSLAverageOf {α : Type} [MeasurableSpace α] (f : α → ENNReal) (μ : MeasureTheory.Measure α) : ENNReal := MeasureTheory.laverage μ f
noncomputable abbrev KSIntegrableOf {α : Type} [MeasurableSpace α] (X : α → ℝ) (μ : MeasureTheory.Measure α) : Prop := MeasureTheory.Integrable X μ
noncomputable abbrev KSEVarianceOf {α : Type} [MeasurableSpace α] (X : α → ℝ) (μ : MeasureTheory.Measure α) : ENNReal := ProbabilityTheory.evariance X μ
noncomputable abbrev KSHaveLebDecOf {α : Type} [MeasurableSpace α] (μ ν : MeasureTheory.Measure α) : Prop := μ.HaveLebesgueDecomposition ν
noncomputable abbrev KSRNDerivOf {α : Type} [MeasurableSpace α] (μ ν : MeasureTheory.Measure α) : α → ENNReal := μ.rnDeriv ν
noncomputable abbrev KSENormOf {α : Type} [NormedAddCommGroup α] (x : α) : ENNReal := ‖x‖ₑ
noncomputable abbrev KSEDistOf {α : Type} [MetricSpace α] (x y : α) : ENNReal := edist x y
noncomputable abbrev KSEDiamOf {α : Type} [MetricSpace α] (A : Set α) : ENNReal := Metric.ediam A
noncomputable abbrev KSEBallOf {α : Type} [MetricSpace α] (r : ENNReal) (x : α) : Set α := Metric.eball x r
noncomputable abbrev KSClosedEBallOf {α : Type} [MetricSpace α] (r : ENNReal) (x : α) : Set α := Metric.closedEBall x r
noncomputable abbrev KSInfEDistOf {α : Type} [MetricSpace α] (x : α) (A : Set α) : ENNReal := Metric.infEDist x A
noncomputable abbrev KSHausdorffEDistOf {α : Type} [MetricSpace α] (A B : Set α) : ENNReal := Metric.hausdorffEDist A B
noncomputable abbrev KSEInfSepOf {α : Type} [MetricSpace α] (A : Set α) : ENNReal := A.einfsep
/-- The element of `ℕ∞` that the model of an article takes as its default (`Vocab.typeLean`). -/
noncomputable def KSENatZero : ℕ∞ := 0
noncomputable abbrev KSENatOfRealOf (x : ℝ) : ℕ∞ := ((⌊x⌋₊ : ℕ) : ℕ∞)
noncomputable abbrev KSENatAddOf (a b : ℕ∞) : ℕ∞ := a + b
noncomputable abbrev KSENatMulOf (a b : ℕ∞) : ℕ∞ := a * b
noncomputable abbrev KSENatLeOf (a b : ℕ∞) : Prop := a ≤ b
noncomputable abbrev KSENatLtOf (a b : ℕ∞) : Prop := a < b
noncomputable abbrev KSENatTopOf : ℕ∞ := ⊤
noncomputable abbrev KSENatToRealOf (n : ℕ∞) : ℝ := (n.toNat : ℝ)
noncomputable abbrev KSEncardOf {α : Type} (A : Set α) : ℕ∞ := A.encard
noncomputable abbrev KSEMultiplicityOf {α : Type} [Monoid α] (a b : α) : ℕ∞ := emultiplicity a b
noncomputable abbrev KSPSOrderOf {α : Type} [Ring α] (f : PowerSeries α) : ℕ∞ := f.order
noncomputable abbrev KSMvPSOrderOf {α β : Type} [Ring α] (f : MvPowerSeries β α) : ℕ∞ := f.order
noncomputable abbrev KSTrailingDegreeOf {α : Type} [Ring α] (p : Polynomial α) : ℕ∞ := p.trailingDegree
noncomputable abbrev KSHeightOf {α : Type} [Preorder α] (x : α) : ℕ∞ := Order.height x
noncomputable abbrev KSCoheightOf {α : Type} [Preorder α] (x : α) : ℕ∞ := Order.coheight x
noncomputable abbrev KSGraphEDistOf {α : Type} (G : SimpleGraph α) (u v : α) : ℕ∞ := G.edist u v
noncomputable abbrev KSGraphEDiamOf {α : Type} (G : SimpleGraph α) : ℕ∞ := G.ediam
noncomputable abbrev KSGraphEccentOf {α : Type} (G : SimpleGraph α) (v : α) : ℕ∞ := G.eccent v
noncomputable abbrev KSGraphRadiusOf {α : Type} (G : SimpleGraph α) : ℕ∞ := G.radius
noncomputable abbrev KSGraphEGirthOf {α : Type} (G : SimpleGraph α) : ℕ∞ := G.egirth
noncomputable abbrev KSGraphVertexCoverNumOf {α : Type} (G : SimpleGraph α) : ℕ∞ := G.vertexCoverNum
abbrev KTNontrivialOf {α : Type} (_ : Set α) : Prop := Nontrivial α
abbrev KTNonemptyOf {α : Type} (_ : Set α) : Prop := Nonempty α
/-- `f` has a class in `L^p(μ)` (Mathlib `MeasureTheory.Lp E p μ`, as a set of classes of maps up to almost everywhere equality). -/
abbrev KTMemLpSpaceOf {α β : Type} [MeasurableSpace α] [NormedAddCommGroup β] (p : ENNReal) (μ : MeasureTheory.Measure α) (f : α → β) : Prop :=
  ∃ h : MeasureTheory.AEStronglyMeasurable f μ, MeasureTheory.AEEqFun.mk f h ∈ MeasureTheory.Lp β p μ
abbrev KTMemLpSimpleOf {α β : Type} [MeasurableSpace α] [NormedAddCommGroup β] (p : ENNReal) (μ : MeasureTheory.Measure α) (f : α → β) : Prop :=
  ∃ h : MeasureTheory.AEStronglyMeasurable f μ, ∃ hm : MeasureTheory.AEEqFun.mk f h ∈ MeasureTheory.Lp β p μ,
    (⟨_, hm⟩ : MeasureTheory.Lp β p μ) ∈ MeasureTheory.Lp.simpleFunc β p μ
abbrev KTLpNormDomOf {α β : Type} [MeasurableSpace α] [NormedAddCommGroup β] (p : ENNReal) (f : α → β) (μ : MeasureTheory.Measure α) : Prop := p ≠ 0 ∧ KTMemLpSpaceOf p μ f
noncomputable abbrev KTLpNormOf {α β : Type} [MeasurableSpace α] [NormedAddCommGroup β] (p : ENNReal) (f : α → β) (μ : MeasureTheory.Measure α) : ℝ := MeasureTheory.lpNorm f p μ
noncomputable abbrev KTELpNormOf {α β : Type} [MeasurableSpace α] [NormedAddCommGroup β] (p : ENNReal) (f : α → β) (μ : MeasureTheory.Measure α) : ENNReal := MeasureTheory.eLpNorm f p μ
noncomputable abbrev KTELpNormRealOf {α β : Type} [MeasurableSpace α] [NormedAddCommGroup β] (q : ℝ) (f : α → β) (μ : MeasureTheory.Measure α) : ENNReal := MeasureTheory.eLpNorm' f q μ
noncomputable abbrev KTELpNormEssSupOf {α β : Type} [MeasurableSpace α] [NormedAddCommGroup β] (f : α → β) (μ : MeasureTheory.Measure α) : ENNReal := MeasureTheory.eLpNormEssSup f μ
abbrev KTMemlpOf {α β : Type} [NormedAddCommGroup β] (p : ENNReal) (f : α → β) : Prop := Memℓp f p
noncomputable abbrev KTEGaugeOf {α : Type} [NormedAddCommGroup α] [NormedSpace ℝ α] (s : Set α) (x : α) : ENNReal := egauge ℝ s x
noncomputable abbrev KTSpectralRadiusOf {α β : Type} [NormedField β] [NormedRing α] [NormedAlgebra β α] (a : α) (_ : Set β) : ENNReal := spectralRadius β a
noncomputable abbrev KTENNToNNRealOf (a : ENNReal) : ℝ := (a.toNNReal : ℝ)
noncomputable abbrev KTENatCeilOf (a : ENNReal) : ℕ∞ := ENat.ceil a
noncomputable abbrev KTENatFloorOf (a : ENNReal) : ℕ∞ := ENat.floor a
abbrev KTIsSeparatedOf {α : Type} [MetricSpace α] (ε : ENNReal) (s : Set α) : Prop := Metric.IsSeparated ε s
noncomputable abbrev KTLevyProkhorovOf {α : Type} [MetricSpace α] [MeasurableSpace α] (μ ν : MeasureTheory.Measure α) : ENNReal := MeasureTheory.levyProkhorovEDist μ ν
noncomputable abbrev KTLConvolutionOf {α : Type} [MeasurableSpace α] [AddCommGroup α] (f g : α → ENNReal) (μ : MeasureTheory.Measure α) : α → ENNReal := MeasureTheory.lconvolution f g μ
noncomputable abbrev KTMLConvolutionOf {α : Type} [MeasurableSpace α] [Group α] (f g : α → ENNReal) (μ : MeasureTheory.Measure α) : α → ENNReal := MeasureTheory.mlconvolution f g μ
noncomputable abbrev KTGaussianPDFOf (m v x : ℝ) : ENNReal := ProbabilityTheory.gaussianPDF m v.toNNReal x
noncomputable abbrev KTCauchyPDFOf (m g x : ℝ) : ENNReal := ProbabilityTheory.cauchyPDF m g.toNNReal x
noncomputable abbrev KTExponentialPDFOf (r x : ℝ) : ENNReal := ProbabilityTheory.exponentialPDF r x
noncomputable abbrev KTGammaPDFOf (a r x : ℝ) : ENNReal := ProbabilityTheory.gammaPDF a r x
noncomputable abbrev KTBetaPDFOf (a c x : ℝ) : ENNReal := ProbabilityTheory.betaPDF a c x
noncomputable abbrev KTParetoPDFOf (t r x : ℝ) : ENNReal := ProbabilityTheory.paretoPDF t r x
abbrev KTPosFiniteMeasureOf {α : Type} [MeasurableSpace α] (s : Set α) (μ : MeasureTheory.Measure α) : Prop := μ s ≠ 0 ∧ μ s ≠ ⊤
noncomputable abbrev KTUniformPDFOf {α : Type} [MeasurableSpace α] (s : Set α) (μ : MeasureTheory.Measure α) (x : α) : ENNReal := MeasureTheory.pdf.uniformPDF s x μ
noncomputable abbrev KTEHolderNormOf {α β : Type} [MetricSpace α] [MetricSpace β] (r : ℝ) (f : α → β) : ENNReal := eHolderNorm r.toNNReal f
noncomputable abbrev KTMkMetricOf {α : Type} [MetricSpace α] [MeasurableSpace α] [BorelSpace α] (m : ENNReal → ENNReal) : MeasureTheory.Measure α := MeasureTheory.Measure.mkMetric m
noncomputable abbrev KTLpAddConstOf (p : ENNReal) : ENNReal := ENNReal.LpAddConst p
abbrev KTHasCoveringExponentOf {α : Type} [MetricSpace α] (d : ENNReal) (C : ℝ) (A : Set α) : Prop := Metric.HasCoveringExponent A d C
noncomputable abbrev KTTruncateToRealOf (t x : ENNReal) : ℝ := ENNReal.truncateToReal t x
noncomputable abbrev KTOscillationOf {α β : Type} [TopologicalSpace α] [MetricSpace β] (f : α → β) (x : α) : ENNReal := oscillation f x
noncomputable abbrev KTOscillationWithinOf {α β : Type} [TopologicalSpace α] [MetricSpace β] (f : α → β) (D : Set α) (x : α) : ENNReal := oscillationWithin f D x
noncomputable abbrev KTConjExponentOf (p : ENNReal) : ENNReal := p.conjExponent
noncomputable abbrev KTRingKrullDimOf {α : Type} [CommRing α] (_ : Set α) : ℕ∞ := (ringKrullDim α).unbotD 0
noncomputable abbrev KTOrderKrullDimOf {α : Type} [Preorder α] (_ : Set α) : ℕ∞ := (Order.krullDim α).unbotD 0
noncomputable abbrev KTTopKrullDimOf {α : Type} [TopologicalSpace α] (_ : Set α) : ℕ∞ := (topologicalKrullDim α).unbotD 0
noncomputable abbrev KTModuleLengthOf {α β : Type} [Ring β] [AddCommGroup α] [Module β α] (_ : Set α) : ℕ∞ := Module.length β α
noncomputable abbrev KTSupportDimOf {α β : Type} [CommRing β] [AddCommGroup α] [Module β α] (_ : Set α) : ℕ∞ := (Module.supportDim β α).unbotD 0
abbrev KTAnalyticAtOf {α β : Type} [NontriviallyNormedField α] [NormedAddCommGroup β] [NormedSpace α β] (f : α → β) (z : α) : Prop := AnalyticAt α f z
noncomputable abbrev KTAnalyticOrderAtOf {α β : Type} [NontriviallyNormedField α] [NormedAddCommGroup β] [NormedSpace α β] (f : α → β) (z : α) : ℕ∞ := analyticOrderAt f z
noncomputable abbrev KTRingOrdOf {α : Type} [Ring α] (x : α) : ℕ∞ := Ring.ord α x
noncomputable abbrev KTGenEigenspaceOf {M R : Type} [CommRing R] [AddCommGroup M] [Module R M] (k : ℕ∞) (f : M → M) (μ : R) : Set M :=
  XAt (F := Module.End R M) f (fun ψ => (ψ.genEigenspace μ k : Set M)) ∅
noncomputable abbrev KTGenEigenrangeOf {M R : Type} [CommRing R] [AddCommGroup M] [Module R M] (k : ℕ∞) (f : M → M) (μ : R) : Set M :=
  XAt (F := Module.End R M) f (fun ψ => (ψ.genEigenrange μ k : Set M)) ∅
abbrev KTHasUnifEigenvalueOf {M R : Type} [CommRing R] [AddCommGroup M] [Module R M] (k : ℕ∞) (μ : R) (f : M → M) : Prop :=
  XAt (F := Module.End R M) f (fun ψ => ψ.HasUnifEigenvalue μ k) False
noncomputable abbrev KTCoveringNumberOf {α : Type} [MetricSpace α] (A : Set α) (ε : ℝ) : ℕ∞ := Metric.coveringNumber ε.toNNReal A
noncomputable abbrev KTExtCoveringNumberOf {α : Type} [MetricSpace α] (A : Set α) (ε : ℝ) : ℕ∞ := Metric.externalCoveringNumber ε.toNNReal A
noncomputable abbrev KTPackingNumberOf {α : Type} [MetricSpace α] (A : Set α) (ε : ℝ) : ℕ∞ := Metric.packingNumber ε.toNNReal A
noncomputable abbrev KTChainHeightOf {α : Type} (s : Set α) (r : α → α → Prop) : ℕ∞ := s.chainHeight r
noncomputable abbrev KTMinOrderOf {α : Type} [Monoid α] (_ : Set α) : ℕ∞ := Monoid.minOrder α
noncomputable abbrev KTAddMinOrderOf {α : Type} [AddMonoid α] (_ : Set α) : ℕ∞ := AddMonoid.minOrder α
noncomputable abbrev KTGraphBallOf {α : Type} (r : ℕ∞) (v : α) (G : SimpleGraph α) : Set α := G.ball v r
noncomputable abbrev KTMatrixERankOf {α β : Type} [Ring α] (A : Matrix β β α) : ℕ∞ := A.eRank
abbrev KTContDiffAtOf (E F K : Type) [NontriviallyNormedField K] [NormedAddCommGroup E] [NormedSpace K E] [NormedAddCommGroup F] [NormedSpace K F] (n : ℕ∞) (x : E) (f : E → F) : Prop := ContDiffAt K (n : WithTop ℕ∞) f x
abbrev KTContDiffWithinAtOf (E F K : Type) [NontriviallyNormedField K] [NormedAddCommGroup E] [NormedSpace K E] [NormedAddCommGroup F] [NormedSpace K F] (n : ℕ∞) (s : Set E) (x : E) (f : E → F) : Prop := ContDiffWithinAt K (n : WithTop ℕ∞) f s x
noncomputable abbrev KTPSSubstOf {α β : Type} [CommRing α] (a : MvPowerSeries β α) (f : PowerSeries α) : MvPowerSeries β α := PowerSeries.subst a f
noncomputable abbrev KTMvPSWeightedOrderOf {α β : Type} [Ring α] (f : MvPowerSeries β α) (w : β → ℝ) : ℕ∞ := MvPowerSeries.weightedOrder (fun i => ⌊w i⌋₊) f
abbrev KTIsRingEndOf {α : Type} [CommRing α] (φ : α → α) : Prop := ∃ g : α →+* α, ⇑g = φ
noncomputable abbrev KTMvPSMapOf {α β : Type} [CommRing α] (φ : α → α) (f : MvPowerSeries β α) : MvPowerSeries β α := by
  classical exact if h : ∃ g : α →+* α, ⇑g = φ then MvPowerSeries.map (Classical.choose h) f else f
/-- A category `O` that is the slice category of a category `C` over an object `base`, given by
functors to and from Mathlib's `Over base`. The reading binds `C/X` as a type of the article with this
class (`Doc.newSlice`), and the translator states it as `Over X` itself (`oyover_built`), where the
base is `X` and the functors are identities. -/
class OYOverOf (C : Type) [Leanify.Types.SmallCategory C] (O : Type) [Leanify.Types.SmallCategory O] where
  base : C
  toOver : CategoryTheory.Functor O (CategoryTheory.Over base)
  ofOver : CategoryTheory.Functor (CategoryTheory.Over base) O
/-- The coslice category of `C` under an object `base` (Mathlib's `Under base`), as `OYOverOf`. -/
class OYUnderOf (C : Type) [Leanify.Types.SmallCategory C] (O : Type) [Leanify.Types.SmallCategory O] where
  base : C
  toUnder : CategoryTheory.Functor O (CategoryTheory.Under base)
  ofUnder : CategoryTheory.Functor (CategoryTheory.Under base) O
/-- Mathlib's slice category of a small category is small. -/
instance OYSmallOver {C : Type} [Leanify.Types.SmallCategory C] (X : C) : Leanify.Types.SmallCategory (CategoryTheory.Over X) where
  toCategory := inferInstance
instance OYSmallUnder {C : Type} [Leanify.Types.SmallCategory C] (X : C) : Leanify.Types.SmallCategory (CategoryTheory.Under X) where
  toCategory := inferInstance
/-- Mathlib's `Over X` is the slice category over `X`. -/
@[reducible] instance OYOverOf.instOver {C : Type} [Leanify.Types.SmallCategory C] (X : C) : OYOverOf C (CategoryTheory.Over X) :=
  ⟨X, CategoryTheory.Functor.id _, CategoryTheory.Functor.id _⟩
@[reducible] instance OYUnderOf.instUnder {C : Type} [Leanify.Types.SmallCategory C] (X : C) : OYUnderOf C (CategoryTheory.Under X) :=
  ⟨X, CategoryTheory.Functor.id _, CategoryTheory.Functor.id _⟩
/-- The type `O` is the slice category of `C` over `X`: its base is `X`, and its functors to and from
`Over X` are inverse to each other. -/
abbrev OYIsOverOf (O C : Type) [Leanify.Types.SmallCategory O] [Leanify.Types.SmallCategory C] [OYOverOf C O] (X : C) : Prop :=
  OYOverOf.base (C := C) (O := O) = X ∧ CategoryTheory.Functor.comp (OYOverOf.ofOver (C := C) (O := O)) OYOverOf.toOver = CategoryTheory.Functor.id _ ∧
    CategoryTheory.Functor.comp (OYOverOf.toOver (C := C) (O := O)) OYOverOf.ofOver = CategoryTheory.Functor.id _
abbrev OYIsUnderOf (O C : Type) [Leanify.Types.SmallCategory O] [Leanify.Types.SmallCategory C] [OYUnderOf C O] (X : C) : Prop :=
  OYUnderOf.base (C := C) (O := O) = X ∧ CategoryTheory.Functor.comp (OYUnderOf.ofUnder (C := C) (O := O)) OYUnderOf.toUnder = CategoryTheory.Functor.id _ ∧
    CategoryTheory.Functor.comp (OYUnderOf.toUnder (C := C) (O := O)) OYUnderOf.ofUnder = CategoryTheory.Functor.id _
theorem oyover_built {C : Type} [Leanify.Types.SmallCategory C] (X : C) : OYIsOverOf (CategoryTheory.Over X) C X := ⟨rfl, rfl, rfl⟩
theorem oyunder_built {C : Type} [Leanify.Types.SmallCategory C] (X : C) : OYIsUnderOf (CategoryTheory.Under X) C X := ⟨rfl, rfl, rfl⟩
/-- The slice category over `X` as the one over `Y`, where `X = Y` (the identity functor where they are the same
object): the functors between slice categories of the article move along the equation of their bases. -/
def OYOverCast {C : Type} [CategoryTheory.Category C] {X Y : C} (h : X = Y) : CategoryTheory.Functor (CategoryTheory.Over X) (CategoryTheory.Over Y) := by
  subst h; exact CategoryTheory.Functor.id _
def OYUnderCast {C : Type} [CategoryTheory.Category C] {X Y : C} (h : X = Y) : CategoryTheory.Functor (CategoryTheory.Under X) (CategoryTheory.Under Y) := by
  subst h; exact CategoryTheory.Functor.id _
@[simp] theorem OYOverCast_rfl {C : Type} [CategoryTheory.Category C] (X : C) : OYOverCast (rfl : X = X) = CategoryTheory.Functor.id _ := rfl
@[simp] theorem OYUnderCast_rfl {C : Type} [CategoryTheory.Category C] (X : C) : OYUnderCast (rfl : X = X) = CategoryTheory.Functor.id _ := rfl
/-- What the classes are at Mathlib's slice categories: the base and the identity functors (for the proofs of
claims, which the translator states for `Over X`). -/
@[simp] theorem OYOverOf.base_over {C : Type} [Leanify.Types.SmallCategory C] (X : C) : OYOverOf.base (C := C) (O := CategoryTheory.Over X) = X := rfl
@[simp] theorem OYOverOf.toOver_over {C : Type} [Leanify.Types.SmallCategory C] (X : C) : OYOverOf.toOver (C := C) (O := CategoryTheory.Over X) = CategoryTheory.Functor.id _ := rfl
@[simp] theorem OYOverOf.ofOver_over {C : Type} [Leanify.Types.SmallCategory C] (X : C) : OYOverOf.ofOver (C := C) (O := CategoryTheory.Over X) = CategoryTheory.Functor.id _ := rfl
@[simp] theorem OYUnderOf.base_under {C : Type} [Leanify.Types.SmallCategory C] (X : C) : OYUnderOf.base (C := C) (O := CategoryTheory.Under X) = X := rfl
@[simp] theorem OYUnderOf.toUnder_under {C : Type} [Leanify.Types.SmallCategory C] (X : C) : OYUnderOf.toUnder (C := C) (O := CategoryTheory.Under X) = CategoryTheory.Functor.id _ := rfl
@[simp] theorem OYUnderOf.ofUnder_under {C : Type} [Leanify.Types.SmallCategory C] (X : C) : OYUnderOf.ofUnder (C := C) (O := CategoryTheory.Under X) = CategoryTheory.Functor.id _ := rfl
abbrev OYOverForgetOf {O C : Type} [Leanify.Types.SmallCategory O] [Leanify.Types.SmallCategory C] [Leanify.Types.OYOverOf C O] (_ : Set O) : Leanify.Types.UFunctorOf O C := (CategoryTheory.Functor.comp (OYOverOf.toOver (C := C) (O := O)) (CategoryTheory.Over.forget _))
abbrev OYUnderForgetOf {O C : Type} [Leanify.Types.SmallCategory O] [Leanify.Types.SmallCategory C] [Leanify.Types.OYUnderOf C O] (_ : Set O) : Leanify.Types.UFunctorOf O C := (CategoryTheory.Functor.comp (OYUnderOf.toUnder (C := C) (O := O)) (CategoryTheory.Under.forget _))
abbrev OYOverMapDomOf {O1 O2 C : Type} [Leanify.Types.SmallCategory O1] [Leanify.Types.SmallCategory O2] [Leanify.Types.SmallCategory C] [Leanify.Types.OYOverOf C O1] [Leanify.Types.OYOverOf C O2] {X Y : C} (_f : X ⟶ Y) (_ : Set O1) (_ : Set O2) : Prop := (OYOverOf.base (C := C) (O := O1)) = X ∧ (OYOverOf.base (C := C) (O := O2)) = Y
open Classical in
noncomputable abbrev OYOverMapOf {O1 O2 C : Type} [Leanify.Types.SmallCategory O1] [Leanify.Types.SmallCategory O2] [Leanify.Types.SmallCategory C] [Leanify.Types.OYOverOf C O1] [Leanify.Types.OYOverOf C O2] {X Y : C} (f : X ⟶ Y) (_ : Set O1) (_ : Set O2) : Leanify.Types.UFunctorOf O1 O2 :=
  if h : (OYOverOf.base (C := C) (O := O1)) = X ∧ (OYOverOf.base (C := C) (O := O2)) = Y then (CategoryTheory.Functor.comp (OYOverOf.toOver (C := C) (O := O1)) (CategoryTheory.Functor.comp (OYOverCast h.1) (CategoryTheory.Functor.comp (CategoryTheory.Over.map f) (CategoryTheory.Functor.comp (OYOverCast h.2.symm) (OYOverOf.ofOver (C := C) (O := O2))))))
  else (CategoryTheory.Functor.const O1).obj ((OYOverOf.ofOver (C := C) (O := O2)).obj (CategoryTheory.Over.mk (CategoryTheory.CategoryStruct.id (OYOverOf.base (C := C) (O := O2)))))
abbrev OYUnderMapDomOf {O1 O2 C : Type} [Leanify.Types.SmallCategory O1] [Leanify.Types.SmallCategory O2] [Leanify.Types.SmallCategory C] [Leanify.Types.OYUnderOf C O1] [Leanify.Types.OYUnderOf C O2] {X Y : C} (_f : X ⟶ Y) (_ : Set O1) (_ : Set O2) : Prop := (OYUnderOf.base (C := C) (O := O1)) = Y ∧ (OYUnderOf.base (C := C) (O := O2)) = X
open Classical in
noncomputable abbrev OYUnderMapOf {O1 O2 C : Type} [Leanify.Types.SmallCategory O1] [Leanify.Types.SmallCategory O2] [Leanify.Types.SmallCategory C] [Leanify.Types.OYUnderOf C O1] [Leanify.Types.OYUnderOf C O2] {X Y : C} (f : X ⟶ Y) (_ : Set O1) (_ : Set O2) : Leanify.Types.UFunctorOf O1 O2 :=
  if h : (OYUnderOf.base (C := C) (O := O1)) = Y ∧ (OYUnderOf.base (C := C) (O := O2)) = X then (CategoryTheory.Functor.comp (OYUnderOf.toUnder (C := C) (O := O1)) (CategoryTheory.Functor.comp (OYUnderCast h.1) (CategoryTheory.Functor.comp (CategoryTheory.Under.map f) (CategoryTheory.Functor.comp (OYUnderCast h.2.symm) (OYUnderOf.ofUnder (C := C) (O := O2))))))
  else (CategoryTheory.Functor.const O1).obj ((OYUnderOf.ofUnder (C := C) (O := O2)).obj (CategoryTheory.Under.mk (CategoryTheory.CategoryStruct.id (OYUnderOf.base (C := C) (O := O2)))))
abbrev OYOverPullbackDomOf {O1 O2 C : Type} [Leanify.Types.SmallCategory O1] [Leanify.Types.SmallCategory O2] [Leanify.Types.SmallCategory C] [Leanify.Types.OYOverOf C O1] [Leanify.Types.OYOverOf C O2] [CategoryTheory.Limits.HasPullbacks C] {X Y : C} (_f : X ⟶ Y) (_ : Set O1) (_ : Set O2) : Prop := (OYOverOf.base (C := C) (O := O1)) = Y ∧ (OYOverOf.base (C := C) (O := O2)) = X
open Classical in
noncomputable abbrev OYOverPullbackOf {O1 O2 C : Type} [Leanify.Types.SmallCategory O1] [Leanify.Types.SmallCategory O2] [Leanify.Types.SmallCategory C] [Leanify.Types.OYOverOf C O1] [Leanify.Types.OYOverOf C O2] [CategoryTheory.Limits.HasPullbacks C] {X Y : C} (f : X ⟶ Y) (_ : Set O1) (_ : Set O2) : Leanify.Types.UFunctorOf O1 O2 :=
  if h : (OYOverOf.base (C := C) (O := O1)) = Y ∧ (OYOverOf.base (C := C) (O := O2)) = X then (CategoryTheory.Functor.comp (OYOverOf.toOver (C := C) (O := O1)) (CategoryTheory.Functor.comp (OYOverCast h.1) (CategoryTheory.Functor.comp (CategoryTheory.Over.pullback f) (CategoryTheory.Functor.comp (OYOverCast h.2.symm) (OYOverOf.ofOver (C := C) (O := O2))))))
  else (CategoryTheory.Functor.const O1).obj ((OYOverOf.ofOver (C := C) (O := O2)).obj (CategoryTheory.Over.mk (CategoryTheory.CategoryStruct.id (OYOverOf.base (C := C) (O := O2)))))
abbrev OYUnderPushoutDomOf {O1 O2 C : Type} [Leanify.Types.SmallCategory O1] [Leanify.Types.SmallCategory O2] [Leanify.Types.SmallCategory C] [Leanify.Types.OYUnderOf C O1] [Leanify.Types.OYUnderOf C O2] [CategoryTheory.Limits.HasPushouts C] {X Y : C} (_f : X ⟶ Y) (_ : Set O1) (_ : Set O2) : Prop := (OYUnderOf.base (C := C) (O := O1)) = X ∧ (OYUnderOf.base (C := C) (O := O2)) = Y
open Classical in
noncomputable abbrev OYUnderPushoutOf {O1 O2 C : Type} [Leanify.Types.SmallCategory O1] [Leanify.Types.SmallCategory O2] [Leanify.Types.SmallCategory C] [Leanify.Types.OYUnderOf C O1] [Leanify.Types.OYUnderOf C O2] [CategoryTheory.Limits.HasPushouts C] {X Y : C} (f : X ⟶ Y) (_ : Set O1) (_ : Set O2) : Leanify.Types.UFunctorOf O1 O2 :=
  if h : (OYUnderOf.base (C := C) (O := O1)) = X ∧ (OYUnderOf.base (C := C) (O := O2)) = Y then (CategoryTheory.Functor.comp (OYUnderOf.toUnder (C := C) (O := O1)) (CategoryTheory.Functor.comp (OYUnderCast h.1) (CategoryTheory.Functor.comp (CategoryTheory.Under.pushout f) (CategoryTheory.Functor.comp (OYUnderCast h.2.symm) (OYUnderOf.ofUnder (C := C) (O := O2))))))
  else (CategoryTheory.Functor.const O1).obj ((OYUnderOf.ofUnder (C := C) (O := O2)).obj (CategoryTheory.Under.mk (CategoryTheory.CategoryStruct.id (OYUnderOf.base (C := C) (O := O2)))))
abbrev OYOverPostDomOf {O1 O2 C D : Type} [Leanify.Types.SmallCategory O1] [Leanify.Types.SmallCategory O2] [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] [Leanify.Types.OYOverOf C O1] [Leanify.Types.OYOverOf D O2] (F : Leanify.Types.UFunctorOf C D) (_ : Set O1) (_ : Set O2) : Prop := F.obj (OYOverOf.base (C := C) (O := O1)) = (OYOverOf.base (C := D) (O := O2))
open Classical in
noncomputable abbrev OYOverPostOf {O1 O2 C D : Type} [Leanify.Types.SmallCategory O1] [Leanify.Types.SmallCategory O2] [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] [Leanify.Types.OYOverOf C O1] [Leanify.Types.OYOverOf D O2] (F : Leanify.Types.UFunctorOf C D) (_ : Set O1) (_ : Set O2) : Leanify.Types.UFunctorOf O1 O2 :=
  if h : F.obj (OYOverOf.base (C := C) (O := O1)) = (OYOverOf.base (C := D) (O := O2)) then (CategoryTheory.Functor.comp (OYOverOf.toOver (C := C) (O := O1)) (CategoryTheory.Functor.comp (CategoryTheory.Over.post F) (CategoryTheory.Functor.comp (OYOverCast h) (OYOverOf.ofOver (C := D) (O := O2)))))
  else (CategoryTheory.Functor.const O1).obj ((OYOverOf.ofOver (C := D) (O := O2)).obj (CategoryTheory.Over.mk (CategoryTheory.CategoryStruct.id (OYOverOf.base (C := D) (O := O2)))))
abbrev OYUnderPostDomOf {O1 O2 C D : Type} [Leanify.Types.SmallCategory O1] [Leanify.Types.SmallCategory O2] [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] [Leanify.Types.OYUnderOf C O1] [Leanify.Types.OYUnderOf D O2] (F : Leanify.Types.UFunctorOf C D) (_ : Set O1) (_ : Set O2) : Prop := F.obj (OYUnderOf.base (C := C) (O := O1)) = (OYUnderOf.base (C := D) (O := O2))
open Classical in
noncomputable abbrev OYUnderPostOf {O1 O2 C D : Type} [Leanify.Types.SmallCategory O1] [Leanify.Types.SmallCategory O2] [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] [Leanify.Types.OYUnderOf C O1] [Leanify.Types.OYUnderOf D O2] (F : Leanify.Types.UFunctorOf C D) (_ : Set O1) (_ : Set O2) : Leanify.Types.UFunctorOf O1 O2 :=
  if h : F.obj (OYUnderOf.base (C := C) (O := O1)) = (OYUnderOf.base (C := D) (O := O2)) then (CategoryTheory.Functor.comp (OYUnderOf.toUnder (C := C) (O := O1)) (CategoryTheory.Functor.comp (CategoryTheory.Under.post F) (CategoryTheory.Functor.comp (OYUnderCast h) (OYUnderOf.ofUnder (C := D) (O := O2)))))
  else (CategoryTheory.Functor.const O1).obj ((OYUnderOf.ofUnder (C := D) (O := O2)).obj (CategoryTheory.Under.mk (CategoryTheory.CategoryStruct.id (OYUnderOf.base (C := D) (O := O2)))))
noncomputable abbrev OYOverStarOf {O C : Type} [Leanify.Types.SmallCategory O] [Leanify.Types.SmallCategory C] [Leanify.Types.OYOverOf C O] [CategoryTheory.Limits.HasBinaryProducts C] (_ : Set O) : Leanify.Types.UFunctorOf C O := (CategoryTheory.Functor.comp (CategoryTheory.Over.star (OYOverOf.base (C := C) (O := O))) (OYOverOf.ofOver (C := C) (O := O)))
noncomputable abbrev OYUnderCostarOf {O C : Type} [Leanify.Types.SmallCategory O] [Leanify.Types.SmallCategory C] [Leanify.Types.OYUnderOf C O] [CategoryTheory.Limits.HasBinaryCoproducts C] (_ : Set O) : Leanify.Types.UFunctorOf C O := (CategoryTheory.Functor.comp (CategoryTheory.Under.costar (OYUnderOf.base (C := C) (O := O))) (OYUnderOf.ofUnder (C := C) (O := O)))
abbrev OYOverMorPropOf {O C : Type} [Leanify.Types.SmallCategory O] [Leanify.Types.SmallCategory C] [Leanify.Types.OYOverOf C O] (_ : Set O) (W : Set (Leanify.Types.ArrowsOf C)) : Set (Leanify.Types.ArrowsOf O) := fun g => (Leanify.Types.UMorphismPropertyOf W).over ((OYOverOf.toOver (C := C) (O := O)).map g.2.2)
abbrev OYUnderMorPropOf {O C : Type} [Leanify.Types.SmallCategory O] [Leanify.Types.SmallCategory C] [Leanify.Types.OYUnderOf C O] (_ : Set O) (W : Set (Leanify.Types.ArrowsOf C)) : Set (Leanify.Types.ArrowsOf O) := fun g => (Leanify.Types.UMorphismPropertyOf W).under ((OYUnderOf.toUnder (C := C) (O := O)).map g.2.2)
abbrev OYPseudoEqualOf {O C : Type} [Leanify.Types.SmallCategory O] [Leanify.Types.SmallCategory C] [Leanify.Types.OYOverOf C O] [CategoryTheory.Abelian C] (A B : O) : Prop := CategoryTheory.Abelian.PseudoEqual (OYOverOf.base (C := C) (O := O)) ((OYOverOf.toOver (C := C) (O := O)).obj A) ((OYOverOf.toOver (C := C) (O := O)).obj B)
/-- A category `A` that is the arrow category of a category `C`, given by functors to and from Mathlib's
`Arrow C`. The reading binds `\mathrm{Arr}(C)` as a type of the article with this class (`Doc.newBuilt`,
role `built:Arr`), and the translator states it as `Arrow C` itself (`oxarrow_built`), where the functors
are identities. -/
class OXArrowOf (C : Type) [Leanify.Types.SmallCategory C] (A : Type) [Leanify.Types.SmallCategory A] where
  toArrow : CategoryTheory.Functor A (CategoryTheory.Arrow C)
  ofArrow : CategoryTheory.Functor (CategoryTheory.Arrow C) A
/-- Mathlib's arrow category of a small category is small. -/
instance OXSmallArrow {C : Type} [Leanify.Types.SmallCategory C] : Leanify.Types.SmallCategory (CategoryTheory.Arrow C) where
  toCategory := inferInstance
@[reducible] instance OXArrowOf.instArrow (C : Type) [Leanify.Types.SmallCategory C] : OXArrowOf C (CategoryTheory.Arrow C) :=
  ⟨CategoryTheory.Functor.id _, CategoryTheory.Functor.id _⟩
/-- The type `A` is the arrow category of `C`: its functors to and from `Arrow C` are inverse to each other. -/
abbrev OXIsArrowOf (A C : Type) [Leanify.Types.SmallCategory A] [Leanify.Types.SmallCategory C] [OXArrowOf C A] : Prop :=
  CategoryTheory.Functor.comp (OXArrowOf.ofArrow (C := C) (A := A)) OXArrowOf.toArrow = CategoryTheory.Functor.id _ ∧
    CategoryTheory.Functor.comp (OXArrowOf.toArrow (C := C) (A := A)) OXArrowOf.ofArrow = CategoryTheory.Functor.id _
theorem oxarrow_built (C : Type) [Leanify.Types.SmallCategory C] : OXIsArrowOf (CategoryTheory.Arrow C) C := ⟨rfl, rfl⟩
@[simp] theorem OXArrowOf.toArrow_arrow (C : Type) [Leanify.Types.SmallCategory C] : OXArrowOf.toArrow (C := C) (A := CategoryTheory.Arrow C) = CategoryTheory.Functor.id _ := rfl
@[simp] theorem OXArrowOf.ofArrow_arrow (C : Type) [Leanify.Types.SmallCategory C] : OXArrowOf.ofArrow (C := C) (A := CategoryTheory.Arrow C) = CategoryTheory.Functor.id _ := rfl
/-- A partially ordered set `S` that is the set of subobjects of an object `base` of a category `C`, given by
an isomorphism of orders with Mathlib's `Subobject base`. The reading binds `\mathrm{Sub}(X)` as a type of the
article with this class (`Doc.newBuilt`, role `built:Sub`), and the translator states it as `Subobject X`
itself (`oxsub_built`), where the base is `X` and the isomorphism is the identity. -/
class OXSubobjectOf (C : Type) [Leanify.Types.SmallCategory C] (S : Type) [PartialOrder S] where
  base : C
  iso : S ≃o CategoryTheory.Subobject base
@[reducible] instance OXSubobjectOf.instSub {C : Type} [Leanify.Types.SmallCategory C] (X : C) : OXSubobjectOf C (CategoryTheory.Subobject X) :=
  ⟨X, OrderIso.refl _⟩
/-- The type `S` is the set of subobjects of `X`: its base is `X`. -/
abbrev OXIsSubobjectOf (S C : Type) [PartialOrder S] [Leanify.Types.SmallCategory C] [OXSubobjectOf C S] (X : C) : Prop :=
  OXSubobjectOf.base (C := C) (S := S) = X
theorem oxsub_built {C : Type} [Leanify.Types.SmallCategory C] (X : C) : OXIsSubobjectOf (CategoryTheory.Subobject X) C X := rfl
/-- The subobjects of `X` as those of `Y`, where `X = Y`. -/
def OXSubCast {C : Type} [CategoryTheory.Category C] {X Y : C} (h : X = Y) : CategoryTheory.Subobject X → CategoryTheory.Subobject Y := by
  subst h; exact id
@[simp] theorem OXSubCast_rfl {C : Type} [CategoryTheory.Category C] (X : C) (P : CategoryTheory.Subobject X) : OXSubCast (rfl : X = X) P = P := rfl
@[simp] theorem OXSubobjectOf.base_sub {C : Type} [Leanify.Types.SmallCategory C] (X : C) : OXSubobjectOf.base (C := C) (S := CategoryTheory.Subobject X) = X := rfl
@[simp] theorem OXSubobjectOf.iso_sub {C : Type} [Leanify.Types.SmallCategory C] (X : C) (P : CategoryTheory.Subobject X) : OXSubobjectOf.iso (C := C) (S := CategoryTheory.Subobject X) P = P := rfl
@[simp] theorem OXSubobjectOf.iso_symm_sub {C : Type} [Leanify.Types.SmallCategory C] (X : C) (P : CategoryTheory.Subobject X) : (OXSubobjectOf.iso (C := C) (S := CategoryTheory.Subobject X)).symm P = P := rfl
/-- The two parts of a proof of `∃ h : p, q h` (`p` a proposition). -/
theorem OXExFst {p : Prop} {q : p → Prop} (h : Exists q) : p := let ⟨x, _⟩ := h; x
theorem OXExSnd {p : Prop} {q : p → Prop} (h : Exists q) : q (OXExFst h) := let ⟨_, y⟩ := h; y
abbrev OXArrowLeftOf {A C : Type} [Leanify.Types.SmallCategory A] [Leanify.Types.SmallCategory C] [Leanify.Types.OXArrowOf C A] (_ : Set A) : Leanify.Types.UFunctorOf A C := (CategoryTheory.Functor.comp (Leanify.Types.OXArrowOf.toArrow (C := C) (A := A)) CategoryTheory.Arrow.leftFunc)
abbrev OXArrowRightOf {A C : Type} [Leanify.Types.SmallCategory A] [Leanify.Types.SmallCategory C] [Leanify.Types.OXArrowOf C A] (_ : Set A) : Leanify.Types.UFunctorOf A C := (CategoryTheory.Functor.comp (Leanify.Types.OXArrowOf.toArrow (C := C) (A := A)) CategoryTheory.Arrow.rightFunc)
noncomputable abbrev OXPushoutProductOf {A C : Type} [Leanify.Types.SmallCategory A] [Leanify.Types.SmallCategory C] [Leanify.Types.OXArrowOf C A] [CategoryTheory.Limits.HasPushouts C] [CategoryTheory.MonoidalCategory C] (X Y : A) : A := (Leanify.Types.OXArrowOf.ofArrow (C := C) (A := A)).obj ((CategoryTheory.MonoidalCategory.Arrow.pushoutProduct.obj ((Leanify.Types.OXArrowOf.toArrow (C := C) (A := A)).obj X)).obj ((Leanify.Types.OXArrowOf.toArrow (C := C) (A := A)).obj Y))
noncomputable abbrev OXSubUnderOf {S C : Type} [PartialOrder S] [Leanify.Types.SmallCategory C] [Leanify.Types.OXSubobjectOf C S] (P : S) : C := CategoryTheory.Subobject.underlying.obj ((Leanify.Types.OXSubobjectOf.iso (C := C) (S := S)) P)
noncomputable abbrev OXSubArrowOf {S C : Type} [PartialOrder S] [Leanify.Types.SmallCategory C] [Leanify.Types.OXSubobjectOf C S] (P : S) : CategoryTheory.Subobject.underlying.obj ((Leanify.Types.OXSubobjectOf.iso (C := C) (S := S)) P) ⟶ (Leanify.Types.OXSubobjectOf.base (C := C) (S := S)) := ((Leanify.Types.OXSubobjectOf.iso (C := C) (S := S)) P).arrow
abbrev OXSubMkDomOf {S C : Type} [PartialOrder S] [Leanify.Types.SmallCategory C] [Leanify.Types.OXSubobjectOf C S] {A X : C} (f : A ⟶ X) (_ : Set S) : Prop := (Leanify.Types.OXSubobjectOf.base (C := C) (S := S)) = X ∧ CategoryTheory.Mono f
open Classical in
noncomputable abbrev OXSubMkOf {S C : Type} [PartialOrder S] [Leanify.Types.SmallCategory C] [Leanify.Types.OXSubobjectOf C S] {A X : C} (f : A ⟶ X) (_ : Set S) : S :=
  if h : (Leanify.Types.OXSubobjectOf.base (C := C) (S := S)) = X ∧ CategoryTheory.Mono f then (Leanify.Types.OXSubobjectOf.iso (C := C) (S := S)).symm (Leanify.Types.OXSubCast h.1.symm (haveI := h.2; (CategoryTheory.Subobject.mk f)))
  else (Leanify.Types.OXSubobjectOf.iso (C := C) (S := S)).symm ⊤
abbrev OXKernelSubDomOf {S C : Type} [PartialOrder S] [Leanify.Types.SmallCategory C] [Leanify.Types.OXSubobjectOf C S] [CategoryTheory.Limits.HasZeroMorphisms C] [CategoryTheory.Limits.HasKernels C] {X Y : C} (_f : X ⟶ Y) (_ : Set S) : Prop := (Leanify.Types.OXSubobjectOf.base (C := C) (S := S)) = X
open Classical in
noncomputable abbrev OXKernelSubOf {S C : Type} [PartialOrder S] [Leanify.Types.SmallCategory C] [Leanify.Types.OXSubobjectOf C S] [CategoryTheory.Limits.HasZeroMorphisms C] [CategoryTheory.Limits.HasKernels C] {X Y : C} (f : X ⟶ Y) (_ : Set S) : S :=
  if h : (Leanify.Types.OXSubobjectOf.base (C := C) (S := S)) = X then (Leanify.Types.OXSubobjectOf.iso (C := C) (S := S)).symm (Leanify.Types.OXSubCast h.symm (CategoryTheory.Limits.kernelSubobject f))
  else (Leanify.Types.OXSubobjectOf.iso (C := C) (S := S)).symm ⊤
abbrev OXImageSubDomOf {S C : Type} [PartialOrder S] [Leanify.Types.SmallCategory C] [Leanify.Types.OXSubobjectOf C S] [CategoryTheory.Limits.HasImages C] {X Y : C} (_f : X ⟶ Y) (_ : Set S) : Prop := (Leanify.Types.OXSubobjectOf.base (C := C) (S := S)) = Y
open Classical in
noncomputable abbrev OXImageSubOf {S C : Type} [PartialOrder S] [Leanify.Types.SmallCategory C] [Leanify.Types.OXSubobjectOf C S] [CategoryTheory.Limits.HasImages C] {X Y : C} (f : X ⟶ Y) (_ : Set S) : S :=
  if h : (Leanify.Types.OXSubobjectOf.base (C := C) (S := S)) = Y then (Leanify.Types.OXSubobjectOf.iso (C := C) (S := S)).symm (Leanify.Types.OXSubCast h.symm (CategoryTheory.Limits.imageSubobject f))
  else (Leanify.Types.OXSubobjectOf.iso (C := C) (S := S)).symm ⊤
abbrev OXEqualizerSubDomOf {S C : Type} [PartialOrder S] [Leanify.Types.SmallCategory C] [Leanify.Types.OXSubobjectOf C S] [CategoryTheory.Limits.HasEqualizers C] {X Y : C} (_f _g : X ⟶ Y) (_ : Set S) : Prop := (Leanify.Types.OXSubobjectOf.base (C := C) (S := S)) = X
open Classical in
noncomputable abbrev OXEqualizerSubOf {S C : Type} [PartialOrder S] [Leanify.Types.SmallCategory C] [Leanify.Types.OXSubobjectOf C S] [CategoryTheory.Limits.HasEqualizers C] {X Y : C} (f g : X ⟶ Y) (_ : Set S) : S :=
  if h : (Leanify.Types.OXSubobjectOf.base (C := C) (S := S)) = X then (Leanify.Types.OXSubobjectOf.iso (C := C) (S := S)).symm (Leanify.Types.OXSubCast h.symm (CategoryTheory.Limits.equalizerSubobject f g))
  else (Leanify.Types.OXSubobjectOf.iso (C := C) (S := S)).symm ⊤
abbrev OXSubFactorsOf {S C : Type} [PartialOrder S] [Leanify.Types.SmallCategory C] [Leanify.Types.OXSubobjectOf C S] {X Y : C} (f : X ⟶ Y) (P : S) : Prop := ∃ h : Y = (Leanify.Types.OXSubobjectOf.base (C := C) (S := S)), ((Leanify.Types.OXSubobjectOf.iso (C := C) (S := S)) P).Factors (CategoryTheory.CategoryStruct.comp f (CategoryTheory.eqToHom h))
noncomputable abbrev OXSubFactorThruOf {S C : Type} [PartialOrder S] [Leanify.Types.SmallCategory C] [Leanify.Types.OXSubobjectOf C S] {X Y : C} (f : X ⟶ Y) (P : S) (h : OXSubFactorsOf f P) : X ⟶ CategoryTheory.Subobject.underlying.obj ((Leanify.Types.OXSubobjectOf.iso (C := C) (S := S)) P) := ((Leanify.Types.OXSubobjectOf.iso (C := C) (S := S)) P).factorThru (CategoryTheory.CategoryStruct.comp f (CategoryTheory.eqToHom (Leanify.Types.OXExFst h))) (Leanify.Types.OXExSnd h)
abbrev OXSubLeOf {S C : Type} [PartialOrder S] [Leanify.Types.SmallCategory C] [Leanify.Types.OXSubobjectOf C S] (x y : S) : Prop := x ≤ y
noncomputable abbrev OXSubOfLEOf {S C : Type} [PartialOrder S] [Leanify.Types.SmallCategory C] [Leanify.Types.OXSubobjectOf C S] (x y : S) (h : OXSubLeOf (C := C) x y) : CategoryTheory.Subobject.underlying.obj ((Leanify.Types.OXSubobjectOf.iso (C := C) (S := S)) x) ⟶ CategoryTheory.Subobject.underlying.obj ((Leanify.Types.OXSubobjectOf.iso (C := C) (S := S)) y) := CategoryTheory.Subobject.ofLE _ _ ((Leanify.Types.OXSubobjectOf.iso (C := C) (S := S)).monotone h)
noncomputable abbrev OXSubInfOf {S C : Type} [PartialOrder S] [Leanify.Types.SmallCategory C] [Leanify.Types.OXSubobjectOf C S] [CategoryTheory.Limits.HasPullbacks C] (x y : S) : S := (Leanify.Types.OXSubobjectOf.iso (C := C) (S := S)).symm ((Leanify.Types.OXSubobjectOf.iso (C := C) (S := S)) x ⊓ (Leanify.Types.OXSubobjectOf.iso (C := C) (S := S)) y)
abbrev OXSubPullbackDomOf {S T C : Type} [PartialOrder S] [PartialOrder T] [Leanify.Types.SmallCategory C] [Leanify.Types.OXSubobjectOf C S] [Leanify.Types.OXSubobjectOf C T] [CategoryTheory.Limits.HasPullbacks C] {X Y : C} (_x : S) (_f : X ⟶ Y) (_ : Set T) : Prop := (Leanify.Types.OXSubobjectOf.base (C := C) (S := S)) = Y ∧ (Leanify.Types.OXSubobjectOf.base (C := C) (S := T)) = X
open Classical in
noncomputable abbrev OXSubPullbackOf {S T C : Type} [PartialOrder S] [PartialOrder T] [Leanify.Types.SmallCategory C] [Leanify.Types.OXSubobjectOf C S] [Leanify.Types.OXSubobjectOf C T] [CategoryTheory.Limits.HasPullbacks C] {X Y : C} (x : S) (f : X ⟶ Y) (_ : Set T) : T :=
  if h : (Leanify.Types.OXSubobjectOf.base (C := C) (S := S)) = Y ∧ (Leanify.Types.OXSubobjectOf.base (C := C) (S := T)) = X then (Leanify.Types.OXSubobjectOf.iso (C := C) (S := T)).symm (Leanify.Types.OXSubCast h.2.symm ((CategoryTheory.Subobject.pullback f).obj (Leanify.Types.OXSubCast h.1 ((Leanify.Types.OXSubobjectOf.iso (C := C) (S := S)) x))))
  else (Leanify.Types.OXSubobjectOf.iso (C := C) (S := T)).symm ⊤
abbrev OXSubExistsDomOf {S T C : Type} [PartialOrder S] [PartialOrder T] [Leanify.Types.SmallCategory C] [Leanify.Types.OXSubobjectOf C S] [Leanify.Types.OXSubobjectOf C T] [CategoryTheory.Limits.HasImages C] {X Y : C} (_x : S) (_f : X ⟶ Y) (_ : Set T) : Prop := (Leanify.Types.OXSubobjectOf.base (C := C) (S := S)) = X ∧ (Leanify.Types.OXSubobjectOf.base (C := C) (S := T)) = Y
open Classical in
noncomputable abbrev OXSubExistsOf {S T C : Type} [PartialOrder S] [PartialOrder T] [Leanify.Types.SmallCategory C] [Leanify.Types.OXSubobjectOf C S] [Leanify.Types.OXSubobjectOf C T] [CategoryTheory.Limits.HasImages C] {X Y : C} (x : S) (f : X ⟶ Y) (_ : Set T) : T :=
  if h : (Leanify.Types.OXSubobjectOf.base (C := C) (S := S)) = X ∧ (Leanify.Types.OXSubobjectOf.base (C := C) (S := T)) = Y then (Leanify.Types.OXSubobjectOf.iso (C := C) (S := T)).symm (Leanify.Types.OXSubCast h.2.symm ((CategoryTheory.Subobject.exists f).obj (Leanify.Types.OXSubCast h.1 ((Leanify.Types.OXSubobjectOf.iso (C := C) (S := S)) x))))
  else (Leanify.Types.OXSubobjectOf.iso (C := C) (S := T)).symm ⊤
abbrev OXSubMapDomOf {S T C : Type} [PartialOrder S] [PartialOrder T] [Leanify.Types.SmallCategory C] [Leanify.Types.OXSubobjectOf C S] [Leanify.Types.OXSubobjectOf C T] {X Y : C} (_x : S) (f : X ⟶ Y) (_ : Set T) : Prop := (Leanify.Types.OXSubobjectOf.base (C := C) (S := S)) = X ∧ (Leanify.Types.OXSubobjectOf.base (C := C) (S := T)) = Y ∧ CategoryTheory.Mono f
open Classical in
noncomputable abbrev OXSubMapOf {S T C : Type} [PartialOrder S] [PartialOrder T] [Leanify.Types.SmallCategory C] [Leanify.Types.OXSubobjectOf C S] [Leanify.Types.OXSubobjectOf C T] {X Y : C} (x : S) (f : X ⟶ Y) (_ : Set T) : T :=
  if h : (Leanify.Types.OXSubobjectOf.base (C := C) (S := S)) = X ∧ (Leanify.Types.OXSubobjectOf.base (C := C) (S := T)) = Y ∧ CategoryTheory.Mono f then (Leanify.Types.OXSubobjectOf.iso (C := C) (S := T)).symm (Leanify.Types.OXSubCast h.2.1.symm ((haveI := h.2.2; (CategoryTheory.Subobject.map f)).obj (Leanify.Types.OXSubCast h.1 ((Leanify.Types.OXSubobjectOf.iso (C := C) (S := S)) x))))
  else (Leanify.Types.OXSubobjectOf.iso (C := C) (S := T)).symm ⊤
abbrev VYSectLOf {P C D : Type} [Leanify.Types.SmallCategory P] [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] [VZProdCatOf C D P] (Z : D) (_ : Set P) : UFunctorOf C P :=
  CategoryTheory.Functor.comp (CategoryTheory.Prod.sectL C Z) (VZProdCatOf.ofProd (C := C) (D := D) (P := P))
abbrev VYSectROf {P C D : Type} [Leanify.Types.SmallCategory P] [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] [VZProdCatOf C D P] (Z : C) (_ : Set P) : UFunctorOf D P :=
  CategoryTheory.Functor.comp (CategoryTheory.Prod.sectR Z D) (VZProdCatOf.ofProd (C := C) (D := D) (P := P))
abbrev VYSwapOf {P C D S : Type} [Pairs C D P] [Leanify.Types.SmallCategory P] [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] [Leanify.Types.SmallCategory S] [VZProdCatOf C D P] [VZProdCatOf D C S] (_ : Set P) : UFunctorOf P S :=
  CategoryTheory.Functor.comp (VZProdCatOf.toProd (C := C) (D := D) (P := P)) (CategoryTheory.Functor.comp (CategoryTheory.Prod.swap C D) (VZProdCatOf.ofProd (C := D) (D := C) (P := S)))
abbrev VYEvalUncurriedOf {P C O D : Type} [Pairs C O P] [Leanify.Types.SmallCategory P] [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory O] [Leanify.Types.SmallCategory D] [VZProdCatOf C O P] [VZFunctorCatOf C D O] (_ : Set P) : UFunctorOf P D :=
  CategoryTheory.Functor.comp (VZProdCatOf.toProd (C := C) (D := O) (P := P)) (CategoryTheory.Functor.comp (CategoryTheory.Functor.prod (CategoryTheory.Functor.id C) (VZFunctorCatOf.toFun (D := C) (E := D) (O := O))) (CategoryTheory.evaluationUncurried C D))
abbrev VYPreservesLimitClassOf {O C D J : Type} [Leanify.Types.SmallCategory O] [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] [Leanify.Types.SmallCategory J] [VZFunctorCatOf C D O] (_ : Set O) (K : UFunctorOf J C) : Set O :=
  {X : O | CategoryTheory.ObjectProperty.preservesLimit K ((VZFunctorCatOf.toFun (D := C) (E := D) (O := O)).obj X)}
abbrev VYPreservesLimitsOfShapeClassOf {O C D J : Type} [Leanify.Types.SmallCategory O] [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] [Leanify.Types.SmallCategory J] [VZFunctorCatOf C D O] (_ : Set O) (_ : Set J) : Set O :=
  {X : O | CategoryTheory.ObjectProperty.preservesLimitsOfShape J ((VZFunctorCatOf.toFun (D := C) (E := D) (O := O)).obj X)}
abbrev VYIsInvertedBy₂Of {O C D J : Type} [Leanify.Types.SmallCategory O] [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] [Leanify.Types.SmallCategory J] [VZFunctorCatOf C D O]
    (W₁ : Set (ArrowsOf J)) (W₂ : Set (ArrowsOf C)) (F : UFunctorOf J O) : Prop :=
  CategoryTheory.MorphismProperty.IsInvertedBy₂ (UMorphismPropertyOf W₁) (UMorphismPropertyOf W₂) (CategoryTheory.Functor.comp F (VZFunctorCatOf.toFun (D := C) (E := D) (O := O)))
abbrev VYNatProdOf {P Q A B C D : Type} [Leanify.Types.SmallCategory P] [Leanify.Types.SmallCategory Q] [Leanify.Types.SmallCategory A] [Leanify.Types.SmallCategory B] [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] [VZProdCatOf A B P] [VZProdCatOf C D Q]
    {F G : UFunctorOf A C} {H K : UFunctorOf B D} (α : F ⟶ G) (β : H ⟶ K) : VZFunctorProdOf (P := P) (Q := Q) F H ⟶ VZFunctorProdOf (P := P) (Q := Q) G K :=
  CategoryTheory.Functor.whiskerLeft VZProdCatOf.toProd (CategoryTheory.Functor.whiskerRight (CategoryTheory.NatTrans.prod α β) VZProdCatOf.ofProd)
/-- (VY) The monoid structures on the objects of a category, each with its object: a sort over the category, indexed by
the object (`VYMonoidStructureAt`, the guard of role `guard1`); a claim binds a variable of it at `CategoryTheory.MonObj X`. -/
def VYMonoidStructuresOf (C : Type) [Leanify.Types.SmallCategory C] [CategoryTheory.MonoidalCategory C] : Type := Σ X : C, CategoryTheory.MonObj X
/-- The monoid structures on the object `X` (Mathlib `CategoryTheory.MonObj X`, the data). -/
abbrev VYMonoidStructureAt {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.MonoidalCategory C] (X : C) : Type := CategoryTheory.MonObj X
/-- (VY) The additive monoid structures on the objects of a category, each with its object: a sort over the category, indexed by
the object (`VYAdditiveMonoidStructureAt`, the guard of role `guard1`); a claim binds a variable of it at `CategoryTheory.AddMonObj X`. -/
def VYAdditiveMonoidStructuresOf (C : Type) [Leanify.Types.SmallCategory C] [CategoryTheory.MonoidalCategory C] : Type := Σ X : C, CategoryTheory.AddMonObj X
/-- The additive monoid structures on the object `X` (Mathlib `CategoryTheory.AddMonObj X`, the data). -/
abbrev VYAdditiveMonoidStructureAt {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.MonoidalCategory C] (X : C) : Type := CategoryTheory.AddMonObj X
/-- (VY) The comonoid structures on the objects of a category, each with its object: a sort over the category, indexed by
the object (`VYComonoidStructureAt`, the guard of role `guard1`); a claim binds a variable of it at `CategoryTheory.ComonObj X`. -/
def VYComonoidStructuresOf (C : Type) [Leanify.Types.SmallCategory C] [CategoryTheory.MonoidalCategory C] : Type := Σ X : C, CategoryTheory.ComonObj X
/-- The comonoid structures on the object `X` (Mathlib `CategoryTheory.ComonObj X`, the data). -/
abbrev VYComonoidStructureAt {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.MonoidalCategory C] (X : C) : Type := CategoryTheory.ComonObj X
/-- (VY) The group structures on the objects of a category, each with its object: a sort over the category, indexed by
the object (`VYGroupStructureAt`, the guard of role `guard1`); a claim binds a variable of it at `CategoryTheory.GrpObj X`. -/
def VYGroupStructuresOf (C : Type) [Leanify.Types.SmallCategory C] [CategoryTheory.CartesianMonoidalCategory C] : Type := Σ X : C, CategoryTheory.GrpObj X
/-- The group structures on the object `X` (Mathlib `CategoryTheory.GrpObj X`, the data). -/
abbrev VYGroupStructureAt {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.CartesianMonoidalCategory C] (X : C) : Type := CategoryTheory.GrpObj X
/-- (VY) The additive group structures on the objects of a category, each with its object: a sort over the category, indexed by
the object (`VYAdditiveGroupStructureAt`, the guard of role `guard1`); a claim binds a variable of it at `CategoryTheory.AddGrpObj X`. -/
def VYAdditiveGroupStructuresOf (C : Type) [Leanify.Types.SmallCategory C] [CategoryTheory.CartesianMonoidalCategory C] : Type := Σ X : C, CategoryTheory.AddGrpObj X
/-- The additive group structures on the object `X` (Mathlib `CategoryTheory.AddGrpObj X`, the data). -/
abbrev VYAdditiveGroupStructureAt {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.CartesianMonoidalCategory C] (X : C) : Type := CategoryTheory.AddGrpObj X
/-- (VY) The bimonoid structures on the objects of a category, each with its object: a sort over the category, indexed by
the object (`VYBimonoidStructureAt`, the guard of role `guard1`); a claim binds a variable of it at `CategoryTheory.BimonObj X`. -/
def VYBimonoidStructuresOf (C : Type) [Leanify.Types.SmallCategory C] [CategoryTheory.MonoidalCategory C] [CategoryTheory.BraidedCategory C] : Type := Σ X : C, CategoryTheory.BimonObj X
/-- The bimonoid structures on the object `X` (Mathlib `CategoryTheory.BimonObj X`, the data). -/
abbrev VYBimonoidStructureAt {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.MonoidalCategory C] [CategoryTheory.BraidedCategory C] (X : C) : Type := CategoryTheory.BimonObj X
/-- (VY) The Hopf monoid structures on the objects of a category, each with its object: a sort over the category, indexed by
the object (`VYHopfMonoidStructureAt`, the guard of role `guard1`); a claim binds a variable of it at `CategoryTheory.HopfObj X`. -/
def VYHopfMonoidStructuresOf (C : Type) [Leanify.Types.SmallCategory C] [CategoryTheory.MonoidalCategory C] [CategoryTheory.BraidedCategory C] : Type := Σ X : C, CategoryTheory.HopfObj X
/-- The Hopf monoid structures on the object `X` (Mathlib `CategoryTheory.HopfObj X`, the data). -/
abbrev VYHopfMonoidStructureAt {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.MonoidalCategory C] [CategoryTheory.BraidedCategory C] (X : C) : Type := CategoryTheory.HopfObj X
/-- (VY) The left dual structures on the objects of a category, each with its object: a sort over the category, indexed by
the object (`VYLeftDualStructureAt`, the guard of role `guard1`); a claim binds a variable of it at `CategoryTheory.HasLeftDual X`. -/
def VYLeftDualStructuresOf (C : Type) [Leanify.Types.SmallCategory C] [CategoryTheory.MonoidalCategory C] : Type := Σ X : C, CategoryTheory.HasLeftDual X
/-- The left dual structures on the object `X` (Mathlib `CategoryTheory.HasLeftDual X`, the data). -/
abbrev VYLeftDualStructureAt {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.MonoidalCategory C] (X : C) : Type := CategoryTheory.HasLeftDual X
/-- (VY) The right dual structures on the objects of a category, each with its object: a sort over the category, indexed by
the object (`VYRightDualStructureAt`, the guard of role `guard1`); a claim binds a variable of it at `CategoryTheory.HasRightDual X`. -/
def VYRightDualStructuresOf (C : Type) [Leanify.Types.SmallCategory C] [CategoryTheory.MonoidalCategory C] : Type := Σ X : C, CategoryTheory.HasRightDual X
/-- The right dual structures on the object `X` (Mathlib `CategoryTheory.HasRightDual X`, the data). -/
abbrev VYRightDualStructureAt {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.MonoidalCategory C] (X : C) : Type := CategoryTheory.HasRightDual X
/-- (VY) The exact pairings of two objects of a category, each with its objects: a sort over the category, indexed by
the two objects (`VYExactPairingAt`, the guards of roles `guard` and `guard2`); a claim binds a variable of it at `CategoryTheory.ExactPairing X Y`. -/
def VYExactPairingsOf (C : Type) [Leanify.Types.SmallCategory C] [CategoryTheory.MonoidalCategory C] : Type := Σ X Y : C, CategoryTheory.ExactPairing X Y
/-- The exact pairings of the objects `X` and `Y` (Mathlib `CategoryTheory.ExactPairing X Y`, the data). -/
abbrev VYExactPairingAt {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.MonoidalCategory C] (X Y : C) : Type := CategoryTheory.ExactPairing X Y
/-- (VY) The structure morphisms of two objects of a category, each with its objects: a sort over the category, indexed by
the two objects (`VYStructureMorphismAt`, the guards of roles `guard` and `guard2`); a claim binds a variable of it at `CategoryTheory.OverClass X Y`. -/
def VYStructureMorphismsOf (C : Type) [Leanify.Types.SmallCategory C] : Type := Σ X Y : C, CategoryTheory.OverClass X Y
/-- The structure morphisms of the objects `X` and `Y` (Mathlib `CategoryTheory.OverClass X Y`, the data). -/
abbrev VYStructureMorphismAt {C : Type} [Leanify.Types.SmallCategory C] (X Y : C) : Type := CategoryTheory.OverClass X Y
abbrev VYMonMulOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.MonoidalCategory C] {X : C} (s : CategoryTheory.MonObj X) :=
  s.mul
abbrev VYMonOneOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.MonoidalCategory C] {X : C} (s : CategoryTheory.MonObj X) :=
  s.one
abbrev VYAddMonAddOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.MonoidalCategory C] {X : C} (s : CategoryTheory.AddMonObj X) :=
  s.add
abbrev VYAddMonZeroOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.MonoidalCategory C] {X : C} (s : CategoryTheory.AddMonObj X) :=
  s.zero
abbrev VYComonComulOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.MonoidalCategory C] {X : C} (s : CategoryTheory.ComonObj X) :=
  s.comul
abbrev VYComonCounitOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.MonoidalCategory C] {X : C} (s : CategoryTheory.ComonObj X) :=
  s.counit
abbrev VYGrpInvOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.CartesianMonoidalCategory C] {X : C} (s : CategoryTheory.GrpObj X) :=
  s.inv
abbrev VYAddGrpNegOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.CartesianMonoidalCategory C] {X : C} (s : CategoryTheory.AddGrpObj X) :=
  s.neg
abbrev VYGrpCommutatorOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.CartesianMonoidalCategory C] {X : C} (s : CategoryTheory.GrpObj X) :=
  @CategoryTheory.GrpObj.commutator C _ _ X s
abbrev VYGrpConjOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.CartesianMonoidalCategory C] {X : C} (s : CategoryTheory.GrpObj X) :=
  @CategoryTheory.GrpObj.conj C _ _ X s
abbrev VYAddGrpCommutatorOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.CartesianMonoidalCategory C] {X : C} (s : CategoryTheory.AddGrpObj X) :=
  @CategoryTheory.AddGrpObj.addCommutator C _ _ X s
abbrev VYAddGrpConjOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.CartesianMonoidalCategory C] {X : C} (s : CategoryTheory.AddGrpObj X) :=
  @CategoryTheory.AddGrpObj.addConj C _ _ X s
abbrev VYHopfAntipodeOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.MonoidalCategory C] [CategoryTheory.BraidedCategory C] {X : C} (s : CategoryTheory.HopfObj X) :=
  s.antipode
abbrev VYOverHomOf {C : Type} [Leanify.Types.SmallCategory C] {X Y : C} (s : CategoryTheory.OverClass X Y) :=
  s.hom
abbrev VYCoevaluationOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.MonoidalCategory C] {X Y : C} (s : CategoryTheory.ExactPairing X Y) :=
  s.coevaluation'
abbrev VYEvaluationOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.MonoidalCategory C] {X Y : C} (s : CategoryTheory.ExactPairing X Y) :=
  s.evaluation'
abbrev VYIsMonHomOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.MonoidalCategory C] {X Y : C} (s : CategoryTheory.MonObj X) (t : CategoryTheory.MonObj Y) (f : X ⟶ Y) : Prop :=
  @CategoryTheory.IsMonHom C _ _ X Y s t f
abbrev VYIsAddMonHomOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.MonoidalCategory C] {X Y : C} (s : CategoryTheory.AddMonObj X) (t : CategoryTheory.AddMonObj Y) (f : X ⟶ Y) : Prop :=
  @CategoryTheory.IsAddMonHom C _ _ X Y s t f
abbrev VYIsComonHomOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.MonoidalCategory C] {X Y : C} (s : CategoryTheory.ComonObj X) (t : CategoryTheory.ComonObj Y) (f : X ⟶ Y) : Prop :=
  @CategoryTheory.IsComonHom C _ _ X Y s t f
abbrev VYIsBimonHomOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.MonoidalCategory C] [CategoryTheory.BraidedCategory C] {X Y : C} (s : CategoryTheory.BimonObj X) (t : CategoryTheory.BimonObj Y) (f : X ⟶ Y) : Prop :=
  @CategoryTheory.IsBimonHom C _ _ _ X Y s t f
abbrev VYHomIsOverOf {C : Type} [Leanify.Types.SmallCategory C] {X Y S : C} (s : CategoryTheory.OverClass X S) (t : CategoryTheory.OverClass Y S) (f : X ⟶ Y) : Prop :=
  @CategoryTheory.HomIsOver C _ X Y f S s t
abbrev VYIsMonHomNormalOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.CartesianMonoidalCategory C] {X Y : C} (s : CategoryTheory.GrpObj X) (t : CategoryTheory.GrpObj Y) (f : X ⟶ Y) : Prop :=
  @CategoryTheory.IsMonHom.Normal C _ _ Y X t s f
abbrev VYIsAddMonHomNormalOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.CartesianMonoidalCategory C] {X Y : C} (s : CategoryTheory.AddGrpObj X) (t : CategoryTheory.AddGrpObj Y) (f : X ⟶ Y) : Prop :=
  @CategoryTheory.IsAddMonHom.Normal C _ _ Y X t s f
abbrev VYIsStableUnderComonoidOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.MonoidalCategory C] {X : C} (W : Set (ArrowsOf C)) (s : CategoryTheory.ComonObj X) : Prop :=
  @CategoryTheory.MorphismProperty.IsStableUnderComonoid C _ _ (UMorphismPropertyOf W) X s
abbrev VYLeftAdjointMateOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.MonoidalCategory C] {X Y : C} (f : X ⟶ Y) (s : CategoryTheory.HasLeftDual X) (t : CategoryTheory.HasLeftDual Y) :=
  @CategoryTheory.leftAdjointMate C _ _ X Y s t f
abbrev VYRightAdjointMateOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.MonoidalCategory C] {X Y : C} (f : X ⟶ Y) (s : CategoryTheory.HasRightDual X) (t : CategoryTheory.HasRightDual Y) :=
  @CategoryTheory.rightAdjointMate C _ _ X Y s t f
noncomputable abbrev MPMvConstantCoeffOf {α β : Type} [CommRing α] (p : MvPolynomial β α) : α := MvPolynomial.constantCoeff p
noncomputable abbrev MPMvExpandOf {α β : Type} [CommRing α] (p : MvPolynomial β α) (n : ℝ) : MvPolynomial β α := MvPolynomial.expand ⌊n⌋₊ p
noncomputable abbrev MPMvHomComponentOf {α β : Type} [CommRing α] (n : ℝ) (p : MvPolynomial β α) : MvPolynomial β α := MvPolynomial.homogeneousComponent ⌊n⌋₊ p
noncomputable abbrev MPMvEsymmOf {α β : Type} [CommRing α] [Finite β] (n : ℝ) (_ : Set β) (_ : Set α) : MvPolynomial β α :=
  by classical exact haveI := Fintype.ofFinite β; MvPolynomial.esymm β α ⌊n⌋₊
noncomputable abbrev MPMvPsumOf {α β : Type} [CommRing α] [Finite β] (n : ℝ) (_ : Set β) (_ : Set α) : MvPolynomial β α :=
  by classical exact haveI := Fintype.ofFinite β; MvPolynomial.psum β α ⌊n⌋₊
noncomputable abbrev MPMvHsymmOf {α β : Type} [CommRing α] [Finite β] (n : ℝ) (_ : Set β) (_ : Set α) : MvPolynomial β α :=
  by classical exact haveI := Fintype.ofFinite β; MvPolynomial.hsymm β α ⌊n⌋₊
noncomputable abbrev MPMvSymmetricSubalgebraOf {α β : Type} [CommRing α] (_ : Set β) (_ : Set α) : Set (MvPolynomial β α) := (MvPolynomial.symmetricSubalgebra β α : Set (MvPolynomial β α))
noncomputable abbrev MPMvIdealOfVarsOf {α β : Type} [CommRing α] (_ : Set β) (_ : Set α) : Set (MvPolynomial β α) := (MvPolynomial.idealOfVars β α : Set (MvPolynomial β α))
noncomputable abbrev MPMvHomSubmoduleOf {α β : Type} [CommRing α] (n : ℝ) (_ : Set β) (_ : Set α) : Set (MvPolynomial β α) := (MvPolynomial.homogeneousSubmodule β α ⌊n⌋₊ : Set (MvPolynomial β α))
noncomputable abbrev MPMvRestrictTotalDegreeOf {α β : Type} [CommRing α] (n : ℝ) (_ : Set β) (_ : Set α) : Set (MvPolynomial β α) := (MvPolynomial.restrictTotalDegree β α ⌊n⌋₊ : Set (MvPolynomial β α))
noncomputable abbrev MPMvRestrictDegreeOf {α β : Type} [CommRing α] (n : ℝ) (_ : Set β) (_ : Set α) : Set (MvPolynomial β α) := (MvPolynomial.restrictDegree β α ⌊n⌋₊ : Set (MvPolynomial β α))
noncomputable abbrev MPMvDegreesLEOf {α β : Type} [CommRing α] (s : Multiset β) (_ : Set α) : Set (MvPolynomial β α) := (MvPolynomial.degreesLE α β s : Set (MvPolynomial β α))
noncomputable abbrev MPMvRestrictSupportOf {α β : Type} [CommRing α] (s : Set (KNMultiIndex β)) (_ : Set α) : Set (MvPolynomial β α) := (MvPolynomial.restrictSupport α s : Set (MvPolynomial β α))
noncomputable abbrev MPMvZeroLocusOf {α β : Type} [Field α] (s : Set (MvPolynomial β α)) : Set (β → α) := MvPolynomial.zeroLocus α (Ideal.span s)
noncomputable abbrev MPMvVanishingIdealOf {α β : Type} [Field α] (V : Set (β → α)) : Set (MvPolynomial β α) := (MvPolynomial.vanishingIdeal α V : Set (MvPolynomial β α))
noncomputable abbrev MPMvIndicatorOf {α β : Type} [Field α] [Finite α] [Finite β] (x : β → α) : MvPolynomial β α :=
  by classical exact haveI := Fintype.ofFinite α; haveI := Fintype.ofFinite β; MvPolynomial.indicator x
noncomputable abbrev MPPolyToMvOf {α β : Type} [CommRing α] (q : Polynomial α) (i : β) : MvPolynomial β α := Polynomial.toMvPolynomial i q
noncomputable abbrev MPPolyDegreeLEOf {α : Type} [CommRing α] (n : ℝ) (_ : Set α) : Set (Polynomial α) := (Polynomial.degreeLE α (⌊n⌋₊ : WithBot ℕ) : Set (Polynomial α))
noncomputable abbrev MPMvRenameOf {α β γ : Type} [CommRing β] (p : MvPolynomial α β) (f : α → γ) : MvPolynomial γ β := MvPolynomial.rename f p
noncomputable abbrev MPMvKillComplOf {α β γ : Type} [CommRing β] (p : MvPolynomial γ β) (f : α → γ) : MvPolynomial α β :=
  by classical exact if h : Function.Injective f then MvPolynomial.killCompl h p else 0
noncomputable abbrev MPMvAevalOf {α β γ : Type} [CommRing β] [CommRing γ] [Algebra β γ] (p : MvPolynomial α β) (x : α → γ) : γ := MvPolynomial.aeval x p
noncomputable abbrev MPMvMapOf {α β γ : Type} [CommRing α] [CommRing γ] (p : MvPolynomial β α) (f : α → γ) : MvPolynomial β γ :=
  XAt (F := α →+* γ) f (fun ψ => MvPolynomial.map ψ p) 0
noncomputable abbrev MPMvEval2Of {α β γ : Type} [CommRing α] [CommRing γ] (p : MvPolynomial β α) (f : α → γ) (x : β → γ) : γ :=
  XAt (F := α →+* γ) f (fun ψ => MvPolynomial.eval₂ ψ x p) 0
abbrev MPMvIsWeightedHomOf {α β γ : Type} [CommRing β] [AddCommMonoid γ] (m : γ) (w : α → γ) (p : MvPolynomial α β) : Prop := MvPolynomial.IsWeightedHomogeneous w p m
noncomputable abbrev MPMvWeightedHomCompOf {α β γ : Type} [CommRing β] [AddCommMonoid γ] (m : γ) (w : α → γ) (p : MvPolynomial α β) : MvPolynomial α β :=
  MvPolynomial.weightedHomogeneousComponent w m p
noncomputable abbrev MPMvWeightedHomSubOf {α β γ : Type} [CommRing β] [AddCommMonoid γ] (m : γ) (w : α → γ) (_ : Set β) : Set (MvPolynomial α β) :=
  (MvPolynomial.weightedHomogeneousSubmodule β w m : Set (MvPolynomial α β))
abbrev MPMeroOrderIsOf {K E : Type} [NontriviallyNormedField K] [NormedAddCommGroup E] [NormedSpace K E] (n : ℝ) (z : K) (f : K → E) : Prop :=
  MeromorphicAt f z ∧ ∃ k : ℤ, (k : ℝ) = n ∧ meromorphicOrderAt f z = (k : WithTop ℤ)
abbrev MPMeroOrderTopOf {K E : Type} [NontriviallyNormedField K] [NormedAddCommGroup E] [NormedSpace K E] (z : K) (f : K → E) : Prop := MeromorphicAt f z ∧ meromorphicOrderAt f z = ⊤
abbrev MPMeroOrderFiniteOf {K E : Type} [NontriviallyNormedField K] [NormedAddCommGroup E] [NormedSpace K E] (f : K → E) (z : K) : Prop := MeromorphicAt f z ∧ meromorphicOrderAt f z ≠ ⊤
noncomputable abbrev MPMeroOrderOf {K E : Type} [NontriviallyNormedField K] [NormedAddCommGroup E] [NormedSpace K E] (f : K → E) (z : K) : ℝ := (((meromorphicOrderAt f z).untopD 0 : ℤ) : ℝ)
abbrev MPMeroOnPlaneOf {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (f : ℂ → E) : Prop := MeromorphicOn f Set.univ
noncomputable abbrev MPProximityOf {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (f : ℂ → E) (a : WithTop E) (r : ℝ) : ℝ := ValueDistribution.proximity f a r
noncomputable abbrev MPLogCountingOf {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (f : ℂ → E) (a : WithTop E) (r : ℝ) : ℝ := ValueDistribution.logCounting f a r
noncomputable abbrev MPCharacteristicOf {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (f : ℂ → E) (a : WithTop E) (r : ℝ) : ℝ := ValueDistribution.characteristic f a r
noncomputable abbrev MPStoppedValueOf {ι Ω β : Type} (u : ι → Ω → β) (τ : Ω → ι) (ω : Ω) : β :=
  haveI : Nonempty ι := ⟨τ ω⟩; MeasureTheory.stoppedValue u (fun ω => (τ ω : WithTop ι)) ω
noncomputable abbrev MPStoppedProcessOf {ι Ω β : Type} [LinearOrder ι] (u : ι → Ω → β) (τ : Ω → ι) (i : ι) (ω : Ω) : β :=
  haveI : Nonempty ι := ⟨i⟩; MeasureTheory.stoppedProcess u (fun ω => (τ ω : WithTop ι)) i ω
noncomputable abbrev MPHittingAfterOf {ι Ω β : Type} [ConditionallyCompleteLinearOrder ι] (u : ι → Ω → β) (s : Set β) (n : ι) (ω : Ω) : WithTop ι :=
  MeasureTheory.hittingAfter u s n ω
noncomputable abbrev MPLeastGEOf {ι Ω β : Type} [ConditionallyCompleteLinearOrderBot ι] [Preorder β] (u : ι → Ω → β) (r : β) (ω : Ω) : WithTop ι :=
  MeasureTheory.leastGE u r ω
abbrev MPPolarSourceOf (x y : ℝ) : Prop := (x, y) ∈ polarCoord.source
noncomputable abbrev MPPolarRadiusOf (x y : ℝ) : ℝ := (polarCoord (x, y)).1
noncomputable abbrev MPPolarAngleOf (x y : ℝ) : ℝ := (polarCoord (x, y)).2
noncomputable abbrev MPUnivUnitBallOf {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (x : E) : E := OpenPartialHomeomorph.univUnitBall x
noncomputable abbrev MPDvrOrderOf {R : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] (x : R) : ℝ :=
  (((IsDiscreteValuationRing.toWithBotNat x).unbotD 0 : ℕ) : ℝ)
abbrev MPLineGraphAdjOf {V : Type} (f : Sym2 V) (G : SimpleGraph V) (e : Sym2 V) : Prop :=
  ∃ he : e ∈ G.edgeSet, ∃ hf : f ∈ G.edgeSet, G.lineGraph.Adj ⟨e, he⟩ ⟨f, hf⟩
/-- The element of `[-∞,∞]` that the model of an article takes as its default (`Vocab.typeLean`). -/
noncomputable def KTERealZero : EReal := 0
noncomputable abbrev KTERealOfRealOf (x : ℝ) : EReal := (x : EReal)
noncomputable abbrev KTERealAddableOf (a b : EReal) : Prop := ¬ (a = ⊤ ∧ b = ⊥) ∧ ¬ (a = ⊥ ∧ b = ⊤)
noncomputable abbrev KTERealAddOf (a b : EReal) : EReal := a + b
noncomputable abbrev KTERealNegOf (a : EReal) : EReal := -a
noncomputable abbrev KTERealSubOf (a b : EReal) : EReal := a - b
noncomputable abbrev KTERealMulOf (a b : EReal) : EReal := a * b
noncomputable abbrev KTERealLeOf (a b : EReal) : Prop := a ≤ b
noncomputable abbrev KTERealLtOf (a b : EReal) : Prop := a < b
noncomputable abbrev KTERealExpOf (x : EReal) : ENNReal := EReal.exp x
noncomputable abbrev KTENNLogOf (a : ENNReal) : EReal := ENNReal.log a
noncomputable abbrev KTERealTopOf : EReal := ⊤
noncomputable abbrev KTERealBotOf : EReal := ⊥
noncomputable abbrev KTENNToERealOf (a : ENNReal) : EReal := (a : EReal)
noncomputable abbrev KTERealNonnegOf (x : EReal) : Prop := 0 ≤ x
noncomputable abbrev KTERealToENNOf (x : EReal) : ENNReal := x.toENNReal
noncomputable abbrev KTERealAbsOf (x : EReal) : ENNReal := x.abs
noncomputable abbrev KTAbscissaOfAbsConvOf (f : ℝ → ℂ) : EReal := LSeries.abscissaOfAbsConv (fun n : ℕ => f n)
noncomputable abbrev KTExpGrowthSupOf (u : ℝ → ENNReal) : EReal := ExpGrowth.expGrowthSup (fun n : ℕ => u n)
noncomputable abbrev KTExpGrowthInfOf (u : ℝ → ENNReal) : EReal := ExpGrowth.expGrowthInf (fun n : ℕ => u n)
noncomputable abbrev KTERealLinGrowthSupOf (u : ℝ → EReal) : EReal := LinearGrowth.linearGrowthSup (fun n : ℕ => u n)
noncomputable abbrev KTERealLinGrowthInfOf (u : ℝ → EReal) : EReal := LinearGrowth.linearGrowthInf (fun n : ℕ => u n)
noncomputable abbrev KTCoverEntropyOf {α : Type} [UniformSpace α] (T : α → α) (F : Set α) : EReal := Dynamics.coverEntropy T F
noncomputable abbrev KTCoverEntropyInfOf {α : Type} [UniformSpace α] (T : α → α) (F : Set α) : EReal := Dynamics.coverEntropyInf T F
noncomputable abbrev KTRealLinGrowthSupOf (u : ℝ → ℝ) : EReal := LinearGrowth.linearGrowthSup (fun n : ℕ => ((u n : ℝ) : EReal))
noncomputable abbrev KTRealLinGrowthInfOf (u : ℝ → ℝ) : EReal := LinearGrowth.linearGrowthInf (fun n : ℕ => ((u n : ℝ) : EReal))
/-- The tensor product `T` of a module `M` over `R` and over an algebra `A` over `R` with compatible scalars
(`IsScalarTower R A M`) and a module `N` over `R` is a module over `A`: its map to `M ⊗[R] N` is `A`-linear (Mathlib
`TensorProduct.leftModule`, `a (m ⊗ n) = (a m) ⊗ n`, the module of `TensorProduct.AlgebraTensorModule`). -/
abbrev TNIsTowerTensorOf {T R M N A : Type} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [Ring A] [Algebra R A] [Module A M] [IsScalarTower R A M] [AddCommGroup T] [Module R T] [Module A T]
    [MNTensorOf R M N T] : Prop :=
  ∀ (a : A) (t : T), MNTensorOf.toTP (R := R) (M := M) (N := N) (a • t) = a • MNTensorOf.toTP (R := R) (M := M) (N := N) t
theorem TNtowerTensor_built {R M N A : Type} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [Ring A] [Algebra R A] [Module A M] [IsScalarTower R A M] :
    TNIsTowerTensorOf (T := TensorProduct R M N) (R := R) (M := M) (N := N) (A := A) := fun _ _ => rfl
/-- The reassociation `(M ⊗ N) ⊗ P ≃ M ⊗ (N ⊗ P)`, `(m ⊗ n) ⊗ p ↦ m ⊗ (n ⊗ p)` (Mathlib `TensorProduct.assoc R M N P`), between
the tensor products `X` of `A = M ⊗ N` and `P` and `Y` of `M` and `B = N ⊗ P`. -/
noncomputable abbrev TNassocOf {X Y R M N P A B : Type} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P] [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y] [MNTensorOf R M N A] [MNTensorOf R A P X] [MNTensorOf R N P B] [MNTensorOf R M B Y] (x : X) : Y :=
  MNTensorOf.ofTP (R := R) (M := M) (N := B) (TensorProduct.map LinearMap.id (MNTensorOf.ofTP (R := R) (M := N) (N := P) (T := B))
    (TensorProduct.assoc R M N P (TensorProduct.map (MNTensorOf.toTP (R := R) (M := M) (N := N) (T := A)) LinearMap.id (MNTensorOf.toTP (R := R) (M := A) (N := P) x))))
/-- The inverse reassociation `M ⊗ (N ⊗ P) ≃ (M ⊗ N) ⊗ P`, `m ⊗ (n ⊗ p) ↦ (m ⊗ n) ⊗ p` (Mathlib `(TensorProduct.assoc R M N P).symm`). -/
noncomputable abbrev TNassocInvOf {X Y R M N P A B : Type} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P] [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y] [MNTensorOf R M N A] [MNTensorOf R A P X] [MNTensorOf R N P B] [MNTensorOf R M B Y] (y : Y) : X :=
  MNTensorOf.ofTP (R := R) (M := A) (N := P) (TensorProduct.map (MNTensorOf.ofTP (R := R) (M := M) (N := N) (T := A)) LinearMap.id
    ((TensorProduct.assoc R M N P).symm (TensorProduct.map LinearMap.id (MNTensorOf.toTP (R := R) (M := N) (N := P) (T := B)) (MNTensorOf.toTP (R := R) (M := M) (N := B) y))))
/-- The left factor exchange `M ⊗ (N ⊗ P) ≃ N ⊗ (M ⊗ P)`, `m ⊗ (n ⊗ p) ↦ n ⊗ (m ⊗ p)` (Mathlib `TensorProduct.leftComm R M N P`). -/
noncomputable abbrev TNleftCommOf {X Y R M N P A B : Type} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P] [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y] [MNTensorOf R N P A] [MNTensorOf R M A X] [MNTensorOf R M P B] [MNTensorOf R N B Y] (x : X) : Y :=
  MNTensorOf.ofTP (R := R) (M := N) (N := B) (TensorProduct.map LinearMap.id (MNTensorOf.ofTP (R := R) (M := M) (N := P) (T := B))
    (TensorProduct.leftComm R M N P (TensorProduct.map LinearMap.id (MNTensorOf.toTP (R := R) (M := N) (N := P) (T := A)) (MNTensorOf.toTP (R := R) (M := M) (N := A) x))))
/-- The right factor exchange `(M ⊗ N) ⊗ P ≃ (M ⊗ P) ⊗ N`, `(m ⊗ n) ⊗ p ↦ (m ⊗ p) ⊗ n` (Mathlib `TensorProduct.rightComm R M N P`). -/
noncomputable abbrev TNrightCommOf {X Y R M N P A B : Type} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P] [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y] [MNTensorOf R M N A] [MNTensorOf R A P X] [MNTensorOf R M P B] [MNTensorOf R B N Y] (x : X) : Y :=
  MNTensorOf.ofTP (R := R) (M := B) (N := N) (TensorProduct.map (MNTensorOf.ofTP (R := R) (M := M) (N := P) (T := B)) LinearMap.id
    (TensorProduct.rightComm R M N P (TensorProduct.map (MNTensorOf.toTP (R := R) (M := M) (N := N) (T := A)) LinearMap.id (MNTensorOf.toTP (R := R) (M := A) (N := P) x))))
noncomputable abbrev OPDecodeDefinedOf {α : Type} [Encodable α] (n : ℝ) (_ : Set α) : Prop := (∃ k : ℕ, (k : ℝ) = n) ∧ (Encodable.decode (α := α) ⌊n⌋₊).isSome
noncomputable abbrev OPDecodeOf {α : Type} [Encodable α] [Nonempty α] (n : ℝ) (_ : Set α) : α := (Encodable.decode (α := α) ⌊n⌋₊).getD (Classical.arbitrary α)
noncomputable abbrev OPDecode2DefinedOf {α : Type} [Encodable α] (n : ℝ) (_ : Set α) : Prop := ∃ x : α, ((Encodable.encode x : ℕ) : ℝ) = n
noncomputable abbrev OPDecode2Of {α : Type} [Encodable α] [Nonempty α] (n : ℝ) (_ : Set α) : α := (Encodable.decode₂ α ⌊n⌋₊).getD (Classical.arbitrary α)
noncomputable abbrev OPListNonemptyOf {α : Type} (l : List α) : Prop := l ≠ []
noncomputable abbrev OPListMaxEntryOf {α β : Type} [Nonempty α] [Preorder β] (l : List α) (f : α → β) : α := by classical exact (List.argmax f l).getD (Classical.arbitrary α)
noncomputable abbrev OPListMinEntryOf {α β : Type} [Nonempty α] [Preorder β] (l : List α) (f : α → β) : α := by classical exact (List.argmin f l).getD (Classical.arbitrary α)
noncomputable abbrev OPMinSqFacDefinedOf (n : ℝ) : Prop := (∃ k : ℕ, (k : ℝ) = n) ∧ (Nat.minSqFac ⌊n⌋₊).isSome
noncomputable abbrev OPMinSqFacOf (n : ℝ) : ℝ := ((Nat.minSqFac ⌊n⌋₊).getD 0 : ℕ)
noncomputable abbrev OPPartialInvDefinedOf {α β : Type} (f : α → β) (y : β) : Prop := Function.Injective f ∧ y ∈ Set.range f
noncomputable abbrev OPPartialInvOf {α β : Type} [Nonempty α] (f : α → β) (y : β) : α := (Function.partialInv f y).getD (Classical.arbitrary α)
noncomputable abbrev OPFindDefinedOf {α : Type} (s : Multiset α) (A : Set α) : Prop := ∃! x, x ∈ s ∧ x ∈ A
noncomputable abbrev OPFindOf {α : Type} [Nonempty α] (s : Multiset α) (A : Set α) : α := by classical exact if h : ∃! x, x ∈ s ∧ x ∈ A then (s.find? (· ∈ A) (show {x | x ∈ s ∧ x ∈ A}.Subsingleton from fun a ha b hb => h.unique ha hb)).getD (Classical.arbitrary α) else Classical.arbitrary α
noncomputable abbrev OPPartialOf {α β : Type} (D : Set α) (g : α → β) : α → Option β := fun y => by classical exact if y ∈ D then some (g y) else none
noncomputable abbrev OPIsPartialInvOf {α β : Type} (f : α → β) (D : Set β) (g : β → α) : Prop := Function.IsPartialInv f (OPPartialOf D g)
noncomputable abbrev OPFilterMapOf {α β : Type} (s : Multiset α) (g : α → β) (D : Set α) : Multiset β := s.filterMap (OPPartialOf D g)
noncomputable abbrev OPOptionSomeOf {α : Type} (x : α) : Option α := some x
noncomputable abbrev OPOptionNoneOf {α : Type} (_ : Set α) : Option α := none
noncomputable abbrev OPOptionMapOf {α β : Type} (a : Option α) (f : α → β) : Option β := a.map f
/-- (batch HC) The chain complexes of a category with zero morphisms, indexed by the natural numbers (Mathlib
`ChainComplex C ℕ`, `HomologicalComplex C (ComplexShape.down ℕ)`): the sort that `Let $K$ be a chain complex in $C$.` binds. -/
abbrev HCChainComplexOf (C : Type) [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C] : Type :=
  HomologicalComplex C (ComplexShape.down ℕ)
/-- (batch HC) The cochain complexes of a category with zero morphisms make a small category (Mathlib's: its morphisms are
the chain maps): a `built class` of the sort, read by `Elab.ensureBuiltSort`. -/
instance HCCochainCat (C : Type) [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C] : Leanify.Types.SmallCategory (UCochainComplexOf C) where
  toCategory := inferInstanceAs (CategoryTheory.Category (HomologicalComplex C (ComplexShape.up ℤ)))
/-- (batch HC) The zero morphisms of the category of cochain complexes (Mathlib's). -/
instance HCCochainZero (C : Type) [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C] : CategoryTheory.Limits.HasZeroMorphisms (UCochainComplexOf C) :=
  inferInstanceAs (CategoryTheory.Limits.HasZeroMorphisms (HomologicalComplex C (ComplexShape.up ℤ)))
/-- (batch HC) The chain complexes of a category with zero morphisms make a small category (Mathlib's: its morphisms are
the chain maps): a `built class` of the sort, read by `Elab.ensureBuiltSort`. -/
instance HCChainCat (C : Type) [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C] : Leanify.Types.SmallCategory (HCChainComplexOf C) where
  toCategory := inferInstanceAs (CategoryTheory.Category (HomologicalComplex C (ComplexShape.down ℕ)))
/-- (batch HC) The zero morphisms of the category of chain complexes (Mathlib's). -/
instance HCChainZero (C : Type) [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C] : CategoryTheory.Limits.HasZeroMorphisms (HCChainComplexOf C) :=
  inferInstanceAs (CategoryTheory.Limits.HasZeroMorphisms (HomologicalComplex C (ComplexShape.down ℕ)))
noncomputable abbrev HCChainObjOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C] (K : HCChainComplexOf C) (n : ℝ) : C := K.X ⌊n⌋₊
noncomputable abbrev HCChainDiffOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C] (K : HCChainComplexOf C) (n : ℝ) : K.X ⌊n⌋₊ ⟶ K.X (⌊n⌋₊ - 1) := K.d ⌊n⌋₊ (⌊n⌋₊ - 1)
abbrev HCChainExactAtOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C] (K : HCChainComplexOf C) (n : ℝ) : Prop := K.ExactAt ⌊n⌋₊
abbrev HCChainAcyclicOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C] (K : HCChainComplexOf C) : Prop := K.Acyclic
abbrev HCCochainHasHomologyOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C] (K : UCochainComplexOf C) (n : ℝ) : Prop := K.HasHomology ⌊n⌋
/-- (batch HC) The chosen homology object of a cochain complex in degree `n` where it has the homology there (Mathlib
`K.homology n`), else `K.X n`: never the meaning of a use, each of which asks the condition. -/
noncomputable def HCCochainHomologyObj {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C] (K : UCochainComplexOf C) (n : ℝ) : C :=
  @dite _ (HCCochainHasHomologyOf K n) (Classical.propDecidable _) (fun h => haveI := h; K.homology ⌊n⌋) (fun _ => K.X ⌊n⌋)
theorem HCCochainHomologyObj_eq {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C] {K : UCochainComplexOf C} {n : ℝ} (h : HCCochainHasHomologyOf K n) :
    (haveI := h; K.homology ⌊n⌋) = HCCochainHomologyObj K n := by
  unfold HCCochainHomologyObj; rw [dite_eq_left h]
noncomputable abbrev HCCochainHomologyOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C] (K : UCochainComplexOf C) (n : ℝ) : C := HCCochainHomologyObj K n
/-- (batch HC) The chosen cycles object of a cochain complex in degree `n` where it has the homology there (Mathlib
`K.cycles n`), else `K.X n`: never the meaning of a use, each of which asks the condition. -/
noncomputable def HCCochainCyclesObj {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C] (K : UCochainComplexOf C) (n : ℝ) : C :=
  @dite _ (HCCochainHasHomologyOf K n) (Classical.propDecidable _) (fun h => haveI := h; K.cycles ⌊n⌋) (fun _ => K.X ⌊n⌋)
theorem HCCochainCyclesObj_eq {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C] {K : UCochainComplexOf C} {n : ℝ} (h : HCCochainHasHomologyOf K n) :
    (haveI := h; K.cycles ⌊n⌋) = HCCochainCyclesObj K n := by
  unfold HCCochainCyclesObj; rw [dite_eq_left h]
noncomputable abbrev HCCochainCyclesOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C] (K : UCochainComplexOf C) (n : ℝ) : C := HCCochainCyclesObj K n
/-- (batch HC) The chosen opcycles object of a cochain complex in degree `n` where it has the homology there (Mathlib
`K.opcycles n`), else `K.X n`: never the meaning of a use, each of which asks the condition. -/
noncomputable def HCCochainOpcyclesObj {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C] (K : UCochainComplexOf C) (n : ℝ) : C :=
  @dite _ (HCCochainHasHomologyOf K n) (Classical.propDecidable _) (fun h => haveI := h; K.opcycles ⌊n⌋) (fun _ => K.X ⌊n⌋)
theorem HCCochainOpcyclesObj_eq {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C] {K : UCochainComplexOf C} {n : ℝ} (h : HCCochainHasHomologyOf K n) :
    (haveI := h; K.opcycles ⌊n⌋) = HCCochainOpcyclesObj K n := by
  unfold HCCochainOpcyclesObj; rw [dite_eq_left h]
noncomputable abbrev HCCochainOpcyclesOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C] (K : UCochainComplexOf C) (n : ℝ) : C := HCCochainOpcyclesObj K n
open CategoryTheory in
noncomputable abbrev HCCochainHomologyProjectionOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C] (K : UCochainComplexOf C) (n : ℝ) : HCCochainCyclesObj K n ⟶ HCCochainHomologyObj K n :=
  @dite _ (HCCochainHasHomologyOf K n) (Classical.propDecidable _) (fun h => haveI := h; CategoryTheory.eqToHom (HCCochainCyclesObj_eq h).symm ≫ K.homologyπ ⌊n⌋ ≫ CategoryTheory.eqToHom (HCCochainHomologyObj_eq h)) (fun _ => 0)
open CategoryTheory in
noncomputable abbrev HCCochainHomologyInclusionOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C] (K : UCochainComplexOf C) (n : ℝ) : HCCochainHomologyObj K n ⟶ HCCochainOpcyclesObj K n :=
  @dite _ (HCCochainHasHomologyOf K n) (Classical.propDecidable _) (fun h => haveI := h; CategoryTheory.eqToHom (HCCochainHomologyObj_eq h).symm ≫ K.homologyι ⌊n⌋ ≫ CategoryTheory.eqToHom (HCCochainOpcyclesObj_eq h)) (fun _ => 0)
open CategoryTheory in
noncomputable abbrev HCCochainCyclesInclusionOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C] (K : UCochainComplexOf C) (n : ℝ) : HCCochainCyclesObj K n ⟶ K.X ⌊n⌋ :=
  @dite _ (HCCochainHasHomologyOf K n) (Classical.propDecidable _) (fun h => haveI := h; CategoryTheory.eqToHom (HCCochainCyclesObj_eq h).symm ≫ K.iCycles ⌊n⌋) (fun _ => 0)
open CategoryTheory in
noncomputable abbrev HCCochainOpcyclesProjectionOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C] (K : UCochainComplexOf C) (n : ℝ) : K.X ⌊n⌋ ⟶ HCCochainOpcyclesObj K n :=
  @dite _ (HCCochainHasHomologyOf K n) (Classical.propDecidable _) (fun h => haveI := h; K.pOpcycles ⌊n⌋ ≫ CategoryTheory.eqToHom (HCCochainOpcyclesObj_eq h)) (fun _ => 0)
open CategoryTheory in
noncomputable abbrev HCCochainToCyclesOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C] (K : UCochainComplexOf C) (n : ℝ) : K.X (⌊n⌋ - 1) ⟶ HCCochainCyclesObj K n :=
  @dite _ (HCCochainHasHomologyOf K n) (Classical.propDecidable _) (fun h => haveI := h; K.toCycles (⌊n⌋ - 1) ⌊n⌋ ≫ CategoryTheory.eqToHom (HCCochainCyclesObj_eq h)) (fun _ => 0)
open CategoryTheory in
noncomputable abbrev HCCochainFromOpcyclesOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C] (K : UCochainComplexOf C) (n : ℝ) : HCCochainOpcyclesObj K n ⟶ K.X (⌊n⌋ + 1) :=
  @dite _ (HCCochainHasHomologyOf K n) (Classical.propDecidable _) (fun h => haveI := h; CategoryTheory.eqToHom (HCCochainOpcyclesObj_eq h).symm ≫ K.fromOpcycles ⌊n⌋ (⌊n⌋ + 1)) (fun _ => 0)
noncomputable abbrev HCCochainComponentOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C] {K L : UCochainComplexOf C} (f : K ⟶ L) (n : ℝ) : K.X ⌊n⌋ ⟶ L.X ⌊n⌋ := f.f ⌊n⌋
abbrev HCCochainBothHomologyOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C] {K L : UCochainComplexOf C} (_ : K ⟶ L) (n : ℝ) : Prop := K.HasHomology ⌊n⌋ ∧ L.HasHomology ⌊n⌋
open CategoryTheory in
noncomputable abbrev HCCochainHomologyMapOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C] {K L : UCochainComplexOf C} (f : K ⟶ L) (n : ℝ) : HCCochainHomologyObj K n ⟶ HCCochainHomologyObj L n :=
  @dite _ (HCCochainBothHomologyOf f n) (Classical.propDecidable _) (fun h => haveI := h.1; haveI := h.2; CategoryTheory.eqToHom (HCCochainHomologyObj_eq h.1).symm ≫ HomologicalComplex.homologyMap f ⌊n⌋ ≫ CategoryTheory.eqToHom (HCCochainHomologyObj_eq h.2)) (fun _ => 0)
open CategoryTheory in
noncomputable abbrev HCCochainCyclesMapOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C] {K L : UCochainComplexOf C} (f : K ⟶ L) (n : ℝ) : HCCochainCyclesObj K n ⟶ HCCochainCyclesObj L n :=
  @dite _ (HCCochainBothHomologyOf f n) (Classical.propDecidable _) (fun h => haveI := h.1; haveI := h.2; CategoryTheory.eqToHom (HCCochainCyclesObj_eq h.1).symm ≫ HomologicalComplex.cyclesMap f ⌊n⌋ ≫ CategoryTheory.eqToHom (HCCochainCyclesObj_eq h.2)) (fun _ => 0)
open CategoryTheory in
noncomputable abbrev HCCochainOpcyclesMapOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C] {K L : UCochainComplexOf C} (f : K ⟶ L) (n : ℝ) : HCCochainOpcyclesObj K n ⟶ HCCochainOpcyclesObj L n :=
  @dite _ (HCCochainBothHomologyOf f n) (Classical.propDecidable _) (fun h => haveI := h.1; haveI := h.2; CategoryTheory.eqToHom (HCCochainOpcyclesObj_eq h.1).symm ≫ HomologicalComplex.opcyclesMap f ⌊n⌋ ≫ CategoryTheory.eqToHom (HCCochainOpcyclesObj_eq h.2)) (fun _ => 0)
abbrev HCCochainQuasiIsoAtOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C] {K L : UCochainComplexOf C} (f : K ⟶ L) (n : ℝ) : Prop :=
  ∃ (_ : K.HasHomology ⌊n⌋) (_ : L.HasHomology ⌊n⌋), QuasiIsoAt f ⌊n⌋
abbrev HCCochainQuasiIsoOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C] {K L : UCochainComplexOf C} (f : K ⟶ L) : Prop :=
  ∃ (_ : ∀ i, K.HasHomology i) (_ : ∀ i, L.HasHomology i), QuasiIso f
abbrev HCCochainHomotopicOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Preadditive C] {K L : UCochainComplexOf C} (f g : K ⟶ L) : Prop := Nonempty (Homotopy f g)
noncomputable abbrev HCCochainSingleOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C] [CategoryTheory.Limits.HasZeroObject C] (A : C) (n : ℝ) : UCochainComplexOf C :=
  (HomologicalComplex.single C (ComplexShape.up ℤ) ⌊n⌋).obj A
abbrev HCChainHasHomologyOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C] (K : HCChainComplexOf C) (n : ℝ) : Prop := K.HasHomology ⌊n⌋₊
/-- (batch HC) The chosen homology object of a chain complex in degree `n` where it has the homology there (Mathlib
`K.homology n`), else `K.X n`: never the meaning of a use, each of which asks the condition. -/
noncomputable def HCChainHomologyObj {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C] (K : HCChainComplexOf C) (n : ℝ) : C :=
  @dite _ (HCChainHasHomologyOf K n) (Classical.propDecidable _) (fun h => haveI := h; K.homology ⌊n⌋₊) (fun _ => K.X ⌊n⌋₊)
theorem HCChainHomologyObj_eq {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C] {K : HCChainComplexOf C} {n : ℝ} (h : HCChainHasHomologyOf K n) :
    (haveI := h; K.homology ⌊n⌋₊) = HCChainHomologyObj K n := by
  unfold HCChainHomologyObj; rw [dite_eq_left h]
noncomputable abbrev HCChainHomologyOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C] (K : HCChainComplexOf C) (n : ℝ) : C := HCChainHomologyObj K n
/-- (batch HC) The chosen cycles object of a chain complex in degree `n` where it has the homology there (Mathlib
`K.cycles n`), else `K.X n`: never the meaning of a use, each of which asks the condition. -/
noncomputable def HCChainCyclesObj {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C] (K : HCChainComplexOf C) (n : ℝ) : C :=
  @dite _ (HCChainHasHomologyOf K n) (Classical.propDecidable _) (fun h => haveI := h; K.cycles ⌊n⌋₊) (fun _ => K.X ⌊n⌋₊)
theorem HCChainCyclesObj_eq {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C] {K : HCChainComplexOf C} {n : ℝ} (h : HCChainHasHomologyOf K n) :
    (haveI := h; K.cycles ⌊n⌋₊) = HCChainCyclesObj K n := by
  unfold HCChainCyclesObj; rw [dite_eq_left h]
noncomputable abbrev HCChainCyclesOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C] (K : HCChainComplexOf C) (n : ℝ) : C := HCChainCyclesObj K n
/-- (batch HC) The chosen opcycles object of a chain complex in degree `n` where it has the homology there (Mathlib
`K.opcycles n`), else `K.X n`: never the meaning of a use, each of which asks the condition. -/
noncomputable def HCChainOpcyclesObj {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C] (K : HCChainComplexOf C) (n : ℝ) : C :=
  @dite _ (HCChainHasHomologyOf K n) (Classical.propDecidable _) (fun h => haveI := h; K.opcycles ⌊n⌋₊) (fun _ => K.X ⌊n⌋₊)
theorem HCChainOpcyclesObj_eq {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C] {K : HCChainComplexOf C} {n : ℝ} (h : HCChainHasHomologyOf K n) :
    (haveI := h; K.opcycles ⌊n⌋₊) = HCChainOpcyclesObj K n := by
  unfold HCChainOpcyclesObj; rw [dite_eq_left h]
noncomputable abbrev HCChainOpcyclesOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C] (K : HCChainComplexOf C) (n : ℝ) : C := HCChainOpcyclesObj K n
open CategoryTheory in
noncomputable abbrev HCChainHomologyProjectionOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C] (K : HCChainComplexOf C) (n : ℝ) : HCChainCyclesObj K n ⟶ HCChainHomologyObj K n :=
  @dite _ (HCChainHasHomologyOf K n) (Classical.propDecidable _) (fun h => haveI := h; CategoryTheory.eqToHom (HCChainCyclesObj_eq h).symm ≫ K.homologyπ ⌊n⌋₊ ≫ CategoryTheory.eqToHom (HCChainHomologyObj_eq h)) (fun _ => 0)
open CategoryTheory in
noncomputable abbrev HCChainHomologyInclusionOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C] (K : HCChainComplexOf C) (n : ℝ) : HCChainHomologyObj K n ⟶ HCChainOpcyclesObj K n :=
  @dite _ (HCChainHasHomologyOf K n) (Classical.propDecidable _) (fun h => haveI := h; CategoryTheory.eqToHom (HCChainHomologyObj_eq h).symm ≫ K.homologyι ⌊n⌋₊ ≫ CategoryTheory.eqToHom (HCChainOpcyclesObj_eq h)) (fun _ => 0)
open CategoryTheory in
noncomputable abbrev HCChainCyclesInclusionOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C] (K : HCChainComplexOf C) (n : ℝ) : HCChainCyclesObj K n ⟶ K.X ⌊n⌋₊ :=
  @dite _ (HCChainHasHomologyOf K n) (Classical.propDecidable _) (fun h => haveI := h; CategoryTheory.eqToHom (HCChainCyclesObj_eq h).symm ≫ K.iCycles ⌊n⌋₊) (fun _ => 0)
open CategoryTheory in
noncomputable abbrev HCChainOpcyclesProjectionOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C] (K : HCChainComplexOf C) (n : ℝ) : K.X ⌊n⌋₊ ⟶ HCChainOpcyclesObj K n :=
  @dite _ (HCChainHasHomologyOf K n) (Classical.propDecidable _) (fun h => haveI := h; K.pOpcycles ⌊n⌋₊ ≫ CategoryTheory.eqToHom (HCChainOpcyclesObj_eq h)) (fun _ => 0)
open CategoryTheory in
noncomputable abbrev HCChainToCyclesOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C] (K : HCChainComplexOf C) (n : ℝ) : K.X (⌊n⌋₊ + 1) ⟶ HCChainCyclesObj K n :=
  @dite _ (HCChainHasHomologyOf K n) (Classical.propDecidable _) (fun h => haveI := h; K.toCycles (⌊n⌋₊ + 1) ⌊n⌋₊ ≫ CategoryTheory.eqToHom (HCChainCyclesObj_eq h)) (fun _ => 0)
open CategoryTheory in
noncomputable abbrev HCChainFromOpcyclesOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C] (K : HCChainComplexOf C) (n : ℝ) : HCChainOpcyclesObj K n ⟶ K.X (⌊n⌋₊ - 1) :=
  @dite _ (HCChainHasHomologyOf K n) (Classical.propDecidable _) (fun h => haveI := h; CategoryTheory.eqToHom (HCChainOpcyclesObj_eq h).symm ≫ K.fromOpcycles ⌊n⌋₊ (⌊n⌋₊ - 1)) (fun _ => 0)
noncomputable abbrev HCChainComponentOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C] {K L : HCChainComplexOf C} (f : K ⟶ L) (n : ℝ) : K.X ⌊n⌋₊ ⟶ L.X ⌊n⌋₊ := f.f ⌊n⌋₊
abbrev HCChainBothHomologyOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C] {K L : HCChainComplexOf C} (_ : K ⟶ L) (n : ℝ) : Prop := K.HasHomology ⌊n⌋₊ ∧ L.HasHomology ⌊n⌋₊
open CategoryTheory in
noncomputable abbrev HCChainHomologyMapOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C] {K L : HCChainComplexOf C} (f : K ⟶ L) (n : ℝ) : HCChainHomologyObj K n ⟶ HCChainHomologyObj L n :=
  @dite _ (HCChainBothHomologyOf f n) (Classical.propDecidable _) (fun h => haveI := h.1; haveI := h.2; CategoryTheory.eqToHom (HCChainHomologyObj_eq h.1).symm ≫ HomologicalComplex.homologyMap f ⌊n⌋₊ ≫ CategoryTheory.eqToHom (HCChainHomologyObj_eq h.2)) (fun _ => 0)
open CategoryTheory in
noncomputable abbrev HCChainCyclesMapOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C] {K L : HCChainComplexOf C} (f : K ⟶ L) (n : ℝ) : HCChainCyclesObj K n ⟶ HCChainCyclesObj L n :=
  @dite _ (HCChainBothHomologyOf f n) (Classical.propDecidable _) (fun h => haveI := h.1; haveI := h.2; CategoryTheory.eqToHom (HCChainCyclesObj_eq h.1).symm ≫ HomologicalComplex.cyclesMap f ⌊n⌋₊ ≫ CategoryTheory.eqToHom (HCChainCyclesObj_eq h.2)) (fun _ => 0)
open CategoryTheory in
noncomputable abbrev HCChainOpcyclesMapOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C] {K L : HCChainComplexOf C} (f : K ⟶ L) (n : ℝ) : HCChainOpcyclesObj K n ⟶ HCChainOpcyclesObj L n :=
  @dite _ (HCChainBothHomologyOf f n) (Classical.propDecidable _) (fun h => haveI := h.1; haveI := h.2; CategoryTheory.eqToHom (HCChainOpcyclesObj_eq h.1).symm ≫ HomologicalComplex.opcyclesMap f ⌊n⌋₊ ≫ CategoryTheory.eqToHom (HCChainOpcyclesObj_eq h.2)) (fun _ => 0)
abbrev HCChainQuasiIsoAtOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C] {K L : HCChainComplexOf C} (f : K ⟶ L) (n : ℝ) : Prop :=
  ∃ (_ : K.HasHomology ⌊n⌋₊) (_ : L.HasHomology ⌊n⌋₊), QuasiIsoAt f ⌊n⌋₊
abbrev HCChainQuasiIsoOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C] {K L : HCChainComplexOf C} (f : K ⟶ L) : Prop :=
  ∃ (_ : ∀ i, K.HasHomology i) (_ : ∀ i, L.HasHomology i), QuasiIso f
abbrev HCChainHomotopicOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Preadditive C] {K L : HCChainComplexOf C} (f g : K ⟶ L) : Prop := Nonempty (Homotopy f g)
noncomputable abbrev HCChainSingleOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C] [CategoryTheory.Limits.HasZeroObject C] (A : C) (n : ℝ) : HCChainComplexOf C :=
  (HomologicalComplex.single C (ComplexShape.down ℕ) ⌊n⌋₊).obj A
/-- (batch HC) The cochain complex `F(K)` of a functor `F` preserving zero morphisms, degreewise (Mathlib
`(F.mapHomologicalComplex _).obj K`); where `F` does not preserve zero morphisms, the objects `F(K^n)` with zero
differentials: never the meaning of a use, each of which asks the condition. -/
noncomputable def HCCochainMapOf {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] [CategoryTheory.Limits.HasZeroMorphisms C] [CategoryTheory.Limits.HasZeroMorphisms D] (K : UCochainComplexOf C) (F : UFunctorOf C D) : UCochainComplexOf D :=
  @dite _ (F.PreservesZeroMorphisms) (Classical.propDecidable _) (fun h => (F.mapHomologicalComplex _).obj K) (fun _ => { X := fun i => F.obj (K.X i), d := fun _ _ => 0, shape := fun _ _ _ => rfl, d_comp_d' := fun _ _ _ _ _ => by simp })
abbrev HCCochainHasCofiberOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Preadditive C] {F G : UCochainComplexOf C} (f : F ⟶ G) : Prop := HomologicalComplex.HasHomotopyCofiber f
/-- (batch HC) The homotopy cofiber of a morphism of cochain complexes where it exists (Mathlib `homotopyCofiber f`), else the
target: never the meaning of a use. -/
noncomputable def HCCochainCofiberObj {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Preadditive C] {F G : UCochainComplexOf C} (f : F ⟶ G) : UCochainComplexOf C :=
  @dite _ (HCCochainHasCofiberOf f) (Classical.propDecidable _) (fun h => haveI := h; HomologicalComplex.homotopyCofiber f) (fun _ => G)
theorem HCCochainCofiberObj_eq {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Preadditive C] {F G : UCochainComplexOf C} {f : F ⟶ G} (h : HCCochainHasCofiberOf f) :
    (haveI := h; HomologicalComplex.homotopyCofiber f) = HCCochainCofiberObj f := by
  unfold HCCochainCofiberObj; rw [dite_eq_left h]
noncomputable abbrev HCCochainCofiberOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Preadditive C] {F G : UCochainComplexOf C} (f : F ⟶ G) : UCochainComplexOf C := HCCochainCofiberObj f
open CategoryTheory in
noncomputable abbrev HCCochainCofiberInrOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Preadditive C] {F G : UCochainComplexOf C} (f : F ⟶ G) : G ⟶ HCCochainCofiberObj f :=
  @dite _ (HCCochainHasCofiberOf f) (Classical.propDecidable _) (fun h => haveI := h; HomologicalComplex.homotopyCofiber.inr f ≫ CategoryTheory.eqToHom (HCCochainCofiberObj_eq h)) (fun _ => 0)
abbrev HCCochainHomotopyEquivOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Preadditive C] {K L : UCochainComplexOf C} (f : K ⟶ L) : Prop := HomologicalComplex.homotopyEquivalences C _ f
/-- (batch HC) The chain complex `F(K)` of a functor `F` preserving zero morphisms, degreewise (Mathlib
`(F.mapHomologicalComplex _).obj K`); where `F` does not preserve zero morphisms, the objects `F(K^n)` with zero
differentials: never the meaning of a use, each of which asks the condition. -/
noncomputable def HCChainMapOf {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] [CategoryTheory.Limits.HasZeroMorphisms C] [CategoryTheory.Limits.HasZeroMorphisms D] (K : HCChainComplexOf C) (F : UFunctorOf C D) : HCChainComplexOf D :=
  @dite _ (F.PreservesZeroMorphisms) (Classical.propDecidable _) (fun h => (F.mapHomologicalComplex _).obj K) (fun _ => { X := fun i => F.obj (K.X i), d := fun _ _ => 0, shape := fun _ _ _ => rfl, d_comp_d' := fun _ _ _ _ _ => by simp })
abbrev HCChainHasCofiberOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Preadditive C] {F G : HCChainComplexOf C} (f : F ⟶ G) : Prop := HomologicalComplex.HasHomotopyCofiber f
/-- (batch HC) The homotopy cofiber of a morphism of chain complexes where it exists (Mathlib `homotopyCofiber f`), else the
target: never the meaning of a use. -/
noncomputable def HCChainCofiberObj {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Preadditive C] {F G : HCChainComplexOf C} (f : F ⟶ G) : HCChainComplexOf C :=
  @dite _ (HCChainHasCofiberOf f) (Classical.propDecidable _) (fun h => haveI := h; HomologicalComplex.homotopyCofiber f) (fun _ => G)
theorem HCChainCofiberObj_eq {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Preadditive C] {F G : HCChainComplexOf C} {f : F ⟶ G} (h : HCChainHasCofiberOf f) :
    (haveI := h; HomologicalComplex.homotopyCofiber f) = HCChainCofiberObj f := by
  unfold HCChainCofiberObj; rw [dite_eq_left h]
noncomputable abbrev HCChainCofiberOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Preadditive C] {F G : HCChainComplexOf C} (f : F ⟶ G) : HCChainComplexOf C := HCChainCofiberObj f
open CategoryTheory in
noncomputable abbrev HCChainCofiberInrOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Preadditive C] {F G : HCChainComplexOf C} (f : F ⟶ G) : G ⟶ HCChainCofiberObj f :=
  @dite _ (HCChainHasCofiberOf f) (Classical.propDecidable _) (fun h => haveI := h; HomologicalComplex.homotopyCofiber.inr f ≫ CategoryTheory.eqToHom (HCChainCofiberObj_eq h)) (fun _ => 0)
abbrev HCChainHomotopyEquivOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Preadditive C] {K L : HCChainComplexOf C} (f : K ⟶ L) : Prop := HomologicalComplex.homotopyEquivalences C _ f
noncomputable def HCMappingConeOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Preadditive C] {F G : UCochainComplexOf C} (f : F ⟶ G) : UCochainComplexOf C :=
  @dite _ (HCCochainHasCofiberOf f) (Classical.propDecidable _) (fun h => haveI := h; CochainComplex.mappingCone f) (fun _ => G)
theorem HCMappingCone_eq {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Preadditive C] {F G : UCochainComplexOf C} {f : F ⟶ G} (h : HCCochainHasCofiberOf f) :
    (haveI := h; CochainComplex.mappingCone f) = HCMappingConeOf f := by
  unfold HCMappingConeOf; rw [dite_eq_left h]
open CategoryTheory in
noncomputable abbrev HCMappingConeInrOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Preadditive C] {F G : UCochainComplexOf C} (f : F ⟶ G) : G ⟶ HCMappingConeOf f :=
  @dite _ (HCCochainHasCofiberOf f) (Classical.propDecidable _) (fun h => haveI := h; CochainComplex.mappingCone.inr f ≫ CategoryTheory.eqToHom (HCMappingCone_eq h)) (fun _ => 0)
noncomputable abbrev HCShiftOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Preadditive C] (K : UCochainComplexOf C) (n : ℝ) : UCochainComplexOf C := (CochainComplex.shiftFunctor C ⌊n⌋).obj K
abbrev HCStrictlyGEOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C] (K : UCochainComplexOf C) (n : ℝ) : Prop := K.IsStrictlyGE ⌊n⌋
abbrev HCStrictlyLEOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C] (K : UCochainComplexOf C) (n : ℝ) : Prop := K.IsStrictlyLE ⌊n⌋
abbrev HCGEOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C] (K : UCochainComplexOf C) (n : ℝ) : Prop := K.IsGE ⌊n⌋
abbrev HCLEOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C] (K : UCochainComplexOf C) (n : ℝ) : Prop := K.IsLE ⌊n⌋
abbrev HCPlusOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C] (K : UCochainComplexOf C) : Prop := CochainComplex.plus C K
/-- (batch HD) The functor of two variables `C ⥤ C ⥤ D` of a functor `F : C ⥤ O` into a category
`O = Fun(C, D)` of functors (Mathlib's bifunctors are functors into `C ⥤ D`). -/
abbrev HDBifOf (C D : Type) {O : Type} [Leanify.Types.SmallCategory O] [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] [VZFunctorCatOf C D O]
    (F : UFunctorOf C O) : CategoryTheory.Functor C (UFunctorOf C D) :=
  CategoryTheory.Functor.comp F (VZFunctorCatOf.toFun (D := C) (E := D))
/-- (batch HD) A functor of two variables `F : C ⥤ C ⥤ D` preserves zero morphisms in each variable (the instances that
Mathlib asks of a bifunctor applied to complexes). -/
abbrev HDBiZeroOf {O C D : Type} [Leanify.Types.SmallCategory O] [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] [VZFunctorCatOf C D O] [CategoryTheory.Limits.HasZeroMorphisms C] [CategoryTheory.Preadditive D] (F : UFunctorOf C O) : Prop :=
  (HDBifOf C D F).PreservesZeroMorphisms ∧ ∀ X, ((HDBifOf C D F).obj X).PreservesZeroMorphisms
/-- (batch HD) Two cochain complexes `K`, `L` of `C` and a bifunctor `F : C ⥤ C ⥤ D` (`D` preadditive): `F` preserves zero
morphisms in each variable and the coproducts that the total complex of `F(K, L)` is made of exist (Mathlib
`HasMapBifunctor K L F`). -/
abbrev HDCochainHasTotalOf {O C D : Type} [Leanify.Types.SmallCategory O] [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] [VZFunctorCatOf C D O] [CategoryTheory.Limits.HasZeroMorphisms C] [CategoryTheory.Preadditive D] (K L : UCochainComplexOf C) (F : UFunctorOf C O) : Prop :=
  ∃ (_ : (HDBifOf C D F).PreservesZeroMorphisms) (_ : ∀ X, ((HDBifOf C D F).obj X).PreservesZeroMorphisms), CochainComplex.HasMapBifunctor K L (HDBifOf C D F)
/-- (batch HD) The total complex of `F(K, L)` where it exists (Mathlib `mapBifunctor K L F`), else the
objects `F(K^n)(L^n)` with zero differentials: never the meaning of a use, each of which asks the condition. -/
noncomputable def HDCochainTotalObj {O C D : Type} [Leanify.Types.SmallCategory O] [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] [VZFunctorCatOf C D O] [CategoryTheory.Limits.HasZeroMorphisms C] [CategoryTheory.Preadditive D] (K L : UCochainComplexOf C) (F : UFunctorOf C O) : UCochainComplexOf D :=
  @dite _ (HDCochainHasTotalOf (D := D) K L F) (Classical.propDecidable _) (fun h => haveI := h.1; haveI := h.2.1; haveI := h.2.2; CochainComplex.mapBifunctor K L (HDBifOf C D F)) (fun _ => { X := fun i => ((HDBifOf C D F).obj (K.X i)).obj (L.X i), d := fun _ _ => 0, shape := fun _ _ _ => rfl, d_comp_d' := fun _ _ _ _ _ => by simp })
theorem HDCochainTotalObj_eq {O C D : Type} [Leanify.Types.SmallCategory O] [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] [VZFunctorCatOf C D O] [CategoryTheory.Limits.HasZeroMorphisms C] [CategoryTheory.Preadditive D] {K L : UCochainComplexOf C} {F : UFunctorOf C O} (h : HDCochainHasTotalOf (D := D) K L F) :
    (haveI := h.1; haveI := h.2.1; haveI := h.2.2; CochainComplex.mapBifunctor K L (HDBifOf C D F)) = HDCochainTotalObj (D := D) K L F := by
  unfold HDCochainTotalObj; rw [dite_eq_left h]
noncomputable abbrev HDCochainTotalOf {O C D : Type} [Leanify.Types.SmallCategory O] [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] [VZFunctorCatOf C D O] [CategoryTheory.Limits.HasZeroMorphisms C] [CategoryTheory.Preadditive D] (K L : UCochainComplexOf C) (F : UFunctorOf C O) : UCochainComplexOf D := HDCochainTotalObj (D := D) K L F
abbrev HDCochainHasTotalMapOf {O C D : Type} [Leanify.Types.SmallCategory O] [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] [VZFunctorCatOf C D O] [CategoryTheory.Limits.HasZeroMorphisms C] [CategoryTheory.Preadditive D] {K₁ L₁ K₂ L₂ : UCochainComplexOf C} (_ : K₁ ⟶ L₁) (_ : K₂ ⟶ L₂) (F : UFunctorOf C O) : Prop :=
  HDCochainHasTotalOf (D := D) K₁ K₂ F ∧ HDCochainHasTotalOf (D := D) L₁ L₂ F
open CategoryTheory in
noncomputable abbrev HDCochainTotalMapOf {O C D : Type} [Leanify.Types.SmallCategory O] [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] [VZFunctorCatOf C D O] [CategoryTheory.Limits.HasZeroMorphisms C] [CategoryTheory.Preadditive D] {K₁ L₁ K₂ L₂ : UCochainComplexOf C} (f : K₁ ⟶ L₁) (g : K₂ ⟶ L₂) (F : UFunctorOf C O) :
    HDCochainTotalObj (D := D) K₁ K₂ F ⟶ HDCochainTotalObj (D := D) L₁ L₂ F :=
  @dite _ (HDCochainHasTotalMapOf (D := D) f g F) (Classical.propDecidable _) (fun h => haveI := h.1.1; haveI := h.1.2.1; haveI := h.1.2.2; haveI := h.2.2.2; eqToHom (HDCochainTotalObj_eq h.1).symm ≫ HomologicalComplex.mapBifunctorMap f g (HDBifOf C D F) (ComplexShape.up ℤ) ≫ eqToHom (HDCochainTotalObj_eq h.2)) (fun _ => 0)
open CategoryTheory in
noncomputable abbrev HDCochainTotalIncOf {O C D : Type} [Leanify.Types.SmallCategory O] [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] [VZFunctorCatOf C D O] [CategoryTheory.Limits.HasZeroMorphisms C] [CategoryTheory.Preadditive D] (K L : UCochainComplexOf C) (F : UFunctorOf C O) (p q : ℝ) :
    ((HDBifOf C D F).obj (K.X ⌊p⌋)).obj (L.X ⌊q⌋) ⟶ (HDCochainTotalObj (D := D) K L F).X (⌊p⌋ + ⌊q⌋) :=
  @dite _ (HDCochainHasTotalOf (D := D) K L F) (Classical.propDecidable _) (fun h => haveI := h.1; haveI := h.2.1; haveI := h.2.2; CochainComplex.ιMapBifunctor K L (HDBifOf C D F) ⌊p⌋ ⌊q⌋ (⌊p⌋ + ⌊q⌋) rfl ≫ eqToHom (congrArg (fun M : UCochainComplexOf D => M.X (⌊p⌋ + ⌊q⌋)) (HDCochainTotalObj_eq h))) (fun _ => 0)
/-- (batch HD) Two cochain complexes of a monoidal preadditive category have a tensor product: the coproducts of the objects
`K^p ⊗ L^q` with `p + q = n` exist (Mathlib `HomologicalComplex.HasTensor K L`). -/
abbrev HDCochainHasTensorOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Preadditive C] [CategoryTheory.MonoidalCategory C] [CategoryTheory.MonoidalPreadditive C] [CategoryTheory.Limits.HasZeroObject C] (K L : UCochainComplexOf C) : Prop := HomologicalComplex.HasTensor K L
/-- (batch HD) The tensor product of two cochain complexes where it exists (Mathlib `HomologicalComplex.tensorObj K L`), else
`K`: never the meaning of a use, each of which asks the condition. -/
noncomputable def HDCochainTensorObj {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Preadditive C] [CategoryTheory.MonoidalCategory C] [CategoryTheory.MonoidalPreadditive C] [CategoryTheory.Limits.HasZeroObject C] (K L : UCochainComplexOf C) : UCochainComplexOf C :=
  @dite _ (HDCochainHasTensorOf K L) (Classical.propDecidable _) (fun h => haveI := h; HomologicalComplex.tensorObj K L) (fun _ => K)
theorem HDCochainTensorObj_eq {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Preadditive C] [CategoryTheory.MonoidalCategory C] [CategoryTheory.MonoidalPreadditive C] [CategoryTheory.Limits.HasZeroObject C] {K L : UCochainComplexOf C} (h : HDCochainHasTensorOf K L) :
    (haveI := h; HomologicalComplex.tensorObj K L) = HDCochainTensorObj K L := by
  unfold HDCochainTensorObj; rw [dite_eq_left h]
noncomputable abbrev HDCochainTensorOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Preadditive C] [CategoryTheory.MonoidalCategory C] [CategoryTheory.MonoidalPreadditive C] [CategoryTheory.Limits.HasZeroObject C] (K L : UCochainComplexOf C) : UCochainComplexOf C := HDCochainTensorObj K L
open CategoryTheory MonoidalCategory in
noncomputable abbrev HDCochainTensorIncOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Preadditive C] [CategoryTheory.MonoidalCategory C] [CategoryTheory.MonoidalPreadditive C] [CategoryTheory.Limits.HasZeroObject C] (K L : UCochainComplexOf C) (p q : ℝ) :
    K.X ⌊p⌋ ⊗ L.X ⌊q⌋ ⟶ (HDCochainTensorObj K L).X (⌊p⌋ + ⌊q⌋) :=
  @dite _ (HDCochainHasTensorOf K L) (Classical.propDecidable _) (fun h => haveI := h; HomologicalComplex.ιTensorObj K L ⌊p⌋ ⌊q⌋ (⌊p⌋ + ⌊q⌋) rfl ≫ eqToHom (congrArg (fun M : UCochainComplexOf C => M.X (⌊p⌋ + ⌊q⌋)) (HDCochainTensorObj_eq h))) (fun _ => 0)
abbrev HDCochainHasTensorMapOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Preadditive C] [CategoryTheory.MonoidalCategory C] [CategoryTheory.MonoidalPreadditive C] [CategoryTheory.Limits.HasZeroObject C] {K₁ L₁ K₂ L₂ : UCochainComplexOf C} (_ : K₁ ⟶ L₁) (_ : K₂ ⟶ L₂) : Prop :=
  HDCochainHasTensorOf K₁ K₂ ∧ HDCochainHasTensorOf L₁ L₂
open CategoryTheory in
noncomputable abbrev HDCochainTensorMapOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Preadditive C] [CategoryTheory.MonoidalCategory C] [CategoryTheory.MonoidalPreadditive C] [CategoryTheory.Limits.HasZeroObject C] {K₁ L₁ K₂ L₂ : UCochainComplexOf C} (f : K₁ ⟶ L₁) (g : K₂ ⟶ L₂) :
    HDCochainTensorObj K₁ K₂ ⟶ HDCochainTensorObj L₁ L₂ :=
  @dite _ (HDCochainHasTensorMapOf f g) (Classical.propDecidable _) (fun h => haveI := h.1; haveI := h.2; eqToHom (HDCochainTensorObj_eq h.1).symm ≫ HomologicalComplex.tensorHom f g ≫ eqToHom (HDCochainTensorObj_eq h.2)) (fun _ => 0)
/-- (batch HD) Two chain complexes `K`, `L` of `C` and a bifunctor `F : C ⥤ C ⥤ D` (`D` preadditive): `F` preserves zero
morphisms in each variable and the coproducts that the total complex of `F(K, L)` is made of exist (Mathlib
`HasMapBifunctor K L F`). -/
abbrev HDChainHasTotalOf {O C D : Type} [Leanify.Types.SmallCategory O] [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] [VZFunctorCatOf C D O] [CategoryTheory.Limits.HasZeroMorphisms C] [CategoryTheory.Preadditive D] (K L : HCChainComplexOf C) (F : UFunctorOf C O) : Prop :=
  ∃ (_ : (HDBifOf C D F).PreservesZeroMorphisms) (_ : ∀ X, ((HDBifOf C D F).obj X).PreservesZeroMorphisms), HomologicalComplex.HasMapBifunctor K L (HDBifOf C D F) (ComplexShape.down ℕ)
/-- (batch HD) The total complex of `F(K, L)` where it exists (Mathlib `mapBifunctor K L F`), else the
objects `F(K^n)(L^n)` with zero differentials: never the meaning of a use, each of which asks the condition. -/
noncomputable def HDChainTotalObj {O C D : Type} [Leanify.Types.SmallCategory O] [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] [VZFunctorCatOf C D O] [CategoryTheory.Limits.HasZeroMorphisms C] [CategoryTheory.Preadditive D] (K L : HCChainComplexOf C) (F : UFunctorOf C O) : HCChainComplexOf D :=
  @dite _ (HDChainHasTotalOf (D := D) K L F) (Classical.propDecidable _) (fun h => haveI := h.1; haveI := h.2.1; haveI := h.2.2; HomologicalComplex.mapBifunctor K L (HDBifOf C D F) (ComplexShape.down ℕ)) (fun _ => { X := fun i => ((HDBifOf C D F).obj (K.X i)).obj (L.X i), d := fun _ _ => 0, shape := fun _ _ _ => rfl, d_comp_d' := fun _ _ _ _ _ => by simp })
theorem HDChainTotalObj_eq {O C D : Type} [Leanify.Types.SmallCategory O] [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] [VZFunctorCatOf C D O] [CategoryTheory.Limits.HasZeroMorphisms C] [CategoryTheory.Preadditive D] {K L : HCChainComplexOf C} {F : UFunctorOf C O} (h : HDChainHasTotalOf (D := D) K L F) :
    (haveI := h.1; haveI := h.2.1; haveI := h.2.2; HomologicalComplex.mapBifunctor K L (HDBifOf C D F) (ComplexShape.down ℕ)) = HDChainTotalObj (D := D) K L F := by
  unfold HDChainTotalObj; rw [dite_eq_left h]
noncomputable abbrev HDChainTotalOf {O C D : Type} [Leanify.Types.SmallCategory O] [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] [VZFunctorCatOf C D O] [CategoryTheory.Limits.HasZeroMorphisms C] [CategoryTheory.Preadditive D] (K L : HCChainComplexOf C) (F : UFunctorOf C O) : HCChainComplexOf D := HDChainTotalObj (D := D) K L F
abbrev HDChainHasTotalMapOf {O C D : Type} [Leanify.Types.SmallCategory O] [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] [VZFunctorCatOf C D O] [CategoryTheory.Limits.HasZeroMorphisms C] [CategoryTheory.Preadditive D] {K₁ L₁ K₂ L₂ : HCChainComplexOf C} (_ : K₁ ⟶ L₁) (_ : K₂ ⟶ L₂) (F : UFunctorOf C O) : Prop :=
  HDChainHasTotalOf (D := D) K₁ K₂ F ∧ HDChainHasTotalOf (D := D) L₁ L₂ F
open CategoryTheory in
noncomputable abbrev HDChainTotalMapOf {O C D : Type} [Leanify.Types.SmallCategory O] [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] [VZFunctorCatOf C D O] [CategoryTheory.Limits.HasZeroMorphisms C] [CategoryTheory.Preadditive D] {K₁ L₁ K₂ L₂ : HCChainComplexOf C} (f : K₁ ⟶ L₁) (g : K₂ ⟶ L₂) (F : UFunctorOf C O) :
    HDChainTotalObj (D := D) K₁ K₂ F ⟶ HDChainTotalObj (D := D) L₁ L₂ F :=
  @dite _ (HDChainHasTotalMapOf (D := D) f g F) (Classical.propDecidable _) (fun h => haveI := h.1.1; haveI := h.1.2.1; haveI := h.1.2.2; haveI := h.2.2.2; eqToHom (HDChainTotalObj_eq h.1).symm ≫ HomologicalComplex.mapBifunctorMap f g (HDBifOf C D F) (ComplexShape.down ℕ) ≫ eqToHom (HDChainTotalObj_eq h.2)) (fun _ => 0)
open CategoryTheory in
noncomputable abbrev HDChainTotalIncOf {O C D : Type} [Leanify.Types.SmallCategory O] [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] [VZFunctorCatOf C D O] [CategoryTheory.Limits.HasZeroMorphisms C] [CategoryTheory.Preadditive D] (K L : HCChainComplexOf C) (F : UFunctorOf C O) (p q : ℝ) :
    ((HDBifOf C D F).obj (K.X ⌊p⌋₊)).obj (L.X ⌊q⌋₊) ⟶ (HDChainTotalObj (D := D) K L F).X (⌊p⌋₊ + ⌊q⌋₊) :=
  @dite _ (HDChainHasTotalOf (D := D) K L F) (Classical.propDecidable _) (fun h => haveI := h.1; haveI := h.2.1; haveI := h.2.2; HomologicalComplex.ιMapBifunctor K L (HDBifOf C D F) (ComplexShape.down ℕ) ⌊p⌋₊ ⌊q⌋₊ (⌊p⌋₊ + ⌊q⌋₊) rfl ≫ eqToHom (congrArg (fun M : HCChainComplexOf D => M.X (⌊p⌋₊ + ⌊q⌋₊)) (HDChainTotalObj_eq h))) (fun _ => 0)
/-- (batch HD) Two chain complexes of a monoidal preadditive category have a tensor product: the coproducts of the objects
`K^p ⊗ L^q` with `p + q = n` exist (Mathlib `HomologicalComplex.HasTensor K L`). -/
abbrev HDChainHasTensorOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Preadditive C] [CategoryTheory.MonoidalCategory C] [CategoryTheory.MonoidalPreadditive C] [CategoryTheory.Limits.HasZeroObject C] (K L : HCChainComplexOf C) : Prop := HomologicalComplex.HasTensor K L
/-- (batch HD) The tensor product of two chain complexes where it exists (Mathlib `HomologicalComplex.tensorObj K L`), else
`K`: never the meaning of a use, each of which asks the condition. -/
noncomputable def HDChainTensorObj {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Preadditive C] [CategoryTheory.MonoidalCategory C] [CategoryTheory.MonoidalPreadditive C] [CategoryTheory.Limits.HasZeroObject C] (K L : HCChainComplexOf C) : HCChainComplexOf C :=
  @dite _ (HDChainHasTensorOf K L) (Classical.propDecidable _) (fun h => haveI := h; HomologicalComplex.tensorObj K L) (fun _ => K)
theorem HDChainTensorObj_eq {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Preadditive C] [CategoryTheory.MonoidalCategory C] [CategoryTheory.MonoidalPreadditive C] [CategoryTheory.Limits.HasZeroObject C] {K L : HCChainComplexOf C} (h : HDChainHasTensorOf K L) :
    (haveI := h; HomologicalComplex.tensorObj K L) = HDChainTensorObj K L := by
  unfold HDChainTensorObj; rw [dite_eq_left h]
noncomputable abbrev HDChainTensorOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Preadditive C] [CategoryTheory.MonoidalCategory C] [CategoryTheory.MonoidalPreadditive C] [CategoryTheory.Limits.HasZeroObject C] (K L : HCChainComplexOf C) : HCChainComplexOf C := HDChainTensorObj K L
open CategoryTheory MonoidalCategory in
noncomputable abbrev HDChainTensorIncOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Preadditive C] [CategoryTheory.MonoidalCategory C] [CategoryTheory.MonoidalPreadditive C] [CategoryTheory.Limits.HasZeroObject C] (K L : HCChainComplexOf C) (p q : ℝ) :
    K.X ⌊p⌋₊ ⊗ L.X ⌊q⌋₊ ⟶ (HDChainTensorObj K L).X (⌊p⌋₊ + ⌊q⌋₊) :=
  @dite _ (HDChainHasTensorOf K L) (Classical.propDecidable _) (fun h => haveI := h; HomologicalComplex.ιTensorObj K L ⌊p⌋₊ ⌊q⌋₊ (⌊p⌋₊ + ⌊q⌋₊) rfl ≫ eqToHom (congrArg (fun M : HCChainComplexOf C => M.X (⌊p⌋₊ + ⌊q⌋₊)) (HDChainTensorObj_eq h))) (fun _ => 0)
abbrev HDChainHasTensorMapOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Preadditive C] [CategoryTheory.MonoidalCategory C] [CategoryTheory.MonoidalPreadditive C] [CategoryTheory.Limits.HasZeroObject C] {K₁ L₁ K₂ L₂ : HCChainComplexOf C} (_ : K₁ ⟶ L₁) (_ : K₂ ⟶ L₂) : Prop :=
  HDChainHasTensorOf K₁ K₂ ∧ HDChainHasTensorOf L₁ L₂
open CategoryTheory in
noncomputable abbrev HDChainTensorMapOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Preadditive C] [CategoryTheory.MonoidalCategory C] [CategoryTheory.MonoidalPreadditive C] [CategoryTheory.Limits.HasZeroObject C] {K₁ L₁ K₂ L₂ : HCChainComplexOf C} (f : K₁ ⟶ L₁) (g : K₂ ⟶ L₂) :
    HDChainTensorObj K₁ K₂ ⟶ HDChainTensorObj L₁ L₂ :=
  @dite _ (HDChainHasTensorMapOf f g) (Classical.propDecidable _) (fun h => haveI := h.1; haveI := h.2; eqToHom (HDChainTensorObj_eq h.1).symm ≫ HomologicalComplex.tensorHom f g ≫ eqToHom (HDChainTensorObj_eq h.2)) (fun _ => 0)
/-- (batch HD) A cochain complex of a preadditive category has the biproducts `K^i ⊞ K^i` and the morphism `(𝟙, -𝟙) : K ⟶ K ⊞ K` has a homotopy cofiber, the cylinder of `K` (Mathlib
`K.HasCylinder`). -/
abbrev HDCochainHasCylinderOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Preadditive C] (K : UCochainComplexOf C) : Prop :=
  ∃ _ : ∀ i, CategoryTheory.Limits.HasBinaryBiproduct (K.X i) (K.X i), HomologicalComplex.HasCylinder K
/-- (batch HD) A cochain complex of a preadditive category has the biproducts `K^i ⊞ K^i` and the morphism `(𝟙, -𝟙) : K ⊞ K ⟶ K` has a homotopy fiber, the path object of `K` (Mathlib
`K.HasPathObject`). -/
abbrev HDCochainHasPathObjectOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Preadditive C] (K : UCochainComplexOf C) : Prop :=
  ∃ _ : ∀ i, CategoryTheory.Limits.HasBinaryBiproduct (K.X i) (K.X i), HomologicalComplex.HasPathObject K
noncomputable abbrev HDCochainCylinderOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Preadditive C] [CategoryTheory.Limits.HasBinaryBiproducts C] (K : UCochainComplexOf C) : UCochainComplexOf C := HomologicalComplex.cylinder K
noncomputable abbrev HDCochainPathObjectOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Preadditive C] [CategoryTheory.Limits.HasBinaryBiproducts C] (K : UCochainComplexOf C) : UCochainComplexOf C := HomologicalComplex.pathObject K
noncomputable abbrev HDCochainCylinderInlOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Preadditive C] [CategoryTheory.Limits.HasBinaryBiproducts C] (K : UCochainComplexOf C) : K ⟶ K.cylinder := HomologicalComplex.cylinder.ι₀ K
noncomputable abbrev HDCochainCylinderInrOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Preadditive C] [CategoryTheory.Limits.HasBinaryBiproducts C] (K : UCochainComplexOf C) : K ⟶ K.cylinder := HomologicalComplex.cylinder.ι₁ K
noncomputable abbrev HDCochainCylinderProjOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Preadditive C] [CategoryTheory.Limits.HasBinaryBiproducts C] (K : UCochainComplexOf C) : K.cylinder ⟶ K := HomologicalComplex.cylinder.π K
noncomputable abbrev HDCochainPathFstOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Preadditive C] [CategoryTheory.Limits.HasBinaryBiproducts C] (K : UCochainComplexOf C) : K.pathObject ⟶ K := HomologicalComplex.pathObject.π₀ K
noncomputable abbrev HDCochainPathSndOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Preadditive C] [CategoryTheory.Limits.HasBinaryBiproducts C] (K : UCochainComplexOf C) : K.pathObject ⟶ K := HomologicalComplex.pathObject.π₁ K
noncomputable abbrev HDCochainPathIncOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Preadditive C] [CategoryTheory.Limits.HasBinaryBiproducts C] (K : UCochainComplexOf C) : K ⟶ K.pathObject := HomologicalComplex.pathObject.ι K
abbrev HDCochainHasFiberOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Preadditive C] {F G : UCochainComplexOf C} (f : F ⟶ G) : Prop := HomologicalComplex.HasHomotopyFiber f
noncomputable abbrev HDCochainFiberOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Preadditive C] [CategoryTheory.Limits.HasBinaryBiproducts C] {F G : UCochainComplexOf C} (f : F ⟶ G) : UCochainComplexOf C := HomologicalComplex.homotopyFiber f
/-- (batch HD) A chain complex of a preadditive category has the biproducts `K^i ⊞ K^i` and the morphism `(𝟙, -𝟙) : K ⟶ K ⊞ K` has a homotopy cofiber, the cylinder of `K` (Mathlib
`K.HasCylinder`). -/
abbrev HDChainHasCylinderOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Preadditive C] (K : HCChainComplexOf C) : Prop :=
  ∃ _ : ∀ i, CategoryTheory.Limits.HasBinaryBiproduct (K.X i) (K.X i), HomologicalComplex.HasCylinder K
/-- (batch HD) A chain complex of a preadditive category has the biproducts `K^i ⊞ K^i` and the morphism `(𝟙, -𝟙) : K ⊞ K ⟶ K` has a homotopy fiber, the path object of `K` (Mathlib
`K.HasPathObject`). -/
abbrev HDChainHasPathObjectOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Preadditive C] (K : HCChainComplexOf C) : Prop :=
  ∃ _ : ∀ i, CategoryTheory.Limits.HasBinaryBiproduct (K.X i) (K.X i), HomologicalComplex.HasPathObject K
noncomputable abbrev HDChainCylinderOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Preadditive C] [CategoryTheory.Limits.HasBinaryBiproducts C] (K : HCChainComplexOf C) : HCChainComplexOf C := HomologicalComplex.cylinder K
noncomputable abbrev HDChainPathObjectOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Preadditive C] [CategoryTheory.Limits.HasBinaryBiproducts C] (K : HCChainComplexOf C) : HCChainComplexOf C := HomologicalComplex.pathObject K
noncomputable abbrev HDChainCylinderInlOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Preadditive C] [CategoryTheory.Limits.HasBinaryBiproducts C] (K : HCChainComplexOf C) : K ⟶ K.cylinder := HomologicalComplex.cylinder.ι₀ K
noncomputable abbrev HDChainCylinderInrOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Preadditive C] [CategoryTheory.Limits.HasBinaryBiproducts C] (K : HCChainComplexOf C) : K ⟶ K.cylinder := HomologicalComplex.cylinder.ι₁ K
noncomputable abbrev HDChainCylinderProjOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Preadditive C] [CategoryTheory.Limits.HasBinaryBiproducts C] (K : HCChainComplexOf C) : K.cylinder ⟶ K := HomologicalComplex.cylinder.π K
noncomputable abbrev HDChainPathFstOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Preadditive C] [CategoryTheory.Limits.HasBinaryBiproducts C] (K : HCChainComplexOf C) : K.pathObject ⟶ K := HomologicalComplex.pathObject.π₀ K
noncomputable abbrev HDChainPathSndOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Preadditive C] [CategoryTheory.Limits.HasBinaryBiproducts C] (K : HCChainComplexOf C) : K.pathObject ⟶ K := HomologicalComplex.pathObject.π₁ K
noncomputable abbrev HDChainPathIncOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Preadditive C] [CategoryTheory.Limits.HasBinaryBiproducts C] (K : HCChainComplexOf C) : K ⟶ K.pathObject := HomologicalComplex.pathObject.ι K
abbrev HDChainHasFiberOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Preadditive C] {F G : HCChainComplexOf C} (f : F ⟶ G) : Prop := HomologicalComplex.HasHomotopyFiber f
noncomputable abbrev HDChainFiberOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Preadditive C] [CategoryTheory.Limits.HasBinaryBiproducts C] {F G : HCChainComplexOf C} (f : F ⟶ G) : HCChainComplexOf C := HomologicalComplex.homotopyFiber f
noncomputable abbrev HDCoconeOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Preadditive C] [CategoryTheory.Limits.HasBinaryBiproducts C] {F G : UCochainComplexOf C} (f : F ⟶ G) : UCochainComplexOf C := CochainComplex.mappingCocone f
noncomputable abbrev HDTruncGEOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Abelian C] (K : UCochainComplexOf C) (n : ℝ) : UCochainComplexOf C := K.truncGE ⌊n⌋
noncomputable abbrev HDTruncLEOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Abelian C] (K : UCochainComplexOf C) (n : ℝ) : UCochainComplexOf C := K.truncLE ⌊n⌋
noncomputable abbrev HDTruncGEProjOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Abelian C] (K : UCochainComplexOf C) (n : ℝ) : K ⟶ K.truncGE ⌊n⌋ := K.πTruncGE ⌊n⌋
noncomputable abbrev HDTruncLEIncOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Abelian C] (K : UCochainComplexOf C) (n : ℝ) : K.truncLE ⌊n⌋ ⟶ K := K.ιTruncLE ⌊n⌋
noncomputable abbrev HDTruncGEMapOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Abelian C] {K L : UCochainComplexOf C} (f : K ⟶ L) (n : ℝ) : K.truncGE ⌊n⌋ ⟶ L.truncGE ⌊n⌋ := CochainComplex.truncGEMap f ⌊n⌋
noncomputable abbrev HDTruncLEMapOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Abelian C] {K L : UCochainComplexOf C} (f : K ⟶ L) (n : ℝ) : K.truncLE ⌊n⌋ ⟶ L.truncLE ⌊n⌋ := CochainComplex.truncLEMap f ⌊n⌋
/-! Agent FM, batch bFM1: families of morphisms `f : (j : J) → X j ⟶ Y j` (a family bound by
`Let $(f_i\colon X_i\to Y_i)_{i\in I}$ be a family of morphisms`), their products, coproducts and
biproducts, wide pullbacks, pushouts, equalizers and coequalizers. Each constant takes the family
as Lean's dependent function; its ends are found by unification (role `indexed`). -/
noncomputable abbrev FMPiLiftOf {J C : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.HasProductsOf C] {X : C} {Y : J → C} (f : (j : J) → X ⟶ Y j) : X ⟶ CategoryTheory.Limits.piObj Y := CategoryTheory.Limits.Pi.lift f
noncomputable abbrev FMSigmaDescOf {J C : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.HasCoproductsOf C] {X : C} {Y : J → C} (f : (j : J) → Y j ⟶ X) : CategoryTheory.Limits.sigmaObj Y ⟶ X := CategoryTheory.Limits.Sigma.desc f
noncomputable abbrev FMPiMapOf {J C : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.HasProductsOf C] {X Y : J → C} (f : (j : J) → X j ⟶ Y j) : CategoryTheory.Limits.piObj X ⟶ CategoryTheory.Limits.piObj Y := CategoryTheory.Limits.Pi.map f
noncomputable abbrev FMSigmaMapOf {J C : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.HasCoproductsOf C] {X Y : J → C} (f : (j : J) → X j ⟶ Y j) : CategoryTheory.Limits.sigmaObj X ⟶ CategoryTheory.Limits.sigmaObj Y := CategoryTheory.Limits.Sigma.map f
noncomputable abbrev FMBiproductLiftOf {J C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C] [CategoryTheory.Limits.HasFiniteBiproducts C] [Finite J] {X : C} {Y : J → C} (f : (j : J) → X ⟶ Y j) : X ⟶ CategoryTheory.Limits.biproduct Y := CategoryTheory.Limits.biproduct.lift f
noncomputable abbrev FMBiproductDescOf {J C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C] [CategoryTheory.Limits.HasFiniteBiproducts C] [Finite J] {X : C} {Y : J → C} (f : (j : J) → Y j ⟶ X) : CategoryTheory.Limits.biproduct Y ⟶ X := CategoryTheory.Limits.biproduct.desc f
noncomputable abbrev FMBiproductMapOf {J C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C] [CategoryTheory.Limits.HasFiniteBiproducts C] [Finite J] {X Y : J → C} (f : (j : J) → X j ⟶ Y j) : CategoryTheory.Limits.biproduct X ⟶ CategoryTheory.Limits.biproduct Y := CategoryTheory.Limits.biproduct.map f
abbrev FMHasWidePullbackOf {J C : Type} [Leanify.Types.SmallCategory C] {B : C} {Y : J → C} (f : (j : J) → Y j ⟶ B) : Prop := CategoryTheory.Limits.HasWidePullback B Y f
abbrev FMHasWidePushoutOf {J C : Type} [Leanify.Types.SmallCategory C] {B : C} {Y : J → C} (f : (j : J) → B ⟶ Y j) : Prop := CategoryTheory.Limits.HasWidePushout B Y f
noncomputable abbrev FMWidePullbackOf {J C : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.HasWidePullbacksOf C] {B : C} {Y : J → C} (f : (j : J) → Y j ⟶ B) : C := CategoryTheory.Limits.widePullback B Y f
noncomputable abbrev FMWidePushoutOf {J C : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.HasWidePushoutsOf C] {B : C} {Y : J → C} (f : (j : J) → B ⟶ Y j) : C := CategoryTheory.Limits.widePushout B Y f
noncomputable abbrev FMWidePullbackPiOf {J C : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.HasWidePullbacksOf C] {B : C} {Y : J → C} (f : (j : J) → Y j ⟶ B) (j : J) : CategoryTheory.Limits.widePullback B Y f ⟶ Y j := CategoryTheory.Limits.WidePullback.π f j
noncomputable abbrev FMWidePushoutIotaOf {J C : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.HasWidePushoutsOf C] {B : C} {Y : J → C} (f : (j : J) → B ⟶ Y j) (j : J) : Y j ⟶ CategoryTheory.Limits.widePushout B Y f := CategoryTheory.Limits.WidePushout.ι f j
noncomputable abbrev FMWidePullbackBaseOf {J C : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.HasWidePullbacksOf C] {B : C} {Y : J → C} (f : (j : J) → Y j ⟶ B) : CategoryTheory.Limits.widePullback B Y f ⟶ B := CategoryTheory.Limits.WidePullback.base f
noncomputable abbrev FMWidePushoutHeadOf {J C : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.HasWidePushoutsOf C] {B : C} {Y : J → C} (f : (j : J) → B ⟶ Y j) : B ⟶ CategoryTheory.Limits.widePushout B Y f := CategoryTheory.Limits.WidePushout.head f
/-- The condition of the factorization through a wide pullback: the family `g` and the morphism `h`
form a cone over the family `f`. -/
abbrev FMWidePullbackLiftDomOf {J C : Type} [Leanify.Types.SmallCategory C] {B W : C} {Y : J → C} (g : (j : J) → W ⟶ Y j) (h : W ⟶ B) (f : (j : J) → Y j ⟶ B) : Prop := ∀ j, CategoryTheory.CategoryStruct.comp (g j) (f j) = h
noncomputable abbrev FMWidePullbackLiftOf {J C : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.HasWidePullbacksOf C] {B W : C} {Y : J → C} (g : (j : J) → W ⟶ Y j) (h : W ⟶ B) (f : (j : J) → Y j ⟶ B) (w : ∀ j, CategoryTheory.CategoryStruct.comp (g j) (f j) = h) : W ⟶ CategoryTheory.Limits.widePullback B Y f := CategoryTheory.Limits.WidePullback.lift h g w
abbrev FMWidePushoutDescDomOf {J C : Type} [Leanify.Types.SmallCategory C] {B W : C} {Y : J → C} (g : (j : J) → Y j ⟶ W) (h : B ⟶ W) (f : (j : J) → B ⟶ Y j) : Prop := ∀ j, CategoryTheory.CategoryStruct.comp (f j) (g j) = h
noncomputable abbrev FMWidePushoutDescOf {J C : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.HasWidePushoutsOf C] {B W : C} {Y : J → C} (g : (j : J) → Y j ⟶ W) (h : B ⟶ W) (f : (j : J) → B ⟶ Y j) (w : ∀ j, CategoryTheory.CategoryStruct.comp (f j) (g j) = h) : CategoryTheory.Limits.widePushout B Y f ⟶ W := CategoryTheory.Limits.WidePushout.desc h g w
abbrev FMHasWideEqualizerOf {J C : Type} [Leanify.Types.SmallCategory C] {X Y : C} (f : J → (X ⟶ Y)) : Prop := CategoryTheory.Limits.HasWideEqualizer f
abbrev FMHasWideCoequalizerOf {J C : Type} [Leanify.Types.SmallCategory C] {X Y : C} (f : J → (X ⟶ Y)) : Prop := CategoryTheory.Limits.HasWideCoequalizer f
noncomputable abbrev FMWideEqualizerOf {J C : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.HasWideEqualizersOf C] {X Y : C} (f : J → (X ⟶ Y)) : C := CategoryTheory.Limits.wideEqualizer f
noncomputable abbrev FMWideCoequalizerOf {J C : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.HasWideCoequalizersOf C] {X Y : C} (f : J → (X ⟶ Y)) : C := CategoryTheory.Limits.wideCoequalizer f
noncomputable abbrev FMWideEqualizerIotaOf {J C : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.HasWideEqualizersOf C] {X Y : C} (f : J → (X ⟶ Y)) : CategoryTheory.Limits.wideEqualizer f ⟶ X := CategoryTheory.Limits.wideEqualizer.ι f
noncomputable abbrev FMWideCoequalizerPiOf {J C : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.HasWideCoequalizersOf C] {X Y : C} (f : J → (X ⟶ Y)) : Y ⟶ CategoryTheory.Limits.wideCoequalizer f := CategoryTheory.Limits.wideCoequalizer.π f
abbrev FMEffectiveEpiFamilyOf {J C : Type} [Leanify.Types.SmallCategory C] {B : C} {Y : J → C} (f : (j : J) → Y j ⟶ B) : Prop := CategoryTheory.EffectiveEpiFamily Y f
noncomputable abbrev MOWhiskerLeftOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.MonoidalCategory C] {Y₁ Y₂ : C} (X : C) (g : Y₁ ⟶ Y₂) : CategoryTheory.MonoidalCategoryStruct.tensorObj X Y₁ ⟶ CategoryTheory.MonoidalCategoryStruct.tensorObj X Y₂ :=
  CategoryTheory.MonoidalCategoryStruct.whiskerLeft X g
abbrev MOIhomOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.MonoidalCategory C] [CategoryTheory.MonoidalClosed C] (A : C) : UFunctorOf C C := CategoryTheory.ihom A
abbrev MOIhomObjOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.MonoidalCategory C] [CategoryTheory.MonoidalClosed C] (A X : C) : C := (CategoryTheory.ihom A).obj X
abbrev MOCurryOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.MonoidalCategory C] [CategoryTheory.MonoidalClosed C] {A Y X : C} (f : CategoryTheory.MonoidalCategoryStruct.tensorObj A Y ⟶ X) : Y ⟶ (CategoryTheory.ihom A).obj X := CategoryTheory.MonoidalClosed.curry f
abbrev MOUncurryOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.MonoidalCategory C] [CategoryTheory.MonoidalClosed C] {A Y X : C} (g : Y ⟶ (CategoryTheory.ihom A).obj X) : CategoryTheory.MonoidalCategoryStruct.tensorObj A Y ⟶ X := CategoryTheory.MonoidalClosed.uncurry g
abbrev MOCurry1Of {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.MonoidalCategory C] [CategoryTheory.MonoidalClosed C] {X Y : C} (f : X ⟶ Y) : CategoryTheory.MonoidalCategoryStruct.tensorUnit C ⟶ (CategoryTheory.ihom X).obj Y := CategoryTheory.MonoidalClosed.curry' f
abbrev MOUncurry1Of {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.MonoidalCategory C] [CategoryTheory.MonoidalClosed C] {X Y : C} (g : CategoryTheory.MonoidalCategoryStruct.tensorUnit C ⟶ (CategoryTheory.ihom X).obj Y) : X ⟶ Y := CategoryTheory.MonoidalClosed.uncurry' g
abbrev MOInternalIdOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.MonoidalCategory C] [CategoryTheory.MonoidalClosed C] (X : C) : CategoryTheory.MonoidalCategoryStruct.tensorUnit C ⟶ (CategoryTheory.ihom X).obj X := CategoryTheory.MonoidalClosed.id X
abbrev MOInternalCompOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.MonoidalCategory C] [CategoryTheory.MonoidalClosed C] (X Y Z : C) : CategoryTheory.MonoidalCategoryStruct.tensorObj ((CategoryTheory.ihom X).obj Y) ((CategoryTheory.ihom Y).obj Z) ⟶ (CategoryTheory.ihom X).obj Z := CategoryTheory.MonoidalClosed.comp X Y Z
abbrev MOUnitIsoSelfOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.MonoidalCategory C] [CategoryTheory.MonoidalClosed C] (X : C) : (CategoryTheory.ihom (CategoryTheory.MonoidalCategoryStruct.tensorUnit C)).obj X ⟶ X := (CategoryTheory.MonoidalClosed.unitIsoSelf X).hom
abbrev MOIhomCurryOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.MonoidalCategory C] [CategoryTheory.MonoidalClosed C] (X Y Z : C) : (CategoryTheory.ihom (CategoryTheory.MonoidalCategoryStruct.tensorObj X Y)).obj Z ⟶ (CategoryTheory.ihom Y).obj ((CategoryTheory.ihom X).obj Z) := CategoryTheory.MonoidalClosed.ihomCurry X Y Z
abbrev MOIhomUncurryOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.MonoidalCategory C] [CategoryTheory.MonoidalClosed C] (X Y Z : C) : (CategoryTheory.ihom Y).obj ((CategoryTheory.ihom X).obj Z) ⟶ (CategoryTheory.ihom (CategoryTheory.MonoidalCategoryStruct.tensorObj X Y)).obj Z := CategoryTheory.MonoidalClosed.ihomUncurry X Y Z
abbrev MOTensorMuOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.MonoidalCategory C] [CategoryTheory.BraidedCategory C] (X₁ X₂ Y₁ Y₂ : C) : CategoryTheory.MonoidalCategoryStruct.tensorObj (CategoryTheory.MonoidalCategoryStruct.tensorObj X₁ X₂) (CategoryTheory.MonoidalCategoryStruct.tensorObj Y₁ Y₂) ⟶ CategoryTheory.MonoidalCategoryStruct.tensorObj (CategoryTheory.MonoidalCategoryStruct.tensorObj X₁ Y₁) (CategoryTheory.MonoidalCategoryStruct.tensorObj X₂ Y₂) := CategoryTheory.MonoidalCategory.tensorμ X₁ X₂ Y₁ Y₂
abbrev MOTensorDeltaOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.MonoidalCategory C] [CategoryTheory.BraidedCategory C] (X₁ X₂ Y₁ Y₂ : C) : CategoryTheory.MonoidalCategoryStruct.tensorObj (CategoryTheory.MonoidalCategoryStruct.tensorObj X₁ Y₁) (CategoryTheory.MonoidalCategoryStruct.tensorObj X₂ Y₂) ⟶ CategoryTheory.MonoidalCategoryStruct.tensorObj (CategoryTheory.MonoidalCategoryStruct.tensorObj X₁ X₂) (CategoryTheory.MonoidalCategoryStruct.tensorObj Y₁ Y₂) := CategoryTheory.MonoidalCategory.tensorδ X₁ X₂ Y₁ Y₂
abbrev MOProdComparisonOf {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] [CategoryTheory.CartesianMonoidalCategory C] [CategoryTheory.CartesianMonoidalCategory D] (F : UFunctorOf C D) (A B : C) : F.obj (CategoryTheory.MonoidalCategoryStruct.tensorObj A B) ⟶ CategoryTheory.MonoidalCategoryStruct.tensorObj (F.obj A) (F.obj B) := CategoryTheory.CartesianMonoidalCategory.prodComparison F A B
abbrev MOTerminalComparisonOf {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] [CategoryTheory.CartesianMonoidalCategory C] [CategoryTheory.CartesianMonoidalCategory D] (F : UFunctorOf C D) : F.obj (CategoryTheory.MonoidalCategoryStruct.tensorUnit C) ⟶ CategoryTheory.MonoidalCategoryStruct.tensorUnit D := CategoryTheory.CartesianMonoidalCategory.terminalComparison F
abbrev MOCurriedTensorOf {O C : Type} [Leanify.Types.SmallCategory O] [Leanify.Types.SmallCategory C] [CategoryTheory.MonoidalCategory C] [VZFunctorCatOf C C O] (_ : Set C) : UFunctorOf C O :=
  CategoryTheory.Functor.comp (CategoryTheory.MonoidalCategory.curriedTensor C) VZFunctorCatOf.ofFun
abbrev MOTensorFunctorOf {P C : Type} [Leanify.Types.SmallCategory P] [Leanify.Types.SmallCategory C] [CategoryTheory.MonoidalCategory C] [VZProdCatOf C C P] (_ : Set P) : UFunctorOf P C :=
  CategoryTheory.Functor.comp (VZProdCatOf.toProd (C := C) (D := C) (P := P)) (CategoryTheory.MonoidalCategory.tensor C)
section VD1
open scoped CategoryTheory
abbrev VDIsTerminalObjectOf {C : Type} [Leanify.Types.SmallCategory C] (X : C) : Prop :=
  Nonempty (CategoryTheory.Limits.IsTerminal X)
abbrev VDIsInitialObjectOf {C : Type} [Leanify.Types.SmallCategory C] (X : C) : Prop :=
  Nonempty (CategoryTheory.Limits.IsInitial X)
abbrev VDProductLegsOf {C : Type} [Leanify.Types.SmallCategory C] {W X Y : C} (p : W ⟶ X) (q : W ⟶ Y) : Prop :=
  Nonempty (CategoryTheory.Limits.IsLimit (CategoryTheory.Limits.BinaryFan.mk p q))
abbrev VDCoproductLegsOf {C : Type} [Leanify.Types.SmallCategory C] {W X Y : C} (i : X ⟶ W) (j : Y ⟶ W) : Prop :=
  Nonempty (CategoryTheory.Limits.IsColimit (CategoryTheory.Limits.BinaryCofan.mk i j))
abbrev VDProductFamilyOf {J C : Type} [Leanify.Types.SmallCategory C] {X : C} {Y : J → C} (p : (j : J) → X ⟶ Y j) : Prop :=
  Nonempty (CategoryTheory.Limits.IsLimit (CategoryTheory.Limits.Fan.mk X p))
abbrev VDCoproductFamilyOf {J C : Type} [Leanify.Types.SmallCategory C] {X : C} {Y : J → C} (i : (j : J) → Y j ⟶ X) : Prop :=
  Nonempty (CategoryTheory.Limits.IsColimit (CategoryTheory.Limits.Cofan.mk X i))
abbrev VDBiproductLegsOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C] {W X Y : C} (p : W ⟶ X) (q : W ⟶ Y) (i : X ⟶ W) (j : Y ⟶ W) : Prop :=
  ∃ (h₁ : i ≫ p = 𝟙 X) (h₂ : i ≫ q = 0) (h₃ : j ≫ p = 0) (h₄ : j ≫ q = 𝟙 Y), Nonempty (CategoryTheory.Limits.BinaryBicone.IsBilimit ⟨W, p, q, i, j, h₁, h₂, h₃, h₄⟩)
abbrev VDBiproductFamilyOf {J C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C] {X : C} {Y : J → C} (p : (j : J) → X ⟶ Y j) (i : (j : J) → Y j ⟶ X) : Prop :=
  ∃ b : CategoryTheory.Limits.Bicone Y, ∃ h : b.pt = X, (∀ j, b.π j = CategoryTheory.eqToHom h ≫ p j) ∧ (∀ j, b.ι j = i j ≫ CategoryTheory.eqToHom h.symm) ∧ Nonempty b.IsBilimit
/-- A relation of morphisms with the same source and target as Mathlib's `HomRel C`. -/
def VDHomRel {C : Type} [Leanify.Types.SmallCategory C] (r : ArrowsOf C → ArrowsOf C → Prop) : HomRel C := fun X Y f g => r ⟨X, Y, f⟩ ⟨X, Y, g⟩
abbrev VDIsHomRelOf {C : Type} [Leanify.Types.SmallCategory C] (r : ArrowsOf C → ArrowsOf C → Prop) : Prop :=
  ∀ a b : ArrowsOf C, r a b → a.1 = b.1 ∧ a.2.1 = b.2.1
abbrev VDRelatedOf {C : Type} [Leanify.Types.SmallCategory C] {X Y X' Y' : C} (g : X ⟶ Y) (f : X' ⟶ Y') (r : ArrowsOf C → ArrowsOf C → Prop) : Prop :=
  r ⟨X', Y', f⟩ ⟨X, Y, g⟩
abbrev VDHomRelStablePostcompOf {C : Type} [Leanify.Types.SmallCategory C] (r : ArrowsOf C → ArrowsOf C → Prop) : Prop :=
  CategoryTheory.HomRel.IsStableUnderPostcomp (VDHomRel r)
abbrev VDHomRelStablePrecompOf {C : Type} [Leanify.Types.SmallCategory C] (r : ArrowsOf C → ArrowsOf C → Prop) : Prop :=
  CategoryTheory.HomRel.IsStableUnderPrecomp (VDHomRel r)
abbrev VDCongruenceOf {C : Type} [Leanify.Types.SmallCategory C] (r : ArrowsOf C → ArrowsOf C → Prop) : Prop :=
  CategoryTheory.Congruence (VDHomRel r)
abbrev VDHomRelShiftOf {C M : Type} [Leanify.Types.SmallCategory C] [AddMonoid M] [Leanify.Types.HasShiftBy M C] (r : ArrowsOf C → ArrowsOf C → Prop) (_ : Set M) : Prop :=
  HomRel.IsCompatibleWithShift (VDHomRel r) M
abbrev VDLeftHomotopyRelOf {C : Type} [Leanify.Types.SmallCategory C] [HomotopicalAlgebra.CategoryWithWeakEquivalences C] {X Y : C} (g f : X ⟶ Y) : Prop :=
  HomotopicalAlgebra.LeftHomotopyRel f g
abbrev VDRightHomotopyRelOf {C : Type} [Leanify.Types.SmallCategory C] [HomotopicalAlgebra.CategoryWithWeakEquivalences C] {X Y : C} (g f : X ⟶ Y) : Prop :=
  HomotopicalAlgebra.RightHomotopyRel f g
/-- A functor `F : J ⥤ Type`, given as the disjoint union `E` of its sets (Mathlib `Σ j, F.obj j`) with the maps
`F.map f` between the fibres. -/
class VDFunctorFamilyOf (J E : Type) [Leanify.Types.SmallCategory J] [Leanify.Types.TypeFamilyOf J E] where
  /-- The map of a morphism. -/
  map : ∀ {i j : J}, (i ⟶ j) → famOf J E i → famOf J E j
  /-- Identities act as the identity. -/
  map_id : ∀ (i : J) (x : famOf J E i), map (𝟙 i) x = x
  /-- Composites act by composition. -/
  map_comp : ∀ {i j k : J} (f : i ⟶ j) (g : j ⟶ k) (x : famOf J E i), map (f ≫ g) x = map g (map f x)
/-- The functor, as Mathlib's. -/
def VDFun (J E : Type) [Leanify.Types.SmallCategory J] [Leanify.Types.TypeFamilyOf J E] [VDFunctorFamilyOf J E] : CategoryTheory.Functor J Type where
  obj := famOf J E
  map f := TypeCat.ofHom (VDFunctorFamilyOf.map f)
  map_id i := by ext x; exact VDFunctorFamilyOf.map_id i x
  map_comp f g := by ext x; exact VDFunctorFamilyOf.map_comp f g x
/-- A presheaf of sets `F : Cᵒᵖ ⥤ Type`, given as the disjoint union `E` of its sets of sections with the
restrictions between the fibres. -/
class VDPresheafFamilyOf (C E : Type) [Leanify.Types.SmallCategory C] [Leanify.Types.TypeFamilyOf C E] where
  /-- The restriction along a morphism. -/
  map : ∀ {i j : C}, (i ⟶ j) → famOf C E j → famOf C E i
  /-- The restriction along an identity. -/
  map_id : ∀ (i : C) (x : famOf C E i), map (𝟙 i) x = x
  /-- The restriction along a composite. -/
  map_comp : ∀ {i j k : C} (f : i ⟶ j) (g : j ⟶ k) (x : famOf C E k), map (f ≫ g) x = map f (map g x)
/-- The presheaf, as Mathlib's. -/
def VDPre (C E : Type) [Leanify.Types.SmallCategory C] [Leanify.Types.TypeFamilyOf C E] [VDPresheafFamilyOf C E] : CategoryTheory.Functor Cᵒᵖ Type where
  obj X := famOf C E X.unop
  map f := TypeCat.ofHom (VDPresheafFamilyOf.map f.unop)
  map_id i := by ext x; exact VDPresheafFamilyOf.map_id i.unop x
  map_comp f g := by ext x; exact VDPresheafFamilyOf.map_comp g.unop f.unop x
/-- The element of the disjoint union that is the element `x` of the fibre over `j`. -/
noncomputable def VDIn {J E : Type} [Leanify.Types.TypeFamilyOf J E] (j : J) (x : famOf J E j) : E := (famEquivOf J E).symm ⟨j, x⟩
abbrev VDOverSourceOf {E J : Type} [Leanify.Types.SmallCategory J] [Leanify.Types.TypeFamilyOf J E] {i j : J} (x : E) (_ : i ⟶ j) : Prop :=
  fibreIndexOf x = i
abbrev VDOverTargetOf {E J : Type} [Leanify.Types.SmallCategory J] [Leanify.Types.TypeFamilyOf J E] {i j : J} (x : E) (_ : i ⟶ j) : Prop :=
  fibreIndexOf x = j
noncomputable abbrev VDTransportOf {E J : Type} [Leanify.Types.SmallCategory J] [Leanify.Types.TypeFamilyOf J E] [VDFunctorFamilyOf J E] {i j : J} (x : E) (f : i ⟶ j) : E :=
  @dite E (fibreIndexOf x = i) (Classical.propDecidable _) (fun h => VDIn j ((VDFun J E).map f (cast (congrArg (famOf J E) h) (famEquivOf J E x).2))) (fun _ => x)
noncomputable abbrev VDPresheafRestrictionOf {E C : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.TypeFamilyOf C E] [VDPresheafFamilyOf C E] {i j : C} (x : E) (f : i ⟶ j) : E :=
  @dite E (fibreIndexOf x = j) (Classical.propDecidable _) (fun h => VDIn i ((VDPre C E).map f.op (cast (congrArg (famOf C E) h) (famEquivOf C E x).2))) (fun _ => x)
abbrev VDFunctorSectionOf {E J : Type} [Leanify.Types.SmallCategory J] [Leanify.Types.TypeFamilyOf J E] [VDFunctorFamilyOf J E] (s : J → E) : Prop :=
  ∃ u ∈ (VDFun J E).sections, ∀ j, s j = VDIn j (u j)
noncomputable abbrev VDEventualRangeOf {E J : Type} [Leanify.Types.SmallCategory J] [Leanify.Types.TypeFamilyOf J E] [VDFunctorFamilyOf J E] (_ : Set E) (j : J) : Set E :=
  VDIn j '' (VDFun J E).eventualRange j
abbrev VDUniversalElementOf {E C : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.TypeFamilyOf C E] [VDPresheafFamilyOf C E] (x : E) : Prop :=
  (VDPre C E).IsRepresentedBy (X := (famEquivOf C E x).1) (famEquivOf C E x).2
abbrev VDCompatibleFamilyOf {I E C : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.TypeFamilyOf C E] [VDPresheafFamilyOf C E] {B : C} {X : I → C} (p : (i : I) → X i ⟶ B) (s : I → E) : Prop :=
  ∃ x : ∀ i, (VDPre C E).obj (Opposite.op (X i)), (∀ i, s i = VDIn (X i) (x i)) ∧ CategoryTheory.Presieve.Arrows.Compatible (VDPre C E) p x
theorem VDIn_equiv {J E : Type} [Leanify.Types.TypeFamilyOf J E] (j : J) (x : famOf J E j) : famEquivOf J E (VDIn j x) = ⟨j, x⟩ := Equiv.apply_symm_apply _ _
theorem VDIn_index {J E : Type} [Leanify.Types.TypeFamilyOf J E] (j : J) (x : famOf J E j) : fibreIndexOf (ι := J) (VDIn j x) = j :=
  congrArg Sigma.fst (VDIn_equiv j x)
theorem VDCast {J : Type} {A : J → Type} (q : Σ j, A j) (i : J) (x : A i) (e : q = ⟨i, x⟩) (h : q.1 = i) : cast (congrArg A h) q.2 = x := by
  subst e; rfl
theorem VDTransport_in {J E : Type} [Leanify.Types.SmallCategory J] [Leanify.Types.TypeFamilyOf J E] [VDFunctorFamilyOf J E] {i j : J} (x : famOf J E i) (f : i ⟶ j) :
    VDTransportOf (VDIn i x) f = VDIn j ((VDFun J E).map f x) := by
  unfold VDTransportOf; rw [dite_eq_left (VDIn_index i x)]; congr 2
  exact VDCast _ _ _ (VDIn_equiv i x) (VDIn_index i x)
theorem VDRestriction_in {C E : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.TypeFamilyOf C E] [VDPresheafFamilyOf C E] {i j : C} (x : famOf C E j) (f : i ⟶ j) :
    VDPresheafRestrictionOf (VDIn j x) f = VDIn i ((VDPre C E).map f.op x) := by
  unfold VDPresheafRestrictionOf; rw [dite_eq_left (VDIn_index j x)]; congr 2
  exact VDCast _ _ _ (VDIn_equiv j x) (VDIn_index j x)
theorem VDIn_injective {J E : Type} [Leanify.Types.TypeFamilyOf J E] (j : J) : Function.Injective (VDIn (E := E) (j := j)) := by
  intro x y h; have h := (famEquivOf J E).symm.injective h; exact eq_of_heq (Sigma.mk.inj h).2
theorem VDIn_self {J E : Type} [Leanify.Types.TypeFamilyOf J E] (x : E) : VDIn (fibreIndexOf (ι := J) x) (famEquivOf J E x).2 = x := Equiv.symm_apply_apply _ _
/-- A property of the value of a quantity that is defined under a condition, where the condition holds. -/
theorem VDDite {P : Prop} {d : Decidable P} {α : Type} {a : P → α} {b : ¬P → α} (Q : α → Prop) (h : P) (q : Q (a h)) : Q (@dite α P d a b) := by
  rw [dite_eq_left h]; exact q
abbrev VDLeftHomologyLegsOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C] {K H X Y Z : C} (i : K ⟶ Y) (π : K ⟶ H) (f : X ⟶ Y) (g : Y ⟶ Z) : Prop :=
  ∃ (w : f ≫ g = 0) (wi : i ≫ g = 0) (hi : CategoryTheory.Limits.IsLimit (CategoryTheory.Limits.KernelFork.ofι i wi)) (wπ : hi.lift (CategoryTheory.Limits.KernelFork.ofι f w) ≫ π = 0), Nonempty (CategoryTheory.Limits.IsColimit (CategoryTheory.Limits.CokernelCofork.ofπ π wπ))
abbrev VDRightHomologyLegsOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C] {Q H X Y Z : C} (p : Y ⟶ Q) (ι : H ⟶ Q) (f : X ⟶ Y) (g : Y ⟶ Z) : Prop :=
  ∃ (w : f ≫ g = 0) (wp : f ≫ p = 0) (hp : CategoryTheory.Limits.IsColimit (CategoryTheory.Limits.CokernelCofork.ofπ p wp)) (wι : ι ≫ hp.desc (CategoryTheory.Limits.CokernelCofork.ofπ g w) = 0), Nonempty (CategoryTheory.Limits.IsLimit (CategoryTheory.Limits.KernelFork.ofι ι wι))
/-- Mathlib's left homology data of the four morphisms. -/
noncomputable def VDLHD {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C] {K H X Y Z : C} {i : K ⟶ Y} {π : K ⟶ H} {f : X ⟶ Y} {g : Y ⟶ Z} (h : VDLeftHomologyLegsOf i π f g) : (CategoryTheory.ShortComplex.mk f g h.1).LeftHomologyData :=
  ⟨K, H, i, π, h.2.1, h.2.2.choose, h.2.2.choose_spec.1, h.2.2.choose_spec.2.some⟩
/-- Mathlib's right homology data of the four morphisms. -/
noncomputable def VDRHD {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C] {Q H X Y Z : C} {p : Y ⟶ Q} {ι : H ⟶ Q} {f : X ⟶ Y} {g : Y ⟶ Z} (h : VDRightHomologyLegsOf p ι f g) : (CategoryTheory.ShortComplex.mk f g h.1).RightHomologyData :=
  ⟨Q, H, p, ι, h.2.1, h.2.2.choose, h.2.2.choose_spec.1, h.2.2.choose_spec.2.some⟩
theorem VDLHas {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C] {K H X Y Z : C} {i : K ⟶ Y} {π : K ⟶ H} {f : X ⟶ Y} {g : Y ⟶ Z} (h : VDLeftHomologyLegsOf i π f g) : VZSCHasLeftHomologyOf f g := ⟨h.1, ⟨⟨VDLHD h⟩⟩⟩
theorem VDRHas {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C] {Q H X Y Z : C} {p : Y ⟶ Q} {ι : H ⟶ Q} {f : X ⟶ Y} {g : Y ⟶ Z} (h : VDRightHomologyLegsOf p ι f g) : VZSCHasRightHomologyOf f g := ⟨h.1, ⟨⟨VDRHD h⟩⟩⟩
theorem VDLegsOfLHD {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C] {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z} {w : f ≫ g = 0} (h : (CategoryTheory.ShortComplex.mk f g w).LeftHomologyData) : VDLeftHomologyLegsOf h.i h.π f g := ⟨w, h.wi, h.hi, h.wπ, ⟨h.hπ⟩⟩
theorem VDLegsOfRHD {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C] {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z} {w : f ≫ g = 0} (h : (CategoryTheory.ShortComplex.mk f g w).RightHomologyData) : VDRightHomologyLegsOf h.p h.ι f g := ⟨w, h.wp, h.hp, h.wι, ⟨h.hι⟩⟩
abbrev VDHomologyLegsOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C] {K Q H X Y Z : C} (i : K ⟶ Y) (π : K ⟶ H) (p : Y ⟶ Q) (ι : H ⟶ Q) (f : X ⟶ Y) (g : Y ⟶ Z) : Prop :=
  VDLeftHomologyLegsOf i π f g ∧ VDRightHomologyLegsOf p ι f g ∧ i ≫ p = π ≫ ι
noncomputable abbrev VDLeftDataHomologyIsoOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C] {K H X Y Z : C} (i : K ⟶ Y) (π : K ⟶ H) (f : X ⟶ Y) (g : Y ⟶ Z) : VZSCHomologyObj f g ⟶ H :=
  @dite _ (VDLeftHomologyLegsOf i π f g ∧ VZSCHasHomologyOf f g) (Classical.propDecidable _) (fun h => haveI := (h.2).2; CategoryTheory.eqToHom (VZSCHomologyObj_eq (h.2)).symm ≫ (VDLHD h.1).homologyIso.hom) (fun _ => 0)
noncomputable abbrev VDLeftDataCyclesIsoOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C] {K H X Y Z : C} (i : K ⟶ Y) (π : K ⟶ H) (f : X ⟶ Y) (g : Y ⟶ Z) : VZSCCyclesObj f g ⟶ K :=
  @dite _ (VDLeftHomologyLegsOf i π f g) (Classical.propDecidable _) (fun h => haveI := (VDLHas h).2; CategoryTheory.eqToHom (VZSCCyclesObj_eq (VDLHas h)).symm ≫ (VDLHD h).cyclesIso.hom) (fun _ => 0)
noncomputable abbrev VDLeftDataLeftHomologyIsoOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C] {K H X Y Z : C} (i : K ⟶ Y) (π : K ⟶ H) (f : X ⟶ Y) (g : Y ⟶ Z) : VZSCLeftHomologyObj f g ⟶ H :=
  @dite _ (VDLeftHomologyLegsOf i π f g) (Classical.propDecidable _) (fun h => haveI := (VDLHas h).2; CategoryTheory.eqToHom (VZSCLeftHomologyObj_eq (VDLHas h)).symm ≫ (VDLHD h).leftHomologyIso.hom) (fun _ => 0)
noncomputable abbrev VDRightDataHomologyIsoOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C] {Q H X Y Z : C} (p : Y ⟶ Q) (ι : H ⟶ Q) (f : X ⟶ Y) (g : Y ⟶ Z) : VZSCHomologyObj f g ⟶ H :=
  @dite _ (VDRightHomologyLegsOf p ι f g ∧ VZSCHasHomologyOf f g) (Classical.propDecidable _) (fun h => haveI := (h.2).2; CategoryTheory.eqToHom (VZSCHomologyObj_eq (h.2)).symm ≫ (VDRHD h.1).homologyIso.hom) (fun _ => 0)
noncomputable abbrev VDRightDataOpcyclesIsoOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C] {Q H X Y Z : C} (p : Y ⟶ Q) (ι : H ⟶ Q) (f : X ⟶ Y) (g : Y ⟶ Z) : VZSCOpcyclesObj f g ⟶ Q :=
  @dite _ (VDRightHomologyLegsOf p ι f g) (Classical.propDecidable _) (fun h => haveI := (VDRHas h).2; CategoryTheory.eqToHom (VZSCOpcyclesObj_eq (VDRHas h)).symm ≫ (VDRHD h).opcyclesIso.hom) (fun _ => 0)
noncomputable abbrev VDRightDataRightHomologyIsoOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C] {Q H X Y Z : C} (p : Y ⟶ Q) (ι : H ⟶ Q) (f : X ⟶ Y) (g : Y ⟶ Z) : VZSCRightHomologyObj f g ⟶ H :=
  @dite _ (VDRightHomologyLegsOf p ι f g) (Classical.propDecidable _) (fun h => haveI := (VDRHas h).2; CategoryTheory.eqToHom (VZSCRightHomologyObj_eq (VDRHas h)).symm ≫ (VDRHD h).rightHomologyIso.hom) (fun _ => 0)
noncomputable abbrev VDCycleLiftOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C] {A K H X Y Z : C} (k : A ⟶ Y) (i : K ⟶ Y) (π : K ⟶ H) (f : X ⟶ Y) (g : Y ⟶ Z) : A ⟶ K :=
  @dite _ (VDLeftHomologyLegsOf i π f g ∧ k ≫ g = 0) (Classical.propDecidable _) (fun h => (VDLHD h.1).liftK k h.2) (fun _ => 0)
abbrev VDComposesToZeroOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C] {X Y Y' Z : C} (f : X ⟶ Y) (g : Y' ⟶ Z) : Prop :=
  ∃ h : Y = Y', f ≫ CategoryTheory.eqToHom h ≫ g = 0
noncomputable abbrev VDOpcycleDescentOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C] {A Q H X Y Z : C} (k : Y ⟶ A) (p : Y ⟶ Q) (ι : H ⟶ Q) (f : X ⟶ Y) (g : Y ⟶ Z) : Q ⟶ A :=
  @dite _ (VDRightHomologyLegsOf p ι f g ∧ f ≫ k = 0) (Classical.propDecidable _) (fun h => (VDRHD h.1).descQ k h.2) (fun _ => 0)
noncomputable abbrev VDLeftRightComparisonOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C] {K H Q H' X Y Z : C} (i : K ⟶ Y) (π : K ⟶ H) (p : Y ⟶ Q) (ι : H' ⟶ Q) (f : X ⟶ Y) (g : Y ⟶ Z) : H ⟶ H' :=
  @dite _ (VDLeftHomologyLegsOf i π f g ∧ VDRightHomologyLegsOf p ι f g) (Classical.propDecidable _) (fun h => CategoryTheory.ShortComplex.leftRightHomologyComparison' (VDLHD h.1) (VDRHD h.2)) (fun _ => 0)
abbrev VDLeftHomologyMapOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C] {K₁ H₁ Y₁ K₂ H₂ Y₂ : C} (b : Y₁ ⟶ Y₂) (i₁ : K₁ ⟶ Y₁) (π₁ : K₁ ⟶ H₁) (i₂ : K₂ ⟶ Y₂) (π₂ : K₂ ⟶ H₂) (u : H₁ ⟶ H₂) : Prop :=
  ∃ (X₁ Z₁ X₂ Z₂ : C) (f₁ : X₁ ⟶ Y₁) (g₁ : Y₁ ⟶ Z₁) (f₂ : X₂ ⟶ Y₂) (g₂ : Y₂ ⟶ Z₂) (h₁ : VDLeftHomologyLegsOf i₁ π₁ f₁ g₁) (h₂ : VDLeftHomologyLegsOf i₂ π₂ f₂ g₂) (φ : CategoryTheory.ShortComplex.mk f₁ g₁ h₁.1 ⟶ CategoryTheory.ShortComplex.mk f₂ g₂ h₂.1), φ.τ₂ = b ∧ u = CategoryTheory.ShortComplex.leftHomologyMap' φ (VDLHD h₁) (VDLHD h₂)
abbrev VDCyclesMapOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C] {K₁ H₁ Y₁ K₂ H₂ Y₂ : C} (b : Y₁ ⟶ Y₂) (i₁ : K₁ ⟶ Y₁) (π₁ : K₁ ⟶ H₁) (i₂ : K₂ ⟶ Y₂) (π₂ : K₂ ⟶ H₂) (u : K₁ ⟶ K₂) : Prop :=
  ∃ (X₁ Z₁ X₂ Z₂ : C) (f₁ : X₁ ⟶ Y₁) (g₁ : Y₁ ⟶ Z₁) (f₂ : X₂ ⟶ Y₂) (g₂ : Y₂ ⟶ Z₂) (h₁ : VDLeftHomologyLegsOf i₁ π₁ f₁ g₁) (h₂ : VDLeftHomologyLegsOf i₂ π₂ f₂ g₂) (φ : CategoryTheory.ShortComplex.mk f₁ g₁ h₁.1 ⟶ CategoryTheory.ShortComplex.mk f₂ g₂ h₂.1), φ.τ₂ = b ∧ u = CategoryTheory.ShortComplex.cyclesMap' φ (VDLHD h₁) (VDLHD h₂)
abbrev VDRightHomologyMapOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C] {Q₁ H₁ Y₁ Q₂ H₂ Y₂ : C} (b : Y₁ ⟶ Y₂) (p₁ : Y₁ ⟶ Q₁) (ι₁ : H₁ ⟶ Q₁) (p₂ : Y₂ ⟶ Q₂) (ι₂ : H₂ ⟶ Q₂) (u : H₁ ⟶ H₂) : Prop :=
  ∃ (X₁ Z₁ X₂ Z₂ : C) (f₁ : X₁ ⟶ Y₁) (g₁ : Y₁ ⟶ Z₁) (f₂ : X₂ ⟶ Y₂) (g₂ : Y₂ ⟶ Z₂) (h₁ : VDRightHomologyLegsOf p₁ ι₁ f₁ g₁) (h₂ : VDRightHomologyLegsOf p₂ ι₂ f₂ g₂) (φ : CategoryTheory.ShortComplex.mk f₁ g₁ h₁.1 ⟶ CategoryTheory.ShortComplex.mk f₂ g₂ h₂.1), φ.τ₂ = b ∧ u = CategoryTheory.ShortComplex.rightHomologyMap' φ (VDRHD h₁) (VDRHD h₂)
abbrev VDOpcyclesMapOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C] {Q₁ H₁ Y₁ Q₂ H₂ Y₂ : C} (b : Y₁ ⟶ Y₂) (p₁ : Y₁ ⟶ Q₁) (ι₁ : H₁ ⟶ Q₁) (p₂ : Y₂ ⟶ Q₂) (ι₂ : H₂ ⟶ Q₂) (u : Q₁ ⟶ Q₂) : Prop :=
  ∃ (X₁ Z₁ X₂ Z₂ : C) (f₁ : X₁ ⟶ Y₁) (g₁ : Y₁ ⟶ Z₁) (f₂ : X₂ ⟶ Y₂) (g₂ : Y₂ ⟶ Z₂) (h₁ : VDRightHomologyLegsOf p₁ ι₁ f₁ g₁) (h₂ : VDRightHomologyLegsOf p₂ ι₂ f₂ g₂) (φ : CategoryTheory.ShortComplex.mk f₁ g₁ h₁.1 ⟶ CategoryTheory.ShortComplex.mk f₂ g₂ h₂.1), φ.τ₂ = b ∧ u = CategoryTheory.ShortComplex.opcyclesMap' φ (VDRHD h₁) (VDRHD h₂)
abbrev VDLeftDataPreservedOf {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] [CategoryTheory.Limits.HasZeroMorphisms C] [CategoryTheory.Limits.HasZeroMorphisms D] {K H X Y Z : C} (i : K ⟶ Y) (π : K ⟶ H) (f : X ⟶ Y) (g : Y ⟶ Z) (F : UFunctorOf C D) : Prop :=
  ∃ (h : VDLeftHomologyLegsOf i π f g) (_ : F.PreservesZeroMorphisms), (VDLHD h).IsPreservedBy F
abbrev VDRightDataPreservedOf {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] [CategoryTheory.Limits.HasZeroMorphisms C] [CategoryTheory.Limits.HasZeroMorphisms D] {Q H X Y Z : C} (p : Y ⟶ Q) (ι : H ⟶ Q) (f : X ⟶ Y) (g : Y ⟶ Z) (F : UFunctorOf C D) : Prop :=
  ∃ (h : VDRightHomologyLegsOf p ι f g) (_ : F.PreservesZeroMorphisms), (VDRHD h).IsPreservedBy F
abbrev VDSplittingLegsOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Preadditive C] {X Y Z : C} (r : Y ⟶ X) (s : Z ⟶ Y) (f : X ⟶ Y) (g : Y ⟶ Z) : Prop :=
  ∃ (w : f ≫ g = 0) (h : (CategoryTheory.ShortComplex.mk f g w).Splitting), h.r = r ∧ h.s = s
abbrev VDShapeEmbeddingOf {I J : Type} (f : I → J) (R : I → I → Prop) (S : J → J → Prop) : Prop :=
  ∃ (c : ComplexShape I) (c' : ComplexShape J) (e : c.Embedding c'), c.Rel = R ∧ c'.Rel = S ∧ e.f = f
abbrev VDShapeRelIffOf {I J : Type} (f : I → J) (R : I → I → Prop) (S : J → J → Prop) : Prop :=
  ∃ (c : ComplexShape I) (c' : ComplexShape J) (e : c.Embedding c'), c.Rel = R ∧ c'.Rel = S ∧ e.f = f ∧ e.IsRelIff
abbrev VDShapeTruncGEOf {I J : Type} (f : I → J) (R : I → I → Prop) (S : J → J → Prop) : Prop :=
  ∃ (c : ComplexShape I) (c' : ComplexShape J) (e : c.Embedding c'), c.Rel = R ∧ c'.Rel = S ∧ e.f = f ∧ e.IsTruncGE
abbrev VDShapeTruncLEOf {I J : Type} (f : I → J) (R : I → I → Prop) (S : J → J → Prop) : Prop :=
  ∃ (c : ComplexShape I) (c' : ComplexShape J) (e : c.Embedding c'), c.Rel = R ∧ c'.Rel = S ∧ e.f = f ∧ e.IsTruncLE
abbrev VDBoundaryGEOf {I J : Type} (i : I) (f : I → J) (R : I → I → Prop) (S : J → J → Prop) : Prop :=
  ∃ (c : ComplexShape I) (c' : ComplexShape J) (e : c.Embedding c'), c.Rel = R ∧ c'.Rel = S ∧ e.f = f ∧ e.BoundaryGE i
abbrev VDBoundaryLEOf {I J : Type} (i : I) (f : I → J) (R : I → I → Prop) (S : J → J → Prop) : Prop :=
  ∃ (c : ComplexShape I) (c' : ComplexShape J) (e : c.Embedding c'), c.Rel = R ∧ c'.Rel = S ∧ e.f = f ∧ e.BoundaryLE i
noncomputable abbrev VDExtendDownOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C] [CategoryTheory.Limits.HasZeroObject C] (K : HCChainComplexOf C) (n : ℝ) : UCochainComplexOf C :=
  K.extend (ComplexShape.embeddingUpIntLE ⌊n⌋)
noncomputable abbrev VDExtendDownMapOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C] [CategoryTheory.Limits.HasZeroObject C] {K L : HCChainComplexOf C} (f : K ⟶ L) (n : ℝ) : K.extend (ComplexShape.embeddingUpIntLE ⌊n⌋) ⟶ L.extend (ComplexShape.embeddingUpIntLE ⌊n⌋) :=
  HomologicalComplex.extendMap f (ComplexShape.embeddingUpIntLE ⌊n⌋)
noncomputable abbrev VDRestrictDownOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C] (K : UCochainComplexOf C) (n : ℝ) : HCChainComplexOf C :=
  K.restriction (ComplexShape.embeddingUpIntLE ⌊n⌋)
noncomputable abbrev VDRestrictDownMapOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C] {K L : UCochainComplexOf C} (f : K ⟶ L) (n : ℝ) : K.restriction (ComplexShape.embeddingUpIntLE ⌊n⌋) ⟶ L.restriction (ComplexShape.embeddingUpIntLE ⌊n⌋) :=
  HomologicalComplex.restrictionMap f (ComplexShape.embeddingUpIntLE ⌊n⌋)
noncomputable abbrev VDStupidLEOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C] [CategoryTheory.Limits.HasZeroObject C] (K : UCochainComplexOf C) (n : ℝ) : UCochainComplexOf C :=
  K.stupidTrunc (ComplexShape.embeddingUpIntLE ⌊n⌋)
noncomputable abbrev VDStupidGEOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C] [CategoryTheory.Limits.HasZeroObject C] (K : UCochainComplexOf C) (n : ℝ) : UCochainComplexOf C :=
  K.stupidTrunc (ComplexShape.embeddingUpIntGE ⌊n⌋)
noncomputable abbrev VDChainTruncLEOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Abelian C] (K : UCochainComplexOf C) (n : ℝ) : HCChainComplexOf C :=
  K.truncLE' (ComplexShape.embeddingUpIntLE ⌊n⌋)
noncomputable abbrev VDExtendHomologyIsoOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C] [CategoryTheory.Limits.HasZeroObject C] (K : HCChainComplexOf C) (n m : ℝ) : HCCochainHomologyObj (VDExtendDownOf K n) (n - m) ⟶ HCChainHomologyObj K m :=
  @dite _ (HCChainHasHomologyOf K m ∧ HCCochainHasHomologyOf (VDExtendDownOf K n) (n - m) ∧ (ComplexShape.embeddingUpIntLE ⌊n⌋).f ⌊m⌋₊ = ⌊n - m⌋) (Classical.propDecidable _) (fun h => haveI := h.1; haveI := h.2.1; CategoryTheory.eqToHom (HCCochainHomologyObj_eq h.2.1).symm ≫ (HomologicalComplex.extendHomologyIso K (ComplexShape.embeddingUpIntLE ⌊n⌋) h.2.2).hom ≫ CategoryTheory.eqToHom (HCChainHomologyObj_eq h.1)) (fun _ => 0)
noncomputable abbrev VDExtendCyclesIsoOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Limits.HasZeroMorphisms C] [CategoryTheory.Limits.HasZeroObject C] (K : HCChainComplexOf C) (n m : ℝ) : HCCochainCyclesObj (VDExtendDownOf K n) (n - m) ⟶ HCChainCyclesObj K m :=
  @dite _ (HCChainHasHomologyOf K m ∧ HCCochainHasHomologyOf (VDExtendDownOf K n) (n - m) ∧ (ComplexShape.embeddingUpIntLE ⌊n⌋).f ⌊m⌋₊ = ⌊n - m⌋) (Classical.propDecidable _) (fun h => haveI := h.1; haveI := h.2.1; CategoryTheory.eqToHom (HCCochainCyclesObj_eq h.2.1).symm ≫ (HomologicalComplex.extendCyclesIso K (ComplexShape.embeddingUpIntLE ⌊n⌋) h.2.2).hom ≫ CategoryTheory.eqToHom (HCChainCyclesObj_eq h.1)) (fun _ => 0)
abbrev VDSchemeHomIsOverOf {X Y S : LZSchemeOf} (f : X ⟶ Y) (p : X ⟶ S) (q : Y ⟶ S) : Prop :=
  letI : X.Over S := ⟨p⟩; letI : Y.Over S := ⟨q⟩; AlgebraicGeometry.Scheme.Hom.IsOver f S
/-- The partial map from `X` to `Y` of a dominant open immersion `j : U ⟶ X` and a morphism `f : U ⟶ Y`: its domain is
the range of `j`. -/
noncomputable def VDPartialMap {U X Y : LZSchemeOf} (j : U ⟶ X) (f : U ⟶ Y) (h : AlgebraicGeometry.IsOpenImmersion j ∧ AlgebraicGeometry.IsDominant j) : AlgebraicGeometry.Scheme.PartialMap X Y :=
  haveI := h.1; ⟨AlgebraicGeometry.Scheme.Hom.opensRange j, h.2.1, (AlgebraicGeometry.Scheme.Hom.isoOpensRange j).inv ≫ f⟩
abbrev VDPartialMapLegsOf {U X Y : LZSchemeOf} (_ : U ⟶ Y) (j : U ⟶ X) : Prop :=
  AlgebraicGeometry.IsOpenImmersion j ∧ AlgebraicGeometry.IsDominant j
abbrev VDPartialMapEquivOf {U V X Y : LZSchemeOf} (f : U ⟶ Y) (j : U ⟶ X) (g : V ⟶ Y) (k : V ⟶ X) : Prop :=
  ∃ (h₁ : AlgebraicGeometry.IsOpenImmersion j ∧ AlgebraicGeometry.IsDominant j) (h₂ : AlgebraicGeometry.IsOpenImmersion k ∧ AlgebraicGeometry.IsDominant k), (VDPartialMap j f h₁).equiv (VDPartialMap k g h₂)
abbrev VDPartialMapIsOverOf {U X Y S : LZSchemeOf} (f : U ⟶ Y) (j : U ⟶ X) (p : X ⟶ S) (q : Y ⟶ S) : Prop :=
  letI : X.Over S := ⟨p⟩; letI : Y.Over S := ⟨q⟩; ∃ h : AlgebraicGeometry.IsOpenImmersion j ∧ AlgebraicGeometry.IsDominant j, AlgebraicGeometry.Scheme.PartialMap.IsOver S (VDPartialMap j f h)
abbrev VDRationalMapIsOverOf {U X Y S : LZSchemeOf} (f : U ⟶ Y) (j : U ⟶ X) (p : X ⟶ S) (q : Y ⟶ S) : Prop :=
  letI : X.Over S := ⟨p⟩; letI : Y.Over S := ⟨q⟩; ∃ h : AlgebraicGeometry.IsOpenImmersion j ∧ AlgebraicGeometry.IsDominant j, AlgebraicGeometry.Scheme.RationalMap.IsOver S (VDPartialMap j f h).toRationalMap
abbrev VDRationalMapDominantOf {U X Y : LZSchemeOf} (f : U ⟶ Y) (j : U ⟶ X) : Prop :=
  ∃ h : AlgebraicGeometry.IsOpenImmersion j ∧ AlgebraicGeometry.IsDominant j, AlgebraicGeometry.Scheme.RationalMap.IsDominant (VDPartialMap j f h).toRationalMap
end VD1
abbrev VAIsLatticeHomOf {α β : Type} [Lattice α] [Lattice β] (f : α → β) : Prop :=
  ∃ ψ : LatticeHom α β, ⇑ψ = f
abbrev VAIsSupHomOf {α β : Type} [SemilatticeSup α] [SemilatticeSup β] (f : α → β) : Prop :=
  ∃ ψ : SupHom α β, ⇑ψ = f
abbrev VAIsInfHomOf {α β : Type} [SemilatticeInf α] [SemilatticeInf β] (f : α → β) : Prop :=
  ∃ ψ : InfHom α β, ⇑ψ = f
abbrev VAIsFrameHomOf {α β : Type} [CompleteLattice α] [CompleteLattice β] (f : α → β) : Prop :=
  ∃ ψ : FrameHom α β, ⇑ψ = f
abbrev VAIsCompleteLatticeHomOf {α β : Type} [CompleteLattice α] [CompleteLattice β] (f : α → β) : Prop :=
  ∃ ψ : CompleteLatticeHom α β, ⇑ψ = f
abbrev VAIsSSupHomOf {α β : Type} [CompleteLattice α] [CompleteLattice β] (f : α → β) : Prop :=
  ∃ ψ : sSupHom α β, ⇑ψ = f
abbrev VAIsTopHomOf {α β : Type} [LE α] [OrderTop α] [LE β] [OrderTop β] (f : α → β) : Prop :=
  f ⊤ = ⊤
abbrev VAIsBotHomOf {α β : Type} [LE α] [OrderBot α] [LE β] [OrderBot β] (f : α → β) : Prop :=
  f ⊥ = ⊥
abbrev VAIsStarMapOf {α β : Type} [Star α] [Star β] (f : α → β) : Prop :=
  ∀ x, f (Star.star x) = Star.star (f x)
abbrev VAIsCentroidHomOf {α : Type} [Ring α] (f : α → α) : Prop :=
  ∃ ψ : CentroidHom α, ⇑ψ = f
abbrev VAIsEquivariantOf {α β γ : Type} [Group γ] [MulAction γ α] [MulAction γ β] (f : α → β) : Prop :=
  ∃ ψ : α →ₑ[(id : γ → γ)] β, ⇑ψ = f
abbrev VAIsAddEquivariantOf {α β γ : Type} [AddGroup γ] [AddAction γ α] [AddAction γ β] (f : α → β) : Prop :=
  ∃ ψ : AddActionHom (id : γ → γ) α β, ⇑ψ = f
abbrev VAIsEquivariantAlongOf {α β γ δ : Type} [Group γ] [Group δ] [MulAction γ α] [MulAction δ β] (f : α → β) (φ : γ → δ) : Prop :=
  ∃ ψ : α →ₑ[φ] β, ⇑ψ = f
abbrev VAIsCoalgHomOf {α β γ : Type} [CommRing γ] [AddCommGroup α] [Module γ α] [Coalgebra γ α] [AddCommGroup β] [Module γ β] [Coalgebra γ β] (f : α → β) : Prop :=
  ∃ ψ : α →ₗc[γ] β, ⇑ψ = f
abbrev VAIsBialgHomOf {α β γ : Type} [CommRing γ] [Ring α] [Bialgebra γ α] [Ring β] [Bialgebra γ β] (f : α → β) : Prop :=
  ∃ ψ : α →ₐc[γ] β, ⇑ψ = f
abbrev VAIsLieModuleHomOf {α β γ δ : Type} [CommRing δ] [LieRing γ] [AddCommGroup α] [Module δ α] [LieRingModule γ α] [AddCommGroup β] [Module δ β] [LieRingModule γ β] (f : α → β) : Prop :=
  ∃ ψ : α →ₗ⁅δ, γ⁆ β, ⇑ψ = f
abbrev VAIsRelHomOf {α β : Type} (f : α → β) (r : α → α → Prop) (s : β → β → Prop) : Prop :=
  ∃ ψ : r →r s, ⇑ψ = f
abbrev VAIsGraphHomOf {α β : Type} (f : α → β) (G : SimpleGraph α) (H : SimpleGraph β) : Prop :=
  ∃ ψ : G →g H, ⇑ψ = f
abbrev VAIsGraphEmbOf {α β : Type} (f : α → β) (G : SimpleGraph α) (H : SimpleGraph β) : Prop :=
  ∃ ψ : G ↪g H, ⇑ψ = f
abbrev VAIsGradedRingHomOf {α β γ : Type} [Ring β] [Ring γ] (f : β → γ) (A : α → Set β) (B : α → Set γ) : Prop :=
  ∃ (A' : α → AddSubgroup β) (B' : α → AddSubgroup γ) (ψ : GradedRingHom A' B'), (∀ i, (A' i : Set β) = A i) ∧ (∀ i, (B' i : Set γ) = B i) ∧ ⇑ψ = f
abbrev VAIsIntertwiningOf {α β γ δ : Type} [CommRing δ] [Group α] [AddCommGroup β] [Module δ β] [AddCommGroup γ] [Module δ γ] (f : β → γ) (r : α → β → β) (s : α → γ → γ) : Prop :=
  ∃ (ρ : Representation δ α β) (σ : Representation δ α γ) (ψ : Representation.IntertwiningMap ρ σ), (∀ g v, ρ g v = r g v) ∧ (∀ g v, σ g v = s g v) ∧ ∀ v, ψ v = f v
abbrev VAIsQuadraticMapOf {α β γ : Type} [CommRing γ] [AddCommGroup α] [Module γ α] [AddCommGroup β] [Module γ β] (f : α → β) : Prop :=
  ∃ ψ : QuadraticMap γ α β, ⇑ψ = f
open Classical in
noncomputable abbrev VAQuadraticOfBilinOf {α β γ : Type} [CommRing γ] [AddCommGroup α] [Module γ α] [AddCommGroup β] [Module γ β] (B : α → α → β) : α → β :=
  if h : ∃ φ : LinearMap.BilinMap γ α β, ∀ x y, φ x y = B x y then ⇑(LinearMap.BilinMap.toQuadraticMap h.choose) else 0
open Classical in
noncomputable abbrev VAAssociatedBilinOf {α β γ : Type} [CommRing γ] [AddCommGroup α] [Module γ α] [AddCommGroup β] [Module γ β] (q : α → β) : α → α → β :=
  if h : (∃ φ : QuadraticMap γ α β, ⇑φ = q) ∧ IsUnit (2 : Module.End γ β) then
    letI : Invertible (2 : Module.End γ β) := h.2.invertible
    fun x y => QuadraticMap.associatedHom γ h.1.choose x y else 0
abbrev VAQuadraticEquivalentOf {α β γ : Type} [CommRing γ] [AddCommGroup α] [Module γ α] [AddCommGroup β] [Module γ β] (p : α → γ) (q : β → γ) : Prop :=
  ∃ (φ : QuadraticForm γ α) (ψ : QuadraticForm γ β), ⇑φ = p ∧ ⇑ψ = q ∧ QuadraticMap.Equivalent φ ψ
noncomputable abbrev VAWeightedSumSquaresOf {α β : Type} [Finite α] [CommRing β] (v w : α → β) : β :=
  letI := Fintype.ofFinite α; QuadraticMap.weightedSumSquares β w v
abbrev VAQuadraticIsometryOf {α β γ : Type} [CommRing γ] [AddCommGroup α] [Module γ α] [AddCommGroup β] [Module γ β] (f : α → β) (p : α → γ) (q : β → γ) : Prop :=
  ∃ (φ : QuadraticForm γ α) (ψ : QuadraticForm γ β) (e : φ →qᵢ ψ), ⇑φ = p ∧ ⇑ψ = q ∧ ⇑e = f
abbrev VAIsPMapOf {α β γ : Type} [Ring γ] [AddCommGroup α] [Module γ α] [AddCommGroup β] [Module γ β] (f : α → β) (D : Set α) : Prop :=
  ∃ T : α →ₗ.[γ] β, (T.domain : Set α) = D ∧ ∀ x : T.domain, T x = f x
open Classical in
noncomputable abbrev VAPMapKerOf {α β γ : Type} [Ring γ] [AddCommGroup α] [Module γ α] [AddCommGroup β] [Module γ β] (f : α → β) (D : Set α) : Set α :=
  if h : ∃ T : α →ₗ.[γ] β, (T.domain : Set α) = D ∧ ∀ x : T.domain, T x = f x then (h.choose.ker : Set α) else ∅
abbrev VAPMapIsClosableOf {α β γ : Type} [RCLike γ] [NormedAddCommGroup α] [InnerProductSpace γ α] [NormedAddCommGroup β] [InnerProductSpace γ β] (f : α → β) (D : Set α) : Prop :=
  ∃ T : α →ₗ.[γ] β, (T.domain : Set α) = D ∧ (∀ x : T.domain, T x = f x) ∧ T.IsClosable
open Classical in
noncomputable abbrev VAPMapClosureOf {α β γ : Type} [RCLike γ] [NormedAddCommGroup α] [InnerProductSpace γ α] [NormedAddCommGroup β] [InnerProductSpace γ β] (f : α → β) (D : Set α) : α → β :=
  fun x => if h : ∃ T : α →ₗ.[γ] β, (T.domain : Set α) = D ∧ ∀ x : T.domain, T x = f x then (if hx : x ∈ h.choose.closure.domain then h.choose.closure ⟨x, hx⟩ else 0) else 0
open Classical in
noncomputable abbrev VAPMapClosureDomainOf {α β γ : Type} [RCLike γ] [NormedAddCommGroup α] [InnerProductSpace γ α] [NormedAddCommGroup β] [InnerProductSpace γ β] (f : α → β) (D : Set α) : Set α :=
  if h : ∃ T : α →ₗ.[γ] β, (T.domain : Set α) = D ∧ ∀ x : T.domain, T x = f x then (h.choose.closure.domain : Set α) else ∅
open Classical in
noncomputable abbrev VAPMapAdjointOf {α β γ : Type} [RCLike γ] [NormedAddCommGroup α] [InnerProductSpace γ α] [NormedAddCommGroup β] [InnerProductSpace γ β] [CompleteSpace α] (f : α → β) (D : Set α) : β → α :=
  fun y => if h : ∃ T : α →ₗ.[γ] β, (T.domain : Set α) = D ∧ ∀ x : T.domain, T x = f x then (if hx : y ∈ h.choose.adjoint.domain then h.choose.adjoint ⟨y, hx⟩ else 0) else 0
open Classical in
noncomputable abbrev VAPMapAdjointDomainOf {α β γ : Type} [RCLike γ] [NormedAddCommGroup α] [InnerProductSpace γ α] [NormedAddCommGroup β] [InnerProductSpace γ β] [CompleteSpace α] (f : α → β) (D : Set α) : Set β :=
  if h : ∃ T : α →ₗ.[γ] β, (T.domain : Set α) = D ∧ ∀ x : T.domain, T x = f x then (h.choose.adjoint.domain : Set β) else ∅
open Classical in
noncomputable abbrev VALocMkOf {α β : Type} [CommMonoid α] [CommMonoid β] (x y : α) (f : α → β) (s : Set α) : β :=
  if h : ∃ (S : Submonoid α) (k : S.LocalizationMap β), ((S : Set α) = s ∧ ⇑k = f) ∧ y ∈ S then h.choose_spec.choose.mk' x ⟨y, h.choose_spec.choose_spec.2⟩ else 1
open Classical in
noncomputable abbrev VALocLiftOf {α β γ : Type} [CommMonoid α] [CommMonoid β] [CommMonoid γ] (g : α → γ) (f : α → β) (s : Set α) : β → γ :=
  if h : ∃ (S : Submonoid α) (k : S.LocalizationMap β) (φ : α →* γ), ((S : Set α) = s ∧ ⇑k = f ∧ ⇑φ = g) ∧ ∀ y : S, IsUnit (φ y) then
    ⇑(h.choose_spec.choose.lift h.choose_spec.choose_spec.choose_spec.2) else fun _ => 1
open Classical in
noncomputable abbrev VAAddLocMkOf {α β : Type} [AddCommMonoid α] [AddCommMonoid β] (x y : α) (f : α → β) (s : Set α) : β :=
  if h : ∃ (S : AddSubmonoid α) (k : S.LocalizationMap β), ((S : Set α) = s ∧ ⇑k = f) ∧ y ∈ S then h.choose_spec.choose.mk' x ⟨y, h.choose_spec.choose_spec.2⟩ else 0
open Classical in
noncomputable abbrev VAAddLocLiftOf {α β γ : Type} [AddCommMonoid α] [AddCommMonoid β] [AddCommMonoid γ] (g : α → γ) (f : α → β) (s : Set α) : β → γ :=
  if h : ∃ (S : AddSubmonoid α) (k : S.LocalizationMap β) (φ : α →+ γ), ((S : Set α) = s ∧ ⇑k = f ∧ ⇑φ = g) ∧ ∀ y : S, IsAddUnit (φ y) then
    ⇑(h.choose_spec.choose.lift h.choose_spec.choose_spec.choose_spec.2) else fun _ => 0
abbrev VAIsRootAdjoinedOf {α β : Type} [CommRing β] [Ring α] [Algebra β α] (a : α) (f : Polynomial β) : Prop :=
  ∃ h : IsAdjoinRoot α f, h.root = a
open Classical in
noncomputable abbrev VARootLiftOf {α β γ : Type} [CommRing β] [Ring α] [Algebra β α] [CommRing γ] (a : α) (f : Polynomial β) (i : β → γ) (x : γ) : α → γ :=
  if h : ∃ (h : IsAdjoinRoot α f) (j : β →+* γ), (h.root = a ∧ ⇑j = i) ∧ f.eval₂ j x = 0 then ⇑(h.choose.lift h.choose_spec.choose x h.choose_spec.choose_spec.2) else 0
open Classical in
noncomputable abbrev VARootAlgEquivOf {α β γ : Type} [CommRing β] [Ring α] [Algebra β α] [Ring γ] [Algebra β γ] (a : α) (c : γ) (f : Polynomial β) : α → γ :=
  if h : ∃ (h : IsAdjoinRoot α f) (k : IsAdjoinRoot γ f), h.root = a ∧ k.root = c then ⇑(h.choose.algEquiv h.choose_spec.choose) else 0
open Classical in
noncomputable abbrev VARootCoeffOf {α β : Type} [CommRing β] [Ring α] [Algebra β α] (z : α) (n : ℝ) (a : α) (f : Polynomial β) : β :=
  if h : ∃ h : IsAdjoinRootMonic α f, h.root = a then h.choose.coeff z ⌊n⌋₊ else 0
open Classical in
noncomputable abbrev VAHaarCharOf {α : Type} [Group α] [TopologicalSpace α] [MeasurableSpace α] [BorelSpace α] [IsTopologicalGroup α] [LocallyCompactSpace α] (f : α → α) : ℝ :=
  if h : ∃ e : α ≃ₜ* α, ⇑e = f then (MeasureTheory.mulEquivHaarChar h.choose : ℝ) else 0
open Classical in
noncomputable abbrev VAAddHaarCharOf {α : Type} [AddCommGroup α] [TopologicalSpace α] [MeasurableSpace α] [BorelSpace α] [IsTopologicalAddGroup α] [LocallyCompactSpace α] (f : α → α) : ℝ :=
  if h : ∃ e : α ≃ₜ+ α, ⇑e = f then (MeasureTheory.addEquivAddHaarChar h.choose : ℝ) else 0
/-- (VA) The points of the schemes, each with its scheme: a sort in `Type 1`, indexed by the scheme (`VASchemePointAt`, the
guard of role `guard1`); a claim binds a variable of it as a point `x : X` of the underlying space. -/
def VASchemePointsOf : Type 1 := Σ X : LZSchemeOf, (X : Type)
/-- The points of the scheme `X` (the type of its underlying space). -/
abbrev VASchemePointAt (X : LZSchemeOf) : Type :=
  X
noncomputable abbrev VASchemeImagePointOf {X Y : LZSchemeOf} (x : VASchemePointAt X) (f : X ⟶ Y) : VASchemePointAt Y :=
  (CategoryTheory.ConcreteCategory.hom (f : AlgebraicGeometry.Scheme.Hom X Y).base) x
noncomputable abbrev VASchemeStalkOf {X : LZSchemeOf} (x : VASchemePointAt X) : LZCommRingCatOf :=
  X.presheaf.stalk x
noncomputable abbrev VASchemeResidueFieldOf {X : LZSchemeOf} (x : VASchemePointAt X) : LZCommRingCatOf :=
  AlgebraicGeometry.Scheme.residueField X x
noncomputable abbrev VASchemeResidueOf {X : LZSchemeOf} (x : VASchemePointAt X) : VASchemeStalkOf x ⟶ VASchemeResidueFieldOf x :=
  AlgebraicGeometry.Scheme.residue X x
noncomputable abbrev VASchemeStalkMapOf {X Y : LZSchemeOf} (f : X ⟶ Y) (x : VASchemePointAt X) : VASchemeStalkOf (VASchemeImagePointOf x f) ⟶ VASchemeStalkOf x :=
  AlgebraicGeometry.Scheme.Hom.stalkMap (X := X) (Y := Y) f x
noncomputable abbrev VASchemeResidueFieldMapOf {X Y : LZSchemeOf} (f : X ⟶ Y) (x : VASchemePointAt X) : VASchemeResidueFieldOf (VASchemeImagePointOf x f) ⟶ VASchemeResidueFieldOf x :=
  AlgebraicGeometry.Scheme.Hom.residueFieldMap (X := X) (Y := Y) f x
noncomputable abbrev VASchemeFromSpecStalkOf {X : LZSchemeOf} (x : VASchemePointAt X) : LZSpecObjOf (VASchemeStalkOf x) ⟶ X :=
  AlgebraicGeometry.Scheme.fromSpecStalk X x
noncomputable abbrev VASchemeFromSpecResidueFieldOf {X : LZSchemeOf} (x : VASchemePointAt X) : LZSpecObjOf (VASchemeResidueFieldOf x) ⟶ X :=
  AlgebraicGeometry.Scheme.fromSpecResidueField X x
noncomputable abbrev VASchemeFiberOf {X Y : LZSchemeOf} (f : X ⟶ Y) (y : VASchemePointAt Y) : LZSchemeOf :=
  AlgebraicGeometry.Scheme.Hom.fiber (X := X) (Y := Y) f y
noncomputable abbrev VASchemeFiberToSpecOf {X Y : LZSchemeOf} (f : X ⟶ Y) (y : VASchemePointAt Y) : VASchemeFiberOf f y ⟶ LZSpecObjOf (VASchemeResidueFieldOf y) :=
  AlgebraicGeometry.Scheme.Hom.fiberToSpecResidueField (X := X) (Y := Y) f y
abbrev VASchemeGermInjectiveOf {X : LZSchemeOf} (x : VASchemePointAt X) : Prop :=
  AlgebraicGeometry.Scheme.IsGermInjectiveAt X x
abbrev VASchemeQuasiFiniteAtOf {X Y : LZSchemeOf} (f : X ⟶ Y) (x : VASchemePointAt X) : Prop :=
  AlgebraicGeometry.Scheme.Hom.QuasiFiniteAt (X := X) (Y := Y) f x
/-! ## Batch QA: affine subspaces, representations, prime spectra, rational functions, free groups,
free, tensor, exterior and Clifford algebras, Witt vectors, p-adic numbers, adjoined roots -/
abbrev QAIsAffineSubspaceOf {α β γ : Type} [Ring γ] [AddCommGroup β] [Module γ β] [AddTorsor β α] (s : Set α) : Prop :=
  ∃ K : AffineSubspace γ α, (K : Set α) = s
noncomputable abbrev QAAffineSpanOf {α β γ : Type} [Ring γ] [AddCommGroup β] [Module γ β] [AddTorsor β α] (s : Set α) : Set α :=
  (affineSpan γ s : Set α)
noncomputable abbrev QADirectionOf {α β γ : Type} [Ring γ] [AddCommGroup β] [Module γ β] [AddTorsor β α] (s : Set α) : Set β :=
  ((affineSpan γ s).direction : Set β)
abbrev QAParallelOf {α β γ : Type} [Ring γ] [AddCommGroup β] [Module γ β] [AddTorsor β α] (t : Set α) (s : Set α) : Prop :=
  ∃ K L : AffineSubspace γ α, (K : Set α) = s ∧ (L : Set α) = t ∧ K.Parallel L
noncomputable abbrev QAAffineThroughOf {α β γ : Type} [Ring γ] [AddCommGroup β] [Module γ β] [AddTorsor β α] (p : α) (d : Set β) : Set α :=
  (AffineSubspace.mk' p (Submodule.span γ d) : Set α)
abbrev QAIsAffineSubspaceVOf {α β : Type} [Ring β] [AddCommGroup α] [Module β α] (s : Set α) : Prop :=
  ∃ K : AffineSubspace β α, (K : Set α) = s
noncomputable abbrev QAAffineSpanVOf {α β : Type} [Ring β] [AddCommGroup α] [Module β α] (s : Set α) : Set α :=
  (affineSpan β s : Set α)
noncomputable abbrev QADirectionVOf {α β : Type} [Ring β] [AddCommGroup α] [Module β α] (s : Set α) : Set α :=
  ((affineSpan β s).direction : Set α)
abbrev QAParallelVOf {α β : Type} [Ring β] [AddCommGroup α] [Module β α] (t : Set α) (s : Set α) : Prop :=
  ∃ K L : AffineSubspace β α, (K : Set α) = s ∧ (L : Set α) = t ∧ K.Parallel L
noncomputable abbrev QAAffineThroughVOf {α β : Type} [Ring β] [AddCommGroup α] [Module β α] (p : α) (d : Set α) : Set α :=
  (AffineSubspace.mk' p (Submodule.span β d) : Set α)
abbrev QAWSameSideOf {α β γ : Type} [CommRing γ] [PartialOrder γ] [IsStrictOrderedRing γ] [AddCommGroup β] [Module γ β] [AddTorsor β α] (s : Set α) (y : α) (x : α) : Prop :=
  ∃ K : AffineSubspace γ α, (K : Set α) = s ∧ K.WSameSide x y
abbrev QASSameSideOf {α β γ : Type} [CommRing γ] [PartialOrder γ] [IsStrictOrderedRing γ] [AddCommGroup β] [Module γ β] [AddTorsor β α] (s : Set α) (y : α) (x : α) : Prop :=
  ∃ K : AffineSubspace γ α, (K : Set α) = s ∧ K.SSameSide x y
abbrev QAWOppSideOf {α β γ : Type} [CommRing γ] [PartialOrder γ] [IsStrictOrderedRing γ] [AddCommGroup β] [Module γ β] [AddTorsor β α] (s : Set α) (y : α) (x : α) : Prop :=
  ∃ K : AffineSubspace γ α, (K : Set α) = s ∧ K.WOppSide x y
abbrev QASOppSideOf {α β γ : Type} [CommRing γ] [PartialOrder γ] [IsStrictOrderedRing γ] [AddCommGroup β] [Module γ β] [AddTorsor β α] (s : Set α) (y : α) (x : α) : Prop :=
  ∃ K : AffineSubspace γ α, (K : Set α) = s ∧ K.SOppSide x y
abbrev QAProjectableOf {α β : Type} [NormedAddCommGroup β] [InnerProductSpace ℝ β] [MetricSpace α] [NormedAddTorsor β α] (s : Set α) : Prop :=
  (affineSpan ℝ s : Set α).Nonempty ∧ (affineSpan ℝ s).direction.HasOrthogonalProjection
open Classical in noncomputable abbrev QAEuclideanProjectionOf {α β : Type} [NormedAddCommGroup β] [InnerProductSpace ℝ β] [MetricSpace α] [NormedAddTorsor β α] (x : α) (s : Set α) : α :=
  if h : (affineSpan ℝ s : Set α).Nonempty ∧ (affineSpan ℝ s).direction.HasOrthogonalProjection then haveI := h.1.to_subtype; haveI := h.2; (EuclideanGeometry.orthogonalProjection (affineSpan ℝ s) x : α) else x
open Classical in noncomputable abbrev QAEuclideanReflectionOf {α β : Type} [NormedAddCommGroup β] [InnerProductSpace ℝ β] [MetricSpace α] [NormedAddTorsor β α] (x : α) (s : Set α) : α :=
  if h : (affineSpan ℝ s : Set α).Nonempty ∧ (affineSpan ℝ s).direction.HasOrthogonalProjection then haveI := h.1.to_subtype; haveI := h.2; EuclideanGeometry.reflection (affineSpan ℝ s) x else x
noncomputable abbrev QAPerpBisectorOf {α β : Type} [NormedAddCommGroup β] [InnerProductSpace ℝ β] [MetricSpace α] [NormedAddTorsor β α] (x : α) (y : α) : Set α :=
  (AffineSubspace.perpBisector x y : Set α)
abbrev QAProjectableVOf {α : Type} [NormedAddCommGroup α] [InnerProductSpace ℝ α] (s : Set α) : Prop :=
  (affineSpan ℝ s : Set α).Nonempty ∧ (affineSpan ℝ s).direction.HasOrthogonalProjection
open Classical in noncomputable abbrev QAEuclideanProjectionVOf {α : Type} [NormedAddCommGroup α] [InnerProductSpace ℝ α] (x : α) (s : Set α) : α :=
  if h : (affineSpan ℝ s : Set α).Nonempty ∧ (affineSpan ℝ s).direction.HasOrthogonalProjection then haveI := h.1.to_subtype; haveI := h.2; (EuclideanGeometry.orthogonalProjection (affineSpan ℝ s) x : α) else x
open Classical in noncomputable abbrev QAEuclideanReflectionVOf {α : Type} [NormedAddCommGroup α] [InnerProductSpace ℝ α] (x : α) (s : Set α) : α :=
  if h : (affineSpan ℝ s : Set α).Nonempty ∧ (affineSpan ℝ s).direction.HasOrthogonalProjection then haveI := h.1.to_subtype; haveI := h.2; EuclideanGeometry.reflection (affineSpan ℝ s) x else x
noncomputable abbrev QAPerpBisectorVOf {α : Type} [NormedAddCommGroup α] [InnerProductSpace ℝ α] (x : α) (y : α) : Set α :=
  (AffineSubspace.perpBisector x y : Set α)
theorem QAproj_singleton {α β : Type} [NormedAddCommGroup β] [InnerProductSpace ℝ β] [MetricSpace α] [NormedAddTorsor β α] (x a : α) :
    QAEuclideanProjectionOf x {a} = a := by
  have h : (affineSpan ℝ ({a} : Set α) : Set α).Nonempty ∧ (affineSpan ℝ ({a} : Set α)).direction.HasOrthogonalProjection := by
    constructor
    · simp
    · rw [direction_affineSpan, vectorSpan_singleton]; infer_instance
  dsimp only [QAEuclideanProjectionOf]; rw [dite_eq_left h]
  have := h.1.to_subtype; have := h.2
  exact (AffineSubspace.mem_affineSpan_singleton ℝ β).1 (Subtype.property _)
theorem QArefl_singleton {α β : Type} [NormedAddCommGroup β] [InnerProductSpace ℝ β] [MetricSpace α] [NormedAddTorsor β α] (a : α) :
    QAEuclideanReflectionOf a {a} = a := by
  dsimp only [QAEuclideanReflectionOf]; split_ifs with h
  · have := h.1.to_subtype; have := h.2
    exact (EuclideanGeometry.reflection_eq_self_iff _).2 (subset_affineSpan ℝ _ rfl)
  · rfl
/-- A map `G → V → V` that is a representation of `G` on `V` over `K`, as Mathlib's `Representation`. -/
abbrev QAIsRep (K : Type) {G V : Type} [Monoid G] [CommRing K] [AddCommGroup V] [Module K V] (r : G → V → V) : Prop :=
  ∃ ρ : Representation K G V, ∀ g v, ρ g v = r g v
/-- The representation with these values (the trivial one, where there is none: no entry uses it there). -/
noncomputable def QArep (K : Type) {G V : Type} [Monoid G] [CommRing K] [AddCommGroup V] [Module K V] (r : G → V → V) :
    Representation K G V := by
  classical exact if h : QAIsRep K r then h.choose else Representation.trivial K G V
theorem QArep_apply (K : Type) {G V : Type} [Monoid G] [CommRing K] [AddCommGroup V] [Module K V] {r : G → V → V}
    (h : QAIsRep K r) (g : G) (v : V) : QArep K r g v = r g v := by
  unfold QArep; rw [dite_eq_left h]; exact h.choose_spec g v
abbrev QAIsRepresentationOf {α β γ : Type} [Monoid α] [CommRing γ] [AddCommGroup β] [Module γ β] (r : α → β → β) : Prop :=
  QAIsRep γ r
abbrev QARepTrivialOf {α β γ : Type} [Monoid α] [CommRing γ] [AddCommGroup β] [Module γ β] (r : α → β → β) : Prop :=
  ∃ ρ : Representation γ α β, (∀ g v, ρ g v = r g v) ∧ ρ.IsTrivial
noncomputable abbrev QATrivialRepOf {α β γ : Type} [Monoid α] [CommRing γ] [AddCommGroup β] [Module γ β]  : α → β → β :=
  fun g v => Representation.trivial γ α β g v
abbrev QARepIrreducibleOf {α β γ : Type} [Monoid α] [Field γ] [AddCommGroup β] [Module γ β] (r : α → β → β) : Prop :=
  ∃ ρ : Representation γ α β, (∀ g v, ρ g v = r g v) ∧ ρ.IsIrreducible
abbrev QARepSemisimpleOf {α β γ : Type} [Monoid α] [Field γ] [AddCommGroup β] [Module γ β] (r : α → β → β) : Prop :=
  ∃ ρ : Representation γ α β, (∀ g v, ρ g v = r g v) ∧ ρ.IsSemisimpleRepresentation
noncomputable abbrev QARepInvariantsOf {α β γ : Type} [Group α] [CommRing γ] [AddCommGroup β] [Module γ β] (r : α → β → β) : Set β :=
  ((Representation.invariants (QArep γ r) : Submodule γ β) : Set β)
noncomputable abbrev QARepCoinvariantsKerOf {α β γ : Type} [Monoid α] [CommRing γ] [AddCommGroup β] [Module γ β] (r : α → β → β) : Set β :=
  (Representation.Coinvariants.ker (QArep γ r) : Set β)
abbrev QARepFiniteOf {α β γ : Type} [Monoid α] [Field γ] [AddCommGroup β] [Module γ β] (r : α → β → β) : Prop :=
  QAIsRep γ r ∧ Module.Finite γ β
noncomputable abbrev QARepCharacterOf {α β γ : Type} [Monoid α] [Field γ] [AddCommGroup β] [Module γ β] (r : α → β → β) (g : α) : γ :=
  (QArep γ r).character g
noncomputable abbrev QARepNormOf {α β γ : Type} [Group α] [Finite α] [CommRing γ] [AddCommGroup β] [Module γ β] (r : α → β → β) (v : β) : β :=
  (letI := Fintype.ofFinite α; (QArep γ r).norm v)
/-- The mean of the images of `v` under a representation of a finite group whose order is invertible in `K`
(`0`, where it is not: no entry uses it there). -/
noncomputable def QAaverage (K : Type) {G V : Type} [Group G] [Finite G] [CommRing K] [AddCommGroup V] [Module K V]
    (ρ : Representation K G V) (v : V) : V := by
  classical
  letI := Fintype.ofFinite G
  exact if h : IsUnit ((Fintype.card G : ℕ) : K) then (letI := h.invertible; ρ.averageMap v) else 0
abbrev QARepAverageableOf {α β γ : Type} [Group α] [Finite α] [CommRing γ] [AddCommGroup β] [Module γ β] (r : α → β → β) : Prop :=
  QAIsRep γ r ∧ IsUnit ((Nat.card α : ℕ) : γ)
noncomputable abbrev QARepAverageOf {α β γ : Type} [Group α] [Finite α] [CommRing γ] [AddCommGroup β] [Module γ β] (r : α → β → β) (v : β) : β :=
  QAaverage γ (QArep γ r) v
noncomputable abbrev QARepStabilizerOf {α β γ : Type} [Group α] [CommRing γ] [AddCommGroup β] [Module γ β] (r : α → β → β) (v : β) : Set α :=
  ((QArep γ r).stabilizer v : Set α)
abbrev QARepInvariantSubOf {α β γ : Type} [Monoid α] [CommRing γ] [AddCommGroup β] [Module γ β] (r : α → β → β) (W : Set β) : Prop :=
  ∃ (ρ : Representation γ α β) (U : Submodule γ β), (∀ g v, ρ g v = r g v) ∧ (U : Set β) = W ∧ U ∈ ρ.invtSubmodule
abbrev QAIsLinearFormOf {α β : Type} [CommRing β] [AddCommGroup α] [Module β α] (f : α → β) : Prop :=
  ∃ g : α →ₗ[β] β, ⇑g = f
abbrev QARepLinearFormOf {α β γ : Type} [Monoid α] [CommRing γ] [AddCommGroup β] [Module γ β] (f : β → γ) : Prop :=
  ∃ g : β →ₗ[γ] γ, ⇑g = f
/-- The linear form with these values (`0`, where the map is not linear: no entry uses it there). -/
noncomputable def QAlin {R M N : Type} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (f : M → N) : M →ₗ[R] N := by
  classical exact if h : ∃ g : M →ₗ[R] N, ⇑g = f then h.choose else 0
theorem QAlin_coe {R M N : Type} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (g : M →ₗ[R] N) : QAlin (R := R) ⇑g = g := by
  unfold QAlin; have h : ∃ g' : M →ₗ[R] N, ⇑g' = ⇑g := ⟨g, rfl⟩; rw [dite_eq_left h]; exact DFunLike.coe_injective h.choose_spec
noncomputable abbrev QARepDualOf {α β γ : Type} [Group α] [CommRing γ] [AddCommGroup β] [Module γ β] (r : α → β → β) (g : α) (f : β → γ) : β → γ :=
  ⇑((QArep γ r).dual g (QAlin f))
abbrev QARepLinearOf {α β γ δ : Type} [Monoid α] [CommRing δ] [AddCommGroup β] [Module δ β] [AddCommGroup γ] [Module δ γ] (f : β → γ) : Prop :=
  ∃ g : β →ₗ[δ] γ, ⇑g = f
abbrev QARepSecondOf {α β γ δ : Type} [Monoid α] [CommRing δ] [AddCommGroup β] [Module δ β] [AddCommGroup γ] [Module δ γ] (s : α → γ → γ) : Prop :=
  QAIsRep δ s
abbrev QARepFirstOf {α β γ δ : Type} [Monoid α] [CommRing δ] [AddCommGroup β] [Module δ β] [AddCommGroup γ] [Module δ γ] (s : α → β → β) : Prop :=
  QAIsRep δ s
noncomputable abbrev QARepLinHomOf {α β γ δ : Type} [Group α] [CommRing δ] [AddCommGroup β] [Module δ β] [AddCommGroup γ] [Module δ γ] (r : α → β → β) (s : α → γ → γ) (g : α) (f : β → γ) : β → γ :=
  ⇑(Representation.linHom (QArep δ r) (QArep δ s) g (QAlin f))
abbrev QAIntertwiningOf {α β γ δ : Type} [Monoid α] [CommRing δ] [AddCommGroup β] [Module δ β] [AddCommGroup γ] [Module δ γ] (r : α → β → β) (s : α → γ → γ) (f : β → γ) : Prop :=
  ∃ (ρ : Representation δ α β) (σ : Representation δ α γ) (φ : β →ₗ[δ] γ), (∀ g v, ρ g v = r g v) ∧ (∀ g v, σ g v = s g v) ∧ ⇑φ = f ∧ ρ.IsIntertwiningMap σ φ
/-- A set of points of the prime spectrum, as the set of these prime ideals. -/
abbrev QAspec {R : Type} [CommRing R] (X : Set (PrimeSpectrum R)) : Set (Set R) := {p | ∃ q ∈ X, (q.asIdeal : Set R) = p}
/-- A subset is a prime ideal, a point of the spectrum. -/
abbrev QAIsPrime {R : Type} [CommRing R] (p : Set R) : Prop := ∃ q : PrimeSpectrum R, (q.asIdeal : Set R) = p
noncomputable abbrev QAPrimeSpecOf {α : Type} [CommRing α]  : Set (Set α) :=
  QAspec (Set.univ : Set (PrimeSpectrum α))
noncomputable abbrev QASpecZeroLocusOf {α : Type} [CommRing α] (s : Set α) : Set (Set α) :=
  QAspec (PrimeSpectrum.zeroLocus s)
noncomputable abbrev QASpecBasicOpenOf {α : Type} [CommRing α] (a : α) : Set (Set α) :=
  QAspec (PrimeSpectrum.basicOpen a : Set (PrimeSpectrum α))
abbrev QASpecPointsOf {α : Type} [CommRing α] (Z : Set (Set α)) : Prop :=
  ∀ p ∈ Z, QAIsPrime p
noncomputable abbrev QASpecVanishingOf {α : Type} [CommRing α] (Z : Set (Set α)) : Set α :=
  (PrimeSpectrum.vanishingIdeal {q : PrimeSpectrum α | (q.asIdeal : Set α) ∈ Z} : Set α)
noncomputable abbrev QAClosedPointOf {α : Type} [CommRing α] [IsLocalRing α]  : Set α :=
  ((IsLocalRing.closedPoint α).asIdeal : Set α)
abbrev QASpecPointTargetOf {α β : Type} [CommRing α] [CommRing β] (p : Set β) : Prop :=
  QAIsPrime p
noncomputable abbrev QASpecComapOf {α β : Type} [CommRing α] [CommRing β] (p : Set β) (f : α → β) : Set α :=
  {x | ∃ (φ : α →+* β) (q : PrimeSpectrum β), ⇑φ = f ∧ (q.asIdeal : Set β) = p ∧ x ∈ (PrimeSpectrum.comap φ q).asIdeal}
abbrev QAHomFlatOf {α β : Type} [CommRing α] [CommRing β] (f : α → β) : Prop :=
  ∃ φ : α →+* β, ⇑φ = f ∧ φ.Flat ∧ φ.Finite
abbrev QASpecPointOf {α : Type} [CommRing α] (p : Set α) : Prop :=
  QAIsPrime p
noncomputable abbrev QAModuleSupportOf {α β : Type} [CommRing β] [AddCommGroup α] [Module β α]  : Set (Set β) :=
  QAspec (Module.support β α)
noncomputable abbrev QAFreeLocusOf {α β : Type} [CommRing β] [AddCommGroup α] [Module β α]  : Set (Set β) :=
  QAspec (Module.freeLocus β α)
abbrev QARankPointOf {α β : Type} [CommRing β] [AddCommGroup α] [Module β α] (p : Set β) : Prop :=
  QAIsPrime p ∧ Module.Finite β α ∧ Module.Projective β α
open Classical in noncomputable abbrev QARankAtOf {α β : Type} [CommRing β] [AddCommGroup α] [Module β α] (p : Set β) : ℝ :=
  if h : QAIsPrime p then (Module.rankAtStalk (R := β) α h.choose : ℝ) else 0
noncomputable abbrev QASmoothLocusOf {α β : Type} [CommRing β] [CommRing α] [Algebra β α]  : Set (Set α) :=
  QAspec (Algebra.smoothLocus β α)
noncomputable abbrev QAEtaleLocusOf {α β : Type} [CommRing β] [CommRing α] [Algebra β α]  : Set (Set α) :=
  QAspec (Algebra.etaleLocus β α)
noncomputable abbrev QAUnramifiedLocusOf {α β : Type} [CommRing β] [CommRing α] [Algebra β α]  : Set (Set α) :=
  QAspec (Algebra.unramifiedLocus β α)
noncomputable instance QARatFuncField (α : Type) [Field α] : Field (RatFunc α) := inferInstance
abbrev QARatFuncCoeffOf {α : Type} [Field α] (f : RatFunc α) (c : α) : Prop :=
  (∃ i, f.num.coeff i = c) ∨ ∃ i, f.denom.coeff i = c
noncomputable abbrev QARatFuncXOf {α : Type} [Field α]  : RatFunc α :=
  (RatFunc.X : RatFunc α)
noncomputable abbrev QARatFuncCOf {α : Type} [Field α] (a : α) : RatFunc α :=
  RatFunc.C a
noncomputable abbrev QARatFuncPolyOf {α : Type} [Field α] (p : Polynomial α) : RatFunc α :=
  algebraMap (Polynomial α) (RatFunc α) p
abbrev QAPolyNonzeroOf {α : Type} [Field α] (q : Polynomial α) : Prop :=
  q ≠ 0
noncomputable abbrev QARatFuncMkOf {α : Type} [Field α] (p : Polynomial α) (q : Polynomial α) : RatFunc α :=
  RatFunc.mk p q
noncomputable abbrev QARatFuncNumOf {α : Type} [Field α] (f : RatFunc α) : Polynomial α :=
  f.num
noncomputable abbrev QARatFuncDenomOf {α : Type} [Field α] (f : RatFunc α) : Polynomial α :=
  f.denom
noncomputable abbrev QARatFuncDegreeOf {α : Type} [Field α] (f : RatFunc α) : ℝ :=
  ((f.intDegree : ℤ) : ℝ)
abbrev QARatFuncRegularAtOf {α : Type} [Field α] (f : RatFunc α) (a : α) : Prop :=
  f.denom.eval a ≠ 0
noncomputable abbrev QARatFuncEvalOf {α : Type} [Field α] (f : RatFunc α) (a : α) : α :=
  RatFunc.eval (RingHom.id α) a f
open Classical in noncomputable abbrev QARatFuncMapOf {α β : Type} [Field α] [Field β] (f : RatFunc α) (g : α → β) : RatFunc β :=
  if h : ∃ φ : α →+* β, ⇑φ = g then RatFunc.mapRingHom (Polynomial.mapRingHom h.choose) (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ (Polynomial.map_injective _ h.choose.injective)) f else 0
noncomputable abbrev QARatFuncLaurentOf {α : Type} [Field α] (f : RatFunc α) (a : α) : RatFunc α :=
  RatFunc.laurent a f
noncomputable instance QAFreeGroupGroup (α : Type) : Group (FreeGroup α) := inferInstance
noncomputable abbrev QAFreeGroupOf {α : Type} (A : Set α) : Set (FreeGroup α) :=
  (Subgroup.closure (FreeGroup.of '' A) : Set (FreeGroup α))
abbrev QAFreeGroupLetterOf {α : Type} (w : FreeGroup α) (x : α) : Prop :=
  ∃ b, (x, b) ∈ (letI := Classical.decEq α; w.toWord)
noncomputable abbrev QAFreeGroupOfOf {α : Type} (x : α) : FreeGroup α :=
  FreeGroup.of x
noncomputable abbrev QAFreeGroupLiftOf {α β : Type} [Group β] (w : FreeGroup α) (f : α → β) : β :=
  FreeGroup.lift f w
noncomputable abbrev QAFreeGroupMapOf {α β : Type} (w : FreeGroup α) (f : α → β) : FreeGroup β :=
  FreeGroup.map f w
noncomputable abbrev QAFreeGroupNormOf {α : Type} (w : FreeGroup α) : ℝ :=
  (letI := Classical.decEq α; (w.norm : ℝ))
noncomputable abbrev QAFreeGroupProdOf {α : Type} [Group α] (w : FreeGroup α) : α :=
  FreeGroup.prod w
noncomputable abbrev QAFreeGroupSumOf {α : Type} [AddGroup α] (w : FreeGroup α) : α :=
  FreeGroup.sum w
/-- An element of some group presented by relations between the elements of `α`, with its relations. -/
def QAPresentedOf (α : Type) : Type := Σ r : Set (FreeGroup α), PresentedGroup r
noncomputable abbrev QAPresentedMkOf {α : Type} (w : FreeGroup α) (r : Set (FreeGroup α)) : QAPresentedOf α :=
  ⟨r, PresentedGroup.mk r w⟩
noncomputable abbrev QAExteriorAddOf {α β : Type} [CommRing β] [AddCommGroup α] [Module β α] (a : ExteriorAlgebra β α) (b : ExteriorAlgebra β α) : ExteriorAlgebra β α :=
  a + b
noncomputable abbrev QAExteriorMulOf {α β : Type} [CommRing β] [AddCommGroup α] [Module β α] (a : ExteriorAlgebra β α) (b : ExteriorAlgebra β α) : ExteriorAlgebra β α :=
  a * b
noncomputable abbrev QAExteriorSubOf {α β : Type} [CommRing β] [AddCommGroup α] [Module β α] (a : ExteriorAlgebra β α) (b : ExteriorAlgebra β α) : ExteriorAlgebra β α :=
  a - b
noncomputable abbrev QATensorAddOf {α β : Type} [CommRing β] [AddCommGroup α] [Module β α] (a : TensorAlgebra β α) (b : TensorAlgebra β α) : TensorAlgebra β α :=
  a + b
noncomputable abbrev QATensorMulOf {α β : Type} [CommRing β] [AddCommGroup α] [Module β α] (a : TensorAlgebra β α) (b : TensorAlgebra β α) : TensorAlgebra β α :=
  a * b
noncomputable abbrev QATensorSubOf {α β : Type} [CommRing β] [AddCommGroup α] [Module β α] (a : TensorAlgebra β α) (b : TensorAlgebra β α) : TensorAlgebra β α :=
  a - b
noncomputable abbrev QAFreeAddOf {α β : Type} [CommRing β] (a : FreeAlgebra β α) (b : FreeAlgebra β α) : FreeAlgebra β α :=
  a + b
noncomputable abbrev QAFreeMulOf {α β : Type} [CommRing β] (a : FreeAlgebra β α) (b : FreeAlgebra β α) : FreeAlgebra β α :=
  a * b
noncomputable abbrev QAFreeSubOf {α β : Type} [CommRing β] (a : FreeAlgebra β α) (b : FreeAlgebra β α) : FreeAlgebra β α :=
  a - b
abbrev QAIsEXOf {α β : Type} [CommRing β] [AddCommGroup α] [Module β α] (_x : ExteriorAlgebra β α) : Prop :=
  True
abbrev QAIsTAOf {α β : Type} [CommRing β] [AddCommGroup α] [Module β α] (_x : TensorAlgebra β α) : Prop :=
  True
abbrev QAIsFAOf {α β : Type} [CommRing β] (_x : FreeAlgebra β α) : Prop :=
  True
noncomputable abbrev QAExteriorAlgOf {α β : Type} [CommRing β] [AddCommGroup α] [Module β α] (A : Set α) : Set (ExteriorAlgebra β α) :=
  (Algebra.adjoin β ((ExteriorAlgebra.ι β : α →ₗ[β] ExteriorAlgebra β α) '' A) : Set (ExteriorAlgebra β α))
noncomputable abbrev QAExteriorIotaOf {α β : Type} [CommRing β] [AddCommGroup α] [Module β α] (m : α) : ExteriorAlgebra β α :=
  ExteriorAlgebra.ι β m
noncomputable abbrev QATensorAlgOf {α β : Type} [CommRing β] [AddCommGroup α] [Module β α] (A : Set α) : Set (TensorAlgebra β α) :=
  (Algebra.adjoin β ((TensorAlgebra.ι β : α →ₗ[β] TensorAlgebra β α) '' A) : Set (TensorAlgebra β α))
noncomputable abbrev QATensorIotaOf {α β : Type} [CommRing β] [AddCommGroup α] [Module β α] (m : α) : TensorAlgebra β α :=
  TensorAlgebra.ι β m
noncomputable abbrev QAFreeIotaOf {α β : Type} [CommRing β] (x : α) : FreeAlgebra β α :=
  FreeAlgebra.ι β x
noncomputable abbrev QAFreeAlgOf {α β : Type} [CommRing β] (A : Set α) : Set (FreeAlgebra β α) :=
  (Algebra.adjoin β (FreeAlgebra.ι β '' A) : Set (FreeAlgebra β α))
noncomputable abbrev QAExteriorPowerOf {α β : Type} [CommRing β] [AddCommGroup α] [Module β α] (n : ℝ) : Set (ExteriorAlgebra β α) :=
  (ExteriorAlgebra.exteriorPower β ⌊n⌋₊ α : Set (ExteriorAlgebra β α))
noncomputable abbrev QAExteriorMultiOf {α β : Type} [CommRing β] [AddCommGroup α] [Module β α] (l : List α) : ExteriorAlgebra β α :=
  ExteriorAlgebra.ιMulti β l.length l.get
noncomputable abbrev QATensorMultiOf {α β : Type} [CommRing β] [AddCommGroup α] [Module β α] (l : List α) : TensorAlgebra β α :=
  TensorAlgebra.tprod β α l.length l.get
abbrev QALinearBetweenOf {α β γ : Type} [CommRing γ] [AddCommGroup α] [Module γ α] [AddCommGroup β] [Module γ β] (f : α → β) : Prop :=
  ∃ g : α →ₗ[γ] β, ⇑g = f
noncomputable abbrev QAExteriorMapOf {α β γ : Type} [CommRing γ] [AddCommGroup α] [Module γ α] [AddCommGroup β] [Module γ β] (x : ExteriorAlgebra γ α) (f : α → β) : ExteriorAlgebra γ β :=
  ExteriorAlgebra.map (QAlin (R := γ) f) x
abbrev QASquareZeroOf {α β γ : Type} [CommRing γ] [AddCommGroup α] [Module γ α] [Ring β] [Algebra γ β] (f : α → β) : Prop :=
  ∃ g : α →ₗ[γ] β, ⇑g = f ∧ ∀ m, g m * g m = 0
open Classical in noncomputable abbrev QAExteriorLiftOf {α β γ : Type} [CommRing γ] [AddCommGroup α] [Module γ α] [Ring β] [Algebra γ β] (x : ExteriorAlgebra γ α) (f : α → β) : β :=
  if h : ∃ g : α →ₗ[γ] β, ⇑g = f ∧ ∀ m, g m * g m = 0 then ExteriorAlgebra.lift γ ⟨h.choose, h.choose_spec.2⟩ x else 0
abbrev QALinearIntoOf {α β γ : Type} [CommRing γ] [AddCommGroup α] [Module γ α] [Ring β] [Algebra γ β] (f : α → β) : Prop :=
  ∃ g : α →ₗ[γ] β, ⇑g = f
noncomputable abbrev QATensorLiftOf {α β γ : Type} [CommRing γ] [AddCommGroup α] [Module γ α] [Ring β] [Algebra γ β] (x : TensorAlgebra γ α) (f : α → β) : β :=
  TensorAlgebra.lift γ (QAlin (R := γ) f) x
noncomputable abbrev QAFreeLiftOf {α β γ : Type} [CommRing γ] [Ring β] [Algebra γ β] (x : FreeAlgebra γ α) (f : α → β) : β :=
  FreeAlgebra.lift γ f x
/-- An operation on two elements of a family of types at the same index (the first, where the indices
differ: no entry uses it there). -/
noncomputable def QAop {I : Type} {A : I → Type} (o : ∀ i, A i → A i → A i) (x y : Σ i, A i) : Σ i, A i := by
  classical exact if h : x.1 = y.1 then ⟨y.1, o y.1 (h ▸ x.2) y.2⟩ else x
@[simp] theorem QAop_mk {I : Type} {A : I → Type} (o : ∀ i, A i → A i → A i) (i : I) (x y : A i) :
    QAop o ⟨i, x⟩ ⟨i, y⟩ = ⟨i, o i x y⟩ := by simp [QAop]
/-- An element of the Clifford algebra of some quadratic form on `M`, with the form. -/
def QACliffordOf (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] : Type := Σ q : QuadraticForm R M, CliffordAlgebra q
/-- The quadratic form with these values (`0`, where there is none: no entry uses it there). -/
noncomputable def QAqf {M R : Type} [CommRing R] [AddCommGroup M] [Module R M] (f : M → R) : QuadraticForm R M := by
  classical exact if h : ∃ q : QuadraticForm R M, ⇑q = f then h.choose else 0
theorem QAqf_coe {M R : Type} [CommRing R] [AddCommGroup M] [Module R M] (q : QuadraticForm R M) : QAqf (R := R) ⇑q = q := by
  unfold QAqf; have h : ∃ q' : QuadraticForm R M, ⇑q' = ⇑q := ⟨q, rfl⟩; rw [dite_eq_left h]; exact DFunLike.coe_injective h.choose_spec
/-- An element of `R[X]/(f)` for some polynomial `f`, with the polynomial. -/
def QAAdjoinOf (R : Type) [CommRing R] : Type := Σ f : Polynomial R, AdjoinRoot f
/-- An element of the localization of `R` at some submonoid, with the submonoid. -/
def QALocalizedOf (R : Type) [CommRing R] : Type := Σ S : Submonoid R, Localization S
abbrev QACliffordSameOf {α β : Type} [CommRing β] [AddCommGroup α] [Module β α] (a : QACliffordOf β α) (b : QACliffordOf β α) : Prop :=
  a.1 = b.1
noncomputable abbrev QACliffordAddOf {α β : Type} [CommRing β] [AddCommGroup α] [Module β α] (a : QACliffordOf β α) (b : QACliffordOf β α) : QACliffordOf β α :=
  QAop (A := fun q : QuadraticForm β α => CliffordAlgebra q) (fun _ a b => a + b) a b
noncomputable abbrev QACliffordMulOf {α β : Type} [CommRing β] [AddCommGroup α] [Module β α] (a : QACliffordOf β α) (b : QACliffordOf β α) : QACliffordOf β α :=
  QAop (A := fun q : QuadraticForm β α => CliffordAlgebra q) (fun _ a b => a * b) a b
noncomputable abbrev QACliffordSubOf {α β : Type} [CommRing β] [AddCommGroup α] [Module β α] (a : QACliffordOf β α) (b : QACliffordOf β α) : QACliffordOf β α :=
  QAop (A := fun q : QuadraticForm β α => CliffordAlgebra q) (fun _ a b => a - b) a b
noncomputable abbrev QACliffordAlgOf {α β : Type} [CommRing β] [AddCommGroup α] [Module β α] (q : α → β) : Set (QACliffordOf β α) :=
  {x | x.1 = QAqf q}
abbrev QACliffordOverOf {α β : Type} [CommRing β] [AddCommGroup α] [Module β α] (q : α → β) (x : QACliffordOf β α) : Prop :=
  ⇑x.1 = q
noncomputable abbrev QACliffordIotaOf {α β : Type} [CommRing β] [AddCommGroup α] [Module β α] (m : α) (q : α → β) : QACliffordOf β α :=
  ⟨QAqf q, CliffordAlgebra.ι _ m⟩
noncomputable abbrev QACliffordScalarOf {α β : Type} [CommRing β] [AddCommGroup α] [Module β α] (r : β) (q : α → β) : QACliffordOf β α :=
  ⟨QAqf q, algebraMap β _ r⟩
noncomputable abbrev QACliffordReverseOf {α β : Type} [CommRing β] [AddCommGroup α] [Module β α] (x : QACliffordOf β α) : QACliffordOf β α :=
  ⟨x.1, CliffordAlgebra.reverse x.2⟩
noncomputable abbrev QACliffordInvoluteOf {α β : Type} [CommRing β] [AddCommGroup α] [Module β α] (x : QACliffordOf β α) : QACliffordOf β α :=
  ⟨x.1, CliffordAlgebra.involute x.2⟩
noncomputable abbrev QACliffordEvenOf {α β : Type} [CommRing β] [AddCommGroup α] [Module β α] (q : α → β) : Set (QACliffordOf β α) :=
  Sigma.mk (QAqf q) '' (CliffordAlgebra.even (QAqf q) : Set (CliffordAlgebra (QAqf q)))
noncomputable abbrev QACliffordPinOf {α β : Type} [CommRing β] [AddCommGroup α] [Module β α] (q : α → β) : Set (QACliffordOf β α) :=
  Sigma.mk (QAqf q) '' (pinGroup (QAqf q) : Set (CliffordAlgebra (QAqf q)))
noncomputable abbrev QACliffordSpinOf {α β : Type} [CommRing β] [AddCommGroup α] [Module β α] (q : α → β) : Set (QACliffordOf β α) :=
  Sigma.mk (QAqf q) '' (spinGroup (QAqf q) : Set (CliffordAlgebra (QAqf q)))
noncomputable abbrev QACliffordLipschitzOf {α β : Type} [CommRing β] [AddCommGroup α] [Module β α] (q : α → β) : Set (QACliffordOf β α) :=
  Sigma.mk (QAqf q) '' {y : CliffordAlgebra (QAqf q) | ∃ u ∈ lipschitzGroup (QAqf q), (u : CliffordAlgebra (QAqf q)) = y}
noncomputable abbrev QACliffordEvenOddOf {α β : Type} [CommRing β] [AddCommGroup α] [Module β α] (q : α → β) (n : ℝ) : Set (QACliffordOf β α) :=
  Sigma.mk (QAqf q) '' (CliffordAlgebra.evenOdd (QAqf q) (⌊n⌋₊ : ZMod 2) : Set (CliffordAlgebra (QAqf q)))
abbrev QALinearFormOf {α β : Type} [CommRing β] [AddCommGroup α] [Module β α] (f : α → β) : Prop :=
  ∃ g : α →ₗ[β] β, ⇑g = f
noncomputable abbrev QACliffordContractLeftOf {α β : Type} [CommRing β] [AddCommGroup α] [Module β α] (x : QACliffordOf β α) (f : α → β) : QACliffordOf β α :=
  ⟨x.1, CliffordAlgebra.contractLeft (QAlin (R := β) f) x.2⟩
noncomputable abbrev QACliffordContractRightOf {α β : Type} [CommRing β] [AddCommGroup α] [Module β α] (x : QACliffordOf β α) (f : α → β) : QACliffordOf β α :=
  ⟨x.1, CliffordAlgebra.contractRight x.2 (QAlin (R := β) f)⟩
abbrev QAAdjoinSameOf {α : Type} [CommRing α] (a : QAAdjoinOf α) (b : QAAdjoinOf α) : Prop :=
  a.1 = b.1
noncomputable abbrev QAAdjoinAddOf {α : Type} [CommRing α] (a : QAAdjoinOf α) (b : QAAdjoinOf α) : QAAdjoinOf α :=
  QAop (A := fun f : Polynomial α => AdjoinRoot f) (fun _ a b => a + b) a b
noncomputable abbrev QAAdjoinMulOf {α : Type} [CommRing α] (a : QAAdjoinOf α) (b : QAAdjoinOf α) : QAAdjoinOf α :=
  QAop (A := fun f : Polynomial α => AdjoinRoot f) (fun _ a b => a * b) a b
noncomputable abbrev QAAdjoinSubOf {α : Type} [CommRing α] (a : QAAdjoinOf α) (b : QAAdjoinOf α) : QAAdjoinOf α :=
  QAop (A := fun f : Polynomial α => AdjoinRoot f) (fun _ a b => a - b) a b
noncomputable abbrev QAAdjoinRootEltOf {α : Type} [CommRing α] (f : Polynomial α) : QAAdjoinOf α :=
  ⟨f, AdjoinRoot.root f⟩
noncomputable abbrev QAAdjoinConstOf {α : Type} [CommRing α] (a : α) (f : Polynomial α) : QAAdjoinOf α :=
  ⟨f, AdjoinRoot.of f a⟩
noncomputable abbrev QAAdjoinMkOf {α : Type} [CommRing α] (g : Polynomial α) (f : Polynomial α) : QAAdjoinOf α :=
  ⟨f, AdjoinRoot.mk f g⟩
abbrev QAAdjoinLiftableOf {α β : Type} [CommRing α] [CommRing β] (z : QAAdjoinOf α) (i : α → β) (b : β) : Prop :=
  ∃ φ : α →+* β, ⇑φ = i ∧ z.1.eval₂ φ b = 0
open Classical in noncomputable abbrev QAAdjoinLiftOf {α β : Type} [CommRing α] [CommRing β] (z : QAAdjoinOf α) (i : α → β) (b : β) : β :=
  if h : ∃ φ : α →+* β, ⇑φ = i ∧ z.1.eval₂ φ b = 0 then AdjoinRoot.lift h.choose b (by rw [h.choose_spec.1 |> fun e => (DFunLike.coe_injective (e.trans h.choose_spec.1.symm) : h.choose = h.choose)]; exact h.choose_spec.2) z.2 else 0
abbrev QALocalizedSameOf {α : Type} [CommRing α] (a : QALocalizedOf α) (b : QALocalizedOf α) : Prop :=
  a.1 = b.1
noncomputable abbrev QALocalizedAddOf {α : Type} [CommRing α] (a : QALocalizedOf α) (b : QALocalizedOf α) : QALocalizedOf α :=
  QAop (A := fun S : Submonoid α => Localization S) (fun _ a b => a + b) a b
noncomputable abbrev QALocalizedMulOf {α : Type} [CommRing α] (a : QALocalizedOf α) (b : QALocalizedOf α) : QALocalizedOf α :=
  QAop (A := fun S : Submonoid α => Localization S) (fun _ a b => a * b) a b
noncomputable abbrev QALocalizedSubOf {α : Type} [CommRing α] (a : QALocalizedOf α) (b : QALocalizedOf α) : QALocalizedOf α :=
  QAop (A := fun S : Submonoid α => Localization S) (fun _ a b => a - b) a b
abbrev QALocalDenominatorOf {α : Type} [CommRing α] (s : α) (S : Set α) : Prop :=
  s ∈ Submonoid.closure S
open Classical in noncomputable abbrev QALocalizedMkOf {α : Type} [CommRing α] (a : α) (s : α) (S : Set α) : QALocalizedOf α :=
  if h : s ∈ Submonoid.closure S then ⟨Submonoid.closure S, Localization.mk a ⟨s, h⟩⟩ else ⟨Submonoid.closure S, Localization.mk a 1⟩
noncomputable abbrev QALocalizedOneOf {α : Type} [CommRing α] (a : α) (S : Set α) : QALocalizedOf α :=
  ⟨Submonoid.closure S, Localization.monoidOf (Submonoid.closure S) a⟩
/-- The `p^n`-th root of `x` in the perfect closure. -/
def QAPerfectMk {K : Type} [CommRing K] (p : ℕ) (h : p.Prime ∧ CharP K p) (n : ℕ) (x : K) : @PerfectClosure K _ p ⟨h.1⟩ h.2 :=
  @PerfectClosure.mk K _ p ⟨h.1⟩ h.2 (n, x)
abbrev QAPerfectEqOf {α : Type} [CommRing α] (m : ℝ) (y : α) (n : ℝ) (p : ℝ) (x : α) : Prop :=
  ∃ h : ⌊p⌋₊.Prime ∧ CharP α ⌊p⌋₊, ((⌊p⌋₊ : ℕ) : ℝ) = p ∧ ((⌊m⌋₊ : ℕ) : ℝ) = m ∧ ((⌊n⌋₊ : ℕ) : ℝ) = n ∧ QAPerfectMk ⌊p⌋₊ h ⌊m⌋₊ x = QAPerfectMk ⌊p⌋₊ h ⌊n⌋₊ y
noncomputable instance QAAbelianizationGroup (α : Type) [Group α] : CommGroup (Abelianization α) := inferInstance
noncomputable abbrev QAAbelianizationClsOf {α : Type} [Group α] (x : α) : Abelianization α :=
  Abelianization.of x
abbrev QAHomToAbelianOf {α β : Type} [Group α] [CommGroup β] (f : α → β) : Prop :=
  ∃ φ : α →* β, ⇑φ = f
open Classical in noncomputable abbrev QAAbelianizationLiftOf {α β : Type} [Group α] [CommGroup β] (z : Abelianization α) (f : α → β) : β :=
  if h : ∃ φ : α →* β, ⇑φ = f then Abelianization.lift h.choose z else 1
/-- The fractional ideal with these elements (`0`, where there is none: no entry uses it there). -/
noncomputable def QAfrac {K : Type} (R : Type) [CommRing R] [Field K] [Algebra R K] (s : Set K) : FractionalIdeal (nonZeroDivisors R) K := by
  classical exact if h : ∃ I : FractionalIdeal (nonZeroDivisors R) K, ((I : Submodule R K) : Set K) = s then h.choose else 0
abbrev QAIsFractionalIdealOf {α β : Type} [CommRing β] [Field α] [Algebra β α] (s : Set α) : Prop :=
  ∃ I : FractionalIdeal (nonZeroDivisors β) α, ((I : Submodule β α) : Set α) = s
noncomputable abbrev QAFracOfIdealOf {α β : Type} [CommRing β] [Field α] [Algebra β α] (I : Set β) : Set α :=
  ((((Ideal.span I : Ideal β) : FractionalIdeal (nonZeroDivisors β) α) : Submodule β α) : Set α)
noncomputable abbrev QAFracPrincipalOf {α β : Type} [CommRing β] [Field α] [Algebra β α] [IsFractionRing β α] (x : α) : Set α :=
  ((FractionalIdeal.spanSingleton (nonZeroDivisors β) x : Submodule β α) : Set α)
noncomputable abbrev QAFracNumOf {α β : Type} [CommRing β] [Field α] [Algebra β α] (I : Set α) : Set β :=
  ((QAfrac β I).num : Set β)
noncomputable abbrev QAFracDenOf {α β : Type} [CommRing β] [Field α] [Algebra β α] (I : Set α) : β :=
  ((QAfrac β I).den : β)
abbrev QAFracNormableOf {α β : Type} [CommRing β] [IsDedekindDomain β] [Field α] [Algebra β α] [IsFractionRing β α] (s : Set α) : Prop :=
  (∃ I : FractionalIdeal (nonZeroDivisors β) α, ((I : Submodule β α) : Set α) = s) ∧ Module.Free ℤ β ∧ Module.Finite ℤ β
open Classical in noncomputable abbrev QAFracNormOf {α β : Type} [CommRing β] [IsDedekindDomain β] [Field α] [Algebra β α] [IsFractionRing β α] (I : Set α) : ℝ :=
  if h : Module.Free ℤ β ∧ Module.Finite ℤ β then (haveI := h.1; haveI := h.2; ((FractionalIdeal.absNorm (QAfrac β I) : ℚ) : ℝ)) else 0
abbrev QAWittPrimeOf {α : Type} [CommRing α] (p : ℝ) : Prop :=
  ((⌊p⌋₊ : ℕ) : ℝ) = p ∧ (⌊p⌋₊).Prime
/-- The Witt vector with these coefficients. -/
def QAwitt {R : Type} (p : ℕ) (x : ℝ → R) : WittVector p R := WittVector.mk p fun n => x n
noncomputable abbrev QAWittVerschiebungOf {α : Type} [CommRing α] (x : ℝ → α) (n : ℝ) : α :=
  (WittVector.verschiebung (p := 2) (QAwitt 2 x)).coeff ⌊n⌋₊
open Classical in noncomputable abbrev QAWittFrobeniusOf {α : Type} [CommRing α] (x : ℝ → α) (n : ℝ) (p : ℝ) : α :=
  if h : ⌊p⌋₊.Prime then (haveI := Fact.mk h; (WittVector.frobenius (QAwitt ⌊p⌋₊ x)).coeff ⌊n⌋₊) else 0
open Classical in noncomputable abbrev QAWittGhostOf {α : Type} [CommRing α] (x : ℝ → α) (n : ℝ) (p : ℝ) : α :=
  if h : ⌊p⌋₊.Prime then (haveI := Fact.mk h; WittVector.ghostComponent ⌊n⌋₊ (QAwitt ⌊p⌋₊ x)) else 0
open Classical in noncomputable abbrev QAWittInitOf {α : Type} [CommRing α] (x : ℝ → α) (k : ℝ) (n : ℝ) (p : ℝ) : α :=
  if h : ⌊p⌋₊.Prime then (haveI := Fact.mk h; (WittVector.init ⌊k⌋₊ (QAwitt ⌊p⌋₊ x)).coeff ⌊n⌋₊) else 0
noncomputable abbrev QAWittTeichmullerOf {α : Type} [CommRing α] (a : α) (n : ℝ) : α :=
  (haveI := Fact.mk Nat.prime_two; (WittVector.teichmuller 2 a).coeff ⌊n⌋₊)
/-- A `p`-adic number for some prime `p`, with the prime. -/
def QAPadicOf : Type := Σ p : Nat.Primes, @Padic p.1 ⟨p.2⟩
/-- The `p`-adic integer with this value (`0`, where the norm is greater than 1: no entry uses it there). -/
noncomputable def QApint (x : QAPadicOf) : @PadicInt x.1.1 ⟨x.1.2⟩ := by
  haveI := Fact.mk x.1.2; classical exact if h : ‖x.2‖ ≤ 1 then ⟨x.2, h⟩ else 0
instance QAPadicNonempty : Nonempty QAPadicOf := ⟨⟨⟨2, Nat.prime_two⟩, haveI := Fact.mk Nat.prime_two; 0⟩⟩
abbrev QAPadicSameOf  (a : QAPadicOf) (b : QAPadicOf) : Prop :=
  a.1 = b.1
noncomputable abbrev QAPadicAddOf  (a : QAPadicOf) (b : QAPadicOf) : QAPadicOf :=
  QAop (A := fun p : Nat.Primes => @Padic p.1 ⟨p.2⟩) (fun p a b => haveI := Fact.mk p.2; a + b) a b
noncomputable abbrev QAPadicMulOf  (a : QAPadicOf) (b : QAPadicOf) : QAPadicOf :=
  QAop (A := fun p : Nat.Primes => @Padic p.1 ⟨p.2⟩) (fun p a b => haveI := Fact.mk p.2; a * b) a b
noncomputable abbrev QAPadicSubOf  (a : QAPadicOf) (b : QAPadicOf) : QAPadicOf :=
  QAop (A := fun p : Nat.Primes => @Padic p.1 ⟨p.2⟩) (fun p a b => haveI := Fact.mk p.2; a - b) a b
abbrev QAIsPrimeNumberOf  (p : ℝ) : Prop :=
  ((⌊p⌋₊ : ℕ) : ℝ) = p ∧ (⌊p⌋₊).Prime
abbrev QAPadicIntegralOf  (x : QAPadicOf) : Prop :=
  (haveI := Fact.mk x.1.2; ‖x.2‖ ≤ 1)
abbrev QAPadicNonzeroOf  (x : QAPadicOf) : Prop :=
  (haveI := Fact.mk x.1.2; x.2 ≠ 0)
noncomputable abbrev QAPadicFieldOf  (p : ℝ) : Set (QAPadicOf) :=
  {x | (x.1.1 : ℝ) = p}
noncomputable abbrev QAPadicIntegersOf  (p : ℝ) : Set (QAPadicOf) :=
  {x | (x.1.1 : ℝ) = p ∧ (haveI := Fact.mk x.1.2; x.2 ∈ PadicInt.subring x.1.1)}
noncomputable abbrev QAPadicNormOf  (x : QAPadicOf) : ℝ :=
  (haveI := Fact.mk x.1.2; ‖x.2‖)
noncomputable abbrev QAPadicValuationOf  (x : QAPadicOf) : ℝ :=
  (haveI := Fact.mk x.1.2; ((x.2.valuation : ℤ) : ℝ))
noncomputable abbrev QAPadicResidueOf  (x : QAPadicOf) : ℝ :=
  (haveI := Fact.mk x.1.2; ((QApint x).zmodRepr : ℝ))
noncomputable abbrev QAPadicApprOf  (x : QAPadicOf) (n : ℝ) : ℝ :=
  (haveI := Fact.mk x.1.2; ((QApint x).appr ⌊n⌋₊ : ℝ))
noncomputable abbrev QAPadicMahlerOf  (x : QAPadicOf) (n : ℝ) : QAPadicOf :=
  ⟨x.1, (haveI := Fact.mk x.1.2; ((mahler ⌊n⌋₊ (QApint x) : ℤ_[x.1.1]) : ℚ_[x.1.1]))⟩
noncomputable abbrev QAGeneralLinearOf {α β : Type} [CommRing β] [AddCommGroup α] [Module β α]  : Set (α → α) :=
  {f | ∃ g : LinearMap.GeneralLinearGroup β α, ⇑(g.toLinearEquiv) = f}
noncomputable abbrev argminOf {α β : Type} [Nonempty α] [LT β] [WellFoundedLT β] (f : α → β) : α := Function.argmin f

-- (end of segment A)

end Leanify.Types
